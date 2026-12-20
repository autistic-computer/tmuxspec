import Tmuxspec.Server.QueueCore

namespace Tmuxspec.Server.Queue

open Tmuxspec.Parse (bytes)

inductive Disposition where
  | normal
  | error
  | wait
deriving DecidableEq, Repr, Inhabited

inductive WaitOp where
  | wait
  | signal
  | lock
  | unlock
deriving DecidableEq, Repr

structure ChannelResult where
  channel : Option Channel
  resumed : List Nat := []
  disposition : Disposition := .normal
  message : Option Bytes := none
deriving DecidableEq, Repr

def removable (channel : Channel) : Bool :=
  !channel.locked && channel.waiters.isEmpty && channel.woken

def emptyChannel (channel : Channel) : Bool :=
  !channel.locked && !channel.woken && channel.waiters.isEmpty && channel.lockers.isEmpty

def removeWoken (channel : Channel) : Option Channel :=
  if removable channel then none else some channel

def channelStep (op : WaitOp) (name : Bytes) (old : Option Channel)
    (item : Nat) (hasClient : Bool) : ChannelResult :=
  let channel := old.getD {}
  match op with
  | .wait =>
    if !hasClient then ⟨old, [], .error, some (bytes "not able to wait")⟩
    else if channel.woken then { channel := removeWoken channel }
    else { channel := some { channel with waiters := channel.waiters ++ [item] }
           disposition := .wait }
  | .signal =>
    if channel.waiters.isEmpty && !channel.woken then
      { channel := some { channel with woken := true } }
    else
      { channel := removeWoken { channel with waiters := [] }, resumed := channel.waiters }
  | .lock =>
    if !hasClient then ⟨old, [], .error, some (bytes "not able to lock")⟩
    else if channel.locked then
      { channel := some { channel with lockers := channel.lockers ++ [item] }
        disposition := .wait }
    else { channel := some { channel with locked := true } }
  | .unlock =>
    if !channel.locked then ⟨old, [], .error, some (bytes "channel " ++ name ++ bytes " not locked")⟩
    else match channel.lockers with
      | [] => { channel := removeWoken { channel with locked := false } }
      | locker :: rest => { channel := some { channel with lockers := rest }, resumed := [locker] }

def setChannel (q : QueueData) (name : Bytes) (channel : Option Channel) : QueueData :=
  { q with channels := match channel with
      | none => q.channels.filter (·.1 != name)
      | some ch => put q.channels name ch }

def itemAt (q : QueueData) (id : Nat) : Option Item :=
  q.queues.findSome? fun entry => entry.2.find? (·.id == id)

def isCliWaiter (q : QueueData) (id : Nat) : Bool :=
  (itemAt q id).any fun item => item.client.isNone && (contextAt q item.context).commandLine

def hasCliChannelWait (q : QueueData) : Bool :=
  q.channels.any fun (_, ch) =>
    (ch.waiters ++ ch.lockers).any (isCliWaiter q)

def hasCliEventWait (q : QueueData) : Bool :=
  q.eventWaiters.any fun waiter => isCliWaiter q waiter.item

def waiterName (st : State) (q : QueueData) (id : Nat) : Bytes :=
  ((itemAt q id).bind (fun item => clientAt st item.client)).map (·.name) |>.getD []

def waiterMatches (st : State) (q : QueueData) (id : Nat) (client : Bytes) : Bool :=
  !isCliWaiter q id && waiterName st q id == client

def wakeNamed (st : State) (q : QueueData) (name client : Bytes) : QueueData :=
  match get q.channels name with
  | none => q
  | some ch =>
    let matchName := fun id => waiterMatches st q id client
    let updated := match ch.waiters.find? matchName with
      | some id => some (id, { ch with waiters := ch.waiters.filter (· != id) })
      | none => (ch.lockers.find? matchName).map fun id =>
          (id, { ch with lockers := ch.lockers.filter (· != id) })
    match updated with
    | none => q
    | some (id, ch) =>
      continueItems (setChannel q name (if emptyChannel ch then none else some ch)) [id]

def clientLostEvents (q : QueueData) (client : Nat) : QueueData :=
  let (lost, kept) := q.eventWaiters.partition
    (fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client))
  continueItems { q with eventWaiters := kept } (lost.map EventWaiter.item)

def waiterBelongs (q : QueueData) (client item : Nat) : Bool :=
  (itemAt q item).any (·.client == some client)

def Channel.dropClient (q : QueueData) (client : Nat) (ch : Channel) : Channel :=
  { ch with
    waiters := ch.waiters.filter (fun id => !waiterBelongs q client id)
    lockers := ch.lockers.filter (fun id => !waiterBelongs q client id) }

def clientLostChannels (q : QueueData) (client : Nat) : QueueData :=
  let ordered := q.channels.mergeSort (fun a b => bytesLE a.1 b.1)
  let resumed := ordered.flatMap (fun (_, ch) =>
    (ch.waiters ++ ch.lockers).filter (waiterBelongs q client))
  let channels := q.channels.filterMap fun (name, ch) =>
    let ch := ch.dropClient q client
    if emptyChannel ch then none else some (name, ch)
  continueItems { q with channels } resumed

def clientLost (q : QueueData) (client : Nat) : QueueData :=
  clientLostChannels (clientLostEvents q client) client

def waitFor (st : State) (q : QueueData) (prep : Prepared) (commandLine : Bool := false) :
    Except Bytes (QueueData × Disposition) := do
  let cmd := prep.command
  let name := cmd.args.head?.map valueText |>.getD []
  if cmd.has 'l' then
    let ch := (get q.channels name).getD {}
    let q := (ch.waiters ++ ch.lockers).foldl (fun q id =>
      print st q prep.client (waiterName st q id)) q
    return (q, .normal)
  if let some client := cmd.flag 'w' then return (wakeNamed st q name client, .normal)
  let op := if cmd.has 'S' then .signal else if cmd.has 'L' then .lock
    else if cmd.has 'U' then .unlock else .wait
  let result := channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)
  let q := continueItems (setChannel q name result.channel) result.resumed
  let q := result.message.elim q (error st q prep.client (some cmd))
  return (q, result.disposition)

end Tmuxspec.Server.Queue
