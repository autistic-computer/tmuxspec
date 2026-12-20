import Tmuxspec.Format.TotalRichThm
import Tmuxspec.Format.Fixture
import Tmuxspec.Server.Formats
import Tmuxspec.Server.BaseExample

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    unfold List.lookup at h
    cases heq : (k == a) with
    | true =>
      simp only [heq] at h
      injection h with hvb
      subst hvb
      have hka : k = a := beq_iff_eq.mp heq
      subst hka
      exact List.mem_cons_self ..
    | false =>
      simp only [heq] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem scanStep_eq_of_noJobs {f1 f2 : Flags} (h : f1.noJobs = f2.noJobs)
    (b : Option Nat) (first : UInt8) (tail : Bytes) :
    scanStep f1 b first tail = scanStep f2 b first tail := by
  unfold scanStep
  split
  · unfold hashStep
    split <;> try rfl
    split <;> try rfl
    simp [h]
  · rfl

theorem scanKeys_eq_of_noJobs {f1 f2 : Flags} (h : f1.noJobs = f2.noJobs) :
    ∀ (s : Bytes) (b : Option Nat), scanKeys f1 s b = scanKeys f2 s b
  | [], _ => by
    rw [scanKeys.eq_def (flags := f1), scanKeys.eq_def (flags := f2)]
  | first :: tail, b => by
    rw [scanKeys.eq_def (flags := f1), scanKeys.eq_def (flags := f2)]
    dsimp only
    rw [scanStep_eq_of_noJobs h b first tail]
    cases scanStep f2 b first tail with
    | error _ => rfl
    | ok act =>
      cases act with
      | stop _ => rfl
      | next _ extra nb => exact scanKeys_eq_of_noJobs h (tail.drop extra) nb
      | key _ extra nb => exact congrArg (Option.map _) (scanKeys_eq_of_noJobs h (tail.drop extra) nb)
termination_by s _ => s.length
decreasing_by all_goals simp <;> omega

theorem richFormat_of_scanKeys_nil (caps : Caps) (flags : Flags) (name : Bytes → Prop)
    (maxObs maxLoop : Nat) (ancestors : List LoopKind) (input : Bytes)
    (htf : flags.time = false)
    (h0 : scanKeys { noJobs := false } (cString input) none = some [])
    (h1 : scanKeys { noJobs := true } (cString input) none = some []) :
    ∀ depth, RichFormat caps flags name maxObs maxLoop ancestors depth input
  | 0 => trivial
  | _ + 1 => by
    have hsk : scanKeys flags (cString input) none = some [] := by
      cases hnj : flags.noJobs with
      | false => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := false }) hnj, h0]
      | true => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := true }) hnj, h1]
    exact ⟨Or.inl (by simp [htf]), [], hsk, fun _ hm => by cases hm⟩

def totalCharacters : Tmuxspec.Find.CharacterTable :=
  fun cp => some ⟨cp, cp, 0⟩

def totalWidths : Widths :=
  fun _ => some 1

def richFixture : Given Fixture :=
  { fixture with characters := totalCharacters, width := totalWidths }

def richFixtureCaps : Caps :=
  { timeDiff := true
    widths := true
    characters := true
    loops := true
    rescan := true
    regex := true }

def FixtureLocOk (loc : Locals) : Prop :=
  ∀ pair ∈ loc, (cString pair.2).length ≤ 22 ∧ (cString pair.2).contains 35 = false

def fixtureRowEntriesOk (kind : LoopKind) (rows : List (LoopItem Fixture)) : Bool :=
  rows.length ≤ 4 &&
  rows.zipIdx.all fun (row, idx) =>
    (rowLocals kind rows.toArray idx ++ row.entries).all fun pair =>
      (cString pair.2).length ≤ 22 && !(cString pair.2).contains 35

theorem fixtureRows_ok_sessions (cur : Bool) (byName rev : Bool) :
    fixtureRowEntriesOk .sessions
      (let rows : List (LoopItem Fixture) :=
        let zed : LoopItem Fixture := { scope := .zed, current := cur }
        let alpha : LoopItem Fixture := { scope := .alpha }
        if byName then [alpha, zed] else [zed, alpha]
       if rev then rows.reverse else rows) = true := by
  cases cur <;> cases byName <;> cases rev <;> decide +kernel

theorem fixtureRows_ok_windows (byName rev : Bool) :
    fixtureRowEntriesOk .windows
      (let rows : List (LoopItem Fixture) :=
        let main : LoopItem Fixture := { scope := .main, current := true, index := 2, userOptions := entries [("@tag", "A")] }
        let alt : LoopItem Fixture := { scope := .alt, index := 7, userOptions := entries [("@tag", "B")] }
        if byName then [alt, main] else [main, alt]
       if rev then rows.reverse else rows) = true := by
  cases byName <;> cases rev <;> decide +kernel

theorem fixtureRows_ok_panes (byIndex rev : Bool) :
    fixtureRowEntriesOk .panes
      (let rows : List (LoopItem Fixture) :=
        let active : LoopItem Fixture := { scope := .activePane, current := true, index := 0 }
        let floating : LoopItem Fixture := { scope := .floatingPane, index := 1 }
        if byIndex then [active, floating] else [floating, active]
       if rev then rows.reverse else rows) = true := by
  cases byIndex <;> cases rev <;> decide +kernel

theorem fixtureRows_ok_clients (byName rev : Bool) :
    fixtureRowEntriesOk .clients
      (let rows : List (LoopItem Fixture) :=
        let ann : LoopItem Fixture := { scope := .ann }
        let zoe : LoopItem Fixture := { scope := .zoe }
        if byName then [ann, zoe] else [zoe, ann]
       if rev then rows.reverse else rows) = true := by
  cases byName <;> cases rev <;> decide +kernel

theorem fixtureRows_ok_options (sel : OptionScope) (sc : Fixture) (sort : SortCriteria) :
    fixtureRowEntriesOk (.options sel) (fixtureRows sc (.options sel) sort) = true := by
  cases sel <;> cases sc <;>
    (unfold fixtureRows; dsimp only;
     simp only [LoopKind.sortScratch, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
     decide +kernel)

theorem fixtureRows_ok_environment (sel : EnvironmentScope) (sc : Fixture) (sort : SortCriteria) :
    fixtureRowEntriesOk (.environment sel) (fixtureRows sc (.environment sel) sort) = true := by
  cases sel <;> cases sc <;>
    (unfold fixtureRows; dsimp only;
     simp only [LoopKind.sortScratch, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
     decide +kernel)

theorem fixtureRows_all_ok (sc : Fixture) (kind : LoopKind) (sort : SortCriteria) :
    fixtureRowEntriesOk kind (fixtureRows sc kind sort) = true := by
  cases kind with
  | sessions =>
    simpa [fixtureRows, LoopKind.sortScratch] using
      fixtureRows_ok_sessions (sc != .noContext) (sort.order == .name) sort.reversed
  | windows =>
    simpa [fixtureRows, LoopKind.sortScratch] using
      fixtureRows_ok_windows (sort.order == .name) sort.reversed
  | panes =>
    simpa [fixtureRows, LoopKind.sortScratch] using
      fixtureRows_ok_panes (sort.order == .index) sort.reversed
  | clients =>
    simpa [fixtureRows, LoopKind.sortScratch] using
      fixtureRows_ok_clients (sort.order == .name) sort.reversed
  | options sel => exact fixtureRows_ok_options sel sc sort
  | environment sel => exact fixtureRows_ok_environment sel sc sort

theorem richFixture_reachable_locOk {sc : Fixture} {loc : Locals}
    (hr : RichReachable richFixture true .root [] sc loc) : FixtureLocOk loc := by
  induction hr with
  | refl => intro _ h; cases h
  | @step sc' _ kind sort _ _ _ _ _ hmem _ =>
    have hok := fixtureRows_all_ok sc' kind sort
    unfold fixtureRowEntriesOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    intro pair hp
    exact hok.2 _ hmem pair hp

theorem fixtureOptions_ok :
    fixtureOptions.all (fun p => (cString p.2).length ≤ 22 && !(cString p.2).contains 35) = true := by
  decide +kernel

theorem fixtureBuiltins_ok (sc : Fixture) :
    (fixtureBuiltins sc).all (fun p => (cString p.2).length ≤ 22 && !(cString p.2).contains 35) = true := by
  cases sc <;> decide +kernel

theorem fixtureTexts_length_ok :
    fixtureTexts.all (fun p => (cString p.2).length ≤ 22) = true := by
  decide +kernel

theorem fixtureLookup_not_outside (sc : Fixture) (mode : LookupMode) (loc : Locals) (key : Bytes) (r : Reason) :
    fixtureLookup sc mode loc key ≠ .outside r := by
  unfold fixtureLookup
  cases (fixtureOptions ++ fixtureBuiltins sc ++ loc).lookup key with
  | some _ => simp
  | none =>
    simp only
    split
    · split
      · simp
      · cases fixtureTexts.lookup key with
        | some _ => simp
        | none =>
          simp only
          split
          · simp
          · split
            · simp
            · split
              · simp
              · split
                · simp
                · split <;> simp
    · simp

theorem richFixture_lookup_length (sc : Fixture) (loc : Locals) (hloc : FixtureLocOk loc) (key : Bytes) :
    (valueText (richFixture.lookup sc .ordinary loc key)).length ≤ 22 := by
  change (valueText (fixtureLookup sc .ordinary loc key)).length ≤ 22
  unfold fixtureLookup
  cases h1 : (fixtureOptions ++ fixtureBuiltins sc ++ loc).lookup key with
  | some v =>
    have hmem := mem_of_lookup_eq_some h1
    simp only [List.mem_append] at hmem
    rcases hmem with (ho | hb) | hl
    · have h := List.all_eq_true.mp fixtureOptions_ok (key, v) ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · have h := List.all_eq_true.mp (fixtureBuiltins_ok sc) (key, v) hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · exact (hloc (key, v) hl).1
  | none =>
    simp only
    split
    · split
      · decide +kernel
      · cases h2 : fixtureTexts.lookup key with
        | some v =>
          have hmem := mem_of_lookup_eq_some h2
          have h := List.all_eq_true.mp fixtureTexts_length_ok (key, v) hmem
          simp only [decide_eq_true_eq] at h
          exact h
        | none =>
          simp only
          split
          · exact Nat.zero_le _
          · split
            · decide +kernel
            · split
              · decide +kernel
              · split
                · decide +kernel
                · split
                  · decide +kernel
                  · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem richFixture_clientQuery_ok (sc : Fixture) (q : ClientQuery) (key : Bytes) :
    (cString (richFixture.clientQuery sc q key)).length ≤ 22 ∧
    (cString (richFixture.clientQuery sc q key)).contains 35 = false := by
  change (cString (fixture.clientQuery sc q key)).length ≤ 22 ∧
    (cString (fixture.clientQuery sc q key)).contains 35 = false
  dsimp only [fixture]
  split
  · exact ⟨Nat.zero_le _, rfl⟩
  · cases q with
    | capability =>
      dsimp only
      cases _ : (key == bytes "cup") <;> decide +kernel
    | feature =>
      dsimp only
      cases _ : (key == bytes "utf8") <;> decide +kernel
    | environment =>
      by_cases h : (key == bytes "TERM") = true
      · simp only [h, ↓reduceIte]; decide +kernel
      · have hf : (key == bytes "TERM") = false := bool_eq_false_of_ne_true h
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; decide +kernel

theorem richFixture_bounded :
    RichBounded richFixtureCaps richFixture .root [] (fun _ => True) 22 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro sc loc hr key _
    exact richFixture_lookup_length sc loc (richFixture_reachable_locOk hr) key
  · intro sc loc _ q key
    exact (richFixture_clientQuery_ok sc q key).1
  · intro _ sc loc _ kind sort _
    have hok := fixtureRows_all_ok sc kind sort
    unfold fixtureRowEntriesOk at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1

theorem fixtureText_shell_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) (d : Nat) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "a b#c]")) :=
  richFormat_of_scanKeys_nil richFixtureCaps f (fun _ => True) 22 4 anc _ htf
    (by decide +kernel) (by decide +kernel) d

theorem fixtureText_datefmt_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) (d : Nat) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "%Y##,%m#")) :=
  richFormat_of_scanKeys_nil richFixtureCaps f (fun _ => True) 22 4 anc _ htf
    (by decide +kernel) (by decide +kernel) d

theorem fixtureText_sty_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) (d : Nat) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "#[fg=red]AB#[default]C")) :=
  richFormat_of_scanKeys_nil richFixtureCaps f (fun _ => True) 22 4 anc _ htf
    (by decide +kernel) (by decide +kernel) d

theorem fixtureText_escsty_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) (d : Nat) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "##[x]")) :=
  richFormat_of_scanKeys_nil richFixtureCaps f (fun _ => True) 22 4 anc _ htf
    (by decide +kernel) (by decide +kernel) d

theorem fixtureText_badsty_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) (d : Nat) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "A#[bad")) :=
  richFormat_of_scanKeys_nil richFixtureCaps f (fun _ => True) 22 4 anc _ htf
    (by decide +kernel) (by decide +kernel) d

theorem fixtureText_hash3_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) (d : Nat) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "###x")) :=
  richFormat_of_scanKeys_nil richFixtureCaps f (fun _ => True) 22 4 anc _ htf
    (by decide +kernel) (by decide +kernel) d

theorem fixtureText_sigil_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) :
    ∀ d, RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "#{yes}"))
  | 0 => trivial
  | d + 1 => by
    have hsk : scanKeys f (cString (cString (bytes "#{yes}"))) none = some [bytes "yes"] := by
      cases hnj : f.noJobs with
      | false => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := false }) hnj]; decide +kernel
      | true => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := true }) hnj]; decide +kernel
    refine ⟨Or.inl (by simp [htf]), [bytes "yes"], hsk, ?_⟩
    intro key hm
    simp only [List.mem_singleton] at hm
    subst hm
    have hpm : parseModifiersSyntax (bytes "yes") = ([], none) := by decide +kernel
    rw [hpm]
    dsimp only [Option.getD_none, List.foldl_nil]
    refine ⟨(fun _ h => by cases h), ?_, (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    have hq : ((bytes "yes").head? == some 63) = false := by decide +kernel
    have hc : containsTemplate (bytes "yes") = false := by decide +kernel
    simp only [hq, hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, (fun h => by cases h)⟩

theorem fixtureText_subpat_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) :
    ∀ d, RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "#{l:b}"))
  | 0 => trivial
  | d + 1 => by
    have hsk : scanKeys f (cString (cString (bytes "#{l:b}"))) none = some [bytes "l:b"] := by
      cases hnj : f.noJobs with
      | false => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := false }) hnj]; decide +kernel
      | true => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := true }) hnj]; decide +kernel
    refine ⟨Or.inl (by simp [htf]), [bytes "l:b"], hsk, ?_⟩
    intro key hm
    simp only [List.mem_singleton] at hm
    subst hm
    have hpm : parseModifiersSyntax (bytes "l:b") = ([⟨[108], []⟩], some ([⟨[108], []⟩], bytes "b")) := by
      decide +kernel
    rw [hpm]
    dsimp only [Option.getD_some]
    have hsh : ([⟨[108], []⟩].foldl (collectShape d f) {}) = { hasLiteral := true } := rfl
    rw [hsh]
    refine ⟨(fun m hm a ha => by simp at hm; subst hm; cases ha), trivial,
      (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩

theorem fixtureText_self_rich (f : Flags) (htf : f.time = false) (anc : List LoopKind) :
    ∀ d, RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString (bytes "pre#{E:self}post"))
  | 0 => trivial
  | d + 1 => by
    have hsk : scanKeys f (cString (cString (bytes "pre#{E:self}post"))) none = some [bytes "E:self"] := by
      cases hnj : f.noJobs with
      | false => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := false }) hnj]; decide +kernel
      | true => rw [scanKeys_eq_of_noJobs (f2 := { noJobs := true }) hnj]; decide +kernel
    refine ⟨Or.inl (by simp [htf]), [bytes "E:self"], hsk, ?_⟩
    intro key hm
    simp only [List.mem_singleton] at hm
    subst hm
    have hpm : parseModifiersSyntax (bytes "E:self") = ([⟨[69], []⟩], some ([⟨[69], []⟩], bytes "self")) := by
      decide +kernel
    rw [hpm]
    dsimp only [Option.getD_some]
    have hsh : ([⟨[69], []⟩].foldl (collectShape d f) {}) = { hasExpand := true } := rfl
    rw [hsh]
    refine ⟨(fun m hm a ha => by simp at hm; subst hm; cases ha), ?_, ?_,
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    · refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have hq : ((bytes "self").head? == some 63) = false := by decide +kernel
      have hc : containsTemplate (bytes "self") = false := by decide +kernel
      simp only [hq, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, (fun h => by cases h)⟩
    · intro _
      refine Or.inr ⟨Or.inl htf, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide +kernel⟩))))⟩

theorem fixtureTexts_all_rich (k v : Bytes) (hmem : (k, v) ∈ fixtureTexts)
    (f : Flags) (htf : f.time = false) (anc : List LoopKind) (d : Nat) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d (cString v) := by
  have htf_imp : f.time = true → richFixtureCaps.time = true := by intro h; rw [htf] at h; cases h
  simp only [fixtureTexts, entries, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact fixtureText_shell_rich f htf anc d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact fixtureText_sigil_rich f htf anc d
  · exact fixtureText_subpat_rich f htf anc d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact fixtureText_datefmt_rich f htf anc d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact fixtureText_sty_rich f htf anc d
  · exact fixtureText_escsty_rich f htf anc d
  · exact fixtureText_badsty_rich f htf anc d
  · exact fixtureText_hash3_rich f htf anc d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d
  · exact fixtureText_self_rich f htf anc d
  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) htf_imp d

theorem richFixture_lookup_rich (sc : Fixture) (loc : Locals) (hloc : FixtureLocOk loc)
    (key : Bytes) (d : Nat) (f : Flags) (anc : List LoopKind)
    (ht : f.time = true → richFixtureCaps.time = true) :
    RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d
      (valueText (richFixture.lookup sc .ordinary loc key)) := by
  have htf : f.time = false := by cases h : f.time with | false => rfl | true => cases ht h
  have hcs_idem : ∀ s : Bytes, (cString (cString s)).contains 35 = (cString s).contains 35 := by
    intro s
    have h0 : 0 ∉ cString s := by
      intro hm
      have hp := mem_takeWhile_prop (· != 0) hm
      simp at hp
    rw [cString_nonzero (cString s) h0]
  change RichFormat richFixtureCaps f (fun _ => True) 22 4 anc d
    (valueText (fixtureLookup sc .ordinary loc key))
  unfold fixtureLookup
  cases h1 : (fixtureOptions ++ fixtureBuiltins sc ++ loc).lookup key with
  | some v =>
    have hmem := mem_of_lookup_eq_some h1
    simp only [List.mem_append] at hmem
    apply richFormat_of_hashFree _ _ _ _ _ _ _ _ ht d
    rw [valueText, hcs_idem]
    rcases hmem with (ho | hb) | hl
    · have h := List.all_eq_true.mp fixtureOptions_ok (key, v) ho
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.2
    · have h := List.all_eq_true.mp (fixtureBuiltins_ok sc) (key, v) hb
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.2
    · exact (hloc (key, v) hl).2
  | none =>
    simp only
    split
    · split
      · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d
      · cases h2 : fixtureTexts.lookup key with
        | some v =>
          exact fixtureTexts_all_rich key v (mem_of_lookup_eq_some h2) f htf anc d
        | none =>
          simp only
          split
          · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d
          · split
            · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d
            · split
              · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d
              · split
                · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d
                · split
                  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d
                  · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d
    · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) ht d

theorem richFixture_available :
    RichAvailable richFixtureCaps richFixture .root [] (fun _ => True) 22 4 depthLimit := by
  refine ⟨?_, (fun h => by cases h), ?_, ?_, ?_, (fun h => by cases h), ?_, ?_, fun _ => richFixture_bounded, fun h => by rcases h with h | h <;> cases h⟩
  · intro sc loc _ key _ r
    exact fixtureLookup_not_outside sc .ordinary loc key r
  · intro _ sc loc _ key _ r
    exact fixtureLookup_not_outside sc .withoutEnvironment loc key r
  · intro _ cp
    exact ⟨1, rfl, by omega⟩
  · intro _ cp _
    rfl
  · intro _ sc loc _ kind sort _
    rfl
  · intro _ sc loc hr
    refine ⟨?_, ?_⟩
    · intro key _ d _ f anc ht
      exact richFixture_lookup_rich sc loc (richFixture_reachable_locOk hr) key d f anc ht
    · intro q key d _ f anc ht
      have h0 : 0 ∉ cString (richFixture.clientQuery sc q key) := by
        intro hm
        have hp := mem_takeWhile_prop (· != 0) hm
        simp at hp
      apply richFormat_of_hashFree _ _ _ _ _ _ _ _ ht d
      rw [cString_nonzero _ h0]
      exact (richFixture_clientQuery_ok sc q key).2

def richFixtureInput : Bytes :=
  bytes "#{W:#{s/a/X/:window_name}:#{E:window_index};}#{E:sigil}"

theorem richFixtureInput_length : richFixtureInput.length = 55 := by
  decide +kernel

theorem richFixtureInput_subst_safe :
    RichFormat richFixtureCaps { noJobs := true } (fun _ => True) 22 4 [.windows] 99
      (bytes "#{s/a/X/:window_name}:#{E:window_index};") := by
  have hsk : scanKeys { noJobs := true } (cString (bytes "#{s/a/X/:window_name}:#{E:window_index};")) none =
      some [bytes "s/a/X/:window_name", bytes "E:window_index"] := by
    decide +kernel
  refine ⟨Or.inl rfl, [bytes "s/a/X/:window_name", bytes "E:window_index"], hsk, ?_⟩
  intro key hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · have hpm : parseModifiersSyntax (bytes "s/a/X/:window_name") =
        ([⟨[115], [bytes "a", bytes "X"]⟩], some ([⟨[115], [bytes "a", bytes "X"]⟩], bytes "window_name")) := by
      decide +kernel
    rw [hpm]
    dsimp only [Option.getD_some]
    have hsh : ([⟨[115], [bytes "a", bytes "X"]⟩].foldl (collectShape 98 { noJobs := true }) {}) =
        { substitutions := [⟨[115], [bytes "a", bytes "X"]⟩] } := rfl
    rw [hsh]
    refine ⟨?_, ?_, (fun h => by rcases h with h | h <;> cases h), ?_,
      (fun h => by rcases h with h | h | h <;> cases h)⟩
    · intro m hm a ha
      simp only [List.mem_singleton] at hm
      subst hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) (fun h => by cases h) 98
      · exact richFormat_of_hashFree _ _ _ _ _ _ _ (by decide +kernel) (fun h => by cases h) 98
    · refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have hq : ((bytes "window_name").head? == some 63) = false := by decide +kernel
      have hc : containsTemplate (bytes "window_name") = false := by decide +kernel
      simp only [hq, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, (fun h => by cases h)⟩
    · intro _
      refine ⟨rfl, rfl, ?_⟩
      dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, RichSubstChain]
      refine Or.inr ⟨by decide +kernel, by decide +kernel, ?_, trivial⟩
      refine Or.inr ?_
      have hkb : keyRescanBound 22 4 { noJobs := true } 98
          (fun f s => exprBound 22 4 f 98 s)
          { substitutions := [⟨[115], [bytes "a", bytes "X"]⟩] }
          (bytes "window_name") = 22 := by
        decide +kernel
      rw [hkb]
      decide +kernel
  · have hpm : parseModifiersSyntax (bytes "E:window_index") =
        ([⟨[69], []⟩], some ([⟨[69], []⟩], bytes "window_index")) := by
      decide +kernel
    rw [hpm]
    dsimp only [Option.getD_some, List.foldl_cons, List.foldl_nil, collectShape]
    refine ⟨(fun m hm a ha => by simp at hm; subst hm; cases ha), ?_, ?_,
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    · refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have hq : ((bytes "window_index").head? == some 63) = false := by decide +kernel
      have hc : containsTemplate (bytes "window_index") = false := by decide +kernel
      simp only [hq, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, (fun h => by cases h)⟩
    · intro _
      exact Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide +kernel⟩))))⟩

theorem richFixtureInput_safe :
    RichFormat richFixtureCaps { noJobs := true } (fun _ => True) 22 4 [] depthLimit richFixtureInput := by
  have hsk : scanKeys { noJobs := true } (cString richFixtureInput) none =
      some [bytes "W:#{s/a/X/:window_name}:#{E:window_index};", bytes "E:sigil"] := by
    decide +kernel
  refine ⟨Or.inl rfl, [bytes "W:#{s/a/X/:window_name}:#{E:window_index};", bytes "E:sigil"], hsk, ?_⟩
  intro key hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · have hpm : parseModifiersSyntax (bytes "W:#{s/a/X/:window_name}:#{E:window_index};") =
        ([⟨[87], []⟩], some ([⟨[87], []⟩], bytes "#{s/a/X/:window_name}:#{E:window_index};")) := by
      decide +kernel
    rw [hpm]
    dsimp only [Option.getD_some, List.foldl_cons, List.foldl_nil, collectShape]
    refine ⟨(fun m hm a ha => by simp at hm; subst hm; cases ha), ?_,
      (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    have hch : choose (bytes "#{s/a/X/:window_name}:#{E:window_index};") = none := by decide +kernel
    simp only [hch, Option.getD_none]
    exact ⟨rfl, rfl, richFixtureInput_subst_safe, richFixtureInput_subst_safe⟩
  · have hpm : parseModifiersSyntax (bytes "E:sigil") =
        ([⟨[69], []⟩], some ([⟨[69], []⟩], bytes "sigil")) := by
      decide +kernel
    rw [hpm]
    dsimp only [Option.getD_some, List.foldl_cons, List.foldl_nil, collectShape]
    refine ⟨(fun m hm a ha => by simp at hm; subst hm; cases ha), ?_, ?_,
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    · refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have hq : ((bytes "sigil").head? == some 63) = false := by decide +kernel
      have hc : containsTemplate (bytes "sigil") = false := by decide +kernel
      simp only [hq, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, (fun h => by cases h)⟩
    · intro _
      exact Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide +kernel⟩))))⟩

theorem richFixtureInput_length_bound :
    ∃ output, expand richFixture .root { noJobs := true } richFixtureInput = .ok output ∧
      output.length ≤ richLengthBound 22 4 depthLimit 55 := by
  simpa [richFixtureInput_length] using
    expand_rich_length_bound richFixtureCaps richFixture .root { noJobs := true }
      richFixtureInput (fun _ => True) 22 4
      richFixtureInput_safe richFixture_available richFixture_bounded

theorem richFixtureInput_eval :
    expand richFixture .root { noJobs := true } richFixtureInput = .ok (bytes "mXin:2;Xlt:7;1") := by
  decide +kernel

def serverWitnessPane : Server.Pane :=
  { id := 0, title := bytes "sh", startPath := bytes "/tmp", tty := bytes "/dev/pts/0", pid := 100 }

def serverWitnessLayout : Layout :=
  Layout.init 80 24

def serverWitnessWindow : Server.Window :=
  { id := 0, name := bytes "win", layout := serverWitnessLayout,
    focus := Focus.init serverWitnessLayout, panes := [serverWitnessPane] }

def serverWitnessSession : Server.Session :=
  { id := 0, name := bytes "main", links := [⟨0, 0⟩], current := 0, cwd := bytes "/tmp" }

def serverWitnessOptions : Options.World :=
  Options.addPane (Options.addWindow (Options.addSession
    { Options.initial Server.workedGiven.convert Server.workedGiven.catalog Server.workedStartup with
      sessions := [], windows := [], panes := [] } 0) 0) 0 0

def serverWitnessState : Server.State :=
  { sessions := [serverWitnessSession]
    windows := [serverWitnessWindow]
    clients := []
    marked := none
    nextSession := 1
    nextWindow := 1
    nextPane := 1
    nextActivePoint := 1
    clock := 1
    options := serverWitnessOptions }

def serverWitnessCtx : Server.Formats.Context :=
  { catalog := Server.workedGiven.catalog
    convert := Server.workedGiven.convert
    environment := {} }

def serverWitnessSource : Given Server.Formats.Scope :=
  Server.Formats.given serverWitnessCtx serverWitnessState

def serverWitnessScope : Server.Formats.Scope :=
  Server.Formats.defaults serverWitnessState none none
    (some serverWitnessSession) (some (serverWitnessSession, ⟨0, 0⟩))
    (some (serverWitnessWindow, serverWitnessPane)) []

def serverWitnessScopeS : Server.Formats.Scope :=
  { serverWitnessScope with kind := .session }

def serverWitnessScopeW : Server.Formats.Scope :=
  { serverWitnessScope with kind := .window }

def serverWitnessLocBasic : Locals :=
  [(bytes "loop_index", bytes "0"), (bytes "loop_last_flag", bytes "1")]

def serverWitnessLocWin : Locals :=
  serverWitnessLocBasic ++ [(bytes "window_after_active", bytes "0"), (bytes "window_before_active", bytes "0")]

def ServerWitnessReach (sc : Server.Formats.Scope) (loc : Locals) : Prop :=
  (sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW) ∧
  (loc = [] ∨ loc = serverWitnessLocBasic ∨ loc = serverWitnessLocWin)

theorem serverWitness_sortedRows_singleton {α : Type} (sort : SortCriteria)
    (cmp : Order → α → α → Ordering) (x : α) :
    Server.Formats.sortedRows sort cmp [x] = [x] := by
  cases sort with
  | mk ord rev =>
    unfold Server.Formats.sortedRows
    cases ord <;> cases rev <;> rfl

theorem serverWitness_orderedLinks_singleton (sort : SortCriteria) (l : Server.Winlink) :
    Server.Formats.orderedLinks serverWitnessState sort [l] = [l] := by
  cases sort with
  | mk ord rev =>
    unfold Server.Formats.orderedLinks
    cases ord <;> cases rev <;> rfl

theorem serverWitness_optionRows_nil (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW)
    (sel : OptionScope) :
    Server.Formats.optionRows serverWitnessCtx serverWitnessState sc sel = [] := by
  rcases hsc with rfl | rfl | rfl <;> cases sel <;> decide +kernel

theorem serverWitness_envRows_nil (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW)
    (sel : EnvironmentScope) :
    Server.Formats.environmentRows serverWitnessCtx serverWitnessState sc sel = [] := by
  rcases hsc with rfl | rfl | rfl <;> cases sel <;> rfl

private theorem serverWitness_commandNames_nil (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW) :
    sc.commandNames = [] := by
  rcases hsc with rfl | rfl | rfl <;> rfl

theorem serverWitness_loopRows_sessions (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW)
    (sort : SortCriteria) :
    serverWitnessSource.loopRows sc .sessions sort =
      [{ scope := serverWitnessScopeS, current := false }] := by
  rcases hsc with rfl | rfl | rfl
  all_goals
    change Server.Formats.sessionRows serverWitnessState _ sort = _
    unfold Server.Formats.sessionRows
    rw [show serverWitnessState.sessions = [serverWitnessSession] from rfl,
      serverWitness_sortedRows_singleton]
    rfl

theorem serverWitness_loopRows_windows (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW)
    (sort : SortCriteria) :
    serverWitnessSource.loopRows sc .windows sort =
      [{ scope := serverWitnessScopeW, current := true, index := 0, userOptions := [] }] := by
  have hsess : sc.session = some serverWitnessSession := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  have hcr : sc.creator = none := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  have hcl : sc.client = none := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  change Server.Formats.windowRows serverWitnessCtx serverWitnessState sc sort = _
  unfold Server.Formats.windowRows
  rw [hsess]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show serverWitnessSession.links = [⟨0, 0⟩] from rfl, serverWitness_orderedLinks_singleton]
  simp only [List.map_cons, List.map_nil, Server.Formats.windowRow, hcr, hcl,
    serverWitness_commandNames_nil sc hsc]
  rfl

theorem serverWitness_loopRows_panes (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW)
    (sort : SortCriteria) :
    serverWitnessSource.loopRows sc .panes sort =
      [{ scope := serverWitnessScope, current := true }] := by
  have hwin : sc.window = some serverWitnessWindow := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  have hcr : sc.creator = none := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  have hcl : sc.client = none := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  have hsess : sc.session = some serverWitnessSession := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  have hlink : sc.link = some (serverWitnessSession, ⟨0, 0⟩) := by
    rcases hsc with rfl | rfl | rfl <;> rfl
  change Server.Formats.paneRows serverWitnessState sc sort = _
  unfold Server.Formats.paneRows
  rw [hwin]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show serverWitnessWindow.panes = [serverWitnessPane] from rfl, serverWitness_sortedRows_singleton]
  simp only [List.map_cons, List.map_nil, hcr, hcl, hsess, hlink,
    serverWitness_commandNames_nil sc hsc]
  rfl

theorem serverWitness_loopRows_clients (sc : Server.Formats.Scope) (sort : SortCriteria) :
    serverWitnessSource.loopRows sc .clients sort = [] := by
  cases sort with
  | mk ord rev =>
    change Server.Formats.clientRows serverWitnessState sc ⟨ord, rev⟩ = []
    unfold Server.Formats.clientRows
    cases ord <;> cases rev <;> rfl

theorem serverWitness_rowLocals_sessions :
    rowLocals .sessions #[{ scope := serverWitnessScopeS, current := false }] 0 ++ [] =
      serverWitnessLocBasic := by
  decide +kernel

theorem serverWitness_rowLocals_windows :
    rowLocals .windows #[{ scope := serverWitnessScopeW, current := true, index := 0, userOptions := [] }] 0 ++ [] =
      serverWitnessLocWin := by
  decide +kernel

theorem serverWitness_rowLocals_panes :
    rowLocals .panes #[{ scope := serverWitnessScope, current := true }] 0 ++ [] =
      serverWitnessLocBasic := by
  decide +kernel

theorem serverWitness_reachable {sc : Server.Formats.Scope} {loc : Locals}
    (hr : RichReachable serverWitnessSource true serverWitnessScope [] sc loc) :
    ServerWitnessReach sc loc := by
  induction hr with
  | refl => exact ⟨Or.inl rfl, Or.inl rfl⟩
  | @step sc' _ kind sort _ _ _ _ _ hmem ih =>
    cases kind with
    | sessions =>
      rw [serverWitness_loopRows_sessions sc' ih.1 sort] at hmem ⊢
      simp only [List.zipIdx, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl serverWitness_rowLocals_sessions)⟩
    | windows =>
      rw [serverWitness_loopRows_windows sc' ih.1 sort] at hmem ⊢
      simp only [List.zipIdx, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr serverWitness_rowLocals_windows)⟩
    | panes =>
      rw [serverWitness_loopRows_panes sc' ih.1 sort] at hmem ⊢
      simp only [List.zipIdx, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨Or.inl rfl, Or.inr (Or.inl serverWitness_rowLocals_panes)⟩
    | clients =>
      rw [serverWitness_loopRows_clients sc' sort] at hmem
      cases hmem
    | options sel =>
      have hnil : serverWitnessSource.loopRows sc' (.options sel) sort = [] :=
        serverWitness_optionRows_nil sc' ih.1 sel
      rw [hnil] at hmem
      cases hmem
    | environment sel =>
      have hnil : serverWitnessSource.loopRows sc' (.environment sel) sort = [] :=
        serverWitness_envRows_nil sc' ih.1 sel
      rw [hnil] at hmem
      cases hmem

theorem serverWitness_loopRows_len (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW)
    (kind : LoopKind) (sort : SortCriteria) :
    (serverWitnessSource.loopRows sc kind sort).length ≤ 1 := by
  cases kind with
  | sessions => rw [serverWitness_loopRows_sessions sc hsc sort]; exact Nat.le_refl 1
  | windows => rw [serverWitness_loopRows_windows sc hsc sort]; exact Nat.le_refl 1
  | panes => rw [serverWitness_loopRows_panes sc hsc sort]; exact Nat.le_refl 1
  | clients => rw [serverWitness_loopRows_clients sc sort]; exact Nat.zero_le 1
  | options sel =>
    change (Server.Formats.optionRows serverWitnessCtx serverWitnessState sc sel).length ≤ 1
    rw [serverWitness_optionRows_nil sc hsc sel]; exact Nat.zero_le 1
  | environment sel =>
    change (Server.Formats.environmentRows serverWitnessCtx serverWitnessState sc sel).length ≤ 1
    rw [serverWitness_envRows_nil sc hsc sel]; exact Nat.zero_le 1

theorem serverWitness_loopError_none (sc : Server.Formats.Scope)
    (hsc : sc = serverWitnessScope ∨ sc = serverWitnessScopeS ∨ sc = serverWitnessScopeW)
    (kind : LoopKind) (sort : SortCriteria) :
    serverWitnessSource.loopError sc kind sort = none := by
  cases sort with
  | mk ord rev =>
    rcases hsc with rfl | rfl | rfl
    all_goals
      cases kind with
      | sessions | clients => cases ord <;> rfl
      | windows => cases ord <;> cases rev <;> decide +kernel
      | panes => cases ord <;> cases rev <;> decide +kernel
      | options sel => cases sel <;> rfl
      | environment sel => cases sel <;> rfl

def serverWitnessNames : List Bytes :=
  [bytes "session_name", bytes "window_name", bytes "window_index",
   bytes "loop_index", bytes "loop_last_flag"]

def serverWitnessName (key : Bytes) : Prop :=
  key ∈ serverWitnessNames

def serverWitnessCaps : Caps :=
  { timeDiff := true
    loops := true
    rescan := true
    regex := true }

def serverValueOk (v : Value) : Bool :=
  match v with
  | .outside _ => false
  | _ => (valueText v).length ≤ 4 && !(cString (valueText v)).contains 35

theorem serverWitness_lookup_ok_pane (mode : LookupMode) (loc : Locals)
    (hloc : loc = [] ∨ loc = serverWitnessLocBasic ∨ loc = serverWitnessLocWin) :
    serverWitnessNames.all (fun k => serverValueOk (serverWitnessSource.lookup serverWitnessScope mode loc k)) = true := by
  cases mode <;> rcases hloc with rfl | rfl | rfl <;> decide +kernel

theorem serverWitness_lookup_ok_session (mode : LookupMode) (loc : Locals)
    (hloc : loc = [] ∨ loc = serverWitnessLocBasic ∨ loc = serverWitnessLocWin) :
    serverWitnessNames.all (fun k => serverValueOk (serverWitnessSource.lookup serverWitnessScopeS mode loc k)) = true := by
  cases mode <;> rcases hloc with rfl | rfl | rfl <;> decide +kernel

theorem serverWitness_lookup_ok_window (mode : LookupMode) (loc : Locals)
    (hloc : loc = [] ∨ loc = serverWitnessLocBasic ∨ loc = serverWitnessLocWin) :
    serverWitnessNames.all (fun k => serverValueOk (serverWitnessSource.lookup serverWitnessScopeW mode loc k)) = true := by
  cases mode <;> rcases hloc with rfl | rfl | rfl <;> decide +kernel

theorem serverWitness_lookup_ok (sc : Server.Formats.Scope) (loc : Locals)
    (hreach : ServerWitnessReach sc loc) (mode : LookupMode) (key : Bytes)
    (hkey : serverWitnessName key) :
    serverValueOk (serverWitnessSource.lookup sc mode loc key) = true := by
  rcases hreach.1 with rfl | rfl | rfl
  · exact List.all_eq_true.mp (serverWitness_lookup_ok_pane mode loc hreach.2) key hkey
  · exact List.all_eq_true.mp (serverWitness_lookup_ok_session mode loc hreach.2) key hkey
  · exact List.all_eq_true.mp (serverWitness_lookup_ok_window mode loc hreach.2) key hkey

theorem serverWitness_bounded :
    RichBounded serverWitnessCaps serverWitnessSource serverWitnessScope [] serverWitnessName 4 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro sc loc hr key hk
    have hok := serverWitness_lookup_ok sc loc (serverWitness_reachable hr) .ordinary key hk
    unfold serverValueOk at hok
    cases hv : serverWitnessSource.lookup sc .ordinary loc key <;> simp only [hv] at hok
    · exact Nat.zero_le _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    · cases hok
  · intro _ _ _ _ _
    exact Nat.zero_le _
  · intro _ sc loc hr kind sort _
    exact serverWitness_loopRows_len sc (serverWitness_reachable hr).1 kind sort

theorem serverWitness_available :
    RichAvailable serverWitnessCaps serverWitnessSource serverWitnessScope [] serverWitnessName 4 1 depthLimit := by
  refine ⟨?_, (fun h => by cases h), ?_, (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), ?_, ?_, fun _ => serverWitness_bounded, fun h => by rcases h with h | h <;> cases h⟩
  · intro sc loc hr key hk r heq
    have hok := serverWitness_lookup_ok sc loc (serverWitness_reachable hr) .ordinary key hk
    rw [heq] at hok; cases hok
  · intro _ sc loc hr key hk r heq
    have hok := serverWitness_lookup_ok sc loc (serverWitness_reachable hr) .withoutEnvironment key hk
    rw [heq] at hok; cases hok
  · intro _ sc loc hr kind sort _
    exact serverWitness_loopError_none sc (serverWitness_reachable hr).1 kind sort
  · intro _ sc loc hr
    refine ⟨?_, ?_⟩
    · intro key hk d _ f anc ht
      have hok := serverWitness_lookup_ok sc loc (serverWitness_reachable hr) .ordinary key hk
      apply richFormat_of_hashFree _ _ _ _ _ _ _ _ ht d
      unfold serverValueOk at hok
      cases hv : serverWitnessSource.lookup sc .ordinary loc key <;> simp only [hv] at hok ⊢
      · rfl
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok; exact hok.2
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok; exact hok.2
      · cases hok
    · intro _ _ d _ f anc ht
      exact richFormat_of_hashFree _ _ _ _ _ _ _ rfl ht d

def serverWitnessInput : Bytes :=
  bytes "#{W:#{E:window_name}:#{window_index}}"

theorem serverWitnessInput_length : serverWitnessInput.length = 37 := by
  decide +kernel

theorem serverWitnessInput_body_safe :
    RichFormat serverWitnessCaps { noJobs := true } serverWitnessName 4 1 [.windows] 99
      (bytes "#{E:window_name}:#{window_index}") := by
  have hsk : scanKeys { noJobs := true } (cString (bytes "#{E:window_name}:#{window_index}")) none =
      some [bytes "E:window_name", bytes "window_index"] := by
    decide +kernel
  refine ⟨Or.inl rfl, [bytes "E:window_name", bytes "window_index"], hsk, ?_⟩
  intro key hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · have hpm : parseModifiersSyntax (bytes "E:window_name") =
        ([⟨[69], []⟩], some ([⟨[69], []⟩], bytes "window_name")) := by
      decide +kernel
    rw [hpm]
    dsimp only [Option.getD_some, List.foldl_cons, List.foldl_nil, collectShape]
    refine ⟨(fun m hm a ha => by simp at hm; subst hm; cases ha), ?_, ?_,
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    · refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have hq : ((bytes "window_name").head? == some 63) = false := by decide +kernel
      have hc : containsTemplate (bytes "window_name") = false := by decide +kernel
      simp only [hq, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by unfold serverWitnessName; decide +kernel, (fun h => by cases h)⟩
    · intro _
      exact Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide +kernel⟩))))⟩
  · have hpm : parseModifiersSyntax (bytes "window_index") = ([], none) := by decide +kernel
    rw [hpm]
    dsimp only [Option.getD_none, List.foldl_nil]
    refine ⟨(fun _ h => by cases h), ?_, (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    have hq : ((bytes "window_index").head? == some 63) = false := by decide +kernel
    have hc : containsTemplate (bytes "window_index") = false := by decide +kernel
    simp only [hq, hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by unfold serverWitnessName; decide +kernel, (fun h => by cases h)⟩

theorem serverWitnessInput_safe :
    RichFormat serverWitnessCaps { noJobs := true } serverWitnessName 4 1 [] depthLimit serverWitnessInput := by
  have hsk : scanKeys { noJobs := true } (cString serverWitnessInput) none =
      some [bytes "W:#{E:window_name}:#{window_index}"] := by
    decide +kernel
  refine ⟨Or.inl rfl, [bytes "W:#{E:window_name}:#{window_index}"], hsk, ?_⟩
  intro key hm
  simp only [List.mem_singleton] at hm
  subst hm
  have hpm : parseModifiersSyntax (bytes "W:#{E:window_name}:#{window_index}") =
      ([⟨[87], []⟩], some ([⟨[87], []⟩], bytes "#{E:window_name}:#{window_index}")) := by
    decide +kernel
  rw [hpm]
  dsimp only [Option.getD_some, List.foldl_cons, List.foldl_nil, collectShape]
  refine ⟨(fun m hm a ha => by simp at hm; subst hm; cases ha), ?_,
    (fun h => by rcases h with h | h <;> cases h),
    (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
  have hch : choose (bytes "#{E:window_name}:#{window_index}") = none := by decide +kernel
  simp only [hch, Option.getD_none]
  exact ⟨rfl, rfl, serverWitnessInput_body_safe, serverWitnessInput_body_safe⟩

theorem serverWitnessInput_length_bound :
    ∃ output, expand serverWitnessSource serverWitnessScope { noJobs := true } serverWitnessInput = .ok output ∧
      output.length ≤ richLengthBound 4 1 depthLimit 37 := by
  simpa [serverWitnessInput_length] using
    expand_rich_length_bound serverWitnessCaps serverWitnessSource serverWitnessScope { noJobs := true }
      serverWitnessInput serverWitnessName 4 1
      serverWitnessInput_safe serverWitness_available serverWitness_bounded

theorem serverWitnessInput_eval :
    expand serverWitnessSource serverWitnessScope { noJobs := true } serverWitnessInput =
      .ok (bytes "win:0") := by
  decide +kernel

theorem serverWitnessSource_blocks_characters :
    ¬ Regex.CompleteCharacters serverWitnessSource.characters := by
  intro hc
  have h0 := hc 0 (by decide)
  cases h0

theorem serverWitnessSource_blocks_widths :
    ¬ ValidWidths serverWitnessSource.width := by
  intro hw
  obtain ⟨_, h0, _⟩ := hw 0
  cases h0

theorem serverWitnessSource_blocks_time :
    serverWitnessSource.zone = none :=
  rfl

end Tmuxspec.Format
