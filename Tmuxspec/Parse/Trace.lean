import Tmuxspec.Parse.Lex

namespace Tmuxspec.Parse

inductive LexTrace (ctx : Ctx) (env : Env) (line : Nat) : LexState → List Token → Prop where
  | done (s : LexState) : s.line = line → LexTrace ctx env line s []
  | step {s next : LexState} {token : Token} {rest : List Token} :
    s.line = line → lexNext ctx env s = (token, next) → LexTrace ctx env line next rest →
    LexTrace ctx env line s (token :: rest)

inductive LineTrace (ctx : Ctx) (env : Env) (line : Nat) (finished : LexState → Prop) :
    LexState → List Token → Prop where
  | done (s : LexState) (atLine : s.line = line) (finish : finished s) :
      LineTrace ctx env line finished s []
  | step {s next : LexState} {token : Token} {rest : List Token} :
    s.line = line → lexNext ctx env s = (token, next) → LineTrace ctx env line finished next rest →
    LineTrace ctx env line finished s (token :: rest)

theorem LineTrace.toLexTrace {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {tokens : List Token} {finished : LexState → Prop}
    (trace : LineTrace ctx env n finished s tokens) : LexTrace ctx env n s tokens := by
  induction trace with
  | done s line _ => exact .done s line
  | step line lexed _ ih => exact .step line lexed ih

theorem LexTrace.toLineTrace {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {tokens : List Token} (trace : LexTrace ctx env n s tokens) :
    LineTrace ctx env n (fun _ => True) s tokens := by
  induction trace with
  | done s line => exact .done s line trivial
  | step line lexed _ ih => exact .step line lexed ih

theorem LineTrace.finishWith {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {tokens : List Token} {before after : LexState → Prop}
    (trace : LineTrace ctx env n before s tokens) (finish : ∀ state, before state → after state) :
    LineTrace ctx env n after s tokens := by
  induction trace with
  | done s line done => exact .done s line (finish s done)
  | step line lexed _ ih => exact .step line lexed ih

theorem LexTrace.prefix {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    (front tail : List Token) (trace : LexTrace ctx env n s (front ++ tail)) :
    LineTrace ctx env n (fun last => LexTrace ctx env n last tail) s front := by
  induction front generalizing s with
  | nil =>
    have line : s.line = n := by cases trace <;> assumption
    exact .done s line trace
  | cons token rest ih =>
    cases trace with
    | step line next trace => exact .step line next (ih trace)

def AtPhysicalLineEnd (line : Nat) (s : LexState) : Prop :=
  ∃ past, s = { LexState.start [] line with past := 10 :: past, eol := true }

end Tmuxspec.Parse
