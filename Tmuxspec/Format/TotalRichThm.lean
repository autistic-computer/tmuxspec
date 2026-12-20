import Tmuxspec.Format.TotalRichSupport

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

variable {σ : Type}

theorem wrappedArgs_length_le (wrapper : UInt8) :
    ∀ (input : Bytes) (a : Bytes), a ∈ (wrappedArgs wrapper input).1 → a.length ≤ input.length
  | [], _, ha => by rw [wrappedArgs.eq_def] at ha; cases ha
  | first :: tail, a, ha => by
    rw [wrappedArgs.eq_def] at ha
    dsimp only at ha
    by_cases hend : modifierEnd (tail.headD 0) = true
    · simp only [hend, ↓reduceIte] at ha; cases ha
    · have hendf : modifierEnd (tail.headD 0) = false := by
        cases hc : modifierEnd (tail.headD 0) <;> simp_all
      simp only [hendf, Bool.false_eq_true, ↓reduceIte] at ha
      cases hsk : seek [wrapper, 59, 58] 0 tail with
      | none => simp only [hsk] at ha; cases ha
      | some idx =>
        simp only [hsk] at ha
        by_cases hae : modifierEnd ((tail.drop idx).headD 0) = true
        · simp only [hae, ↓reduceIte, List.mem_singleton] at ha
          subst ha
          simp only [List.length_take, List.length_cons]
          omega
        · have haef : modifierEnd ((tail.drop idx).headD 0) = false := by
            cases hc : modifierEnd ((tail.drop idx).headD 0) <;> simp_all
          simp only [haef, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ha
          rcases ha with rfl | hrec
          · simp only [List.length_take, List.length_cons]; omega
          · have ih := wrappedArgs_length_le wrapper (tail.drop idx) a hrec
            simp only [List.length_drop, List.length_cons] at ih ⊢
            omega
termination_by input _ _ => input.length
decreasing_by simp; omega

theorem modifierStep_length_le (first : UInt8) (tail : Bytes) (m : Modifier) (extra : Nat)
    (h : modifierStep first tail = some (m, extra)) :
    ∀ a ∈ m.args, a.length ≤ tail.length := by
  unfold modifierStep at h
  dsimp only at h
  split at h
  · injection h with hp; injection hp with hm _; subst hm; intro a ha; cases ha
  · split at h
    · injection h with hp; injection hp with hm _; subst hm; intro a ha; cases ha
    · split at h
      · split at h
        · injection h with hp; injection hp with hm _; subst hm; intro a ha; cases ha
        · split at h
          · injection h with hp; injection hp with hm _; subst hm
            exact fun a ha => wrappedArgs_length_le (tail.headD 0) tail a ha
          · cases hsk : seek [58, 59] 0 tail with
            | none => simp [hsk] at h
            | some idx =>
              simp only [hsk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              intro a ha
              simp only [List.mem_singleton] at ha
              subst ha
              simp only [List.length_take]
              omega
      · cases h

theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

theorem boolean_length_le (b : Bool) : (boolean b).length ≤ 1 := by
  cases b <;> decide

theorem modifierPass_length_le (first : UInt8) (tail : Bytes) :
    match modifierPass first tail with
    | .done body => body.length ≤ tail.length
    | .invalid => True
    | .step m _ => ∀ a ∈ m.args, a.length ≤ tail.length := by
  have hpref : ∀ (f : UInt8) (t : Bytes),
      match modifierPrefix f t with
      | .done body => body.length ≤ t.length
      | .invalid => True
      | .step m _ => ∀ a ∈ m.args, a.length ≤ t.length := by
    intro f t
    unfold modifierPrefix
    by_cases h58 : f = 58
    · subst h58; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.le_refl _
    · by_cases h63 : f = 63
      · subst h63; simp only [beq_iff_eq, h58, ↓reduceIte, beq_self_eq_true]
      · simp only [beq_iff_eq, h58, h63, ↓reduceIte]
        cases hs : modifierStep f t with
        | none => trivial
        | some p => exact modifierStep_length_le f t p.1 p.2 hs
  unfold modifierPass
  by_cases h59 : first = 59
  · subst h59
    simp only [beq_self_eq_true, ↓reduceIte]
    cases tail with
    | nil => trivial
    | cons next after =>
      have h1 : ∀ (r : ModifierPrefix),
          (match r with
            | .done b => b.length ≤ after.length
            | .invalid => True
            | .step m _ => ∀ a ∈ m.args, a.length ≤ after.length) →
          match (match r with | .step m e => ModifierPrefix.step m (e + 1) | other => other) with
          | .done b => b.length ≤ (next :: after).length
          | .invalid => True
          | .step m _ => ∀ a ∈ m.args, a.length ≤ (next :: after).length := by
        intro r hr
        cases r with
        | done b => simp only [List.length_cons]; omega
        | invalid => trivial
        | step m e => intro a ha; have := hr a ha; simp only [List.length_cons]; omega
      exact h1 (modifierPrefix next after) (hpref next after)
  · simp only [beq_iff_eq, h59, ↓reduceIte]
    exact hpref first tail

theorem parseModifiersSyntax_length_le :
    ∀ (input : Bytes),
      (∀ m ∈ (parseModifiersSyntax input).1, ∀ a ∈ m.args, a.length ≤ input.length) ∧
      (∀ mods body, (parseModifiersSyntax input).2 = some (mods, body) → body.length ≤ input.length)
  | [] => ⟨fun _ hm => (by rw [parseModifiersSyntax.eq_def] at hm; cases hm),
      fun _ _ h => (by rw [parseModifiersSyntax.eq_def] at h; cases h)⟩
  | first :: tail => by
    have hstep : ∀ (r : ModifierPrefix),
        (match r with
          | .done body => body.length ≤ tail.length
          | .invalid => True
          | .step m _ => ∀ a ∈ m.args, a.length ≤ tail.length) →
        let res : List Modifier × Option (List Modifier × Bytes) :=
          match r with
          | .done body => ([], some ([], body))
          | .invalid => ([], none)
          | .step m extra =>
            let rem := parseModifiersSyntax (tail.drop extra)
            (m :: rem.1, rem.2.map fun (ms, b) => (m :: ms, b))
        (∀ m ∈ res.1, ∀ a ∈ m.args, a.length ≤ (first :: tail).length) ∧
        (∀ mods body, res.2 = some (mods, body) → body.length ≤ (first :: tail).length) := by
      intro r hr
      cases r with
      | done body =>
        refine ⟨fun _ hm => (by cases hm), fun mods b hb => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨_, rfl⟩ := hb
        simp only [List.length_cons]
        omega
      | invalid =>
        exact ⟨fun _ hm => (by cases hm), fun _ _ h => (by cases h)⟩
      | step m extra =>
        have ih := parseModifiersSyntax_length_le (tail.drop extra)
        refine ⟨?_, ?_⟩
        · intro mod hmod a ha
          rcases List.mem_cons.mp hmod with rfl | htl
          · have := hr a ha; simp only [List.length_cons]; omega
          · have := ih.1 mod htl a ha
            simp only [List.length_drop, List.length_cons] at this ⊢
            omega
        · intro mods b hb
          cases hrem : (parseModifiersSyntax (tail.drop extra)).2 with
          | none => simp [hrem] at hb
          | some pair =>
            obtain ⟨ms, body⟩ := pair
            simp only [hrem, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨_, rfl⟩ := hb
            have := ih.2 ms body hrem
            simp only [List.length_drop, List.length_cons] at this ⊢
            omega
    rw [parseModifiersSyntax.eq_def]
    exact hstep (modifierPass first tail) (modifierPass_length_le first tail)
termination_by input => input.length
decreasing_by simp; omega

theorem choose_length_le (body l r : Bytes) (h : choose body = some (l, r)) :
    l.length ≤ body.length ∧ r.length ≤ body.length := by
  unfold choose at h
  cases hsk : seek [44] 0 body with
  | none => simp [hsk] at h
  | some idx =>
    simp only [hsk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_take, List.length_drop]
    omega

theorem splitVisible_length_le :
    ∀ (body : Bytes) (p : Bytes), p ∈ splitVisible body → p.length ≤ body.length
  | [], p, hp => by rw [splitVisible.eq_def] at hp; simp at hp; subst hp; exact Nat.le_refl _
  | b :: tail, p, hp => by
    rw [splitVisible.eq_def] at hp
    cases hsk : seek [44] 0 (b :: tail) with
    | none =>
      simp only [hsk, List.mem_singleton] at hp
      subst hp; exact Nat.le_refl _
    | some idx =>
      simp only [hsk, List.mem_cons] at hp
      rcases hp with rfl | htl
      · simp only [List.length_take]; omega
      · have ih := splitVisible_length_le (tail.drop idx) p htl
        simp only [List.length_drop, List.length_cons] at ih ⊢
        omega
termination_by body _ _ => body.length
decreasing_by simp; omega

structure Caps where
  time : Bool := false
  timeDiff : Bool := false
  widths : Bool := false
  characters : Bool := false
  paneSearch : Bool := false
  loops : Bool := false
  rescan : Bool := false
  regex : Bool := false
  timestamp : Bool := false
  timeFormats : Option (List Bytes) := none
deriving DecidableEq, Inhabited

structure TimeModifierShape where
  mayPretty : Bool := false
  custom : Option (Option Bytes) := some none

structure ModShape where
  hasTime : Bool := false
  timeSafeWithoutZone : Bool := false
  customTimeNoHash : Bool := true
  timeModifiers : TimeModifierShape := {}
  hasI : Bool := false
  maybeI : Bool := false
  hasAnimate : Bool := false
  hasLiteral : Bool := false
  hasCharacter : Bool := false
  hasColour : Bool := false
  hasSessions : Bool := false
  hasWindows : Bool := false
  hasPanes : Bool := false
  hasClients : Bool := false
  hasOptions : Bool := false
  hasEnvironment : Bool := false
  hasN : Bool := false
  maybeN : Bool := false
  hasPaneSearch : Bool := false
  hasRepeat : Bool := false
  hasNegate : Bool := false
  hasDoubleNegate : Bool := false
  booleanOp : Option Bool := none
  compareOp : Option Modifier := none
  expression : Option Modifier := none
  substitutions : List Modifier := []
  hasLimit : Bool := false
  limitMarkers : List Bytes := []
  hasPad : Bool := false
  hasExpand : Bool := false
  hasExpandTime : Bool := false
  hasByteLength : Bool := false
  hasDisplayWidth : Bool := false
  hasBasename : Bool := false
  hasDirname : Bool := false
  hasQuoteShell : Bool := false
  hasQuoteSingle : Bool := false
  hasQuoteStyle : Bool := false
  hasQuoteArg : Bool := false
  maybeQuote : Bool := false
  hasQuoteStyleStatic : Bool := false
  maybeQuoteArg : Bool := false
deriving Inhabited

def staticUnescape (depth : Nat) (flags : Flags) (raw : Bytes) : Option Bytes :=
  match depth with
  | 0 => some []
  | _ + 1 =>
    let u := unescape 0 raw
    if isStatic flags u then some u else none

theorem staticUnescape_expandAt (sources : Given σ) (depth : Nat) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (raw u : Bytes)
    (h : staticUnescape depth flags raw = some u) :
    expandAt sources depth scope locals flags ancestors (unescape 0 raw) = .ok u := by
  cases depth with
  | zero =>
    unfold staticUnescape at h
    injection h with hEq; subst hEq; rfl
  | succ d =>
    unfold staticUnescape at h
    dsimp only at h
    split at h
    · rename_i his
      injection h with hEq; subst hEq
      exact expandAt_static sources d scope locals flags ancestors (unescape 0 raw) his
    · cases h

def collectTimeModifierShape (depth : Nat) (flags : Flags) (shape : TimeModifierShape)
    (args : List Bytes) : TimeModifierShape :=
  let modifierFlags := staticUnescape depth flags (args.headD [])
  { mayPretty := shape.mayPretty || modifierFlags.all (·.contains 112)
    custom := if args.length < 2 then shape.custom
      else match modifierFlags with
      | none => none
      | some f =>
        if f.contains 112 || f.contains 114 || f.contains 100 || !f.contains 102 then shape.custom
        else (staticUnescape depth flags (args[1]?.getD [])).map (some ∘ stripTimeFormat 0 ∘ cString) }

def collectShape (depth : Nat) (flags : Flags) (sh : ModShape) (m : Modifier) : ModShape :=
  let args := m.args
  let rawFlags := args.headD []
  match m.name with
  | [109] | [60] | [62] | [61, 61] | [33, 61] | [60, 61] | [62, 61] =>
    { sh with compareOp := some m }
  | [124, 124] => { sh with booleanOp := some false }
  | [38, 38] => { sh with booleanOp := some true }
  | [33, 33] => { sh with hasDoubleNegate := true }
  | [101] =>
    if args.isEmpty || args.length > 3 then sh else { sh with expression := some m }
  | [115] =>
    if args.length ≥ 2 then { sh with substitutions := m :: sh.substitutions } else sh
  | [61] =>
    if args.isEmpty then sh
    else { sh with hasLimit := true,
                   limitMarkers := match args[1]? with
                     | some mk => unescape 0 mk :: sh.limitMarkers
                     | none => sh.limitMarkers }
  | [112] =>
    if args.isEmpty then sh else { sh with hasPad := true }
  | [65] => { sh with hasAnimate := true }
  | [99] => { sh with hasColour := true }
  | [73] =>
    let defI := match staticUnescape depth flags rawFlags with
      | some f => f.contains 99 || f.contains 102 || f.contains 101
      | none => false
    { sh with hasI := sh.hasI || defI, maybeI := true }
  | [116] =>
    let defSafe := match staticUnescape depth flags rawFlags with
      | some f => !f.contains 112 && (f.contains 114 || f.contains 100)
      | none => false
    let fmtOk :=
      if args.length < 2 then sh.customTimeNoHash
      else match staticUnescape depth flags rawFlags with
        | some f =>
          if f.contains 112 || f.contains 114 || f.contains 100 || !f.contains 102 then sh.customTimeNoHash
          else match staticUnescape depth flags (args[1]?.getD []) with
            | some a1 => !(cString (stripTimeFormat 0 (cString a1))).contains 35
            | none => false
        | none =>
          match staticUnescape depth flags (args[1]?.getD []) with
          | some a1 => sh.customTimeNoHash && !(cString (stripTimeFormat 0 (cString a1))).contains 35
          | none => false
    { sh with hasTime := true,
              timeSafeWithoutZone := sh.timeSafeWithoutZone || defSafe,
              customTimeNoHash := fmtOk
              timeModifiers := collectTimeModifierShape depth flags sh.timeModifiers args }
  | [113] =>
    match args with
    | [] => { sh with hasQuoteShell := true }
    | a0 :: _ =>
      match staticUnescape depth flags a0 with
      | some f =>
        if f.contains 115 then { sh with hasQuoteSingle := true }
        else if f.contains 101 || f.contains 104 then
          { sh with hasQuoteStyle := true, hasQuoteStyleStatic := true }
        else if f.contains 97 then { sh with hasQuoteArg := true, maybeQuoteArg := true }
        else sh
      | none => { sh with maybeQuote := true, maybeQuoteArg := true }
  | [78] =>
    let defN := args.isEmpty || match staticUnescape depth flags rawFlags with
      | some f => f.contains 119 || f.contains 115
      | none => false
    { sh with hasN := sh.hasN || defN, maybeN := true }
  | [83] => { sh with hasSessions := true }
  | [87] => { sh with hasWindows := true }
  | [80] => { sh with hasPanes := true }
  | [76] => { sh with hasClients := true }
  | [79] => { sh with hasOptions := true }
  | [86] => { sh with hasEnvironment := true }
  | [33] => { sh with hasNegate := true }
  | [67] => { sh with hasPaneSearch := true }
  | [69] => { sh with hasExpand := true }
  | [82] => { sh with hasRepeat := true }
  | [84] => { sh with hasExpandTime := true }
  | [97] => { sh with hasCharacter := true }
  | [98] => { sh with hasBasename := true }
  | [100] => { sh with hasDirname := true }
  | [108] => { sh with hasLiteral := true }
  | [110] => { sh with hasByteLength := true }
  | [119] => { sh with hasDisplayWidth := true }
  | _ => sh

def shapeLookupBound (sh : ModShape) (maxObs : Nat) : Nat :=
  if sh.maybeQuote then 64 * maxObs + 147
  else
    let n := if sh.hasBasename then max 1 maxObs else maxObs
    let n := if sh.hasDirname then max 2 n else n
    let n := if sh.hasQuoteShell then 2 * n else n
    let n := if sh.hasQuoteSingle then 4 * n + 2 else n
    let n := if sh.hasQuoteStyle then 2 * n else n
    if sh.hasQuoteArg then 4 * n + 3 else n

theorem shapeLookupBound_le_linear (sh : ModShape) (maxObs : Nat) :
    shapeLookupBound sh maxObs ≤ 64 * maxObs + 147 := by
  unfold shapeLookupBound
  split
  · exact Nat.le_refl _
  · dsimp only
    cases sh.hasBasename <;> cases sh.hasDirname <;> cases sh.hasQuoteShell <;>
      cases sh.hasQuoteSingle <;> cases sh.hasQuoteStyle <;> cases sh.hasQuoteArg <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;> omega

def EvalModMatch (eval : Bytes → Result) (m m' : Modifier) : Prop :=
  m'.name = m.name ∧ m'.args.length = m.args.length ∧
    ∀ (j : Nat) (a : Bytes), m.args[j]? = some a → ∃ v, m'.args[j]? = some v ∧ eval (unescape 0 a) = .ok v

def ShapeSound (eval : Bytes → Result) (sh : ModShape) (set : Settings) : Prop :=
  set.has .time = sh.hasTime ∧
  (sh.timeSafeWithoutZone = true → set.has .relativeTime = true ∨ set.has .timeDifference = true) ∧
  (sh.customTimeNoHash = true → ∀ fmt, set.customTime = some fmt → (cString fmt).contains 35 = false) ∧
  (sh.hasI = true → (set.has .capability || set.has .feature || set.has .clientEnvironment) = true) ∧
  ((set.has .capability || set.has .feature || set.has .clientEnvironment) = true → sh.maybeI = true) ∧
  set.has .animate = sh.hasAnimate ∧
  set.has .literal = sh.hasLiteral ∧
  set.has .character = sh.hasCharacter ∧
  set.has .colour = sh.hasColour ∧
  set.has .sessions = sh.hasSessions ∧
  set.has .windows = sh.hasWindows ∧
  set.has .panes = sh.hasPanes ∧
  set.has .clients = sh.hasClients ∧
  set.has .options = sh.hasOptions ∧
  set.has .environment = sh.hasEnvironment ∧
  (sh.hasN = true → (set.has .windowName || set.has .sessionName) = true) ∧
  ((set.has .windowName || set.has .sessionName) = true → sh.maybeN = true) ∧
  set.has .paneSearch = sh.hasPaneSearch ∧
  set.has .repeatValue = sh.hasRepeat ∧
  set.has .negate = sh.hasNegate ∧
  set.has .doubleNegate = sh.hasDoubleNegate ∧
  set.booleanOp = sh.booleanOp ∧
  (match sh.compareOp, set.compareOp with
    | none, none => True
    | some m, some m' => EvalModMatch eval m m'
    | _, _ => False) ∧
  set.expression.isSome = sh.expression.isSome ∧
  EvalModList eval sh.substitutions set.substitutions ∧
  (sh.hasLimit = false → set.limit = 0) ∧
  (set.marker = [] ∨ ∃ a ∈ sh.limitMarkers, eval a = .ok set.marker) ∧
  (sh.hasPad = false → set.padding = 0) ∧
  set.has .expand = sh.hasExpand ∧
  set.has .expandTime = sh.hasExpandTime ∧
  set.has .byteLength = sh.hasByteLength ∧
  set.has .displayWidth = sh.hasDisplayWidth ∧
  set.has .basename = sh.hasBasename ∧
  set.has .dirname = sh.hasDirname ∧
  (sh.maybeQuote = false →
    set.has .quoteShell = sh.hasQuoteShell ∧
    set.has .quoteSingle = sh.hasQuoteSingle ∧
    set.has .quoteStyle = sh.hasQuoteStyle ∧
    set.has .quoteArgument = sh.hasQuoteArg) ∧
  (sh.hasQuoteStyleStatic = true → set.has .quoteStyle = true) ∧
  (set.has .quoteArgument = true → sh.maybeQuoteArg = true)

theorem shapeSound_lookupBound {eval : Bytes → Result} {sh : ModShape} {set : Settings}
    (hs : ShapeSound eval sh set) (maxObs : Nat) :
    lookupTransformBound set maxObs ≤ shapeLookupBound sh maxObs := by
  unfold shapeLookupBound
  by_cases hmq : sh.maybeQuote = true
  · simp only [hmq, ↓reduceIte]
    exact lookupTransformBound_le_linear set maxObs
  · have hmqf : sh.maybeQuote = false := by cases h : sh.maybeQuote <;> simp_all
    simp only [hmqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbas, hdir, hq, _, _⟩ := hs
    obtain ⟨hqs, hqsi, hqst, hqa⟩ := hq hmqf
    unfold lookupTransformBound
    rw [hbas, hdir, hqs, hqsi, hqst, hqa]
    exact Nat.le_refl _

theorem shapeSound_init (eval : Bytes → Result) : ShapeSound eval {} {} := by
  refine ⟨rfl, fun h => (by cases h), fun _ _ h => (by cases h),
    fun h => (by cases h), fun h => (by cases h),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun h => (by cases h), fun h => (by cases h),
    rfl, rfl, rfl, rfl, rfl, trivial, rfl, .nil, fun _ => rfl, Or.inl rfl,
    fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun h => (by cases h), fun h => (by cases h)⟩

theorem settings_has_withSwitch (set : Settings) (a b : Switch) :
    (set.withSwitch a).has b = (b == a || set.has b) :=
  List.contains_cons

theorem settings_has_withFlags (set : Settings) (fs : List Switch) (b : Switch) :
    (set.withFlags fs).has b = (fs.contains b || set.has b) := by
  simp [Settings.withFlags, Settings.has]

theorem staticUnescape_eval {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {m m' : Modifier} (hm : EvalModMatch eval m m') {j : Nat} {a u : Bytes}
    (ha : m.args[j]? = some a) (hu : staticUnescape depth flags a = some u) :
    m'.args[j]? = some u := by
  obtain ⟨v, hv, hev⟩ := hm.2.2 j a ha
  rw [hstat a u hu] at hev
  injection hev with hvEq
  subst hvEq
  exact hv

theorem staticUnescape_headD {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {m m' : Modifier} (hm : EvalModMatch eval m m') {u : Bytes}
    (hu : staticUnescape depth flags (m.args.headD []) = some u) :
    m'.args.headD [] = u := by
  cases h0 : m.args with
  | nil =>
    have h0' : m'.args = [] := List.eq_nil_of_length_eq_zero (by rw [hm.2.1, h0]; rfl)
    rw [h0, List.headD_nil] at hu
    cases depth with
    | zero =>
      unfold staticUnescape at hu; injection hu with hEq; subst hEq; rw [h0']; rfl
    | succ d =>
      unfold staticUnescape at hu
      have hu0 : unescape 0 [] = [] := rfl
      rw [hu0] at hu
      dsimp only at hu
      split at hu
      · injection hu with hEq; subst hEq; rw [h0']; rfl
      · cases hu
  | cons a rest =>
    rw [h0, List.headD_cons] at hu
    have hget := staticUnescape_eval hstat hm (j := 0) (by rw [h0]; rfl) hu
    cases h0' : m'.args with
    | nil => rw [h0'] at hget; cases hget
    | cons a' rest' =>
      rw [h0'] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rfl

theorem shapeSound_addSwitch {eval : Bytes → Result} {sh sh' : ModShape} {set set' : Settings}
    (hs : ShapeSound eval sh set) (sw : Switch)
    (hsw : set'.switches = sw :: set.switches := by rfl)
    (hcf : set'.customTime = set.customTime := by rfl)
    (hbo : set'.booleanOp = set.booleanOp := by rfl)
    (hco : set'.compareOp = set.compareOp := by rfl)
    (hex : set'.expression = set.expression := by rfl)
    (hsu : set'.substitutions = set.substitutions := by rfl)
    (hli : set'.limit = set.limit := by rfl)
    (hmk : set'.marker = set.marker := by rfl)
    (hpd : set'.padding = set.padding := by rfl)
    (e1 : sh'.hasTime = (.time == sw || sh.hasTime) := by rfl)
    (e2 : sh'.timeSafeWithoutZone = sh.timeSafeWithoutZone := by rfl)
    (e3 : sh'.customTimeNoHash = sh.customTimeNoHash := by rfl)
    (e4 : sh'.hasI = sh.hasI := by rfl) (e5 : sh'.maybeI = sh.maybeI := by rfl)
    (eI1 : (.capability == sw) = false := by rfl) (eI2 : (.feature == sw) = false := by rfl)
    (eI3 : (.clientEnvironment == sw) = false := by rfl)
    (e6 : sh'.hasAnimate = (.animate == sw || sh.hasAnimate) := by rfl)
    (e7 : sh'.hasLiteral = (.literal == sw || sh.hasLiteral) := by rfl)
    (e8 : sh'.hasCharacter = (.character == sw || sh.hasCharacter) := by rfl)
    (e9 : sh'.hasColour = (.colour == sw || sh.hasColour) := by rfl)
    (e10 : sh'.hasSessions = (.sessions == sw || sh.hasSessions) := by rfl)
    (e11 : sh'.hasWindows = (.windows == sw || sh.hasWindows) := by rfl)
    (e12 : sh'.hasPanes = (.panes == sw || sh.hasPanes) := by rfl)
    (e13 : sh'.hasClients = (.clients == sw || sh.hasClients) := by rfl)
    (e14 : sh'.hasOptions = (.options == sw || sh.hasOptions) := by rfl)
    (e15 : sh'.hasEnvironment = (.environment == sw || sh.hasEnvironment) := by rfl)
    (e16 : sh'.hasN = sh.hasN := by rfl) (e17 : sh'.maybeN = sh.maybeN := by rfl)
    (eN1 : (.windowName == sw) = false := by rfl) (eN2 : (.sessionName == sw) = false := by rfl)
    (e18 : sh'.hasPaneSearch = (.paneSearch == sw || sh.hasPaneSearch) := by rfl)
    (e19 : sh'.hasRepeat = (.repeatValue == sw || sh.hasRepeat) := by rfl)
    (e20 : sh'.hasNegate = (.negate == sw || sh.hasNegate) := by rfl)
    (e21 : sh'.hasDoubleNegate = (.doubleNegate == sw || sh.hasDoubleNegate) := by rfl)
    (e22 : sh'.booleanOp = sh.booleanOp := by rfl) (e23 : sh'.compareOp = sh.compareOp := by rfl)
    (e24 : sh'.expression = sh.expression := by rfl) (e25 : sh'.substitutions = sh.substitutions := by rfl)
    (e26 : sh'.hasLimit = sh.hasLimit := by rfl) (e27 : sh'.limitMarkers = sh.limitMarkers := by rfl)
    (e28 : sh'.hasPad = sh.hasPad := by rfl)
    (e29 : sh'.hasExpand = (.expand == sw || sh.hasExpand) := by rfl)
    (e30 : sh'.hasExpandTime = (.expandTime == sw || sh.hasExpandTime) := by rfl)
    (e31 : sh'.hasByteLength = (.byteLength == sw || sh.hasByteLength) := by rfl)
    (e32 : sh'.hasDisplayWidth = (.displayWidth == sw || sh.hasDisplayWidth) := by rfl)
    (e33 : sh'.hasBasename = (.basename == sw || sh.hasBasename) := by rfl)
    (e34 : sh'.hasDirname = (.dirname == sw || sh.hasDirname) := by rfl)
    (e35 : sh'.maybeQuote = sh.maybeQuote := by rfl)
    (e36 : sh'.hasQuoteShell = sh.hasQuoteShell := by rfl) (e37 : sh'.hasQuoteSingle = sh.hasQuoteSingle := by rfl)
    (e38 : sh'.hasQuoteStyle = sh.hasQuoteStyle := by rfl) (e39 : sh'.hasQuoteArg = sh.hasQuoteArg := by rfl)
    (e40 : sh'.hasQuoteStyleStatic = sh.hasQuoteStyleStatic := by rfl) (e41 : sh'.maybeQuoteArg = sh.maybeQuoteArg := by rfl)
    (eQ1 : (.quoteShell == sw) = false := by rfl) (eQ2 : (.quoteSingle == sw) = false := by rfl)
    (eQ3 : (.quoteStyle == sw) = false := by rfl) (eQ4 : (.quoteArgument == sw) = false := by rfl) :
    ShapeSound eval sh' set' := by
  have hhas : ∀ b : Switch, set'.has b = (b == sw || set.has b) := by
    intro b; unfold Settings.has; rw [hsw]; exact List.contains_cons
  obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
    hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
    hBas, hDir, hQ, hQst, hQa⟩ := hs
  refine ⟨by rw [hhas, hTime, e1],
    fun h => by rw [e2] at h; rcases hTimeSafe h with h1 | h1 <;> rw [hhas, hhas] <;> simp [h1],
    by rw [e3, hcf]; exact hTimeFmt,
    fun h => by rw [e4] at h; rw [hhas, hhas, hhas, eI1, eI2, eI3]; exact hDefI h,
    fun h => by rw [e5]; rw [hhas, hhas, hhas, eI1, eI2, eI3] at h; exact hMayI h,
    by rw [hhas, hAnim, e6], by rw [hhas, hLit, e7], by rw [hhas, hChar, e8], by rw [hhas, hCol, e9],
    by rw [hhas, hSess, e10], by rw [hhas, hWin, e11], by rw [hhas, hPan, e12], by rw [hhas, hCli, e13],
    by rw [hhas, hOpt, e14], by rw [hhas, hEnv, e15],
    fun h => by rw [e16] at h; rw [hhas, hhas, eN1, eN2]; exact hDefN h,
    fun h => by rw [e17]; rw [hhas, hhas, eN1, eN2] at h; exact hMayN h,
    by rw [hhas, hPS, e18], by rw [hhas, hRep, e19], by rw [hhas, hNeg, e20], by rw [hhas, hDNeg, e21],
    by rw [hbo, e22]; exact hBool, by rw [hco, e23]; exact hCmp,
    by rw [hex, e24]; exact hExpr, by rw [hsu, e25]; exact hSub,
    by rw [hli, e26]; exact hLim, by rw [hmk, e27]; exact hMark, by rw [hpd, e28]; exact hPad,
    by rw [hhas, hExp, e29], by rw [hhas, hExpT, e30], by rw [hhas, hBL, e31], by rw [hhas, hDW, e32],
    by rw [hhas, hBas, e33], by rw [hhas, hDir, e34],
    fun hmq => by
      rw [e35] at hmq
      obtain ⟨a, b, c, d⟩ := hQ hmq
      rw [hhas, hhas, hhas, hhas, eQ1, eQ2, eQ3, eQ4, e36, e37, e38, e39]
      exact ⟨a, b, c, d⟩,
    fun h => by rw [e40] at h; rw [hhas, eQ3]; exact hQst h,
    fun h => by rw [e41]; rw [hhas, eQ4] at h; exact hQa h⟩

theorem collectShape_I_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {sh : ModShape} {set : Settings} (hs : ShapeSound eval sh set)
    {m m' : Modifier} (hm : EvalModMatch eval m m') :
    ShapeSound eval
      { sh with
        hasI := sh.hasI || match staticUnescape depth flags (m.args.headD []) with
          | some f => f.contains 99 || f.contains 102 || f.contains 101
          | none => false
        maybeI := true }
      (set.withFlags
        ((if (m'.args.headD []).contains 99 then [Switch.capability] else []) ++
         (if (m'.args.headD []).contains 102 then [.feature] else []) ++
         (if (m'.args.headD []).contains 101 then [.clientEnvironment] else []))) := by
  obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
    hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
    hBas, hDir, hQ, hQst, hQa⟩ := hs
  let fs := (if (m'.args.headD []).contains 99 then [Switch.capability] else []) ++
    (if (m'.args.headD []).contains 102 then [.feature] else []) ++
    (if (m'.args.headD []).contains 101 then [.clientEnvironment] else [])
  have hnot : ∀ b : Switch, b ≠ .capability → b ≠ .feature → b ≠ .clientEnvironment →
      fs.contains b = false := by
    intro b hc hf he
    dsimp only [fs]
    cases (m'.args.headD []).contains 99 <;> cases (m'.args.headD []).contains 102 <;>
      cases (m'.args.headD []).contains 101 <;> simp [hc, hf, he]
  have hfn : ∀ b : Switch, b ≠ .capability → b ≠ .feature → b ≠ .clientEnvironment →
      (set.withFlags fs).has b = set.has b := by
    intro b hc hf he
    rw [settings_has_withFlags, hnot b hc hf he, Bool.false_or]
  refine ⟨by rw [hfn] <;> first | exact hTime | decide,
    fun h => by
      rcases hTimeSafe h with h1 | h1
      · exact Or.inl (by rw [hfn] <;> first | exact h1 | decide)
      · exact Or.inr (by rw [hfn] <;> first | exact h1 | decide),
    hTimeFmt, ?_, fun _ => rfl,
    by rw [hfn] <;> first | exact hAnim | decide, by rw [hfn] <;> first | exact hLit | decide,
    by rw [hfn] <;> first | exact hChar | decide, by rw [hfn] <;> first | exact hCol | decide,
    by rw [hfn] <;> first | exact hSess | decide, by rw [hfn] <;> first | exact hWin | decide,
    by rw [hfn] <;> first | exact hPan | decide, by rw [hfn] <;> first | exact hCli | decide,
    by rw [hfn] <;> first | exact hOpt | decide, by rw [hfn] <;> first | exact hEnv | decide,
    fun h => by rw [hfn, hfn] <;> first | exact hDefN h | decide,
    fun h => by rw [hfn, hfn] at h <;> first | exact hMayN h | decide,
    by rw [hfn] <;> first | exact hPS | decide, by rw [hfn] <;> first | exact hRep | decide,
    by rw [hfn] <;> first | exact hNeg | decide, by rw [hfn] <;> first | exact hDNeg | decide,
    hBool, hCmp, hExpr, hSub, hLim, hMark, hPad,
    by rw [hfn] <;> first | exact hExp | decide, by rw [hfn] <;> first | exact hExpT | decide,
    by rw [hfn] <;> first | exact hBL | decide, by rw [hfn] <;> first | exact hDW | decide,
    by rw [hfn] <;> first | exact hBas | decide, by rw [hfn] <;> first | exact hDir | decide,
    fun hmq => by
      obtain ⟨a, b, c, d⟩ := hQ hmq
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hfn] <;> first | exact a | exact b | exact c | exact d | decide,
    fun h => by rw [hfn] <;> first | exact hQst h | decide,
    fun h => by rw [hfn] at h <;> first | exact hQa h | decide⟩
  intro hor
  rcases Bool.or_eq_true _ _ |>.mp hor with hold | hnew
  · have h1 := hDefI hold
    rw [settings_has_withFlags, settings_has_withFlags, settings_has_withFlags]
    cases h1c : set.has .capability <;> cases h1f : set.has .feature <;> cases h1e : set.has .clientEnvironment <;>
      simp [h1c, h1f, h1e] at h1 ⊢
  · cases hst : staticUnescape depth flags (m.args.headD []) with
    | none => rw [hst] at hnew; cases hnew
    | some f =>
      rw [hst] at hnew
      have heq := staticUnescape_headD hstat hm hst
      rw [settings_has_withFlags, settings_has_withFlags, settings_has_withFlags]
      rcases Bool.or_eq_true _ _ |>.mp hnew with h1 | h101
      · rcases Bool.or_eq_true _ _ |>.mp h1 with h99 | h102
        · simp only [heq, h99, ↓reduceIte, List.contains_append, List.contains_cons, beq_self_eq_true, Bool.true_or]
        · simp only [heq, h102, ↓reduceIte, List.contains_append, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true]
      · simp only [heq, h101, ↓reduceIte, List.contains_append, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true]

theorem collectShape_t_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {sh : ModShape} {set : Settings} (hs : ShapeSound eval sh set)
    {m m' : Modifier} (hm : EvalModMatch eval m m') :
    ShapeSound eval
      { sh with
        hasTime := true
        timeSafeWithoutZone := sh.timeSafeWithoutZone ||
          match staticUnescape depth flags (m.args.headD []) with
          | some f => !f.contains 112 && (f.contains 114 || f.contains 100)
          | none => false
        customTimeNoHash :=
          if m.args.length < 2 then sh.customTimeNoHash
          else match staticUnescape depth flags (m.args.headD []) with
            | some f =>
              if f.contains 112 || f.contains 114 || f.contains 100 || !f.contains 102 then sh.customTimeNoHash
              else match staticUnescape depth flags (m.args[1]?.getD []) with
                | some a1 => !(cString (stripTimeFormat 0 (cString a1))).contains 35
                | none => false
            | none =>
              match staticUnescape depth flags (m.args[1]?.getD []) with
              | some a1 => sh.customTimeNoHash && !(cString (stripTimeFormat 0 (cString a1))).contains 35
              | none => false }
      (collectTime set m'.args) := by
  obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
    hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
    hBas, hDir, hQ, hQst, hQa⟩ := hs
  have hct_has : ∀ b : Switch, b ≠ .time → b ≠ .prettyTime → b ≠ .relativeTime → b ≠ .timeDifference →
      (collectTime set m'.args).has b = set.has b := by
    intro b ht hp hr hd
    unfold collectTime
    dsimp only
    split
    · simp [settings_has_withSwitch, beq_false_of_ne ht, beq_false_of_ne hp]
    · split
      · simp [settings_has_withSwitch, beq_false_of_ne ht, beq_false_of_ne hr]
      · split
        · simp [settings_has_withSwitch, beq_false_of_ne ht, beq_false_of_ne hd]
        · split
          · change (set.withSwitch .time).has b = set.has b; simp [settings_has_withSwitch, beq_false_of_ne ht]
          · simp [settings_has_withSwitch, beq_false_of_ne ht]
  have hct_time : (collectTime set m'.args).has .time = true := by
    unfold collectTime; dsimp only
    split
    · simp [settings_has_withSwitch]
    · split
      · simp [settings_has_withSwitch]
      · split
        · simp [settings_has_withSwitch]
        · split
          · change (set.withSwitch .time).has .time = true; simp [settings_has_withSwitch]
          · simp [settings_has_withSwitch]
  have hct_preserve : ∀ b : Switch, (b = .relativeTime ∨ b = .timeDifference) →
      set.has b = true → (collectTime set m'.args).has b = true := by
    intro b hb hset
    unfold collectTime; dsimp only
    split
    · simp [settings_has_withSwitch, hset]
    · split
      · simp [settings_has_withSwitch, hset]
      · split
        · simp [settings_has_withSwitch, hset]
        · split
          · change (set.withSwitch .time).has b = true; simp [settings_has_withSwitch, hset]
          · simp [settings_has_withSwitch, hset]
  have hct_fields : (collectTime set m'.args).booleanOp = set.booleanOp ∧
      (collectTime set m'.args).compareOp = set.compareOp ∧
      (collectTime set m'.args).expression = set.expression ∧
      (collectTime set m'.args).substitutions = set.substitutions ∧
      (collectTime set m'.args).limit = set.limit ∧
      (collectTime set m'.args).marker = set.marker ∧
      (collectTime set m'.args).padding = set.padding := by
    unfold collectTime; dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hct_time, ?_, ?_,
    fun h => by rw [hct_has, hct_has, hct_has] <;> first | exact hDefI h | decide,
    fun h => by rw [hct_has, hct_has, hct_has] at h <;> first | exact hMayI h | decide,
    by rw [hct_has] <;> first | exact hAnim | decide, by rw [hct_has] <;> first | exact hLit | decide,
    by rw [hct_has] <;> first | exact hChar | decide, by rw [hct_has] <;> first | exact hCol | decide,
    by rw [hct_has] <;> first | exact hSess | decide, by rw [hct_has] <;> first | exact hWin | decide,
    by rw [hct_has] <;> first | exact hPan | decide, by rw [hct_has] <;> first | exact hCli | decide,
    by rw [hct_has] <;> first | exact hOpt | decide, by rw [hct_has] <;> first | exact hEnv | decide,
    fun h => by rw [hct_has, hct_has] <;> first | exact hDefN h | decide,
    fun h => by rw [hct_has, hct_has] at h <;> first | exact hMayN h | decide,
    by rw [hct_has] <;> first | exact hPS | decide, by rw [hct_has] <;> first | exact hRep | decide,
    by rw [hct_has] <;> first | exact hNeg | decide, by rw [hct_has] <;> first | exact hDNeg | decide,
    by rw [hct_fields.1]; exact hBool, by rw [hct_fields.2.1]; exact hCmp,
    by rw [hct_fields.2.2.1]; exact hExpr, by rw [hct_fields.2.2.2.1]; exact hSub,
    by rw [hct_fields.2.2.2.2.1]; exact hLim, by rw [hct_fields.2.2.2.2.2.1]; exact hMark,
    by rw [hct_fields.2.2.2.2.2.2]; exact hPad,
    by rw [hct_has] <;> first | exact hExp | decide, by rw [hct_has] <;> first | exact hExpT | decide,
    by rw [hct_has] <;> first | exact hBL | decide, by rw [hct_has] <;> first | exact hDW | decide,
    by rw [hct_has] <;> first | exact hBas | decide, by rw [hct_has] <;> first | exact hDir | decide,
    fun hmq => by
      obtain ⟨a, b, c, d⟩ := hQ hmq
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hct_has] <;> first | exact a | exact b | exact c | exact d | decide,
    fun h => by rw [hct_has] <;> first | exact hQst h | decide,
    fun h => by rw [hct_has] at h <;> first | exact hQa h | decide⟩
  · intro hor
    rcases Bool.or_eq_true _ _ |>.mp hor with hold | hnew
    · rcases hTimeSafe hold with h1 | h1
      · exact Or.inl (hct_preserve .relativeTime (Or.inl rfl) h1)
      · exact Or.inr (hct_preserve .timeDifference (Or.inr rfl) h1)
    · cases hst : staticUnescape depth flags (m.args.headD []) with
      | none => rw [hst] at hnew; cases hnew
      | some f =>
        rw [hst] at hnew
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hnew
        have heq := staticUnescape_headD hstat hm hst
        unfold collectTime; dsimp only; rw [heq, hnew.1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hnew.2 with hr | hd
        · simp only [hr, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or, true_or]
        · by_cases hr : f.contains 114 = true
          · simp only [hr, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or, true_or]
          · have hrf := bool_eq_false_of_ne_true hr
            simp only [hrf, hd, Bool.false_eq_true, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or, or_true]
  · intro hfmt fmt hcf
    unfold collectTime at hcf
    dsimp only at hcf
    by_cases hlt2 : m.args.length < 2
    · have hge2f : ¬(m'.args.length ≥ 2) := by rw [hm.2.1]; omega
      simp only [hlt2, ↓reduceIte] at hfmt
      split at hcf
      · exact hTimeFmt hfmt fmt hcf
      · split at hcf
        · exact hTimeFmt hfmt fmt hcf
        · split at hcf
          · exact hTimeFmt hfmt fmt hcf
          · split at hcf
            · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact absurd hc.2 hge2f
            · exact hTimeFmt hfmt fmt hcf
    · simp only [hlt2, ↓reduceIte] at hfmt
      have hget1 : ∃ a1, m.args[1]? = some a1 := by
        cases h1 : m.args[1]? with
        | none => rw [List.getElem?_eq_none_iff] at h1; omega
        | some a1 => exact ⟨a1, rfl⟩
      obtain ⟨a1, ha1⟩ := hget1
      cases hst : staticUnescape depth flags (m.args.headD []) with
      | some f =>
        rw [hst] at hfmt
        have heq := staticUnescape_headD hstat hm hst
        rw [heq] at hcf
        by_cases hskip : (f.contains 112 || f.contains 114 || f.contains 100 || !f.contains 102) = true
        · simp only [hskip, ↓reduceIte] at hfmt
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
          split at hcf
          · exact hTimeFmt hfmt fmt hcf
          · split at hcf
            · exact hTimeFmt hfmt fmt hcf
            · split at hcf
              · exact hTimeFmt hfmt fmt hcf
              · split at hcf
                · rename_i hc; simp only [Bool.and_eq_true] at hc
                  rcases hskip with (((h1 | h2) | h3) | h4) <;> simp_all
                · exact hTimeFmt hfmt fmt hcf
        · have hskipf := bool_eq_false_of_ne_true hskip
          simp only [hskipf, Bool.false_eq_true, ↓reduceIte, ha1, Option.getD_some] at hfmt
          cases ha1st : staticUnescape depth flags a1 with
          | none => rw [ha1st] at hfmt; cases hfmt
          | some u1 =>
            rw [ha1st] at hfmt
            simp only [Bool.not_eq_true'] at hfmt
            have hm1 := staticUnescape_eval hstat hm ha1 ha1st
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hskipf
            obtain ⟨⟨⟨h112, h114⟩, h100⟩, h102⟩ := hskipf
            have hge2 : m'.args.length ≥ 2 := by rw [hm.2.1]; omega
            simp only [h112, h114, h100, h102, hge2, decide_true, Bool.and_true, Bool.false_eq_true,
              ↓reduceIte, hm1, Option.getD_some, Option.some.injEq] at hcf
            subst hcf
            exact hfmt
      | none =>
        rw [hst, ha1] at hfmt
        simp only [Option.getD_some] at hfmt
        cases ha1st : staticUnescape depth flags a1 with
        | none => rw [ha1st] at hfmt; cases hfmt
        | some u1 =>
          rw [ha1st] at hfmt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfmt
          have hm1 := staticUnescape_eval hstat hm ha1 ha1st
          split at hcf
          · exact hTimeFmt hfmt.1 fmt hcf
          · split at hcf
            · exact hTimeFmt hfmt.1 fmt hcf
            · split at hcf
              · exact hTimeFmt hfmt.1 fmt hcf
              · split at hcf
                · simp only [hm1, Option.getD_some, Option.some.injEq] at hcf
                  subst hcf; exact hfmt.2
                · exact hTimeFmt hfmt.1 fmt hcf

theorem collectShape_q_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {sh : ModShape} {set : Settings} (hs : ShapeSound eval sh set)
    {m m' : Modifier} (hm : EvalModMatch eval m m') :
    ShapeSound eval
      (match m.args with
      | [] => { sh with hasQuoteShell := true }
      | a0 :: _ =>
        match staticUnescape depth flags a0 with
        | some f =>
          if f.contains 115 then { sh with hasQuoteSingle := true }
          else if f.contains 101 || f.contains 104 then
            { sh with hasQuoteStyle := true, hasQuoteStyleStatic := true }
          else if f.contains 97 then { sh with hasQuoteArg := true, maybeQuoteArg := true }
          else sh
        | none => { sh with maybeQuote := true, maybeQuoteArg := true })
      (collectQuote set m'.args) := by
  obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
    hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
    hBas, hDir, hQ, hQst, hQa⟩ := hs
  have hcq_has : ∀ b : Switch, b ≠ .quoteShell → b ≠ .quoteSingle → b ≠ .quoteStyle → b ≠ .quoteArgument →
      (collectQuote set m'.args).has b = set.has b := by
    intro b h1 h2 h3 h4
    generalize m'.args = qargs
    cases qargs with
    | nil => unfold collectQuote; simp [settings_has_withSwitch, beq_false_of_ne h1]
    | cons f _ =>
      unfold collectQuote; dsimp only
      split
      · simp [settings_has_withSwitch, beq_false_of_ne h2]
      · split
        · simp [settings_has_withSwitch, beq_false_of_ne h3]
        · split
          · simp [settings_has_withSwitch, beq_false_of_ne h4]
          · rfl
  have hcq_fields : (collectQuote set m'.args).customTime = set.customTime ∧
      (collectQuote set m'.args).booleanOp = set.booleanOp ∧
      (collectQuote set m'.args).compareOp = set.compareOp ∧
      (collectQuote set m'.args).expression = set.expression ∧
      (collectQuote set m'.args).substitutions = set.substitutions ∧
      (collectQuote set m'.args).limit = set.limit ∧
      (collectQuote set m'.args).marker = set.marker ∧
      (collectQuote set m'.args).padding = set.padding := by
    generalize m'.args = qargs
    cases qargs with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons f _ =>
      unfold collectQuote; dsimp only
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcq_pres_qs : set.has .quoteStyle = true → (collectQuote set m'.args).has .quoteStyle = true := by
    intro h
    generalize m'.args = qargs
    cases qargs with
    | nil => unfold collectQuote; simp [settings_has_withSwitch, h]
    | cons f _ =>
      unfold collectQuote; dsimp only
      split
      · simp [settings_has_withSwitch, h]
      · split
        · simp [settings_has_withSwitch, h]
        · split
          · simp [settings_has_withSwitch, h]
          · exact h
  have hcq_other : ∀ (sh' : ModShape),
      sh'.hasTime = sh.hasTime → sh'.timeSafeWithoutZone = sh.timeSafeWithoutZone →
      sh'.customTimeNoHash = sh.customTimeNoHash → sh'.hasI = sh.hasI → sh'.maybeI = sh.maybeI →
      sh'.hasAnimate = sh.hasAnimate → sh'.hasLiteral = sh.hasLiteral → sh'.hasCharacter = sh.hasCharacter →
      sh'.hasColour = sh.hasColour → sh'.hasSessions = sh.hasSessions → sh'.hasWindows = sh.hasWindows →
      sh'.hasPanes = sh.hasPanes → sh'.hasClients = sh.hasClients → sh'.hasOptions = sh.hasOptions →
      sh'.hasEnvironment = sh.hasEnvironment → sh'.hasN = sh.hasN → sh'.maybeN = sh.maybeN →
      sh'.hasPaneSearch = sh.hasPaneSearch → sh'.hasRepeat = sh.hasRepeat → sh'.hasNegate = sh.hasNegate →
      sh'.hasDoubleNegate = sh.hasDoubleNegate → sh'.booleanOp = sh.booleanOp →
      sh'.compareOp = sh.compareOp → sh'.expression = sh.expression →
      sh'.substitutions = sh.substitutions → sh'.hasLimit = sh.hasLimit →
      sh'.limitMarkers = sh.limitMarkers → sh'.hasPad = sh.hasPad →
      sh'.hasExpand = sh.hasExpand → sh'.hasExpandTime = sh.hasExpandTime →
      sh'.hasByteLength = sh.hasByteLength → sh'.hasDisplayWidth = sh.hasDisplayWidth →
      sh'.hasBasename = sh.hasBasename → sh'.hasDirname = sh.hasDirname →
      (sh'.maybeQuote = false →
        (collectQuote set m'.args).has .quoteShell = sh'.hasQuoteShell ∧
        (collectQuote set m'.args).has .quoteSingle = sh'.hasQuoteSingle ∧
        (collectQuote set m'.args).has .quoteStyle = sh'.hasQuoteStyle ∧
        (collectQuote set m'.args).has .quoteArgument = sh'.hasQuoteArg) →
      (sh'.hasQuoteStyleStatic = true → (collectQuote set m'.args).has .quoteStyle = true) →
      ((collectQuote set m'.args).has .quoteArgument = true → sh'.maybeQuoteArg = true) →
      ShapeSound eval sh' (collectQuote set m'.args) := by
    intro sh' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 hq1 hq2 hq3
    refine ⟨by rw [e1, hcq_has] <;> first | exact hTime | decide,
      fun h => by
        rw [e2] at h
        rcases hTimeSafe h with h1 | h1
        · exact Or.inl (by rw [hcq_has] <;> first | exact h1 | decide)
        · exact Or.inr (by rw [hcq_has] <;> first | exact h1 | decide),
      by rw [e3, hcq_fields.1]; exact hTimeFmt,
      fun h => by rw [e4] at h; rw [hcq_has, hcq_has, hcq_has] <;> first | exact hDefI h | decide,
      fun h => by rw [e5]; rw [hcq_has, hcq_has, hcq_has] at h <;> first | exact hMayI h | decide,
      by rw [e6, hcq_has] <;> first | exact hAnim | decide, by rw [e7, hcq_has] <;> first | exact hLit | decide,
      by rw [e8, hcq_has] <;> first | exact hChar | decide, by rw [e9, hcq_has] <;> first | exact hCol | decide,
      by rw [e10, hcq_has] <;> first | exact hSess | decide, by rw [e11, hcq_has] <;> first | exact hWin | decide,
      by rw [e12, hcq_has] <;> first | exact hPan | decide, by rw [e13, hcq_has] <;> first | exact hCli | decide,
      by rw [e14, hcq_has] <;> first | exact hOpt | decide, by rw [e15, hcq_has] <;> first | exact hEnv | decide,
      fun h => by rw [e16] at h; rw [hcq_has, hcq_has] <;> first | exact hDefN h | decide,
      fun h => by rw [e17]; rw [hcq_has, hcq_has] at h <;> first | exact hMayN h | decide,
      by rw [e18, hcq_has] <;> first | exact hPS | decide, by rw [e19, hcq_has] <;> first | exact hRep | decide,
      by rw [e20, hcq_has] <;> first | exact hNeg | decide, by rw [e21, hcq_has] <;> first | exact hDNeg | decide,
      by rw [e22, hcq_fields.2.1]; exact hBool, by rw [e23, hcq_fields.2.2.1]; exact hCmp,
      by rw [e24, hcq_fields.2.2.2.1]; exact hExpr, by rw [e25, hcq_fields.2.2.2.2.1]; exact hSub,
      by rw [e26, hcq_fields.2.2.2.2.2.1]; exact hLim, by rw [e27, hcq_fields.2.2.2.2.2.2.1]; exact hMark,
      by rw [e28, hcq_fields.2.2.2.2.2.2.2]; exact hPad,
      by rw [e29, hcq_has] <;> first | exact hExp | decide, by rw [e30, hcq_has] <;> first | exact hExpT | decide,
      by rw [e31, hcq_has] <;> first | exact hBL | decide, by rw [e32, hcq_has] <;> first | exact hDW | decide,
      by rw [e33, hcq_has] <;> first | exact hBas | decide, by rw [e34, hcq_has] <;> first | exact hDir | decide,
      hq1, hq2, hq3⟩
  cases hargs : m.args with
  | nil =>
    dsimp only
    have hargs' : m'.args = [] := List.eq_nil_of_length_eq_zero (by rw [hm.2.1, hargs]; rfl)
    apply hcq_other; all_goals first | rfl | skip
    · intro hmq; obtain ⟨a, b, c, d⟩ := hQ hmq; rw [hargs']; simp [collectQuote, settings_has_withSwitch, b, c, d]
    · intro h; exact hcq_pres_qs (hQst h)
    · intro h; rw [hargs'] at h; simp [collectQuote, settings_has_withSwitch] at h; exact hQa h
  | cons a0 rest =>
    dsimp only
    cases hst : staticUnescape depth flags a0 with
    | none =>
      dsimp only
      apply hcq_other; all_goals first | rfl | skip
      · intro h; exact Bool.noConfusion h
      · intro h; exact hcq_pres_qs (hQst h)
      · intro _; rfl
    | some f =>
      dsimp only
      have hget0 := staticUnescape_eval hstat hm (j := 0) (by rw [hargs]; rfl) hst
      have hex : ∃ rest', m'.args = f :: rest' := by
        cases hma : m'.args with
        | nil => rw [hma] at hget0; cases hget0
        | cons f' rest' =>
          rw [hma] at hget0; simp only [List.getElem?_cons_zero, Option.some.injEq] at hget0
          exact ⟨rest', by rw [hget0]⟩
      obtain ⟨rest', hargs'⟩ := hex
      by_cases h115 : f.contains 115 = true
      · simp only [h115, ↓reduceIte]
        apply hcq_other; all_goals first | rfl | skip
        · intro hmq; obtain ⟨a, b, c, d⟩ := hQ hmq
          rw [hargs']
          simp only [collectQuote, h115, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or,
            show (Switch.quoteShell == .quoteSingle) = false from rfl,
            show (Switch.quoteStyle == .quoteSingle) = false from rfl,
            show (Switch.quoteArgument == .quoteSingle) = false from rfl, Bool.false_or, a, c, d, and_self]
        · intro h; exact hcq_pres_qs (hQst h)
        · intro h; rw [hargs'] at h
          simp only [collectQuote, h115, ↓reduceIte, settings_has_withSwitch,
            show (Switch.quoteArgument == .quoteSingle) = false from rfl, Bool.false_or] at h
          exact hQa h
      · have h115f := bool_eq_false_of_ne_true h115
        simp only [h115f, Bool.false_eq_true, ↓reduceIte]
        by_cases h101 : (f.contains 101 || f.contains 104) = true
        · simp only [h101, ↓reduceIte]
          apply hcq_other; all_goals first | rfl | skip
          · intro hmq; obtain ⟨a, b, c, d⟩ := hQ hmq
            rw [hargs']
            simp only [collectQuote, h115f, h101, Bool.false_eq_true, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or,
              show (Switch.quoteShell == .quoteStyle) = false from rfl,
              show (Switch.quoteSingle == .quoteStyle) = false from rfl,
              show (Switch.quoteArgument == .quoteStyle) = false from rfl, Bool.false_or, a, b, d, and_self]
          · intro _; rw [hargs']
            simp only [collectQuote, h115f, h101, Bool.false_eq_true, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or]
          · intro h; rw [hargs'] at h
            simp only [collectQuote, h115f, h101, Bool.false_eq_true, ↓reduceIte, settings_has_withSwitch,
              show (Switch.quoteArgument == .quoteStyle) = false from rfl, Bool.false_or] at h
            exact hQa h
        · have h101f := bool_eq_false_of_ne_true h101
          simp only [h101f, Bool.false_eq_true, ↓reduceIte]
          by_cases h97 : f.contains 97 = true
          · simp only [h97, ↓reduceIte]
            apply hcq_other; all_goals first | rfl | skip
            · intro hmq; obtain ⟨a, b, c, d⟩ := hQ hmq
              rw [hargs']
              simp only [collectQuote, h115f, h101f, h97, Bool.false_eq_true, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or,
                show (Switch.quoteShell == .quoteArgument) = false from rfl,
                show (Switch.quoteSingle == .quoteArgument) = false from rfl,
                show (Switch.quoteStyle == .quoteArgument) = false from rfl, Bool.false_or, a, b, c, and_self]
            · intro h; exact hcq_pres_qs (hQst h)
            · intro _; rfl
          · have h97f := bool_eq_false_of_ne_true h97
            simp only [h97f, Bool.false_eq_true, ↓reduceIte]
            apply hcq_other; all_goals first | rfl | skip
            · intro hmq; obtain ⟨a, b, c, d⟩ := hQ hmq
              rw [hargs']
              simp only [collectQuote, h115f, h101f, h97f, Bool.false_eq_true, ↓reduceIte, a, b, c, d, and_self]
            · intro h; exact hcq_pres_qs (hQst h)
            · intro h; rw [hargs'] at h
              simp only [collectQuote, h115f, h101f, h97f, Bool.false_eq_true, ↓reduceIte] at h
              exact hQa h

theorem collectShape_N_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {sh : ModShape} {set : Settings} (hs : ShapeSound eval sh set)
    {m m' : Modifier} (hm : EvalModMatch eval m m') :
    ShapeSound eval
      { sh with
        hasN := sh.hasN || (m.args.isEmpty || match staticUnescape depth flags (m.args.headD []) with
          | some f => f.contains 119 || f.contains 115
          | none => false)
        maybeN := true }
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set) := by
  obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
    hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
    hBas, hDir, hQ, hQst, hQa⟩ := hs
  have hns_has : ∀ b : Switch, b ≠ .windowName → b ≠ .sessionName →
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).has b = set.has b := by
    intro b hw hse
    split
    · simp [settings_has_withSwitch, beq_false_of_ne hw]
    · split
      · simp [settings_has_withSwitch, beq_false_of_ne hse]
      · rfl
  have hns_fields : (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).customTime = set.customTime ∧
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).booleanOp = set.booleanOp ∧
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).compareOp = set.compareOp ∧
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).expression = set.expression ∧
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).substitutions = set.substitutions ∧
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).limit = set.limit ∧
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).marker = set.marker ∧
      (if m'.args.isEmpty || (m'.args.headD []).contains 119 then set.withSwitch .windowName
       else if (m'.args.headD []).contains 115 then set.withSwitch .sessionName else set).padding = set.padding := by
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨by rw [hns_has] <;> first | exact hTime | decide,
    fun h => by
      rcases hTimeSafe h with h1 | h1
      · exact Or.inl (by rw [hns_has] <;> first | exact h1 | decide)
      · exact Or.inr (by rw [hns_has] <;> first | exact h1 | decide),
    by rw [hns_fields.1]; exact hTimeFmt,
    fun h => by rw [hns_has, hns_has, hns_has] <;> first | exact hDefI h | decide,
    fun h => by rw [hns_has, hns_has, hns_has] at h <;> first | exact hMayI h | decide,
    by rw [hns_has] <;> first | exact hAnim | decide, by rw [hns_has] <;> first | exact hLit | decide,
    by rw [hns_has] <;> first | exact hChar | decide, by rw [hns_has] <;> first | exact hCol | decide,
    by rw [hns_has] <;> first | exact hSess | decide, by rw [hns_has] <;> first | exact hWin | decide,
    by rw [hns_has] <;> first | exact hPan | decide, by rw [hns_has] <;> first | exact hCli | decide,
    by rw [hns_has] <;> first | exact hOpt | decide, by rw [hns_has] <;> first | exact hEnv | decide,
    ?_, fun _ => rfl,
    by rw [hns_has] <;> first | exact hPS | decide, by rw [hns_has] <;> first | exact hRep | decide,
    by rw [hns_has] <;> first | exact hNeg | decide, by rw [hns_has] <;> first | exact hDNeg | decide,
    by rw [hns_fields.2.1]; exact hBool, by rw [hns_fields.2.2.1]; exact hCmp,
    by rw [hns_fields.2.2.2.1]; exact hExpr, by rw [hns_fields.2.2.2.2.1]; exact hSub,
    by rw [hns_fields.2.2.2.2.2.1]; exact hLim, by rw [hns_fields.2.2.2.2.2.2.1]; exact hMark,
    by rw [hns_fields.2.2.2.2.2.2.2]; exact hPad,
    by rw [hns_has] <;> first | exact hExp | decide, by rw [hns_has] <;> first | exact hExpT | decide,
    by rw [hns_has] <;> first | exact hBL | decide, by rw [hns_has] <;> first | exact hDW | decide,
    by rw [hns_has] <;> first | exact hBas | decide, by rw [hns_has] <;> first | exact hDir | decide,
    fun hmq => by
      obtain ⟨a, b, c, d⟩ := hQ hmq
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hns_has] <;> first | exact a | exact b | exact c | exact d | decide,
    fun h => by rw [hns_has] <;> first | exact hQst h | decide,
    fun h => by rw [hns_has] at h <;> first | exact hQa h | decide⟩
  intro hor
  rcases Bool.or_eq_true _ _ |>.mp hor with hold | hnew
  · have h1 := hDefN hold
    split
    · simp [settings_has_withSwitch]
    · split
      · simp [settings_has_withSwitch]
      · exact h1
  · rcases Bool.or_eq_true _ _ |>.mp hnew with hemp | hst_b
    · have hemp' : m'.args.isEmpty = true := by
        rw [List.isEmpty_iff_length_eq_zero, hm.2.1]
        exact List.isEmpty_iff_length_eq_zero.mp hemp
      simp only [hemp', Bool.true_or, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true]
    · cases hst : staticUnescape depth flags (m.args.headD []) with
      | none => rw [hst] at hst_b; cases hst_b
      | some f =>
        rw [hst] at hst_b
        have heq := staticUnescape_headD hstat hm hst
        rw [heq]
        rcases Bool.or_eq_true _ _ |>.mp hst_b with h119 | h115
        · simp only [h119, Bool.or_true, ↓reduceIte, settings_has_withSwitch, beq_self_eq_true, Bool.true_or]
        · split
          · simp only [settings_has_withSwitch, beq_self_eq_true, Bool.true_or]
          · simp only [settings_has_withSwitch, beq_self_eq_true, Bool.true_or, Bool.or_true]

def switchModNames : List Bytes :=
  [[33, 33], [65], [83], [87], [80], [76], [79], [86],
   [33], [67], [69], [82], [84], [97], [98], [100], [108], [110], [119]]

def opsModNames : List Bytes :=
  [[109], [60], [62], [61, 61], [33, 61], [60, 61], [62, 61],
   [124, 124], [38, 38], [101], [115], [61], [112], [99]]

def knownModNames : List Bytes :=
  opsModNames ++ [[73], [116], [113], [78]] ++ switchModNames

theorem collectShape_unknown (depth : Nat) (flags : Flags) (sh : ModShape) (m : Modifier)
    (hnot : knownModNames.contains m.name = false) :
    collectShape depth flags sh m = sh := by
  generalize hnm : m.name = nm at hnot
  unfold collectShape; rw [hnm]; dsimp only
  split
  all_goals first | rfl | exact Bool.noConfusion hnot

theorem collect_unknown (set : Settings) (m : Modifier)
    (hnot : knownModNames.contains m.name = false) :
    collect set m = set := by
  generalize hnm : m.name = nm at hnot
  unfold collect; rw [hnm]; dsimp only
  split
  all_goals first | rfl | exact Bool.noConfusion hnot

theorem collectShape_switch_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    {sh : ModShape} {set : Settings} (hs : ShapeSound eval sh set)
    {m m' : Modifier} (hm_name : m'.name = m.name)
    (hsw : switchModNames.contains m.name = true) :
    ShapeSound eval (collectShape depth flags sh m) (collect set m') := by
  simp only [switchModNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hsw
  rcases hsw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (unfold collect collectShape; rw [hm_name, h]; dsimp only)
  all_goals first
    | exact shapeSound_addSwitch hs _
    | (by_cases hemp : m'.args.isEmpty = true <;> (simp only [hemp, ↓reduceIte]; exact shapeSound_addSwitch hs .animate))
    | (by_cases hlen : (m'.args.length == 1) = true <;> (simp only [hlen, ↓reduceIte]; exact shapeSound_addSwitch hs _))

theorem collectShape_ops_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    {sh : ModShape} {set : Settings} (hs : ShapeSound eval sh set)
    {m m' : Modifier} (hm_map : m.args.mapM (fun a => eval (unescape 0 a)) = .ok m'.args)
    (hm_name : m'.name = m.name)
    (hops : opsModNames.contains m.name = true) :
    ShapeSound eval (collectShape depth flags sh m) (collect set m') := by
  have hm : EvalModMatch eval m m' :=
    ⟨hm_name, mapM_except_length _ hm_map, fun j a ha => mapM_except_getElem? _ j hm_map a ha⟩
  have hs0 := hs
  obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
    hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
    hBas, hDir, hQ, hQst, hQa⟩ := hs
  simp only [opsModNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hops
  rcases hops with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (unfold collect collectShape; rw [hm_name, h]; dsimp only)
  all_goals first
    | exact ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
        hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hm, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
        hBas, hDir, hQ, hQst, hQa⟩
    | exact ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
        hDefN, hMayN, hPS, hRep, hNeg, hDNeg, rfl, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
        hBas, hDir, hQ, hQst, hQa⟩
    | skip
  · have hemp : m'.args.isEmpty = m.args.isEmpty := by
      have hl := hm.2.1
      cases h1 : m.args <;> cases h2 : m'.args <;> simp_all
    have hlen : (m'.args.isEmpty || m'.args.length > 3) = (m.args.isEmpty || m.args.length > 3) := by
      rw [hemp, hm.2.1]
    rw [hlen]
    by_cases hc : (m.args.isEmpty || m.args.length > 3) = true
    · simp only [hc, ↓reduceIte]; exact hs0
    · simp only [hc]
      exact ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
        hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, rfl, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
        hBas, hDir, hQ, hQst, hQa⟩
  · rw [hm.2.1]
    by_cases hc : m.args.length ≥ 2
    · simp only [hc, ↓reduceIte]
      refine ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
        hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, ?_, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
        hBas, hDir, hQ, hQst, hQa⟩
      cases m with
      | mk mn ma =>
        cases m' with
        | mk mn' ma' =>
          dsimp only at hm_name hm_map
          subst hm_name
          exact .cons hm_map hSub
    · simp only [hc, ↓reduceIte]; exact hs0
  · have hemp : m'.args.isEmpty = m.args.isEmpty := by
      have hl := hm.2.1
      cases h1 : m.args <;> cases h2 : m'.args <;> simp_all
    rw [hemp]
    by_cases hc : m.args.isEmpty = true
    · simp only [hc, ↓reduceIte]; exact hs0
    · simp only [hc]
      refine ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
        hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, fun h => (by cases h), ?_, hPad,
        hExp, hExpT, hBL, hDW, hBas, hDir, hQ, hQst, hQa⟩
      cases h1 : m.args[1]? with
      | none =>
        have h1' : m'.args[1]? = none := by
          rw [List.getElem?_eq_none_iff] at h1 ⊢
          have := hm.2.1; omega
        simp only [h1', Option.getD_none]
        exact hMark
      | some mk =>
        obtain ⟨v, hv, hev⟩ := hm.2.2 1 mk h1
        simp only [hv, Option.getD_some]
        exact Or.inr ⟨unescape 0 mk, by simp, hev⟩
  · have hemp : m'.args.isEmpty = m.args.isEmpty := by
      have hl := hm.2.1
      cases h1 : m.args <;> cases h2 : m'.args <;> simp_all
    rw [hemp]
    by_cases hc : m.args.isEmpty = true
    · simp only [hc, ↓reduceIte]; exact hs0
    · simp only [hc]
      exact ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
        hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, fun h => (by cases h),
        hExp, hExpT, hBL, hDW, hBas, hDir, hQ, hQst, hQa⟩
  · change ShapeSound eval { sh with hasColour := true }
      (set.withFlags (.colour :: ((if (m'.args.headD []).contains 102 then [Switch.foreground] else []) ++
        (if (m'.args.headD []).contains 98 then [Switch.background] else []))))
    have hnot : ∀ b : Switch, b ≠ .colour → b ≠ .foreground → b ≠ .background →
        ((if (m'.args.headD []).contains 102 then [Switch.foreground] else []) ++
         (if (m'.args.headD []).contains 98 then [Switch.background] else [])).contains b = false := by
      intro b _ hfg hbg
      cases (m'.args.headD []).contains 102 <;> cases (m'.args.headD []).contains 98 <;>
        simp [hfg, hbg]
    have hf : ∀ b : Switch, b ≠ .colour → b ≠ .foreground → b ≠ .background →
        (set.withFlags (.colour :: ((if (m'.args.headD []).contains 102 then [Switch.foreground] else []) ++
          (if (m'.args.headD []).contains 98 then [Switch.background] else [])))).has b = set.has b := by
      intro b hc hfg hbg
      rw [settings_has_withFlags, List.contains_cons, hnot b hc hfg hbg]
      simp [hc]
    refine ⟨by rw [hf] <;> first | exact hTime | decide,
      fun h => by
        rcases hTimeSafe h with h1 | h1
        · exact Or.inl (by rw [hf] <;> first | exact h1 | decide)
        · exact Or.inr (by rw [hf] <;> first | exact h1 | decide),
      hTimeFmt,
      fun h => by rw [hf, hf, hf] <;> first | exact hDefI h | decide,
      fun h => by rw [hf, hf, hf] at h <;> first | exact hMayI h | decide,
      by rw [hf] <;> first | exact hAnim | decide, by rw [hf] <;> first | exact hLit | decide,
      by rw [hf] <;> first | exact hChar | decide,
      by rw [settings_has_withFlags, List.contains_cons]; simp,
      by rw [hf] <;> first | exact hSess | decide, by rw [hf] <;> first | exact hWin | decide,
      by rw [hf] <;> first | exact hPan | decide, by rw [hf] <;> first | exact hCli | decide,
      by rw [hf] <;> first | exact hOpt | decide, by rw [hf] <;> first | exact hEnv | decide,
      fun h => by rw [hf, hf] <;> first | exact hDefN h | decide,
      fun h => by rw [hf, hf] at h <;> first | exact hMayN h | decide,
      by rw [hf] <;> first | exact hPS | decide, by rw [hf] <;> first | exact hRep | decide,
      by rw [hf] <;> first | exact hNeg | decide, by rw [hf] <;> first | exact hDNeg | decide,
      hBool, hCmp, hExpr, hSub, hLim, hMark, hPad,
      by rw [hf] <;> first | exact hExp | decide, by rw [hf] <;> first | exact hExpT | decide,
      by rw [hf] <;> first | exact hBL | decide, by rw [hf] <;> first | exact hDW | decide,
      by rw [hf] <;> first | exact hBas | decide, by rw [hf] <;> first | exact hDir | decide,
      fun hmq => by
        obtain ⟨a, b, c, d⟩ := hQ hmq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hf] <;> first | exact a | exact b | exact c | exact d | decide,
      fun h => by rw [hf] <;> first | exact hQst h | decide,
      fun h => by rw [hf] at h <;> first | exact hQa h | decide⟩

theorem collectShape_step_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {sh : ModShape} {set : Settings} (hs : ShapeSound eval sh set)
    {m m' : Modifier} (hm_map : m.args.mapM (fun a => eval (unescape 0 a)) = .ok m'.args)
    (hm_name : m'.name = m.name) :
    ShapeSound eval (collectShape depth flags sh m) (collect set m') := by
  have hm : EvalModMatch eval m m' :=
    ⟨hm_name, mapM_except_length _ hm_map, fun j a ha => mapM_except_getElem? _ j hm_map a ha⟩
  by_cases hops : opsModNames.contains m.name = true
  · exact collectShape_ops_sound hs hm_map hm_name hops
  · by_cases hsw : switchModNames.contains m.name = true
    · exact collectShape_switch_sound hs hm_name hsw
    · by_cases h73 : m.name = [73]
      · unfold collect collectShape; rw [hm_name, h73]; dsimp only
        exact collectShape_I_sound hstat hs hm
      · by_cases h116 : m.name = [116]
        · unfold collect collectShape; rw [hm_name, h116]; dsimp only
          exact collectShape_t_sound hstat hs hm
        · by_cases h113 : m.name = [113]
          · unfold collect collectShape; rw [hm_name, h113]; dsimp only
            exact collectShape_q_sound hstat hs hm
          · by_cases h78 : m.name = [78]
            · unfold collect collectShape; rw [hm_name, h78]; dsimp only
              exact collectShape_N_sound hstat hs hm
            · have hnot : knownModNames.contains m.name = false := by
                unfold knownModNames
                simp only [List.contains_append, bool_eq_false_of_ne_true hops, bool_eq_false_of_ne_true hsw,
                  Bool.or_false, List.contains_cons, List.contains_nil,
                  beq_false_of_ne h73, beq_false_of_ne h116, beq_false_of_ne h113, beq_false_of_ne h78]
              rw [collectShape_unknown depth flags sh m hnot,
                collect_unknown set m' (by rw [hm_name]; exact hnot)]
              exact hs

theorem collectShape_fold_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {ms ms' : List Modifier} (h : EvalModList eval ms ms') :
    ∀ sh set, ShapeSound eval sh set →
      ShapeSound eval (ms.foldl (collectShape depth flags) sh) (ms'.foldl collect set) := by
  induction h with
  | nil => intro sh set hs; exact hs
  | cons hmap _ ih =>
    intro sh set hs
    exact ih _ _ (collectShape_step_sound hstat hs hmap rfl)

theorem collectShape_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {ms ms' : List Modifier} (h : EvalModList eval ms ms') :
    ShapeSound eval (ms.foldl (collectShape depth flags) {}) (ms'.foldl collect {}) :=
  collectShape_fold_sound hstat h {} {} (shapeSound_init eval)

def TimeModifierShape.Sound (shape : TimeModifierShape) (set : Settings) : Prop :=
  (shape.mayPretty = false → set.has .prettyTime = false) ∧
    ∀ custom, shape.custom = some custom → set.customTime = custom

private theorem collectShape_time_sound {eval : Bytes → Result} {depth : Nat} {flags : Flags}
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval (unescape 0 raw) = .ok u)
    {ms ms' : List Modifier} (h : EvalModList eval ms ms') :
    ∀ sh set, sh.timeModifiers.Sound set →
      ((ms.foldl (collectShape depth flags) sh).timeModifiers).Sound (ms'.foldl collect set) := by
  induction h with
  | nil => intro sh set hs; exact hs
  | @cons name rawArgs evalArgs _ _ hmap _ ih =>
    intro sh set hs
    apply ih
    by_cases timed : name = [116]
    · subst name
      change (collectTimeModifierShape depth flags sh.timeModifiers rawArgs).Sound (collectTime set evalArgs)
      let raw : Modifier := ⟨[116], rawArgs⟩
      let evaluated : Modifier := ⟨[116], evalArgs⟩
      have hm : EvalModMatch eval raw evaluated :=
        ⟨rfl, mapM_except_length _ hmap, fun j a ha => mapM_except_getElem? _ j hmap a ha⟩
      have hlen : evalArgs.length = rawArgs.length := hm.2.1
      unfold TimeModifierShape.Sound collectTimeModifierShape
      dsimp only
      constructor
      · intro noPretty
        obtain ⟨previous, current⟩ := Bool.or_eq_false_iff.mp noPretty
        cases hf : staticUnescape depth flags (rawArgs.headD []) with
        | none => simp only [hf, Option.all, Bool.true_eq_false] at current
        | some f =>
          have he : evalArgs.headD [] = f := staticUnescape_headD hstat hm hf
          simp only [hf, Option.all] at current
          simp only [collectTime, he, current, Bool.false_eq_true, ↓reduceIte]
          cases hr : f.contains 114 <;> cases hd : f.contains 100 <;>
            cases custom : (f.contains 102 && decide (2 ≤ evalArgs.length)) <;>
            simp only [hr, hd, custom, Bool.false_eq_true, ↓reduceIte] <;>
            first | exact hs.1 previous | simp [Settings.has, Settings.withSwitch, hs.1 previous]
      · intro custom known
        by_cases length : rawArgs.length < 2
        · simp only [length, ↓reduceIte] at known
          have short : decide (2 ≤ evalArgs.length) = false := by
            apply decide_eq_false
            omega
          simp only [collectTime, short, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          cases hp : (evalArgs.headD []).contains 112 <;> cases hr : (evalArgs.headD []).contains 114 <;>
            cases hd : (evalArgs.headD []).contains 100 <;>
            simp only [hp, hr, hd, Bool.false_eq_true, ↓reduceIte] <;> exact hs.2 _ known
        · simp only [length, ↓reduceIte] at known
          cases hf : staticUnescape depth flags (rawArgs.headD []) with
          | none => rw [hf] at known; cases known
          | some f =>
            have he : evalArgs.headD [] = f := staticUnescape_headD hstat hm hf
            have enough : decide (2 ≤ evalArgs.length) = true := by
              apply decide_eq_true
              omega
            simp only [hf] at known
            simp only [collectTime, he, enough, Bool.and_true]
            cases hp : f.contains 112 <;> cases hr : f.contains 114 <;>
              cases hd : f.contains 100 <;> cases hc : f.contains 102 <;>
              simp only [hp, hr, hd, hc, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
                Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at known ⊢ <;>
              try exact hs.2 _ known
            cases a1 : rawArgs[1]? with
            | none => have := List.getElem?_eq_none_iff.mp a1; omega
            | some arg =>
              cases harg : staticUnescape depth flags arg with
              | none => simp only [a1, Option.getD_some, harg, Option.map_none] at known; cases known
              | some actual =>
                have evaluatedArg : evalArgs[1]? = some actual := staticUnescape_eval hstat hm a1 harg
                simpa only [a1, Option.getD_some, harg, Option.map_some, Option.some.injEq,
                  Function.comp_apply, evaluatedArg] using known
    · have shape : (collectShape depth flags sh ⟨name, rawArgs⟩).timeModifiers = sh.timeModifiers := by
        unfold collectShape
        dsimp only
        split
        all_goals try contradiction
        all_goals try rfl
        all_goals repeat' (first | rfl | split)
        all_goals
          cases rawArgs with
          | nil => rfl
          | cons head tail =>
            cases staticUnescape depth flags head <;> (repeat' (first | rfl | split))
      have settings : (collect set ⟨name, evalArgs⟩).has .prettyTime = set.has .prettyTime ∧
          (collect set ⟨name, evalArgs⟩).customTime = set.customTime := by
        unfold collect
        dsimp only
        split
        all_goals try contradiction
        all_goals try exact ⟨rfl, rfl⟩
        all_goals
          try simp only [collectQuote]
          repeat' (first | exact ⟨rfl, rfl⟩ | split)
          all_goals first | rfl | simp [Settings.has, Settings.withSwitch, Settings.withFlags, List.contains_append]
      rw [shape]
      exact ⟨fun h => settings.1.trans (hs.1 h), fun custom h => settings.2.trans (hs.2 custom h)⟩

example :
    let modifier : Modifier := ⟨[116], [bytes "f", bytes "%Y"]⟩
    (collectShape 1 {} {} modifier).timeModifiers.Sound (collect {} modifier) := by
  let sources : Given Unit := { lookup := fun _ _ _ _ => .missing }
  let modifier : Modifier := ⟨[116], [bytes "f", bytes "%Y"]⟩
  have evaluated : EvalModList (expandAt sources 1 () [] {} []) [modifier] [modifier] :=
    .cons (by decide +kernel) .nil
  exact collectShape_time_sound (staticUnescape_expandAt sources 1 () [] {} []) evaluated {} {}
    ⟨fun _ => rfl, fun _ equal => Option.some.inj equal⟩

def richLengthBound (maxObs maxLoop : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | depth + 1, n =>
    let inner := richLengthBound maxObs maxLoop depth
    let m := max 12 n
    let baseB := max (max (max (max m 65536) (64 * maxObs + 147)) (maxLoop * inner m)) (22 * inner m)
    let rescanB := max (max (2 * baseB) 8191) (inner maxObs)
    let substB := max rescanB (Regex.substituteBound 4096 m true)
    let keyB := 2 * substB + inner m + 10001
    8191 + n + n * keyB

theorem substituteBound_mono_rep (a : Nat) {r1 r2 : Nat} (hr : r1 ≤ r2) (hb : Bool) :
    Regex.substituteBound a r1 hb ≤ Regex.substituteBound a r2 hb := by
  unfold Regex.substituteBound Regex.replacementBound
  cases hb <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have h2 := Nat.mul_le_mul_left (2 * a + 2) hr
    omega
  · have h1 : r1 * max 1 a ≤ r2 * max 1 a := Nat.mul_le_mul_right _ hr
    have h2 := Nat.mul_le_mul_left (2 * a + 2) h1
    omega

theorem substituteBound_mono_bool (a r : Nat) (hb : Bool) :
    Regex.substituteBound a r hb ≤ Regex.substituteBound a r true := by
  unfold Regex.substituteBound Regex.replacementBound
  cases hb <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have h1 : r ≤ r * max 1 a := Nat.le_mul_of_pos_right r (by omega)
    have h2 := Nat.mul_le_mul_left (2 * a + 2) h1
    omega
  · exact Nat.le_refl _

theorem richLengthBound_mono (maxObs maxLoop : Nat) :
    ∀ (depth : Nat) {a b : Nat}, a ≤ b →
      richLengthBound maxObs maxLoop depth a ≤ richLengthBound maxObs maxLoop depth b
  | 0, _, _, _ => Nat.le_refl 0
  | depth + 1, a, b, hab => by
    unfold richLengthBound
    dsimp only
    have hm : max 12 a ≤ max 12 b := by omega
    have hi : richLengthBound maxObs maxLoop depth (max 12 a) ≤
        richLengthBound maxObs maxLoop depth (max 12 b) :=
      richLengthBound_mono maxObs maxLoop depth hm
    have hml : maxLoop * richLengthBound maxObs maxLoop depth (max 12 a) ≤
        maxLoop * richLengthBound maxObs maxLoop depth (max 12 b) :=
      Nat.mul_le_mul_left maxLoop hi
    have hbase : max (max (max (max (max 12 a) 65536) (64 * maxObs + 147))
          (maxLoop * richLengthBound maxObs maxLoop depth (max 12 a)))
          (22 * richLengthBound maxObs maxLoop depth (max 12 a)) ≤
        max (max (max (max (max 12 b) 65536) (64 * maxObs + 147))
          (maxLoop * richLengthBound maxObs maxLoop depth (max 12 b)))
          (22 * richLengthBound maxObs maxLoop depth (max 12 b)) := by omega
    have hsub : Regex.substituteBound 4096 (max 12 a) true ≤
        Regex.substituteBound 4096 (max 12 b) true :=
      substituteBound_mono_rep 4096 hm true
    have hkey :
        2 * max (max (max (2 * max (max (max (max (max 12 a) 65536) (64 * maxObs + 147))
              (maxLoop * richLengthBound maxObs maxLoop depth (max 12 a)))
              (22 * richLengthBound maxObs maxLoop depth (max 12 a))) 8191)
              (richLengthBound maxObs maxLoop depth maxObs))
            (Regex.substituteBound 4096 (max 12 a) true) +
          richLengthBound maxObs maxLoop depth (max 12 a) + 10001 ≤
        2 * max (max (max (2 * max (max (max (max (max 12 b) 65536) (64 * maxObs + 147))
              (maxLoop * richLengthBound maxObs maxLoop depth (max 12 b)))
              (22 * richLengthBound maxObs maxLoop depth (max 12 b))) 8191)
              (richLengthBound maxObs maxLoop depth maxObs))
            (Regex.substituteBound 4096 (max 12 b) true) +
          richLengthBound maxObs maxLoop depth (max 12 b) + 10001 := by omega
    have hprod := Nat.mul_le_mul hab hkey
    omega

def isPureLookupBase (sh : ModShape) (body : Bytes) : Bool :=
  !sh.hasI && !sh.hasAnimate && !sh.hasLiteral && !sh.hasCharacter && !sh.hasColour &&
  !sh.hasSessions && !sh.hasWindows && !sh.hasPanes && !sh.hasClients && !sh.hasOptions &&
  !sh.hasEnvironment && !sh.hasN && !sh.maybeN && !sh.hasPaneSearch && !sh.hasRepeat &&
  !sh.hasNegate && !sh.hasDoubleNegate && sh.booleanOp.isNone && sh.compareOp.isNone &&
  body.head? != some 63 && sh.expression.isNone && !containsTemplate body

def isPlainLookupOrI (sh : ModShape) (body : Bytes) : Bool :=
  sh.hasI ||
  (isPureLookupBase sh body && !sh.hasTime && !sh.hasBasename && !sh.hasDirname &&
    !sh.hasQuoteShell && !sh.hasQuoteSingle && !sh.hasQuoteStyle && !sh.hasQuoteArg && !sh.maybeQuote)

def compareIsNonFuzzy (depth : Nat) (flags : Flags) (cm : Modifier) : Bool :=
  if cm.name != [109] then true
  else match staticUnescape depth flags (cm.args.headD []) with
    | some f => !f.contains 112 && !f.contains 122
    | none => false

def baseGuaranteedHashFree (depth : Nat) (flags : Flags) (sh : ModShape) (body : Bytes) : Bool :=
  if sh.maybeI then false
  else if sh.hasAnimate || sh.hasLiteral || sh.hasCharacter then false
  else if sh.hasColour then true
  else if sh.hasSessions || sh.hasWindows || sh.hasPanes || sh.hasClients ||
      sh.hasOptions || sh.hasEnvironment then false
  else if sh.hasN then true
  else if sh.maybeN then false
  else if sh.hasPaneSearch then true
  else if sh.hasRepeat then false
  else if sh.hasNegate || sh.hasDoubleNegate || sh.booleanOp.isSome then true
  else match sh.compareOp with
    | some cm => compareIsNonFuzzy depth flags cm
    | none =>
      if body.head? == some 63 then false
      else if sh.expression.isSome then true
      else if containsTemplate body then false
      else sh.hasTime && sh.customTimeNoHash

def substChainBound (depth : Nat) : Nat → List Modifier → Nat
  | cur, [] => cur
  | cur, m :: rest =>
    if depth == 0 then cur
    else
      let rawPat := unescape 0 (m.args.headD [])
      let rawWith := unescape 0 (m.args[1]?.getD [])
      let next := if rawPat.isEmpty then cur
        else Regex.substituteBound cur rawWith.length (rawWith.contains 92)
      substChainBound depth next rest

def keyBaseBound (maxObs maxLoop : Nat) (depth : Nat) (flags : Flags)
    (inner : Flags → Bytes → Nat) (sh : ModShape) (body : Bytes) : Nat :=
  let core :=
    if sh.hasI then maxObs
    else if sh.hasAnimate then body.length
    else if sh.hasLiteral then (unescape 0 body).length
    else if sh.hasCharacter then 1
    else if sh.hasColour then 32
    else if sh.hasSessions || sh.hasWindows || sh.hasPanes then
      let (normal, active) := (choose body).getD (body, body)
      maxLoop * max (inner flags normal) (inner flags active)
    else if sh.hasClients || sh.hasOptions || sh.hasEnvironment then
      maxLoop * inner flags body
    else if sh.hasN then 1
    else if sh.hasPaneSearch then 1
    else if sh.hasRepeat then 65536
    else if sh.hasNegate || sh.hasDoubleNegate || sh.booleanOp.isSome then 1
    else match sh.compareOp with
      | some cm =>
        if compareIsNonFuzzy depth flags cm then 1
        else match choose body with
          | some (_, r) => max 11 (22 * inner flags r)
          | none => 0
      | none =>
        if body.head? == some 63 then
          (splitVisible body.tail).foldl (fun acc p => max acc (inner flags p)) 0
        else if sh.expression.isSome then 444
        else if containsTemplate body then inner flags body
        else if sh.hasTime then 511
        else shapeLookupBound sh maxObs
  let core := if sh.maybeI && !sh.hasI then max core maxObs else core
  if sh.maybeN && !sh.hasN then max core 1 else core

def keyRescanBound (maxObs maxLoop : Nat) (flags : Flags) (depth : Nat)
    (inner : Flags → Bytes → Nat) (sh : ModShape) (body : Bytes) : Nat :=
  let baseB := keyBaseBound maxObs maxLoop depth flags inner sh body
  if !sh.hasExpand && !sh.hasExpandTime then baseB
  else if depth == 0 then 0
  else
    let nextFlags := if sh.hasExpand then flags else { flags with time := true }
    if sh.hasLiteral && !sh.maybeI && !sh.hasAnimate then
      inner nextFlags (unescape 0 body)
    else if sh.hasAnimate && !sh.maybeI then
      (body.splitOn 44).foldl (fun acc f => max acc (inner nextFlags f)) 0
    else if sh.hasCharacter && !sh.maybeI && !sh.hasAnimate && !sh.hasLiteral then
      max 1 8191
    else if baseGuaranteedHashFree depth flags sh body then
      max baseB 8191
    else if sh.hasQuoteStyleStatic && !sh.maybeQuoteArg && !sh.hasTime &&
        !nextFlags.time && isPureLookupBase sh body && !sh.maybeI then
      2 * baseB
    else
      richLengthBound maxObs maxLoop depth maxObs

def keyPostBound (maxObs maxLoop : Nat) (flags : Flags) (depth : Nat)
    (inner : Flags → Bytes → Nat) (sh : ModShape) (body : Bytes) : Nat :=
  let afterRescan := keyRescanBound maxObs maxLoop flags depth inner sh body
  let afterSubst := substChainBound depth afterRescan sh.substitutions.reverse
  let markerMax := sh.limitMarkers.foldl (fun acc a => max acc (inner flags a)) 0
  let afterTrim := if sh.hasLimit then 2 * afterSubst + markerMax else afterSubst
  let afterPad := if sh.hasPad then afterTrim + 10000 else afterTrim
  let afterLen := if sh.hasByteLength then afterPad + 1 else afterPad
  if sh.hasDisplayWidth then 10 else afterLen

def exprBound (maxObs maxLoop : Nat) : Flags → Nat → Bytes → Nat
  | _, 0, _ => 0
  | flags, depth + 1, input =>
    let cs := cString input
    match scanKeys flags cs with
    | none => 0
    | some keys =>
      let timeExtra := if flags.time && cs.contains 37 then 8191 else 0
      let keySum := (keys.map fun key =>
        let (mods, body) := (parseModifiersSyntax key).2.getD ([], key)
        let sh := mods.foldl (collectShape depth flags) {}
        keyPostBound maxObs maxLoop flags depth (fun f s => exprBound maxObs maxLoop f depth s) sh body).sum
      timeExtra + cs.length + keySum

def RichCompare (caps : Caps) (flags : Flags) (maxObs maxLoop depth : Nat)
    (cm : Modifier) (l r : Bytes) : Prop :=
  if cm.name != [109] then True
  else
    match staticUnescape depth flags (cm.args.headD []) with
    | some fs =>
      if fs.contains 112 || fs.contains 122 then caps.widths = true
      else if fs.contains 114 then
        caps.characters = true ∧ caps.regex = true ∧
          (depth = 0 ∨ (isStatic flags l = true ∧
            Regex.regexPatternSafe (exprBound maxObs maxLoop flags depth r) l = true))
      else
        (fs.contains 105 = false ∧ (depth = 0 ∨ (isStatic flags l = true ∧ hasGlobClass l = false))) ∨
          caps.characters = true
    | none =>
      caps.widths = true ∧ caps.characters = true ∧ caps.regex = true ∧
        (depth = 0 ∨ (isStatic flags l = true ∧
          Regex.regexPatternSafe (exprBound maxObs maxLoop flags depth r) l = true))

def RichSubstChain (depth : Nat) (flags : Flags) : Nat → List Modifier → Prop
  | _, [] => True
  | cur, m :: rest =>
    depth = 0 ∨
      let rawPat := unescape 0 (m.args.headD [])
      let rawWith := unescape 0 (m.args[1]?.getD [])
      isStatic flags rawPat = true ∧
      isStatic flags rawWith = true ∧
      (rawPat.isEmpty = true ∨ Regex.regexPatternSafe cur rawPat = true) ∧
      let next := if rawPat.isEmpty then cur
        else Regex.substituteBound cur rawWith.length (rawWith.contains 92)
      RichSubstChain depth flags next rest

def RichBranches (fragment : Bytes → Prop) (name : Bytes → Prop)
    (timeOk : Prop) : List Bytes → Prop
  | [] => True
  | [fallback] => fragment fallback
  | cond :: branch :: rest =>
    name cond ∧ timeOk ∧ fragment cond ∧ fragment branch ∧ RichBranches fragment name timeOk rest

def RichTimeLookup (caps : Caps) (sh : ModShape) : Prop :=
  sh.hasTime = true →
    (sh.timeSafeWithoutZone = true ∧ caps.timeDiff = true) ∨
    ((caps.time = true ∨ (caps.timestamp = true ∧ sh.timeModifiers.mayPretty = false)) ∧
      ∀ format, sh.timeModifiers.custom.all (· == some format) = true →
        caps.timeFormats.all (·.contains format) = true)

def RichKeyBody (caps : Caps) (flags : Flags) (name : Bytes → Prop)
    (maxObs maxLoop : Nat) (ancestors : List LoopKind) (depth : Nat)
    (recFmt : Flags → List LoopKind → Bytes → Prop)
    (sh : ModShape) (body : Bytes) : Prop :=
  let timeLookupOk := RichTimeLookup caps sh
  let ordBase : Prop :=
    (sh.maybeN = true → recFmt flags ancestors body) ∧
    (sh.hasN = false →
      if sh.hasPaneSearch then caps.paneSearch = true ∧ recFmt flags ancestors body
      else if sh.hasRepeat then ∀ l r, choose body = some (l, r) →
        recFmt flags ancestors l ∧ recFmt flags ancestors r
      else if sh.hasNegate || sh.hasDoubleNegate then recFmt flags ancestors body
      else if sh.booleanOp.isSome then ∀ p ∈ splitVisible body, recFmt flags ancestors p
      else match sh.compareOp with
        | some cm => ∀ l r, choose body = some (l, r) →
          recFmt flags ancestors l ∧ recFmt flags ancestors r ∧
          RichCompare caps flags maxObs maxLoop depth cm l r
        | none =>
          if body.head? == some 63 then
            RichBranches (recFmt flags ancestors) name timeLookupOk (splitVisible body.tail)
          else if sh.expression.isSome then
            ∀ l r, choose body = some (l, r) →
              recFmt flags ancestors l ∧ recFmt flags ancestors r
          else if containsTemplate body then recFmt flags ancestors body
          else name body ∧ timeLookupOk)
  let baseProp : Prop :=
    if sh.hasI then True
    else if sh.hasAnimate then True
    else if sh.hasLiteral then True
    else if sh.hasCharacter then recFmt flags ancestors body
    else if sh.hasColour then recFmt flags ancestors body
    else if sh.hasSessions then
      caps.loops = true ∧ ancestors.contains .sessions = false ∧
      let (normal, active) := (choose body).getD (body, body)
      recFmt flags (.sessions :: ancestors) normal ∧ recFmt flags (.sessions :: ancestors) active
    else if sh.hasWindows then
      caps.loops = true ∧ ancestors.contains .windows = false ∧
      let (normal, active) := (choose body).getD (body, body)
      recFmt flags (.windows :: ancestors) normal ∧ recFmt flags (.windows :: ancestors) active
    else if sh.hasPanes then
      caps.loops = true ∧ ancestors.contains .panes = false ∧
      let (normal, active) := (choose body).getD (body, body)
      recFmt flags (.panes :: ancestors) normal ∧ recFmt flags (.panes :: ancestors) active
    else if sh.hasClients then
      caps.loops = true ∧ ancestors.contains .clients = false ∧
      recFmt flags (.clients :: ancestors) body
    else if sh.hasOptions then
      caps.loops = true ∧ recFmt flags ancestors body
    else if sh.hasEnvironment then
      caps.loops = true ∧ recFmt flags ancestors body
    else ordBase
  let rescanProp : Prop :=
    (sh.hasExpand = true ∨ sh.hasExpandTime = true) →
      depth = 0 ∨
      let nextFlags := if sh.hasExpand then flags else { flags with time := true }
      (nextFlags.time = false ∨ caps.time = true) ∧
      ((sh.hasLiteral = true ∧ sh.maybeI = false ∧ sh.hasAnimate = false ∧
          recFmt nextFlags ancestors (unescape 0 body)) ∨
       (sh.hasAnimate = true ∧ sh.maybeI = false ∧
          ∀ f ∈ body.splitOn 44, recFmt nextFlags ancestors f) ∨
       (sh.hasCharacter = true ∧ sh.maybeI = false ∧ sh.hasAnimate = false ∧ sh.hasLiteral = false) ∨
       (baseGuaranteedHashFree depth flags sh body = true) ∨
       (sh.hasQuoteStyleStatic = true ∧ sh.maybeQuoteArg = false ∧ sh.hasTime = false ∧
          nextFlags.time = false ∧ isPureLookupBase sh body = true ∧ sh.maybeI = false) ∨
       (caps.rescan = true ∧ isPlainLookupOrI sh body = true))
  let substProp : Prop :=
    sh.substitutions.isEmpty = false →
      caps.characters = true ∧ caps.regex = true ∧
      RichSubstChain depth flags
        (keyRescanBound maxObs maxLoop flags depth (fun f s => exprBound maxObs maxLoop f depth s) sh body)
        sh.substitutions.reverse
  let widthProp : Prop :=
    (sh.hasLimit = true ∨ sh.hasPad = true ∨ sh.hasDisplayWidth = true) → caps.widths = true
  baseProp ∧ rescanProp ∧ substProp ∧ widthProp

def RichFormat (caps : Caps) (flags : Flags) (name : Bytes → Prop)
    (maxObs maxLoop : Nat) (ancestors : List LoopKind) : Nat → Bytes → Prop
  | 0, _ => True
  | depth + 1, input =>
    let cs := cString input
    ((flags.time && cs.contains 37) = false ∨
      (caps.time = true ∧ (cs.contains 35 = false ∨ timeSeparatedClean cs = true))) ∧
    ∃ keys, scanKeys flags cs = some keys ∧ ∀ key ∈ keys,
      let parsed := parseModifiersSyntax key
      (∀ m ∈ parsed.1, ∀ a ∈ m.args,
        RichFormat caps flags name maxObs maxLoop ancestors depth (unescape 0 a)) ∧
      let (mods, body) := parsed.2.getD ([], key)
      let sh := mods.foldl (collectShape depth flags) {}
      RichKeyBody caps flags name maxObs maxLoop ancestors depth
        (fun f anc s => RichFormat caps f name maxObs maxLoop anc depth s) sh body

def loopEnabled (sources : Given σ) (scope : σ) : LoopKind → Bool
  | .windows => sources.hasObject scope .session
  | .panes => sources.hasObject scope .window
  | .options .session | .environment .session => sources.hasObject scope .session
  | .options .window => sources.hasObject scope .window
  | .options .pane => sources.hasObject scope .pane
  | .sessions | .clients | .options .server | .options .globalSession | .options .globalWindow
  | .environment .global | .environment .client => true

inductive RichReachable (sources : Given σ) (loops : Bool)
    (startScope : σ) (startLocals : Locals) : σ → Locals → Prop where
  | refl : RichReachable sources loops startScope startLocals startScope startLocals
  | step {sc : σ} {loc : Locals} (kind : LoopKind) (sort : SortCriteria)
      (hloops : loops = true)
      (hreach : RichReachable sources loops startScope startLocals sc loc)
      (henabled : loopEnabled sources sc kind = true)
      {row : LoopItem σ} {index : Nat}
      (hmem : (row, index) ∈ (sources.loopRows sc kind sort).zipIdx) :
      RichReachable sources loops startScope startLocals row.scope
        (rowLocals kind (sources.loopRows sc kind sort).toArray index ++ row.entries)

theorem richReachable_trans {sources : Given σ} {loops : Bool}
    {s0 s1 s2 : σ} {l0 l1 l2 : Locals}
    (h1 : RichReachable sources loops s0 l0 s1 l1)
    (h2 : RichReachable sources loops s1 l1 s2 l2) :
    RichReachable sources loops s0 l0 s2 l2 := by
  induction h2 with
  | refl => exact h1
  | step kind sort hloops _ henabled hmem ih =>
    exact .step kind sort hloops ih henabled hmem

theorem richReachable_false_eq {sources : Given σ} {s0 sc : σ} {l0 loc : Locals}
    (h : RichReachable sources false s0 l0 sc loc) : sc = s0 ∧ loc = l0 := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step _ _ hloops => cases hloops

theorem loopEnabled_of_guards {sources : Given σ} {scope : σ} {kind : LoopKind}
    (h1 : ¬ (((kind == .windows && !sources.hasObject scope .session) ||
      (kind == .panes && !sources.hasObject scope .window)) = true))
    (h2 : ¬ (((kind == .options .session || kind == .environment .session) &&
      !sources.hasObject scope .session) = true))
    (h3 : ¬ ((kind == .options .window && !sources.hasObject scope .window) = true))
    (h4 : ¬ ((kind == .options .pane && !sources.hasObject scope .pane) = true)) :
    loopEnabled sources scope kind = true := by
  cases kind with
  | sessions | clients => rfl
  | windows => cases hs : sources.hasObject scope .session <;> simp_all [loopEnabled]
  | panes => cases hw : sources.hasObject scope .window <;> simp_all [loopEnabled]
  | options sel =>
    cases sel with
    | server | globalSession | globalWindow => rfl
    | session => cases hs : sources.hasObject scope .session <;> simp_all [loopEnabled]
    | window => cases hw : sources.hasObject scope .window <;> simp_all [loopEnabled]
    | pane => cases hp : sources.hasObject scope .pane <;> simp_all [loopEnabled]
  | environment sel =>
    cases sel with
    | global | client => rfl
    | session => cases hs : sources.hasObject scope .session <;> simp_all [loopEnabled]

def RichBounded (caps : Caps) (sources : Given σ) (scope : σ) (locals : Locals)
    (name : Bytes → Prop) (maxObs maxLoop : Nat) : Prop :=
  (∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
    ∀ key, name key → (valueText (sources.lookup sc .ordinary loc key)).length ≤ maxObs) ∧
  (∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
    ∀ q key, (cString (sources.clientQuery sc q key)).length ≤ maxObs) ∧
  (caps.loops = true →
    ∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
      ∀ kind sort, loopEnabled sources sc kind = true →
        (sources.loopRows sc kind sort).length ≤ maxLoop)

theorem richBounded_loop {caps : Caps} {sources : Given σ} {scope scope' : σ}
    {locals locals' : Locals} {name : Bytes → Prop} {maxObs maxLoop : Nat}
    (hstep : RichReachable sources caps.loops scope locals scope' locals')
    (hb : RichBounded caps sources scope locals name maxObs maxLoop) :
    RichBounded caps sources scope' locals' name maxObs maxLoop :=
  ⟨fun sc loc hr => hb.1 sc loc (richReachable_trans hstep hr),
   fun sc loc hr => hb.2.1 sc loc (richReachable_trans hstep hr),
   fun hl sc loc hr => hb.2.2 hl sc loc (richReachable_trans hstep hr)⟩

def RichAvailable (caps : Caps) (sources : Given σ) (scope : σ) (locals : Locals)
    (name : Bytes → Prop) (maxObs maxLoop depth : Nat) (requireWidths : Bool := true) : Prop :=
  (∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
    ∀ key, name key → ∀ r, sources.lookup sc .ordinary loc key ≠ .outside r) ∧
  (caps.time = true →
    (∃ zone, sources.zone = some zone ∧ (cString zone.abbreviation).contains 35 = false) ∧
    (∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
      ∀ key, name key → ∀ r, sources.lookup sc .withoutEnvironment loc key ≠ .outside r)) ∧
  (caps.timeDiff = true →
    ∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
      ∀ key, name key → ∀ r, sources.lookup sc .withoutEnvironment loc key ≠ .outside r) ∧
  (if requireWidths then caps.widths = true → ValidWidths sources.width else True) ∧
  (caps.characters = true → Regex.CompleteCharacters sources.characters) ∧
  (caps.paneSearch = true →
    ∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
      sources.hasObject sc .pane = false) ∧
  (caps.loops = true →
    ∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
      ∀ kind sort, loopEnabled sources sc kind = true →
        sources.loopError sc kind sort = none) ∧
  (caps.rescan = true →
    ∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
      (∀ key, name key → ∀ d < depth, ∀ f anc, (f.time = true → caps.time = true) →
        RichFormat caps f name maxObs maxLoop anc d (valueText (sources.lookup sc .ordinary loc key))) ∧
      (∀ q key, ∀ d < depth, ∀ f anc, (f.time = true → caps.time = true) →
        RichFormat caps f name maxObs maxLoop anc d (cString (sources.clientQuery sc q key)))) ∧
  (caps.regex = true → RichBounded caps sources scope locals name maxObs maxLoop) ∧
  ((caps.time = true ∨ caps.timestamp = true) →
    ∀ sc loc, RichReachable sources caps.loops scope locals sc loc →
      ∀ key, name key → ∀ set : Settings,
        (caps.time = true ∨ set.has .prettyTime = false) →
        (∀ format, set.customTime = some format → caps.timeFormats.all (·.contains format) = true) →
        let value := sources.lookup sc .withoutEnvironment loc key
        (∀ reason, value ≠ .outside reason) ∧
          ∃ zone, sources.timestampZone set value = some zone ∧
            (cString zone.abbreviation).contains 35 = false ∧ TimeRenderFits set value zone)

theorem richAvailable_with_widths {caps : Caps} {sources : Given σ} {scope : σ}
    {locals : Locals} {name : Bytes → Prop} {maxObs maxLoop depth : Nat}
    (available : RichAvailable caps sources scope locals name maxObs maxLoop depth (requireWidths := false))
    (widths : ValidWidths sources.width) :
    RichAvailable caps sources scope locals name maxObs maxLoop depth := by
  obtain ⟨lookup, time, timeDiff, _, rest⟩ := available
  exact ⟨lookup, time, timeDiff, fun _ => widths, rest⟩

theorem richAvailable_down {caps : Caps} {sources : Given σ} {scope : σ} {locals : Locals}
    {name : Bytes → Prop} {maxObs maxLoop d1 d2 : Nat} (hle : d1 ≤ d2)
    (ha : RichAvailable caps sources scope locals name maxObs maxLoop d2) :
    RichAvailable caps sources scope locals name maxObs maxLoop d1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ha
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10⟩
  intro hr sc loc hreach
  obtain ⟨hl, hq⟩ := h8 hr sc loc hreach
  exact ⟨fun k hk d hd => hl k hk d (Nat.lt_of_lt_of_le hd hle),
         fun q k d hd => hq q k d (Nat.lt_of_lt_of_le hd hle)⟩

theorem richAvailable_loop {caps : Caps} {sources : Given σ} {scope scope' : σ}
    {locals locals' : Locals} {name : Bytes → Prop} {maxObs maxLoop d1 d2 : Nat}
    (hle : d1 ≤ d2)
    (hstep : RichReachable sources caps.loops scope locals scope' locals')
    (ha : RichAvailable caps sources scope locals name maxObs maxLoop d2) :
    RichAvailable caps sources scope' locals' name maxObs maxLoop d1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ha
  refine ⟨fun sc loc hr => h1 sc loc (richReachable_trans hstep hr),
    fun ht => ⟨(h2 ht).1, fun sc loc hr => (h2 ht).2 sc loc (richReachable_trans hstep hr)⟩,
    fun htd sc loc hr => h3 htd sc loc (richReachable_trans hstep hr),
    h4, h5,
    fun hp sc loc hr => h6 hp sc loc (richReachable_trans hstep hr),
    fun hl sc loc hr => h7 hl sc loc (richReachable_trans hstep hr),
    ?_,
    fun hrx => richBounded_loop hstep (h9 hrx),
    fun ht sc loc hr => h10 ht sc loc (richReachable_trans hstep hr)⟩
  intro hr sc loc hreach
  obtain ⟨hl, hq⟩ := h8 hr sc loc (richReachable_trans hstep hreach)
  exact ⟨fun k hk d hd => hl k hk d (Nat.lt_of_lt_of_le hd hle),
         fun q k d hd => hq q k d (Nat.lt_of_lt_of_le hd hle)⟩

theorem richBranches_mono {f1 f2 name : Bytes → Prop} {t : Prop}
    (himp : ∀ s, f1 s → f2 s) :
    ∀ parts, RichBranches f1 name t parts → RichBranches f2 name t parts
  | [], _ => trivial
  | [fb], h => himp fb h
  | _ :: _ :: rest, ⟨hn, ht, hfc, hfb, hr⟩ =>
    ⟨hn, ht, himp _ hfc, himp _ hfb, richBranches_mono himp rest hr⟩

theorem richKeyBody_ancestors_congr (caps : Caps) (flags : Flags) (name : Bytes → Prop)
    (maxObs maxLoop depth : Nat) (a1 a2 : List LoopKind) (sh : ModShape) (body : Bytes)
    (rec1 rec2 : Flags → List LoopKind → Bytes → Prop)
    (heq : ∀ k, k.sortScratch = true → a1.contains k = a2.contains k)
    (hrec : ∀ f s, rec1 f a1 s → rec2 f a2 s)
    (hrec_cons : ∀ k f s, rec1 f (k :: a1) s → rec2 f (k :: a2) s)
    (h : RichKeyBody caps flags name maxObs maxLoop a1 depth rec1 sh body) :
    RichKeyBody caps flags name maxObs maxLoop a2 depth rec2 sh body := by
  obtain ⟨hbase, hrescan, hsubst, hwid⟩ := h
  refine ⟨?_, ?_, hsubst, hwid⟩
  · dsimp only at hbase ⊢
    cases h1 : sh.hasI <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    cases h2 : sh.hasAnimate <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    cases h3 : sh.hasLiteral <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    cases h4 : sh.hasCharacter <;> simp only [h4, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · cases h5 : sh.hasColour <;> simp only [h5, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · cases h6 : sh.hasSessions <;> simp only [h6, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · cases h7 : sh.hasWindows <;> simp only [h7, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
          · cases h8 : sh.hasPanes <;> simp only [h8, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
            · cases h9 : sh.hasClients <;> simp only [h9, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
              · cases h10 : sh.hasOptions <;> simp only [h10, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
                · cases h11 : sh.hasEnvironment <;> simp only [h11, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
                  · refine ⟨fun hn => hrec flags _ (hbase.1 hn), fun hn => ?_⟩
                    have ho := hbase.2 hn
                    cases h12 : sh.hasPaneSearch <;> simp only [h12, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                    · cases h13 : sh.hasRepeat <;> simp only [h13, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                      · cases h14 : (sh.hasNegate || sh.hasDoubleNegate) <;> simp only [h14, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                        · cases h15 : sh.booleanOp.isSome <;> simp only [h15, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                          · cases h16 : sh.compareOp <;> simp only [h16] at ho ⊢
                            · cases h17 : (body.head? == some 63) <;> simp only [h17, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                              · cases h18 : sh.expression.isSome <;> simp only [h18, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                                · cases h19 : containsTemplate body <;> simp only [h19, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                                  · exact ho
                                  · exact hrec flags _ ho
                                · intro l r hch; exact ⟨hrec flags _ (ho l r hch).1, hrec flags _ (ho l r hch).2⟩
                              · exact richBranches_mono (hrec flags) _ ho
                            · intro l r hch
                              exact ⟨hrec flags _ (ho l r hch).1, hrec flags _ (ho l r hch).2.1, (ho l r hch).2.2⟩
                          · intro p hp; exact hrec flags _ (ho p hp)
                        · exact hrec flags _ ho
                      · intro l r hch; exact ⟨hrec flags _ (ho l r hch).1, hrec flags _ (ho l r hch).2⟩
                    · exact ⟨ho.1, hrec flags _ ho.2⟩
                  · exact ⟨hbase.1, hrec flags _ hbase.2⟩
                · exact ⟨hbase.1, hrec flags _ hbase.2⟩
              · rw [heq .clients rfl] at hbase
                exact ⟨hbase.1, hbase.2.1, hrec_cons .clients flags _ hbase.2.2⟩
            · rw [heq .panes rfl] at hbase
              exact ⟨hbase.1, hbase.2.1, hrec_cons .panes flags _ hbase.2.2.1, hrec_cons .panes flags _ hbase.2.2.2⟩
          · rw [heq .windows rfl] at hbase
            exact ⟨hbase.1, hbase.2.1, hrec_cons .windows flags _ hbase.2.2.1, hrec_cons .windows flags _ hbase.2.2.2⟩
        · rw [heq .sessions rfl] at hbase
          exact ⟨hbase.1, hbase.2.1, hrec_cons .sessions flags _ hbase.2.2.1, hrec_cons .sessions flags _ hbase.2.2.2⟩
      · exact hrec flags _ hbase
    · exact hrec flags _ hbase
  · intro hex
    rcases hrescan hex with h0 | ⟨htm, hcases⟩
    · exact Or.inl h0
    · refine Or.inr ⟨htm, ?_⟩
      rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | h3 | h4 | h5 | h6
      · exact Or.inl ⟨h1, h2, h3, hrec _ _ h4⟩
      · exact Or.inr (Or.inl ⟨h1, h2, fun f hf => hrec _ _ (h3 f hf)⟩)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

theorem richFormat_ancestors_congr (caps : Caps) (name : Bytes → Prop) (maxObs maxLoop : Nat) :
    ∀ (depth : Nat) (flags : Flags) (a1 a2 : List LoopKind) (input : Bytes),
      (∀ k, k.sortScratch = true → a1.contains k = a2.contains k) →
      RichFormat caps flags name maxObs maxLoop a1 depth input →
      RichFormat caps flags name maxObs maxLoop a2 depth input
  | 0, _, _, _, _, _, _ => trivial
  | depth + 1, flags, a1, a2, input, heq, ⟨htime, keys, hsk, hkeys⟩ => by
    refine ⟨htime, keys, hsk, fun key hmem => ?_⟩
    obtain ⟨hargs, hbody⟩ := hkeys key hmem
    have hrec : ∀ f s, RichFormat caps f name maxObs maxLoop a1 depth s →
        RichFormat caps f name maxObs maxLoop a2 depth s :=
      fun f s hs => richFormat_ancestors_congr caps name maxObs maxLoop depth f a1 a2 s heq hs
    have hcons : ∀ (k : LoopKind),
        (∀ j, j.sortScratch = true → (k :: a1).contains j = (k :: a2).contains j) := by
      intro k j hj
      simp only [List.contains_cons, heq j hj]
    exact ⟨fun m hm a ha => hrec flags _ (hargs m hm a ha),
      richKeyBody_ancestors_congr caps flags name maxObs maxLoop depth a1 a2 _ _ _ _ heq hrec
        (fun k f s hs => richFormat_ancestors_congr caps name maxObs maxLoop depth f (k :: a1) (k :: a2) s (hcons k) hs)
        hbody⟩

theorem richFormat_of_hashFree (caps : Caps) (flags : Flags) (name : Bytes → Prop)
    (maxObs maxLoop : Nat) (ancestors : List LoopKind) (input : Bytes)
    (h35 : (cString input).contains 35 = false)
    (htime : flags.time = true → caps.time = true) :
    ∀ depth, RichFormat caps flags name maxObs maxLoop ancestors depth input
  | 0 => trivial
  | depth + 1 => by
    have hsk : ∀ s : Bytes, ∀ b, s.contains 35 = false → scanKeys flags s b = some [] := by
      intro s
      induction s with
      | nil => intro b _; rw [scanKeys.eq_def]
      | cons c tl ih =>
        intro b hc
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
        have hne : (c == 35) = false := beq_false_of_ne (Ne.symm hc.1)
        rw [scanKeys.eq_def]
        simp only [scanStep, hne, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
        exact ih b hc.2
    refine ⟨?_, [], hsk (cString input) none h35, fun _ hm => by cases hm⟩
    by_cases ht : (flags.time && (cString input).contains 37) = true
    · exact Or.inr ⟨htime (Bool.and_eq_true _ _ |>.mp ht).1, Or.inl h35⟩
    · exact Or.inl (by cases h : (flags.time && (cString input).contains 37) <;> simp_all)

theorem foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs, init => by
    have ih := foldl_max_le f xs (max init (f x))
    simp only [List.foldl_cons]
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | htl
    · omega
    · exact ih.2 y htl

theorem foldl_max_bound {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ B → (∀ x ∈ xs, f x ≤ B) →
      xs.foldl (fun acc x => max acc (f x)) init ≤ B
  | [], init, hinit, _ => hinit
  | x :: xs, init, hinit, hall => by
    simp only [List.foldl_cons]
    exact foldl_max_bound f B xs (max init (f x))
      (Nat.max_le.mpr ⟨hinit, hall x (by simp)⟩)
      (fun y hy => hall y (by simp [hy]))

theorem booleanFold_total_bound (eval : Bytes → Result) (conj : Bool) :
    ∀ parts : List Bytes, (∀ p ∈ parts, ∃ v, eval p = .ok v) →
      ∃ out, booleanFold eval conj parts = .ok out ∧ out.length ≤ 1 ∧ out.contains 35 = false
  | [], _ => ⟨boolean conj, rfl, by cases conj <;> decide, boolean_no_hash conj⟩
  | p :: rest, h => by
    obtain ⟨v, hv⟩ := h p (by simp)
    unfold booleanFold
    simp only [hv, Bind.bind, Except.bind]
    split
    · exact ⟨boolean (!conj), rfl, by cases !conj <;> decide, boolean_no_hash (!conj)⟩
    · exact booleanFold_total_bound eval conj rest (fun x hx => h x (by simp [hx]))

theorem conditional_total_bound (lookup : Bytes → Except Reason (Option Bytes))
    (eval : Bytes → Result) (frag name : Bytes → Prop) (timeOk : Prop)
    (B1 B2 : Bytes → Nat)
    (hobs : ∀ k, name k → timeOk → ∃ v, lookup k = .ok v)
    (heval : ∀ s, frag s → ∃ v, eval s = .ok v ∧ v.length ≤ B1 s ∧ v.length ≤ B2 s) :
    ∀ parts, RichBranches frag name timeOk parts →
      ∃ out, conditional lookup eval parts = .ok out ∧
        out.length ≤ parts.foldl (fun acc p => max acc (B1 p)) 0 ∧
        (∀ M, (∀ p ∈ parts, B2 p ≤ M) → out.length ≤ M)
  | [], _ => ⟨[], rfl, Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | [fb], hfb => by
    obtain ⟨v, hv, hb1, hb2⟩ := heval fb hfb
    refine ⟨v, hv, ?_, fun M hM => Nat.le_trans hb2 (hM fb (by simp))⟩
    simp only [List.foldl_cons, List.foldl_nil]; omega
  | cond :: branch :: rest, ⟨hn, ht, hfc, hfb, hrest⟩ => by
    obtain ⟨lk, hlk⟩ := hobs cond hn ht
    obtain ⟨cv, hcv, _, _⟩ := heval cond hfc
    obtain ⟨bv, hbv, hbb1, hbb2⟩ := heval branch hfb
    obtain ⟨rv, hrv, hrb1, hrb2⟩ :=
      conditional_total_bound lookup eval frag name timeOk B1 B2 hobs heval rest hrest
    have hfold_b : B1 branch ≤ (cond :: branch :: rest).foldl (fun acc p => max acc (B1 p)) 0 :=
      (foldl_max_le B1 (cond :: branch :: rest) 0).2 branch (by simp)
    have hfold_r : rest.foldl (fun acc p => max acc (B1 p)) 0 ≤
        (cond :: branch :: rest).foldl (fun acc p => max acc (B1 p)) 0 :=
      foldl_max_bound B1 _ rest 0 (Nat.zero_le _)
        (fun p hp => (foldl_max_le B1 (cond :: branch :: rest) 0).2 p (by simp [hp]))
    cases lk with
    | none =>
      rw [conditional_missing _ _ _ _ _ _ hlk hcv]
      split
      · exact ⟨bv, hbv, Nat.le_trans hbb1 hfold_b, fun M hM => Nat.le_trans hbb2 (hM branch (by simp))⟩
      · exact ⟨rv, hrv, Nat.le_trans hrb1 hfold_r, fun M hM => hrb2 M (fun p hp => hM p (by simp [hp]))⟩
    | some val =>
      rw [conditional_found _ _ _ _ _ _ hlk]
      split
      · exact ⟨bv, hbv, Nat.le_trans hbb1 hfold_b, fun M hM => Nat.le_trans hbb2 (hM branch (by simp))⟩
      · exact ⟨rv, hrv, Nat.le_trans hrb1 hfold_r, fun M hM => hrb2 M (fun p hp => hM p (by simp [hp]))⟩

theorem lookupValue_total_bound (sources : Given σ) (scope : σ) (locals : Locals)
    (set : Settings) (key : Bytes) (sh : ModShape) (maxObs : Nat)
    (hs_time : set.has .time = sh.hasTime)
    (hs_safe : sh.timeSafeWithoutZone = true → set.has .relativeTime = true ∨ set.has .timeDifference = true)
    (hs_bound : lookupTransformBound set maxObs ≤ shapeLookupBound sh maxObs)
    (hord : ∀ r, sources.lookup scope .ordinary locals key ≠ .outside r)
    (htime : sh.hasTime = true →
      (∀ r, sources.lookup scope .withoutEnvironment locals key ≠ .outside r) ∧
      (sh.timeSafeWithoutZone = true ∨ ∃ zone,
        sources.timestampZone set (sources.lookup scope .withoutEnvironment locals key) = some zone ∧
        TimeRenderFits set (sources.lookup scope .withoutEnvironment locals key) zone)) :
    ∃ out, lookupValue sources scope locals set key = .ok out ∧
      (∀ v, (valueText (sources.lookup scope .ordinary locals key)).length ≤ maxObs →
        out = some v → v.length ≤ if sh.hasTime then 511 else shapeLookupBound sh maxObs) := by
  unfold lookupValue
  rw [hs_time]
  by_cases ht : sh.hasTime = true
  · simp only [ht, ↓reduceIte]
    obtain ⟨hwo, htz⟩ := htime ht
    cases hv : sources.lookup scope .withoutEnvironment locals key with
    | outside r => exact (hwo r hv).elim
    | missing | text _ | time _ =>
      rcases htz with hsafe | ⟨zone, hzone, renderFits⟩
      · have hsr := hs_safe hsafe
        unfold lookupTime
        cases htv : timeValue _ with
        | none => exact ⟨none, rfl, fun _ _ h => nomatch h⟩
        | some secs =>
          by_cases hrel : set.has .relativeTime = true
          · simp only [hrel, ↓reduceIte]
            split
            · exact ⟨none, rfl, fun _ _ h => nomatch h⟩
            · refine ⟨some (relativeTime (signedTimeDifference sources.now secs)), rfl, fun v _ heq => ?_⟩
              injection heq with hvEq; subst hvEq
              exact Nat.le_trans (relativeTime_length_le _) (by omega)
          · have hdiff : set.has .timeDifference = true := by
              rcases hsr with h1 | h2
              · exact absurd h1 hrel
              · exact h2
            simp only [hrel, Bool.false_eq_true, ↓reduceIte, hdiff]
            refine ⟨some (decimal (signedTimeDifference sources.now secs)), rfl, fun v _ heq => ?_⟩
            injection heq with hvEq; subst hvEq
            have hr := signedTimeDifference_range sources.now secs
            have hna : (signedTimeDifference sources.now secs).natAbs < 10 ^ 20 := by omega
            have hd := decimal_int_length_le_pow (by decide : 1 ≤ 20) hna
            omega
      · rw [hv] at hzone renderFits
        rw [hzone]
        obtain ⟨out, hout, hlen⟩ := lookupTime_total_bound sources.now set _ zone renderFits
        exact ⟨out, hout, fun v _ heq => hlen v heq⟩
  · have htf : sh.hasTime = false := by cases h : sh.hasTime <;> simp_all
    simp only [htf, Bool.false_eq_true, ↓reduceIte]
    cases hv : sources.lookup scope .ordinary locals key with
    | outside r => exact (hord r hv).elim
    | missing => exact ⟨none, by simp, fun _ _ h => nomatch h⟩
    | text s =>
      have hne : (Value.text s == Value.missing || Value.text s == Value.time 0) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, fun v hobs heq => ?_⟩
      injection heq with hvEq; subst hvEq
      exact Nat.le_trans (lookupValue_text_bound set (valueText (.text s)) maxObs hobs) hs_bound
    | time secs =>
      by_cases h0 : secs = 0
      · subst h0; exact ⟨none, by simp, fun _ _ h => nomatch h⟩
      · have hne : (Value.time secs == Value.missing || Value.time secs == Value.time 0) = false := by
          simp [h0]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, fun v hobs heq => ?_⟩
        injection heq with hvEq; subst hvEq
        exact Nat.le_trans (lookupValue_text_bound set (valueText (.time secs)) maxObs hobs) hs_bound

theorem substChain_total_bound (depth : Nat) (eval : Flags → Bytes → Result) (flags : Flags)
    (chars : Tmuxspec.Find.CharacterTable) (hchar : Regex.CompleteCharacters chars)
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval flags (unescape 0 raw) = .ok u)
    (hstat0 : depth = 0 → ∀ s, eval flags s = .ok [])
    (hstat1 : ∀ d, depth = d + 1 → ∀ s, isStatic flags s = true → eval flags s = .ok s)
    (mBound : Nat) :
    ∀ (rawSubs evalSubs : List Modifier) (curBound : Nat) (val : Bytes),
      EvalModList (eval flags) rawSubs evalSubs →
      (∀ m ∈ rawSubs, ∀ a ∈ m.args, a.length ≤ mBound) →
      RichSubstChain depth flags curBound rawSubs →
      val.length ≤ curBound →
      ∃ out, evalSubs.foldlM (fun value modifier => do
        let pattern ← eval flags (modifier.args.headD [])
        let withText ← eval flags (modifier.args[1]?.getD [])
        Regex.substitute chars ((modifier.args[2]?.getD []).contains 105) pattern withText value) val = .ok out ∧
        out.length ≤ substChainBound depth curBound rawSubs ∧
        out.length ≤ max curBound (Regex.substituteBound 4096 mBound true)
  | [], [], cur, val, .nil, _, _, hlen =>
    ⟨val, rfl, hlen, Nat.le_trans hlen (Nat.le_max_left _ _)⟩
  | ⟨nm, rawA⟩ :: rs, ⟨_, evalA⟩ :: es, cur, val, .cons hmap hrest, hmB, hchain, hlen => by
    cases depth with
    | zero =>
      have h0 := hstat0 rfl
      have hsub_nil : Regex.substitute chars ((evalA[2]?.getD []).contains 105) [] [] val = .ok val := by
        unfold Regex.substitute; simp [Pure.pure, Except.pure]
      obtain ⟨out, hout, h1, h2⟩ := substChain_total_bound 0 eval flags chars hchar hstat hstat0 hstat1 mBound
        rs es cur val hrest (fun x hx => hmB x (by simp [hx])) (by cases rs <;> simp [RichSubstChain]) hlen
      refine ⟨out, ?_, ?_, h2⟩
      · simp only [List.foldlM_cons, Bind.bind, Except.bind]
        rw [h0, h0]
        simp only [hsub_nil]
        exact hout
      · unfold substChainBound; simp only [beq_self_eq_true, ↓reduceIte]
        have hcur_eq : substChainBound 0 cur rs = cur := by cases rs <;> simp [substChainBound]
        rw [hcur_eq] at h1; exact h1
    | succ d =>
      rcases hchain with h0 | ⟨hpatSt, hwithSt, hsafe, hchainRest⟩
      · cases h0
      · dsimp only at hpatSt hwithSt hsafe hchainRest
        have hm : EvalModMatch (eval flags) ⟨nm, rawA⟩ ⟨nm, evalA⟩ :=
          ⟨rfl, mapM_except_length _ hmap, fun j a ha => mapM_except_getElem? _ j hmap a ha⟩
        have hpat_eq : evalA.headD [] = unescape 0 (rawA.headD []) := by
          apply staticUnescape_headD (depth := d + 1) hstat hm
          unfold staticUnescape; simp only [hpatSt, ↓reduceIte]
        have hwith_eq : evalA[1]?.getD [] = unescape 0 (rawA[1]?.getD []) := by
          cases h1 : rawA[1]? with
          | none =>
            have h1' : evalA[1]? = none := by
              rw [List.getElem?_eq_none_iff] at h1 ⊢
              rw [hm.2.1]; exact h1
            simp [h1', unescape]
          | some a1 =>
            rw [h1] at hwithSt
            simp only [Option.getD_some] at hwithSt ⊢
            have hget := staticUnescape_eval (depth := d + 1) hstat hm h1 (by unfold staticUnescape; simp only [hwithSt, ↓reduceIte]; rfl)
            simp [hget]
        have hev_pat : eval flags (evalA.headD []) = .ok (unescape 0 (rawA.headD [])) := by
          rw [hpat_eq]; exact hstat1 d rfl _ hpatSt
        have hev_with : eval flags (evalA[1]?.getD []) = .ok (unescape 0 (rawA[1]?.getD [])) := by
          rw [hwith_eq]; exact hstat1 d rfl _ hwithSt
        obtain ⟨mid, hmid, hmid_len⟩ := Regex.regex_substitute_total_bound chars
          ((evalA[2]?.getD []).contains 105) (unescape 0 (rawA.headD []))
          (unescape 0 (rawA[1]?.getD [])) val cur hchar hlen hsafe
        obtain ⟨out, hout, hout_chain, hout_max⟩ := substChain_total_bound (d + 1) eval flags chars hchar hstat hstat0 hstat1 mBound
          rs es _ mid hrest (fun x hx => hmB x (by simp [hx])) hchainRest hmid_len
        refine ⟨out, ?_, ?_, ?_⟩
        · simp only [List.foldlM_cons, hev_pat, hev_with, Bind.bind, Except.bind, hmid]
          exact hout
        · unfold substChainBound; simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
          exact hout_chain
        · by_cases hemp : (unescape 0 (rawA.headD [])).isEmpty = true
          · simp only [hemp, ↓reduceIte] at hout_max
            exact hout_max
          · have hempf := bool_eq_false_of_ne_true hemp
            simp only [hempf, Bool.false_eq_true, ↓reduceIte] at hout_max
            have hcur4096 : cur ≤ 4096 := by
              rcases hsafe with h | h
              · rw [hempf] at h; exact Bool.noConfusion h
              · unfold Regex.regexPatternSafe at h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                exact h.1.2
            have hwith_len : (unescape 0 (rawA[1]?.getD [])).length ≤ mBound := by
              cases h1 : rawA[1]? with
              | none => simp [unescape]
              | some a1 =>
                have hmem : a1 ∈ rawA := List.mem_of_getElem? h1
                exact Nat.le_trans (unescape_length_le 0 a1) (hmB ⟨nm, rawA⟩ (by simp) a1 hmem)
            have hsb1 : Regex.substituteBound cur (unescape 0 (rawA[1]?.getD [])).length
                ((unescape 0 (rawA[1]?.getD [])).contains 92) ≤
                Regex.substituteBound 4096 mBound true :=
              Nat.le_trans (Regex.substituteBound_mono hcur4096)
                (Nat.le_trans (substituteBound_mono_rep 4096 hwith_len _)
                  (substituteBound_mono_bool 4096 mBound _))
            omega

theorem evalModList_reverse {eval : Bytes → Result} {ms ms' : List Modifier}
    (h : EvalModList eval ms ms') : EvalModList eval ms.reverse ms'.reverse := by
  have happ : ∀ {a b a' b' : List Modifier},
      EvalModList eval a a' → EvalModList eval b b' → EvalModList eval (a ++ b) (a' ++ b') := by
    intro a b a' b' ha hb
    induction ha with
    | nil => exact hb
    | cons hm _ ih => exact .cons hm ih
  induction h with
  | nil => exact .nil
  | cons hm _ ih =>
    simp only [List.reverse_cons]
    exact happ ih (.cons hm .nil)

theorem mapM_loop_total_bound {α : Type} (f : α → Result) (B1 B2 : Nat) :
    ∀ xs : List α,
      (∀ x ∈ xs, ∃ v, f x = .ok v ∧ v.length ≤ B1 ∧ v.length ≤ B2) →
      ∃ vs, xs.mapM f = .ok vs ∧
        vs.flatten.length ≤ xs.length * B1 ∧ vs.flatten.length ≤ xs.length * B2
  | [], _ => ⟨[], rfl, Nat.zero_le _, Nat.zero_le _⟩
  | x :: xs, h => by
    obtain ⟨v, hv, hb1, hb2⟩ := h x (by simp)
    obtain ⟨vs, hvs, hs1, hs2⟩ := mapM_loop_total_bound f B1 B2 xs (fun y hy => h y (by simp [hy]))
    refine ⟨v :: vs, by simp [hv, hvs, Bind.bind, Except.bind, Pure.pure, Except.pure], ?_, ?_⟩
    · simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega

theorem globMatch_no_hash (sources : Given σ) (fold : Bool) (pat text out : Bytes)
    (h : globMatch sources fold pat text = .ok out) : out.contains 35 = false := by
  unfold globMatch at h
  cases hsg : sources.glob fold pat text with
  | some b => rw [hsg] at h; injection h with heq; subst heq; exact boolean_no_hash b
  | none =>
    rw [hsg] at h
    by_cases hf : fold = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    · split at h
      · injection h with heq; subst heq; exact boolean_no_hash _
      · cases h
    · split at h
      · cases h
      · injection h with heq; subst heq; exact boolean_no_hash _

theorem compareValues_rich_total (caps : Caps) (sources : Given σ) (flags : Flags)
    (maxObs maxLoop depth : Nat) (cm cm' : Modifier) (l r lv rv : Bytes)
    (hm : EvalModMatch (expandAt sources depth scope locals flags ancestors) cm cm')
    (hcmp : RichCompare caps flags maxObs maxLoop depth cm l r)
    (hlv : expandAt sources depth scope locals flags ancestors l = .ok lv)
    (hrv : expandAt sources depth scope locals flags ancestors r = .ok rv)
    (hw : caps.widths = true → ValidWidths sources.width)
    (hc : caps.characters = true → Regex.CompleteCharacters sources.characters)
    (hrlen : caps.regex = true → rv.length ≤ exprBound maxObs maxLoop flags depth r) :
    ∃ out, compareValues sources cm' lv rv = .ok out ∧
      (compareIsNonFuzzy depth flags cm = true → out.length ≤ 1 ∧ out.contains 35 = false) ∧
      out.length ≤ max 11 (22 * rv.length) := by
  unfold compareValues
  rw [hm.1]
  by_cases h109 : cm.name = [109]
  · rw [h109]
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold RichCompare at hcmp
    rw [h109] at hcmp
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcmp
    have hstat : ∀ raw u, staticUnescape depth flags raw = some u →
        expandAt sources depth scope locals flags ancestors (unescape 0 raw) = .ok u :=
      fun raw u hu => staticUnescape_expandAt sources depth scope locals flags ancestors raw u hu
    have hregex_branch :
        ∀ (hch : Regex.CompleteCharacters sources.characters)
          (hpat : depth = 0 ∨ (isStatic flags l = true ∧
            Regex.regexPatternSafe (exprBound maxObs maxLoop flags depth r) l = true))
          (hrl : rv.length ≤ exprBound maxObs maxLoop flags depth r)
          (fold : Bool),
        ∃ out, ((Regex.test sources.characters fold lv rv).map boolean) = .ok out ∧
          out.length ≤ 1 ∧ out.contains 35 = false := by
      intro hch hpat hrl fold
      rcases hpat with rfl | ⟨hsl, hsafe⟩
      · have hlv0 : lv = [] := by cases hlv; rfl
        have hrv0 : rv = [] := by cases hrv; rfl
        subst hlv0 hrv0
        have htest : ∃ b, Regex.test sources.characters fold [] [] = .ok b := by
          apply Regex.regex_test_total sources.characters fold [] [] 0 hch (Nat.le_refl 0)
          decide +kernel
        obtain ⟨b, hb⟩ := htest
        exact ⟨boolean b, by simp [hb, Except.map], by cases b <;> decide, boolean_no_hash b⟩
      · cases depth with
        | zero =>
          have hlv0 : lv = [] := by cases hlv; rfl
          have hrv0 : rv = [] := by cases hrv; rfl
          subst hlv0 hrv0
          obtain ⟨b, hb⟩ := Regex.regex_test_total sources.characters fold [] [] 0 hch (Nat.le_refl 0) (by decide +kernel)
          exact ⟨boolean b, by simp [hb, Except.map], by cases b <;> decide, boolean_no_hash b⟩
        | succ d =>
          have hlv_eq : lv = l := by
            have := expandAt_static sources d scope locals flags ancestors l hsl
            rw [this] at hlv; injection hlv with heq; exact heq.symm
          subst hlv_eq
          obtain ⟨b, hb⟩ := Regex.regex_test_total sources.characters fold lv rv
            (exprBound maxObs maxLoop flags (d + 1) r) hch hrl hsafe
          exact ⟨boolean b, by simp [hb, Except.map], by cases b <;> decide, boolean_no_hash b⟩
    cases hst : staticUnescape depth flags (cm.args.headD []) with
    | some fs =>
      rw [hst] at hcmp
      have hfs_eq : cm'.args.headD [] = fs := staticUnescape_headD hstat hm hst
      rw [hfs_eq]
      by_cases hp : fs.contains 112 = true
      · simp only [hp, ↓reduceIte, Bool.true_or] at hcmp ⊢
        obtain ⟨out, hout, hlen⟩ := fuzzy_total_bound (hw hcmp) true lv rv
        simp only [↓reduceIte] at hlen
        refine ⟨out, hout, fun hnf => ?_, by omega⟩
        unfold compareIsNonFuzzy at hnf
        simp only [h109, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hst, hp, Bool.not_true, Bool.false_and] at hnf
      · have hpf := bool_eq_false_of_ne_true hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hcmp ⊢
        by_cases hz : fs.contains 122 = true
        · simp only [hz, ↓reduceIte] at hcmp ⊢
          obtain ⟨out, hout, hlen⟩ := fuzzy_total_bound (hw hcmp) false lv rv
          simp only [Bool.false_eq_true, ↓reduceIte] at hlen
          refine ⟨out, hout, fun hnf => ?_, by omega⟩
          unfold compareIsNonFuzzy at hnf
          simp only [h109, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hst, hz, Bool.not_true, Bool.and_false] at hnf
        · have hzf := bool_eq_false_of_ne_true hz
          simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
          by_cases hr : fs.contains 114 = true
          · simp only [hr, ↓reduceIte] at hcmp ⊢
            obtain ⟨hch, hrx, hpat⟩ := hcmp
            obtain ⟨out, hout, hlen, h35⟩ := hregex_branch (hc hch) hpat (hrlen hrx) (fs.contains 105)
            exact ⟨out, hout, fun _ => ⟨hlen, h35⟩, by omega⟩
          · have hrf := bool_eq_false_of_ne_true hr
            simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
            rcases hcmp with ⟨h105f, hpat0⟩ | hch
            · unfold globMatch
              cases sources.glob (fs.contains 105) lv rv with
              | some b => exact ⟨boolean b, rfl, fun _ => ⟨boolean_length_le b, boolean_no_hash b⟩, Nat.le_trans (boolean_length_le b) (by omega)⟩
              | none =>
                have hno_cls : hasGlobClass lv = false := by
                  rcases hpat0 with rfl | ⟨hsl, hnc⟩
                  · have hlv0 : lv = [] := by cases hlv; rfl
                    subst hlv0; rfl
                  · cases depth with
                    | zero =>
                      have hlv0 : lv = [] := by cases hlv; rfl
                      subst hlv0; rfl
                    | succ d =>
                      have := expandAt_static sources d scope locals flags ancestors l hsl
                      rw [this] at hlv; injection hlv with hEq; subst hEq; exact hnc
                simp only [h105f, hno_cls, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact ⟨boolean _, rfl, fun _ => ⟨boolean_length_le _, boolean_no_hash _⟩, Nat.le_trans (boolean_length_le _) (by omega)⟩
            · obtain ⟨out, hout, hlen⟩ := globMatch_total (hc hch) (fs.contains 105) lv rv
              have hnh := globMatch_no_hash sources (fs.contains 105) lv rv out hout
              exact ⟨out, hout, fun _ => ⟨hlen, hnh⟩, by omega⟩
    | none =>
      rw [hst] at hcmp
      obtain ⟨hwid, hch, hrx, hpat⟩ := hcmp
      have hnf_false : compareIsNonFuzzy depth flags cm = false := by
        unfold compareIsNonFuzzy; simp only [h109, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hst]
      by_cases hp : (cm'.args.headD []).contains 112 = true
      · simp only [hp, ↓reduceIte]
        obtain ⟨out, hout, hlen⟩ := fuzzy_total_bound (hw hwid) true lv rv
        simp only [↓reduceIte] at hlen
        exact ⟨out, hout, fun h => (by rw [hnf_false] at h; cases h), by omega⟩
      · have hpf := bool_eq_false_of_ne_true hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        by_cases hz : (cm'.args.headD []).contains 122 = true
        · simp only [hz, ↓reduceIte]
          obtain ⟨out, hout, hlen⟩ := fuzzy_total_bound (hw hwid) false lv rv
          simp only [Bool.false_eq_true, ↓reduceIte] at hlen
          exact ⟨out, hout, fun h => (by rw [hnf_false] at h; cases h), by omega⟩
        · have hzf := bool_eq_false_of_ne_true hz
          simp only [hzf, Bool.false_eq_true, ↓reduceIte]
          by_cases hr : (cm'.args.headD []).contains 114 = true
          · simp only [hr, ↓reduceIte]
            obtain ⟨out, hout, hlen, h35⟩ := hregex_branch (hc hch) hpat (hrlen hrx) ((cm'.args.headD []).contains 105)
            exact ⟨out, hout, fun _ => ⟨hlen, h35⟩, by omega⟩
          · have hrf := bool_eq_false_of_ne_true hr
            simp only [hrf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨out, hout, hlen⟩ := globMatch_total (hc hch) ((cm'.args.headD []).contains 105) lv rv
            have hnh := globMatch_no_hash sources ((cm'.args.headD []).contains 105) lv rv out hout
            exact ⟨out, hout, fun _ => ⟨hlen, hnh⟩, by omega⟩
  · have hne : (cm.name == [109]) = false := beq_false_of_ne h109
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨boolean _, rfl, fun _ => ⟨boolean_length_le _, boolean_no_hash _⟩,
      Nat.le_trans (boolean_length_le _) (by omega)⟩

theorem collectShape_limitMarkers_step (depth : Nat) (flags : Flags) (P : Bytes → Prop)
    (sh0 : ModShape) (m : Modifier)
    (hm : ∀ a ∈ m.args, P (unescape 0 a))
    (h0 : ∀ a ∈ sh0.limitMarkers, P a) :
    ∀ a ∈ (collectShape depth flags sh0 m).limitMarkers, P a := by
  intro a ha
  unfold collectShape at ha
  dsimp only at ha
  split at ha
  all_goals first
    | exact h0 a ha
    | (split at ha <;> exact h0 a ha)
    | (split at ha
       · exact h0 a ha
       · cases h1 : m.args[1]? with
         | none => rw [h1] at ha; exact h0 a ha
         | some mk =>
           rw [h1] at ha
           rcases List.mem_cons.mp ha with rfl | htl
           · exact hm mk (List.mem_of_getElem? h1)
           · exact h0 a htl)
    | (split at ha
       · exact h0 a ha
       · split at ha
         · split at ha
           · exact h0 a ha
           · split at ha
             · exact h0 a ha
             · split at ha <;> exact h0 a ha
         · exact h0 a ha)

theorem collectShape_limitMarkers (depth : Nat) (flags : Flags) (P : Bytes → Prop) :
    ∀ (ms : List Modifier) (sh0 : ModShape),
      (∀ m ∈ ms, ∀ a ∈ m.args, P (unescape 0 a)) →
      (∀ a ∈ sh0.limitMarkers, P a) →
      ∀ a ∈ (ms.foldl (collectShape depth flags) sh0).limitMarkers, P a
  | [], _, _, h0 => h0
  | m :: rest, sh0, hm, h0 =>
    collectShape_limitMarkers depth flags P rest (collectShape depth flags sh0 m)
      (fun x hx => hm x (by simp [hx]))
      (collectShape_limitMarkers_step depth flags P sh0 m (hm m (by simp)) h0)

theorem collectShape_substitutions_step (depth : Nat) (flags : Flags) (P : Modifier → Prop)
    (sh0 : ModShape) (m : Modifier)
    (hm : P m) (h0 : ∀ x ∈ sh0.substitutions, P x) :
    ∀ x ∈ (collectShape depth flags sh0 m).substitutions, P x := by
  intro x hx
  unfold collectShape at hx
  dsimp only at hx
  split at hx
  all_goals first
    | exact h0 x hx
    | (split at hx <;> exact h0 x hx)
    | (split at hx
       · rcases List.mem_cons.mp hx with rfl | htl
         · exact hm
         · exact h0 x htl
       · exact h0 x hx)
    | (split at hx
       · exact h0 x hx
       · split at hx
         · split at hx
           · exact h0 x hx
           · split at hx
             · exact h0 x hx
             · split at hx <;> exact h0 x hx
         · exact h0 x hx)

theorem collectShape_substitutions (depth : Nat) (flags : Flags) (P : Modifier → Prop) :
    ∀ (ms : List Modifier) (sh0 : ModShape),
      (∀ m ∈ ms, P m) →
      (∀ x ∈ sh0.substitutions, P x) →
      ∀ x ∈ (ms.foldl (collectShape depth flags) sh0).substitutions, P x
  | [], _, _, h0 => h0
  | m :: rest, sh0, hm, h0 =>
    collectShape_substitutions depth flags P rest (collectShape depth flags sh0 m)
      (fun x hx => hm x (by simp [hx]))
      (collectShape_substitutions_step depth flags P sh0 m (hm m (by simp)) h0)

def baseCapOf (maxObs maxLoop depth mLen : Nat) : Nat :=
  let innerB := richLengthBound maxObs maxLoop depth
  max (max (max (max mLen 65536) (64 * maxObs + 147)) (maxLoop * innerB mLen)) (22 * innerB mLen)

def rescanCapOf (maxObs maxLoop depth mLen : Nat) : Nat :=
  let innerB := richLengthBound maxObs maxLoop depth
  max (max (2 * baseCapOf maxObs maxLoop depth mLen) 8191) (innerB maxObs)

def substCapOf (maxObs maxLoop depth mLen : Nat) : Nat :=
  max (rescanCapOf maxObs maxLoop depth mLen) (Regex.substituteBound 4096 mLen true)

def keyCapOf (maxObs maxLoop depth mLen : Nat) : Nat :=
  2 * substCapOf maxObs maxLoop depth mLen + richLengthBound maxObs maxLoop depth mLen + 10001

def BaseRichPost (caps : Caps) (sources : Given σ) (maxObs maxLoop : Nat) (bounded : Bool)
    (depth : Nat) (flags : Flags) (sh : ModShape) (body : Bytes) (mLen : Nat) (base : Bytes) : Prop :=
  ((bounded = true ∨ caps.regex = true) →
    base.length ≤ keyBaseBound maxObs maxLoop depth flags (fun f s => exprBound maxObs maxLoop f depth s) sh body ∧
    base.length ≤ baseCapOf maxObs maxLoop depth mLen) ∧
  (baseGuaranteedHashFree depth flags sh body = true → base.contains 35 = false) ∧
  (sh.hasLiteral = true → sh.maybeI = false → sh.hasAnimate = false → base = unescape 0 body) ∧
  (sh.hasAnimate = true → sh.maybeI = false → base = [] ∨ base ∈ body.splitOn 44) ∧
  (sh.hasCharacter = true → sh.maybeI = false → sh.hasAnimate = false → sh.hasLiteral = false → base.length ≤ 1) ∧
  (sh.hasQuoteStyleStatic = true → sh.maybeQuoteArg = false → sh.hasTime = false →
    isPureLookupBase sh body = true → sh.maybeI = false →
    ∃ raw, base = quoteStyle raw ∧ raw.length ≤ base.length) ∧
  (isPlainLookupOrI sh body = true →
    (∃ sc q k, base = cString (sources.clientQuery sc q k)) ∨
    (∃ sc loc k, base = valueText (sources.lookup sc .ordinary loc k)))

theorem mem_takeWhile_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → x ∈ xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    unfold List.takeWhile at h
    split at h
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem y (mem_takeWhile_mem htl)
    · cases h

theorem quoteStyle_length_ge : ∀ u : Bytes, u.length ≤ (quoteStyle u).length
  | [] => Nat.le_refl 0
  | c :: tl => by
    have ih := quoteStyle_length_ge tl
    unfold quoteStyle at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem arithmetic_no_hash {eval : Bytes → Result} {expr : Modifier} {body out : Bytes}
    (hout : arithmetic eval expr body = .ok out) : out.contains 35 = false := by
  unfold arithmetic at hout
  dsimp only at hout
  cases hop : arithmeticOp (expr.args.headD []) with
  | none => rw [hop] at hout; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hout; subst hout; rfl
  | some op =>
    rw [hop] at hout; dsimp only at hout
    split at hout
    · cases hch : choose body with
      | none => rw [hch] at hout; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hout; subst hout; rfl
      | some pair =>
        rw [hch] at hout; dsimp only at hout
        cases h1 : eval pair.1 with
        | error _ => rw [h1] at hout; simp [Bind.bind, Except.bind] at hout
        | ok lv =>
          rw [h1] at hout
          cases h2 : eval pair.2 with
          | error _ => rw [h2] at hout; simp [Bind.bind, Except.bind] at hout
          | ok rv =>
            rw [h2] at hout; simp only [Bind.bind, Except.bind] at hout
            cases ha : Binary64.parse lv with
            | none => rw [ha] at hout; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hout; subst hout; rfl
            | some a =>
              rw [ha] at hout
              cases hb : Binary64.parse rv with
              | none => rw [hb] at hout; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hout; subst hout; rfl
              | some b =>
                rw [hb] at hout; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hout
                subst hout
                exact expressionValue_no_hash _ _ _ _ _
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hout; subst hout; rfl

theorem substChain_cap_bound (depth : Nat) (eval : Flags → Bytes → Result) (flags : Flags)
    (chars : Tmuxspec.Find.CharacterTable) (hchar : Regex.CompleteCharacters chars)
    (hstat : ∀ raw u, staticUnescape depth flags raw = some u → eval flags (unescape 0 raw) = .ok u)
    (hstat0 : depth = 0 → ∀ s, eval flags s = .ok [])
    (hstat1 : ∀ d, depth = d + 1 → ∀ s, isStatic flags s = true → eval flags s = .ok s)
    (mLen rescanCap : Nat) :
    ∀ (rs es : List Modifier) (cur : Nat) (v : Bytes),
      EvalModList (eval flags) rs es →
      (∀ m ∈ rs, ∀ a ∈ m.args, a.length ≤ mLen) →
      RichSubstChain depth flags cur rs →
      v.length ≤ cur → v.length ≤ rescanCap →
      ∀ out, es.foldlM (fun value modifier => do
        let pattern ← eval flags (modifier.args.headD [])
        let withText ← eval flags (modifier.args[1]?.getD [])
        Regex.substitute chars ((modifier.args[2]?.getD []).contains 105) pattern withText value) v = .ok out →
      out.length ≤ max rescanCap (Regex.substituteBound 4096 mLen true)
  | [], [], _, v, .nil, _, _, _, hv, out, hout => by
    simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hout
    subst hout
    exact Nat.le_trans hv (Nat.le_max_left _ _)
  | ⟨nm, rawA⟩ :: rs, ⟨_, evalA⟩ :: es, cur, v, .cons hmap hrest, hml, hch, hvc, hv, out, hout => by
    cases depth with
    | zero =>
      have h0 := hstat0 rfl
      have hsub_nil : Regex.substitute chars ((evalA[2]?.getD []).contains 105) [] [] v = .ok v := by
        unfold Regex.substitute; simp [Pure.pure, Except.pure]
      rw [List.foldlM_cons] at hout
      dsimp only at hout
      rw [h0, h0] at hout
      simp only [Bind.bind, Except.bind, hsub_nil] at hout
      exact substChain_cap_bound 0 eval flags chars hchar hstat hstat0 hstat1 mLen rescanCap
        rs es cur v hrest (fun x hx => hml x (by simp [hx])) (by cases rs <;> simp [RichSubstChain]) hvc hv out hout
    | succ d =>
      rcases hch with h0 | ⟨hpatSt, hwithSt, hsafe, hchRest⟩
      · cases h0
      · dsimp only at hpatSt hwithSt hsafe hchRest
        have hm : EvalModMatch (eval flags) ⟨nm, rawA⟩ ⟨nm, evalA⟩ :=
          ⟨rfl, mapM_except_length _ hmap, fun j a ha => mapM_except_getElem? _ j hmap a ha⟩
        have hpat_eq : evalA.headD [] = unescape 0 (rawA.headD []) := by
          apply staticUnescape_headD (depth := d + 1) hstat hm
          unfold staticUnescape; simp only [hpatSt, ↓reduceIte]
        have hwith_eq : evalA[1]?.getD [] = unescape 0 (rawA[1]?.getD []) := by
          cases h1 : rawA[1]? with
          | none =>
            have h1' : evalA[1]? = none := by rw [List.getElem?_eq_none_iff] at h1 ⊢; rw [hm.2.1]; exact h1
            simp [h1', unescape]
          | some a1 =>
            rw [h1] at hwithSt
            simp only [Option.getD_some] at hwithSt ⊢
            have hget := staticUnescape_eval (depth := d + 1) hstat hm h1
              (by unfold staticUnescape; simp only [hwithSt, ↓reduceIte]; rfl)
            simp [hget]
        have hev_pat : eval flags (evalA.headD []) = .ok (unescape 0 (rawA.headD [])) := by
          rw [hpat_eq]; exact hstat1 d rfl _ hpatSt
        have hev_with : eval flags (evalA[1]?.getD []) = .ok (unescape 0 (rawA[1]?.getD [])) := by
          rw [hwith_eq]; exact hstat1 d rfl _ hwithSt
        simp only [List.foldlM_cons, hev_pat, hev_with, Bind.bind, Except.bind] at hout
        obtain ⟨mid, hmid, hmid_len⟩ := Regex.regex_substitute_total_bound chars
          ((evalA[2]?.getD []).contains 105) (unescape 0 (rawA.headD [])) (unescape 0 (rawA[1]?.getD [])) v cur
          hchar hvc hsafe
        rw [hmid] at hout
        by_cases hemp : (unescape 0 (rawA.headD [])).isEmpty = true
        · simp only [hemp, ↓reduceIte] at hmid_len hchRest
          have hmid_eq : mid = v := by
            unfold Regex.substitute at hmid
            simp only [hemp, Bool.or_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hmid
            exact hmid.symm
          subst mid
          exact substChain_cap_bound (d + 1) eval flags chars hchar hstat hstat0 hstat1 mLen rescanCap
            rs es cur v hrest (fun x hx => hml x (by simp [hx])) hchRest hvc hv out hout
        · have hempf := bool_eq_false_of_ne_true hemp
          simp only [hempf, Bool.false_eq_true, ↓reduceIte] at hmid_len
          have hcur4096 : cur ≤ 4096 := by
            rcases hsafe with h | h
            · rw [hempf] at h; cases h
            · unfold Regex.regexPatternSafe at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
          have hwl : (unescape 0 (rawA[1]?.getD [])).length ≤ mLen := by
            cases h1 : rawA[1]? with
            | none => simp [unescape]
            | some a1 => exact Nat.le_trans (unescape_length_le 0 a1) (hml ⟨nm, rawA⟩ (by simp) a1 (List.mem_of_getElem? h1))
          have hsb_next : Regex.substituteBound cur (unescape 0 (rawA[1]?.getD [])).length
              ((unescape 0 (rawA[1]?.getD [])).contains 92) ≤ Regex.substituteBound 4096 mLen true :=
            Nat.le_trans (Regex.substituteBound_mono hcur4096)
              (Nat.le_trans (substituteBound_mono_rep 4096 hwl _) (substituteBound_mono_bool 4096 mLen _))
          obtain ⟨out', hout', _, hmax'⟩ := substChain_total_bound (d + 1) eval flags chars hchar hstat hstat0 hstat1
            mLen rs es _ mid hrest (fun x hx => hml x (by simp [hx])) hchRest
            (by simp only [hempf, Bool.false_eq_true, ↓reduceIte]; exact hmid_len)
          simp only [Bind.bind, Except.bind] at hout'
          dsimp only at hout
          rw [hout'] at hout; injection hout with heq; subst heq
          simp only [hempf, Bool.false_eq_true, ↓reduceIte] at hmax'
          omega

theorem postprocess_step {eval : Flags → Bytes → Result} {flags : Flags} {set : Settings}
    {base rval sval : Bytes} {widths : Widths} {chars : Tmuxspec.Find.CharacterTable}
    (hr : (match rescanFlags set flags with | none => Except.ok base | some next => eval next base) = .ok rval)
    (hs : set.substitutions.reverse.foldlM (fun value modifier => do
      let pattern ← eval flags (modifier.args.headD [])
      let withText ← eval flags (modifier.args[1]?.getD [])
      Regex.substitute chars ((modifier.args[2]?.getD []).contains 105) pattern withText value) rval = .ok sval) :
    postprocess eval flags set base widths chars =
    (do
      let value ← trim set.limit set.marker sval widths
      let value ← pad set.padding value widths
      let value := if set.has .byteLength then decimal (Int.ofNat value.length) else value
      if set.has .displayWidth then return decimal (Int.ofNat (← displayWidth value 0 widths))
      return value) := by
  unfold postprocess
  cases hrf : rescanFlags set flags with
  | none =>
    rw [hrf] at hr; injection hr with hEq; subst hEq
    simp only [Pure.pure, Except.pure, Bind.bind, Except.bind] at hs ⊢
    rw [hs]
  | some next =>
    rw [hrf] at hr
    simp only [Bind.bind, Except.bind, hr] at hs ⊢
    rw [hs]

theorem postprocess_tail_total_bound {widths : Widths}
    {set : Settings} {sh : ModShape} {sval : Bytes}
    {afterSubst substCap markerMax innerCap : Nat}
    {bounded : Bool} {hasRegex : Bool}
    (hLim : sh.hasLimit = false → set.limit = 0)
    (hPad : sh.hasPad = false → set.padding = 0)
    (hBL : set.has .byteLength = sh.hasByteLength)
    (hDW : set.has .displayWidth = sh.hasDisplayWidth)
    (hpadBound : set.padding.natAbs ≤ 10000)
    (hwid : (sh.hasLimit = true ∨ sh.hasPad = true ∨ sh.hasDisplayWidth = true) → ValidWidths widths)
    (hsval_len : (bounded = true ∨ hasRegex = true) → sval.length ≤ afterSubst ∧ sval.length ≤ substCap)
    (hmk_len : (bounded = true ∨ hasRegex = true) → set.marker.length ≤ markerMax ∧ set.marker.length ≤ innerCap) :
    ∃ out,
      (do
        let value ← trim set.limit set.marker sval widths
        let value ← pad set.padding value widths
        let value := if set.has .byteLength then decimal (Int.ofNat value.length) else value
        if set.has .displayWidth then return decimal (Int.ofNat (← displayWidth value 0 widths))
        return value) = .ok out ∧
      ((bounded = true ∨ hasRegex = true) →
        out.length ≤
          (let afterTrim := if sh.hasLimit then 2 * afterSubst + markerMax else afterSubst
           let afterPad := if sh.hasPad then afterTrim + 10000 else afterTrim
           let afterLen := if sh.hasByteLength then afterPad + 1 else afterPad
           if sh.hasDisplayWidth then 10 else afterLen) ∧
        out.length ≤ 2 * substCap + innerCap + 10001) := by
  have htrim_ok : ∃ tval,
      trim set.limit set.marker sval widths = .ok tval ∧
      ((bounded = true ∨ hasRegex = true) →
        tval.length ≤ (if sh.hasLimit then 2 * afterSubst + markerMax else afterSubst) ∧
        tval.length ≤ 2 * substCap + innerCap) := by
    by_cases hlim : sh.hasLimit = true
    · simp only [hlim, ↓reduceIte]
      obtain ⟨tval, htval, htlen⟩ := trim_total_bound (hwid (Or.inl hlim)) set.limit set.marker sval
      refine ⟨tval, htval, fun hbr => ?_⟩
      obtain ⟨hs1, hs2⟩ := hsval_len hbr
      obtain ⟨hm1, hm2⟩ := hmk_len hbr
      exact ⟨by omega, by omega⟩
    · have hlimf := bool_eq_false_of_ne_true hlim
      simp only [hlimf, Bool.false_eq_true, ↓reduceIte]
      rw [hLim hlimf]
      have htr0 : trim 0 set.marker sval widths = .ok sval := by unfold trim; simp [Pure.pure, Except.pure]
      refine ⟨sval, htr0, fun hbr => ?_⟩
      obtain ⟨hs1, hs2⟩ := hsval_len hbr
      exact ⟨hs1, by omega⟩
  obtain ⟨tval, htval, htval_len⟩ := htrim_ok
  simp only [htval, Bind.bind, Except.bind]
  have hpad_ok : ∃ pval,
      pad set.padding tval widths = .ok pval ∧
      ((bounded = true ∨ hasRegex = true) →
        pval.length ≤
          (let atrim := if sh.hasLimit then 2 * afterSubst + markerMax else afterSubst
           if sh.hasPad then atrim + 10000 else atrim) ∧
        pval.length ≤ 2 * substCap + innerCap + 10000) := by
    by_cases hpd : sh.hasPad = true
    · simp only [hpd, ↓reduceIte]
      obtain ⟨pval, hpval, hplen⟩ := pad_total_bound (hwid (Or.inr (Or.inl hpd))) set.padding tval
      refine ⟨pval, hpval, fun hbr => ?_⟩
      obtain ⟨ht1, ht2⟩ := htval_len hbr
      exact ⟨by omega, by omega⟩
    · have hpdf := bool_eq_false_of_ne_true hpd
      simp only [hpdf, Bool.false_eq_true, ↓reduceIte]
      rw [hPad hpdf]
      have hpd0 : pad 0 tval widths = .ok tval := by unfold pad; simp [Pure.pure, Except.pure]
      refine ⟨tval, hpd0, fun hbr => ?_⟩
      obtain ⟨ht1, ht2⟩ := htval_len hbr
      exact ⟨ht1, by omega⟩
  obtain ⟨pval, hpval, hpval_len⟩ := hpad_ok
  simp only [hpval]
  rw [hBL, hDW]
  let lval := if sh.hasByteLength then decimal (Int.ofNat pval.length) else pval
  have hlval_len : (bounded = true ∨ hasRegex = true) →
      lval.length ≤
        (let atrim := if sh.hasLimit then 2 * afterSubst + markerMax else afterSubst
         let apad := if sh.hasPad then atrim + 10000 else atrim
         if sh.hasByteLength then apad + 1 else apad) ∧
      lval.length ≤ 2 * substCap + innerCap + 10001 := by
    intro hbr
    obtain ⟨hp1, hp2⟩ := hpval_len hbr
    dsimp only [lval] at hp1 ⊢
    by_cases hbl : sh.hasByteLength = true
    · simp only [hbl, ↓reduceIte]
      have hdl := decimal_nat_length_le pval.length
      exact ⟨by omega, by omega⟩
    · have hblf := bool_eq_false_of_ne_true hbl
      simp only [hblf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hp1, by omega⟩
  by_cases hdw : sh.hasDisplayWidth = true
  · simp only [hdw, ↓reduceIte]
    obtain ⟨w, hw_eq, _, hw_lt⟩ := displayWidth_total_le (hwid (Or.inr (Or.inr hdw))) lval 0
    dsimp only [lval] at hw_eq
    simp only [hw_eq, Pure.pure, Except.pure]
    refine ⟨decimal (Int.ofNat w), rfl, fun _ => ?_⟩
    have h10 : (decimal (Int.ofNat w)).length ≤ 10 := decimal_u32_length_le (by omega)
    exact ⟨h10, by omega⟩
  · have hdwf := bool_eq_false_of_ne_true hdw
    simp only [hdwf, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
    exact ⟨lval, rfl, hlval_len⟩

theorem expandAt_rich_core (caps : Caps) (sources : Given σ) (name : Bytes → Prop)
    (maxObs maxLoop : Nat) (bounded : Bool) :
    ∀ depth scope locals flags ancestors input,
      RichAvailable caps sources scope locals name maxObs maxLoop depth →
      RichFormat caps flags name maxObs maxLoop ancestors depth input →
      ((bounded = true ∨ caps.regex = true) → RichBounded caps sources scope locals name maxObs maxLoop) →
      ∃ out, expandAt sources depth scope locals flags ancestors input = .ok out ∧
        ((bounded = true ∨ caps.regex = true) →
          out.length ≤ exprBound maxObs maxLoop flags depth input ∧
          out.length ≤ richLengthBound maxObs maxLoop depth input.length)
  | 0, _, _, _, _, _, _, _, _ => ⟨[], rfl, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | depth + 1, scope, locals, flags, ancestors, input, hav, hfmt, hbd => by
    obtain ⟨htime, keys, hsk, hkeys⟩ := hfmt
    have hav_down := richAvailable_down (Nat.le_succ depth) hav
    have hrec_self : ∀ f s, RichFormat caps f name maxObs maxLoop ancestors depth s →
        ∃ out, expandAt sources depth scope locals f ancestors s = .ok out ∧
          ((bounded = true ∨ caps.regex = true) →
            out.length ≤ exprBound maxObs maxLoop f depth s ∧
            out.length ≤ richLengthBound maxObs maxLoop depth s.length) :=
      fun f s hs => expandAt_rich_core caps sources name maxObs maxLoop bounded
        depth scope locals f ancestors s hav_down hs hbd
    have hstat : ∀ f raw u, staticUnescape depth f raw = some u →
        expandAt sources depth scope locals f ancestors (unescape 0 raw) = .ok u :=
      fun f raw u hu => staticUnescape_expandAt sources depth scope locals f ancestors raw u hu
    let innerB := richLengthBound maxObs maxLoop depth
    let mLen := max 12 input.length
    let baseCap := max (max (max (max mLen 65536) (64 * maxObs + 147)) (maxLoop * innerB mLen)) (22 * innerB mLen)
    let rescanCap := max (max (2 * baseCap) 8191) (innerB maxObs)
    let substCap := max rescanCap (Regex.substituteBound 4096 mLen true)
    let keyCap := 2 * substCap + innerB mLen + 10001
    have hkey_ok : ∀ key ∈ keys,
        let (mods, body) := (parseModifiersSyntax key).2.getD ([], key)
        let sh := mods.foldl (collectShape depth flags) {}
        ∃ val, replace sources (expandAt sources depth) scope locals flags ancestors key = .ok val ∧
          ((bounded = true ∨ caps.regex = true) →
            val.elim 0 List.length ≤
              keyPostBound maxObs maxLoop flags depth (fun f s => exprBound maxObs maxLoop f depth s) sh body ∧
            val.elim 0 List.length ≤ keyCap) := by
      intro key hmem
      let mods := ((parseModifiersSyntax key).2.getD ([], key)).1
      let body := ((parseModifiersSyntax key).2.getD ([], key)).2
      let sh := mods.foldl (collectShape depth flags) {}
      have hkey_spec := hkeys key hmem
      have hargs : ∀ m ∈ (parseModifiersSyntax key).1, ∀ a ∈ m.args,
          RichFormat caps flags name maxObs maxLoop ancestors depth (unescape 0 a) := hkey_spec.1
      have hbody_spec : RichKeyBody caps flags name maxObs maxLoop ancestors depth
          (fun f anc s => RichFormat caps f name maxObs maxLoop anc depth s) sh body := hkey_spec.2
      obtain ⟨hbaseProp, hrescanProp, hsubstProp, hwidProp⟩ := hbody_spec
      have hkey_len : key.length ≤ mLen := by
        have hst := (scanKeys_stats flags (cString input) none keys hsk).2 key hmem
        have hcl := cString_length_le input
        dsimp only [mLen]; omega
      have hpm_len := parseModifiersSyntax_length_le key
      have hpm_args : ∀ m ∈ (parseModifiersSyntax key).1, ∀ a ∈ m.args,
          ∃ v, expandAt sources depth scope locals flags ancestors (unescape 0 a) = .ok v :=
        fun m hm a ha => let ⟨v, hv, _⟩ := hrec_self flags _ (hargs m hm a ha); ⟨v, hv⟩
      have hpm := parseModifiers_of_syntax (expandAt sources depth scope locals flags ancestors) key hpm_args
      have hmods_eval : ∃ mods',
          parseModifiers (expandAt sources depth scope locals flags ancestors) key =
            .ok ((parseModifiersSyntax key).2.map fun (_, b) => (mods', b)) ∧
          EvalModList (expandAt sources depth scope locals flags ancestors)
            ((parseModifiersSyntax key).2.getD ([], key)).1 mods' := by
        cases h2 : (parseModifiersSyntax key).2 with
        | none =>
          rw [h2] at hpm
          exact ⟨[], hpm, .nil⟩
        | some pair =>
          obtain ⟨mods1, body1⟩ := pair
          rw [h2] at hpm
          obtain ⟨mods', hpm', hev⟩ := hpm
          exact ⟨mods', hpm', hev⟩
      obtain ⟨mods', hpm_eq, hevMods⟩ := hmods_eval
      have hbody_len : body.length ≤ mLen := by
        dsimp only [body]
        cases h2 : (parseModifiersSyntax key).2 with
        | none => exact hkey_len
        | some pair =>
          obtain ⟨ms, b⟩ := pair
          exact Nat.le_trans (hpm_len.2 ms b h2) hkey_len
      have hmods_sub : ∀ m ∈ mods, m ∈ (parseModifiersSyntax key).1 := by
        intro m hm
        dsimp only [mods] at hm
        cases h2 : (parseModifiersSyntax key).2 with
        | none => rw [h2] at hm; cases hm
        | some pair =>
          obtain ⟨ms, b⟩ := pair
          rw [h2] at hm
          rw [parseModifiersSyntax_sub key ms b h2]
          exact hm
      have hmods_len : ∀ m ∈ mods, ∀ a ∈ m.args, a.length ≤ mLen :=
        fun m hm a ha => Nat.le_trans (hpm_len.1 m (hmods_sub m hm) a ha) hkey_len
      let evalMods := if (parseModifiersSyntax key).2.isSome then mods' else []
      have hevEvalMods : EvalModList (expandAt sources depth scope locals flags ancestors) mods evalMods := by
        dsimp only [mods, evalMods]
        cases h2 : (parseModifiersSyntax key).2 with
        | none => exact .nil
        | some pair => rw [h2] at hevMods; exact hevMods
      let set := evalMods.foldl collect {}
      have hsh : ShapeSound (expandAt sources depth scope locals flags ancestors) sh set :=
        collectShape_sound (hstat flags) hevEvalMods
      have hrep_eq :
          replace sources (expandAt sources depth) scope locals flags ancestors key =
          (do
            let some base ← baseValue sources (expandAt sources depth) scope locals flags ancestors set body
              | return none
            return some (← postprocess (fun mode => expandAt sources depth scope locals mode ancestors)
              flags set base sources.width sources.characters)) := by
        unfold replace
        rw [hpm_eq]
        cases h2 : (parseModifiersSyntax key).2 with
        | none =>
          simp only [h2, body, set, evalMods, Option.map_none, Option.getD_none, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
          rfl
        | some pair =>
          obtain ⟨ms, b⟩ := pair
          simp only [h2, body, set, evalMods, Option.map_some, Option.getD_some, Option.isSome_some,
            ↓reduceIte, Bind.bind, Except.bind]
          rfl
      rw [hrep_eq]
      have hmarkers_ok : ∀ a ∈ sh.limitMarkers,
          RichFormat caps flags name maxObs maxLoop ancestors depth a ∧ a.length ≤ mLen :=
        collectShape_limitMarkers depth flags
          (fun a => RichFormat caps flags name maxObs maxLoop ancestors depth a ∧ a.length ≤ mLen)
          mods {}
          (fun m hm arg harg =>
            ⟨hargs m (hmods_sub m hm) arg harg,
             Nat.le_trans (unescape_length_le 0 arg) (hmods_len m hm arg harg)⟩)
          (fun _ h => by cases h)
      have hsubs_len : ∀ m ∈ sh.substitutions, ∀ a ∈ m.args, a.length ≤ mLen :=
        collectShape_substitutions depth flags (fun m => ∀ a ∈ m.args, a.length ≤ mLen)
          mods {} hmods_len (fun _ h => by cases h)
      have timeModifiers : sh.timeModifiers.Sound set := by
        apply collectShape_time_sound (hstat flags) hevEvalMods
        exact ⟨fun _ => rfl, fun _ equal => (Option.some.inj equal)⟩
      have htime_obs : ∀ k, name k → RichTimeLookup caps sh → sh.hasTime = true →
          let value := sources.lookup scope .withoutEnvironment locals k
          (∀ reason, value ≠ .outside reason) ∧
          (sh.timeSafeWithoutZone = true ∨ ∃ zone, sources.timestampZone set value = some zone ∧
            (cString zone.abbreviation).contains 35 = false ∧ TimeRenderFits set value zone) := by
        intro k hk htok ht
        rcases htok ht with ⟨safe, diff⟩ | ⟨calendar, admitted⟩
        · exact ⟨hav.2.2.1 diff scope locals .refl k hk, Or.inl safe⟩
        · have enabled : caps.time = true ∨ caps.timestamp = true := calendar.imp id And.left
          have pretty : caps.time = true ∨ set.has .prettyTime = false :=
            calendar.imp id (fun h => timeModifiers.1 h.2)
          have formats : ∀ format, set.customTime = some format →
              caps.timeFormats.all (·.contains format) = true := by
            intro format custom
            apply admitted
            cases shape : sh.timeModifiers.custom with
            | none => rfl
            | some known =>
              have equal := (timeModifiers.2 known shape).symm.trans custom
              simp [equal]
          obtain ⟨lookup, zone⟩ := hav.2.2.2.2.2.2.2.2.2 enabled scope locals .refl k hk set pretty formats
          exact ⟨lookup, Or.inr zone⟩
      have htime_bound : ∀ k, name k → RichTimeLookup caps sh → sh.hasTime = true →
          (∀ reason, sources.lookup scope .withoutEnvironment locals k ≠ .outside reason) ∧
          (sh.timeSafeWithoutZone = true ∨ ∃ zone,
            sources.timestampZone set (sources.lookup scope .withoutEnvironment locals k) = some zone ∧
            TimeRenderFits set (sources.lookup scope .withoutEnvironment locals k) zone) := by
        intro k hk htok ht
        obtain ⟨available, ready⟩ := htime_obs k hk htok ht
        exact ⟨available, ready.imp id (fun ⟨zone, known, _, fits⟩ => ⟨zone, known, fits⟩)⟩
      let BasePost (bOpt : Option Bytes) : Prop :=
        ∀ base, bOpt = some base →
          ((bounded = true ∨ caps.regex = true) →
            base.length ≤ keyBaseBound maxObs maxLoop depth flags (fun f s => exprBound maxObs maxLoop f depth s) sh body ∧
            base.length ≤ baseCap) ∧
          (baseGuaranteedHashFree depth flags sh body = true → base.contains 35 = false) ∧
          (sh.hasLiteral = true → sh.maybeI = false → sh.hasAnimate = false → base = unescape 0 body) ∧
          (sh.hasAnimate = true → sh.maybeI = false →
            base = [] ∨ base ∈ body.splitOn 44) ∧
          (sh.hasCharacter = true → sh.maybeI = false → sh.hasAnimate = false → sh.hasLiteral = false →
            base.length ≤ 1) ∧
          (sh.hasQuoteStyleStatic = true → sh.maybeQuoteArg = false → sh.hasTime = false →
            isPureLookupBase sh body = true → sh.maybeI = false →
            ∃ raw, base = quoteStyle raw ∧ raw.length ≤ base.length) ∧
          (isPlainLookupOrI sh body = true →
            (∃ q, base = cString (sources.clientQuery scope q body)) ∨
            (name body ∧ base = valueText (sources.lookup scope .ordinary locals body)))
      have hbase_ok : ∃ bOpt,
          baseValue sources (expandAt sources depth) scope locals flags ancestors set body = .ok bOpt ∧
          BasePost bOpt := by
        have hsh0 := hsh
        obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
          hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
          hBas, hDir, hQ, hQst, hQa⟩ := hsh
        have hbaseB_eq_I : ∀ {b : Bool} (c : Nat), c ≤ (if b then max c maxObs else c) := by
          intro b c; cases b <;> simp <;> omega
        have hbaseB_eq_N : ∀ {b : Bool} (c : Nat), c ≤ (if b then max c 1 else c) := by
          intro b c; cases b <;> simp <;> omega
        unfold baseValue
        by_cases hIset : (set.has .capability || set.has .feature || set.has .clientEnvironment) = true
        · simp only [hIset, ↓reduceIte]
          have hmayI : sh.maybeI = true := hMayI hIset
          refine ⟨some _, rfl, fun base heq => ?_⟩
          injection heq with hbEq; subst hbEq
          refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hmayI] at hgf),
            fun _ hmi _ => (by rw [hmayI] at hmi; cases hmi),
            fun _ hmi => (by rw [hmayI] at hmi; cases hmi),
            fun _ hmi _ _ => (by rw [hmayI] at hmi; cases hmi),
            fun _ _ _ _ hmi => (by rw [hmayI] at hmi; cases hmi),
            fun _ => Or.inl ⟨_, rfl⟩⟩
          have hqlen := (hbd hbr).2.1 scope locals .refl
            (if set.has .clientEnvironment then .environment else if set.has .feature then .feature else .capability) body
          refine ⟨?_, by dsimp only [baseCap]; omega⟩
          unfold keyBaseBound
          dsimp only
          by_cases hdi : sh.hasI = true
          · simp only [hdi, ↓reduceIte, Bool.not_true, Bool.and_false]
            exact Nat.le_trans hqlen (hbaseB_eq_N _)
          · have hdif := bool_eq_false_of_ne_true hdi
            simp only [hdif, hmayI, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
            exact Nat.le_trans hqlen (Nat.le_trans (Nat.le_max_right _ _) (hbaseB_eq_N _))
        · have hIsetf := bool_eq_false_of_ne_true hIset
          have hshIf : sh.hasI = false := by
            cases h : sh.hasI with
            | false => rfl
            | true => rw [hDefI h] at hIsetf; exact Bool.noConfusion hIsetf
          simp only [hIsetf, Bool.false_eq_true, ↓reduceIte]
          simp only [hshIf, Bool.false_eq_true, ↓reduceIte] at hbaseProp
          rw [hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv]
          by_cases hA : sh.hasAnimate = true
          · simp only [hA, ↓reduceIte]
            refine ⟨some _, rfl, fun base heq => ?_⟩
            injection heq with hbEq; subst hbEq
            refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hA] at hgf),
              fun _ _ ha => (by rw [hA] at ha; cases ha),
              fun _ _ => by
                unfold cycle
                split
                · exact Or.inl rfl
                · dsimp only
                  cases hget : (body.splitOn 44)[((sources.originMs % 18446744073709551616) / (set.cycleStep * 100) % (body.splitOn 44).length)]? with
                  | none => exact Or.inl (by simp)
                  | some f => exact Or.inr (by simp; exact List.mem_of_getElem? hget),
              fun _ _ ha _ => (by rw [hA] at ha; cases ha),
              fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hA] at hp,
              fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hA] at hp⟩
            have hcl := cycle_length_le sources flags set.cycleStep body
            refine ⟨?_, by dsimp only [baseCap]; omega⟩
            unfold keyBaseBound; simp only [hshIf, hA, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans hcl (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
          · have hAf := bool_eq_false_of_ne_true hA
            simp only [hAf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
            by_cases hL : sh.hasLiteral = true
            · simp only [hL, ↓reduceIte]
              refine ⟨some _, rfl, fun base heq => ?_⟩
              injection heq with hbEq; subst hbEq
              refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hL] at hgf),
                fun _ _ _ => rfl,
                fun ha _ => (by rw [hAf] at ha; cases ha),
                fun _ _ _ hl => (by rw [hL] at hl; cases hl),
                fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hL] at hp,
                fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hL] at hp⟩
              have hul := unescape_length_le 0 body
              refine ⟨?_, by dsimp only [baseCap]; omega⟩
              unfold keyBaseBound; simp only [hshIf, hAf, hL, Bool.false_eq_true, ↓reduceIte]
              exact Nat.le_trans (Nat.le_refl _) (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
            · have hLf := bool_eq_false_of_ne_true hL
              simp only [hLf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
              by_cases hCh : sh.hasCharacter = true
              · simp only [hCh, ↓reduceIte] at hbaseProp ⊢
                obtain ⟨tv, htv, _⟩ := hrec_self flags body hbaseProp
                simp only [htv, Bind.bind, Except.bind, Pure.pure, Except.pure]
                refine ⟨some _, rfl, fun base heq => ?_⟩
                injection heq with hbEq; subst hbEq
                have hlen1 : (((number tv 32 126).map fun n => [n.toNat.toUInt8]).getD []).length ≤ 1 := by
                  cases number tv 32 126 <;> simp
                refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                  fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hCh] at hgf),
                  fun hl _ _ => (by rw [hLf] at hl; cases hl),
                  fun ha _ => (by rw [hAf] at ha; cases ha),
                  fun _ _ _ _ => hlen1,
                  fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hCh] at hp,
                  fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hCh] at hp⟩
                unfold keyBaseBound; simp only [hshIf, hAf, hLf, hCh, Bool.false_eq_true, ↓reduceIte]
                exact Nat.le_trans hlen1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
              · have hChf := bool_eq_false_of_ne_true hCh
                simp only [hChf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                by_cases hCo : sh.hasColour = true
                · simp only [hCo, ↓reduceIte] at hbaseProp ⊢
                  obtain ⟨tv, htv, _⟩ := hrec_self flags body hbaseProp
                  simp only [htv, Bind.bind, Except.bind]
                  by_cases hfb : (set.has .foreground || set.has .background) = true
                  · simp only [hfb, ↓reduceIte, Pure.pure, Except.pure]
                    refine ⟨some _, rfl, fun base heq => ?_⟩
                    injection heq with hbEq; subst hbEq
                    have h32 := toSgr_length_le (sources.themeColour scope) (set.has .background) tv
                    refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                      fun _ => toSgr_no_hash _ _ _,
                      fun hl _ _ => (by rw [hLf] at hl; cases hl),
                      fun ha _ => (by rw [hAf] at ha; cases ha),
                      fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                      fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hCo] at hp,
                      fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hCo] at hp⟩
                    unfold keyBaseBound; simp only [hshIf, hAf, hLf, hChf, hCo, Bool.false_eq_true, ↓reduceIte]
                    exact Nat.le_trans h32 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                  · have hfbf := bool_eq_false_of_ne_true hfb
                    simp only [hfbf, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
                    refine ⟨some _, rfl, fun base heq => ?_⟩
                    injection heq with hbEq; subst hbEq
                    have h32 : ((Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames tv).map forceRgb |>.getD []).length ≤ 32 := by
                      cases Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames tv with
                      | none => simp
                      | some c => have := forceRgb_length_le c; simp; omega
                    have hnh : ((Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames tv).map forceRgb |>.getD []).contains 35 = false := by
                      cases Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames tv with
                      | none => rfl
                      | some c => exact forceRgb_no_hash c
                    refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                      fun _ => hnh,
                      fun hl _ _ => (by rw [hLf] at hl; cases hl),
                      fun ha _ => (by rw [hAf] at ha; cases ha),
                      fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                      fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hCo] at hp,
                      fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hCo] at hp⟩
                    unfold keyBaseBound; simp only [hshIf, hAf, hLf, hChf, hCo, Bool.false_eq_true, ↓reduceIte]
                    exact Nat.le_trans h32 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                · have hCof := bool_eq_false_of_ne_true hCo
                  simp only [hCof, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                  have hloop_helper : ∀ (kind : LoopKind) (hloops : caps.loops = true)
                      (hnore : kind.sortScratch = true → ancestors.contains kind = false)
                      (hnorm : RichFormat caps flags name maxObs maxLoop (kind :: ancestors) depth
                        ((if kind.activeTemplate then choose body else none).getD (body, body)).1)
                      (hact : RichFormat caps flags name maxObs maxLoop (kind :: ancestors) depth
                        ((if kind.activeTemplate then choose body else none).getD (body, body)).2),
                      ∃ bOpt, expandLoop sources (expandAt sources depth) scope flags ancestors set kind body = .ok bOpt ∧
                        ∀ base, bOpt = some base →
                          (bounded = true ∨ caps.regex = true) →
                          let pair := (if kind.activeTemplate then choose body else none).getD (body, body)
                          base.length ≤ maxLoop * max (exprBound maxObs maxLoop flags depth pair.1)
                            (exprBound maxObs maxLoop flags depth pair.2) ∧
                          base.length ≤ maxLoop * innerB mLen := by
                    intro kind hloops hnore hnorm hact
                    unfold expandLoop
                    split
                    · exact ⟨none, rfl, fun _ h => nomatch h⟩
                    · rename_i hng1
                      split
                      · exact ⟨some [], rfl, fun _ h _ => by injection h with he; subst he; exact ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
                      · rename_i hng2
                        split
                        · exact ⟨some [], rfl, fun _ h _ => by injection h with he; subst he; exact ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
                        · rename_i hng3
                          split
                          · exact ⟨some [], rfl, fun _ h _ => by injection h with he; subst he; exact ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
                          · rename_i hng4
                            have henabled : loopEnabled sources scope kind = true :=
                              loopEnabled_of_guards hng1 hng2 hng3 hng4
                            have hno_re : (kind.sortScratch && ancestors.contains kind) = false := by
                              cases hss : kind.sortScratch with
                              | false => rfl
                              | true => simp only [hnore hss, Bool.true_and]
                            simp only [hno_re, Bool.false_eq_true, ↓reduceIte]
                            have herr := hav.2.2.2.2.2.2.1 hloops scope locals .refl kind set.sort henabled
                            simp only [herr]
                            let pair := (if kind.activeTemplate then choose body else none).getD (body, body)
                            have hpair_len : pair.1.length ≤ mLen ∧ pair.2.length ≤ mLen := by
                              dsimp only [pair]
                              cases kind.activeTemplate with
                              | false => exact ⟨hbody_len, hbody_len⟩
                              | true =>
                                cases hch : choose body with
                                | none => exact ⟨hbody_len, hbody_len⟩
                                | some p =>
                                  have hc := choose_length_le body p.1 p.2 hch
                                  exact ⟨Nat.le_trans hc.1 hbody_len, Nat.le_trans hc.2 hbody_len⟩
                            let rows := (sources.loopRows scope kind set.sort).toArray
                            have hrow_ok : ∀ x ∈ rows.toList.zipIdx,
                                ∃ v, expandAt sources depth x.1.scope (rowLocals kind rows x.2 ++ x.1.entries) flags (kind :: ancestors)
                                  (if x.1.current then pair.2 else pair.1) = .ok v ∧
                                  ((bounded = true ∨ caps.regex = true) →
                                    v.length ≤ max (exprBound maxObs maxLoop flags depth pair.1)
                                      (exprBound maxObs maxLoop flags depth pair.2) ∧
                                    v.length ≤ innerB mLen) := by
                              intro x hx
                              have hstep : RichReachable sources caps.loops scope locals
                                  x.1.scope (rowLocals kind rows x.2 ++ x.1.entries) :=
                                RichReachable.step kind set.sort hloops .refl henabled hx
                              have hav_row := richAvailable_loop (Nat.le_succ depth) hstep hav
                              have hbd_row : (bounded = true ∨ caps.regex = true) →
                                  RichBounded caps sources x.1.scope (rowLocals kind rows x.2 ++ x.1.entries) name maxObs maxLoop :=
                                fun hbr => richBounded_loop hstep (hbd hbr)
                              cases x.1.current with
                              | false =>
                                obtain ⟨v, hv, hvb⟩ := expandAt_rich_core caps sources name maxObs maxLoop bounded
                                  depth x.1.scope (rowLocals kind rows x.2 ++ x.1.entries) flags (kind :: ancestors) pair.1
                                  hav_row hnorm hbd_row
                                exact ⟨v, hv, fun hbr =>
                                  ⟨Nat.le_trans (hvb hbr).1 (Nat.le_max_left _ _),
                                   Nat.le_trans (hvb hbr).2 (richLengthBound_mono maxObs maxLoop depth hpair_len.1)⟩⟩
                              | true =>
                                obtain ⟨v, hv, hvb⟩ := expandAt_rich_core caps sources name maxObs maxLoop bounded
                                  depth x.1.scope (rowLocals kind rows x.2 ++ x.1.entries) flags (kind :: ancestors) pair.2
                                  hav_row hact hbd_row
                                exact ⟨v, hv, fun hbr =>
                                  ⟨Nat.le_trans (hvb hbr).1 (Nat.le_max_right _ _),
                                   Nat.le_trans (hvb hbr).2 (richLengthBound_mono maxObs maxLoop depth hpair_len.2)⟩⟩
                            have hmap : ∃ vs,
                                (rows.toList.zipIdx.mapM fun x =>
                                  expandAt sources depth x.1.scope (rowLocals kind rows x.2 ++ x.1.entries) flags (kind :: ancestors)
                                    (if x.1.current then pair.2 else pair.1)) = .ok vs ∧
                                ((bounded = true ∨ caps.regex = true) →
                                  vs.flatten.length ≤ rows.toList.zipIdx.length *
                                    max (exprBound maxObs maxLoop flags depth pair.1)
                                      (exprBound maxObs maxLoop flags depth pair.2) ∧
                                  vs.flatten.length ≤ rows.toList.zipIdx.length * innerB mLen) := by
                              by_cases hbr : bounded = true ∨ caps.regex = true
                              · obtain ⟨vs, hvs, hb1, hb2⟩ := mapM_loop_total_bound _
                                  (max (exprBound maxObs maxLoop flags depth pair.1) (exprBound maxObs maxLoop flags depth pair.2))
                                  (innerB mLen) rows.toList.zipIdx
                                  (fun x hx => let ⟨v, hv, hb⟩ := hrow_ok x hx; ⟨v, hv, (hb hbr).1, (hb hbr).2⟩)
                                exact ⟨vs, hvs, fun _ => ⟨hb1, hb2⟩⟩
                              · obtain ⟨vs, hvs⟩ := mapM_except_of_forall _ rows.toList.zipIdx
                                  (fun x hx => let ⟨v, hv, _⟩ := hrow_ok x hx; ⟨v, hv⟩)
                                exact ⟨vs, hvs, fun h => absurd h hbr⟩
                            obtain ⟨vs, hvs, hvlen⟩ := hmap
                            refine ⟨some vs.flatten, by simp [rows, pair, hvs, Bind.bind, Except.bind, Pure.pure, Except.pure],
                              fun base heq hbr => ?_⟩
                            injection heq with hbEq; subst hbEq
                            have hrl : rows.toList.zipIdx.length ≤ maxLoop := by
                              simpa [rows] using (hbd hbr).2.2 hloops scope locals .refl kind set.sort henabled
                            obtain ⟨h1, h2⟩ := hvlen hbr
                            exact ⟨Nat.le_trans h1 (Nat.mul_le_mul_right _ hrl),
                                   Nat.le_trans h2 (Nat.mul_le_mul_right _ hrl)⟩
                  by_cases hS : sh.hasSessions = true
                  · simp only [hS, ↓reduceIte] at hbaseProp ⊢
                    obtain ⟨hloops, hnoanc, hnorm, hact⟩ := hbaseProp
                    obtain ⟨bOpt, hbOpt, hblen⟩ := hloop_helper .sessions hloops (fun _ => hnoanc) hnorm hact
                    refine ⟨bOpt, hbOpt, fun base heq => ?_⟩
                    refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hCof, hS] at hgf),
                      fun hl _ _ => (by rw [hLf] at hl; cases hl),
                      fun ha _ => (by rw [hAf] at ha; cases ha),
                      fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                      fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hS] at hp,
                      fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hS] at hp⟩
                    obtain ⟨h1, h2⟩ := hblen base heq hbr
                    refine ⟨?_, by dsimp only [baseCap]; omega⟩
                    unfold keyBaseBound
                    simp only [hshIf, hAf, hLf, hChf, hCof, hS, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
                    exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                  · have hSf := bool_eq_false_of_ne_true hS
                    simp only [hSf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                    by_cases hW : sh.hasWindows = true
                    · simp only [hW, ↓reduceIte] at hbaseProp ⊢
                      obtain ⟨hloops, hnoanc, hnorm, hact⟩ := hbaseProp
                      obtain ⟨bOpt, hbOpt, hblen⟩ := hloop_helper .windows hloops (fun _ => hnoanc) hnorm hact
                      refine ⟨bOpt, hbOpt, fun base heq => ?_⟩
                      refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hCof, hW] at hgf),
                        fun hl _ _ => (by rw [hLf] at hl; cases hl),
                        fun ha _ => (by rw [hAf] at ha; cases ha),
                        fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                        fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hW] at hp,
                        fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hW] at hp⟩
                      obtain ⟨h1, h2⟩ := hblen base heq hbr
                      refine ⟨?_, by dsimp only [baseCap]; omega⟩
                      unfold keyBaseBound
                      simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hW, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
                      exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                    · have hWf := bool_eq_false_of_ne_true hW
                      simp only [hWf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                      by_cases hP : sh.hasPanes = true
                      · simp only [hP, ↓reduceIte] at hbaseProp ⊢
                        obtain ⟨hloops, hnoanc, hnorm, hact⟩ := hbaseProp
                        obtain ⟨bOpt, hbOpt, hblen⟩ := hloop_helper .panes hloops (fun _ => hnoanc) hnorm hact
                        refine ⟨bOpt, hbOpt, fun base heq => ?_⟩
                        refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hCof, hP] at hgf),
                          fun hl _ _ => (by rw [hLf] at hl; cases hl),
                          fun ha _ => (by rw [hAf] at ha; cases ha),
                          fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                          fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hP] at hp,
                          fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hP] at hp⟩
                        obtain ⟨h1, h2⟩ := hblen base heq hbr
                        refine ⟨?_, by dsimp only [baseCap]; omega⟩
                        unfold keyBaseBound
                        simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hP, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                        exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                      · have hPf := bool_eq_false_of_ne_true hP
                        simp only [hPf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                        by_cases hCl : sh.hasClients = true
                        · simp only [hCl, ↓reduceIte] at hbaseProp ⊢
                          obtain ⟨hloops, hnoanc, hbody_fmt⟩ := hbaseProp
                          obtain ⟨bOpt, hbOpt, hblen⟩ := hloop_helper .clients hloops (fun _ => hnoanc) hbody_fmt hbody_fmt
                          refine ⟨bOpt, hbOpt, fun base heq => ?_⟩
                          refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hCof, hCl] at hgf),
                            fun hl _ _ => (by rw [hLf] at hl; cases hl),
                            fun ha _ => (by rw [hAf] at ha; cases ha),
                            fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                            fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hCl] at hp,
                            fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hCl] at hp⟩
                          obtain ⟨h1, h2⟩ := hblen base heq hbr
                          simp only [LoopKind.activeTemplate, Bool.false_eq_true, ↓reduceIte, Option.getD_none, Nat.max_self] at h1
                          refine ⟨?_, by dsimp only [baseCap]; omega⟩
                          unfold keyBaseBound
                          simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hCl, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
                          exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                        · have hClf := bool_eq_false_of_ne_true hCl
                          simp only [hClf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                          by_cases hO : sh.hasOptions = true
                          · simp only [hO, ↓reduceIte] at hbaseProp ⊢
                            obtain ⟨hloops, hbody_fmt⟩ := hbaseProp
                            cases hos : optionScope set.loopFlags with
                            | none =>
                              refine ⟨some [], rfl, fun base heq => ?_⟩
                              injection heq with hbEq; subst hbEq
                              exact ⟨fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => rfl,
                                fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                fun ha _ => (by rw [hAf] at ha; cases ha),
                                fun _ _ _ _ => Nat.zero_le _,
                                fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hO] at hp,
                                fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hO] at hp⟩
                            | some sel =>
                              have hbody_fmt' : RichFormat caps flags name maxObs maxLoop (.options sel :: ancestors) depth body :=
                                richFormat_ancestors_congr caps name maxObs maxLoop depth flags ancestors (.options sel :: ancestors) body
                                  (fun k hk => by
                                    have hne : k ≠ .options sel := by cases k <;> simp [LoopKind.sortScratch] at hk ⊢
                                    simp only [List.contains_cons, beq_false_of_ne hne, Bool.false_or]) hbody_fmt
                              obtain ⟨bOpt, hbOpt, hblen⟩ := hloop_helper (.options sel) hloops (fun h => by cases h) hbody_fmt' hbody_fmt'
                              refine ⟨bOpt, hbOpt, fun base heq => ?_⟩
                              refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hCof, hO] at hgf),
                                fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                fun ha _ => (by rw [hAf] at ha; cases ha),
                                fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hO] at hp,
                                fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hO] at hp⟩
                              obtain ⟨h1, h2⟩ := hblen base heq hbr
                              simp only [LoopKind.activeTemplate, Bool.false_eq_true, ↓reduceIte, Option.getD_none, Nat.max_self] at h1
                              refine ⟨?_, by dsimp only [baseCap]; omega⟩
                              unfold keyBaseBound
                              simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hO, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
                              exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                          · have hOf := bool_eq_false_of_ne_true hO
                            simp only [hOf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                            by_cases hE : sh.hasEnvironment = true
                            · simp only [hE, ↓reduceIte] at hbaseProp ⊢
                              obtain ⟨hloops, hbody_fmt⟩ := hbaseProp
                              cases hes : environmentScope set.loopFlags with
                              | none =>
                                refine ⟨some [], rfl, fun base heq => ?_⟩
                                injection heq with hbEq; subst hbEq
                                exact ⟨fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => rfl,
                                  fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                  fun ha _ => (by rw [hAf] at ha; cases ha),
                                  fun _ _ _ _ => Nat.zero_le _,
                                  fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hE] at hp,
                                  fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hE] at hp⟩
                              | some sel =>
                                have hbody_fmt' : RichFormat caps flags name maxObs maxLoop (.environment sel :: ancestors) depth body :=
                                  richFormat_ancestors_congr caps name maxObs maxLoop depth flags ancestors (.environment sel :: ancestors) body
                                    (fun k hk => by
                                      have hne : k ≠ .environment sel := by cases k <;> simp [LoopKind.sortScratch] at hk ⊢
                                      simp only [List.contains_cons, beq_false_of_ne hne, Bool.false_or]) hbody_fmt
                                obtain ⟨bOpt, hbOpt, hblen⟩ := hloop_helper (.environment sel) hloops (fun h => by cases h) hbody_fmt' hbody_fmt'
                                refine ⟨bOpt, hbOpt, fun base heq => ?_⟩
                                refine ⟨fun hbr => ?_, fun hgf => (by unfold baseGuaranteedHashFree at hgf; simp [hCof, hE] at hgf),
                                  fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                  fun ha _ => (by rw [hAf] at ha; cases ha),
                                  fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                  fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hE] at hp,
                                  fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hE] at hp⟩
                                obtain ⟨h1, h2⟩ := hblen base heq hbr
                                simp only [LoopKind.activeTemplate, Bool.false_eq_true, ↓reduceIte, Option.getD_none, Nat.max_self] at h1
                                refine ⟨?_, by dsimp only [baseCap]; omega⟩
                                unfold keyBaseBound
                                simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hE, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                            · have hEf := bool_eq_false_of_ne_true hE
                              simp only [hEf, Bool.false_eq_true, ↓reduceIte] at hbaseProp ⊢
                              obtain ⟨hMayN_prop, hOrdProp⟩ := hbaseProp
                              unfold ordinaryBase
                              by_cases hNset : (set.has .windowName || set.has .sessionName) = true
                              · simp only [hNset, ↓reduceIte]
                                have hmayN : sh.maybeN = true := hMayN hNset
                                by_cases hwin_miss : ((if set.has .windowName then ObjectKind.window else .session) == .window && !sources.hasObject scope .session) = true
                                · simp only [hwin_miss, ↓reduceIte, Pure.pure, Except.pure]
                                  exact ⟨none, rfl, fun _ h => nomatch h⟩
                                · have hwf := bool_eq_false_of_ne_true hwin_miss
                                  simp only [hwf, Bool.false_eq_true, ↓reduceIte]
                                  obtain ⟨tv, htv, _⟩ := hrec_self flags body (hMayN_prop hmayN)
                                  simp only [htv, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                  refine ⟨some _, rfl, fun base heq => ?_⟩
                                  injection heq with hbEq; subst hbEq
                                  have hbl1 : (boolean (sources.nameExists scope (if set.has .windowName then ObjectKind.window else .session) tv)).length ≤ 1 := by
                                    cases sources.nameExists scope (if set.has .windowName then ObjectKind.window else .session) tv <;> decide
                                  refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                                    fun _ => boolean_no_hash _,
                                    fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                    fun ha _ => (by rw [hAf] at ha; cases ha),
                                    fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                    fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hmayN] at hp,
                                    fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hmayN] at hp⟩
                                  unfold keyBaseBound
                                  simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf,
                                    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                  by_cases hdn : sh.hasN = true
                                  · simp only [hdn, ↓reduceIte, Bool.not_true, Bool.and_false]
                                    exact Nat.le_trans hbl1 (hbaseB_eq_I _)
                                  · have hdnf := bool_eq_false_of_ne_true hdn
                                    simp only [hdnf, hmayN, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
                                    omega
                              · have hNsetf := bool_eq_false_of_ne_true hNset
                                have hshNf : sh.hasN = false := by
                                  cases h : sh.hasN with
                                  | false => rfl
                                  | true => rw [hDefN h] at hNsetf; exact Bool.noConfusion hNsetf
                                simp only [hNsetf, Bool.false_eq_true, ↓reduceIte]
                                have hord := hOrdProp hshNf
                                rw [hPS, hRep, hNeg, hDNeg, hBool]
                                by_cases hps : sh.hasPaneSearch = true
                                · simp only [hps, ↓reduceIte] at hord ⊢
                                  obtain ⟨hcps, hbf⟩ := hord
                                  obtain ⟨_, htv, _⟩ := hrec_self flags body hbf
                                  have hnopane := hav.2.2.2.2.2.1 hcps scope locals .refl
                                  simp only [htv, hnopane, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                  refine ⟨some [48], rfl, fun base heq => ?_⟩
                                  injection heq with hbEq; subst hbEq
                                  refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; simp only [List.length_singleton]; omega⟩,
                                    fun _ => by decide,
                                    fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                    fun ha _ => (by rw [hAf] at ha; cases ha),
                                    fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                    fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hps] at hp,
                                    fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hps] at hp⟩
                                  unfold keyBaseBound
                                  simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hps,
                                    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                  exact Nat.le_trans (Nat.le_refl 1) (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                · have hpsf := bool_eq_false_of_ne_true hps
                                  simp only [hpsf, Bool.false_eq_true, ↓reduceIte] at hord ⊢
                                  by_cases hrp : sh.hasRepeat = true
                                  · simp only [hrp, ↓reduceIte] at hord ⊢
                                    cases hch : choose body with
                                    | none => exact ⟨none, rfl, fun _ h => nomatch h⟩
                                    | some pair =>
                                      obtain ⟨l, r⟩ := pair
                                      obtain ⟨hlf, hrf⟩ := hord l r hch
                                      obtain ⟨lv, hlv, _⟩ := hrec_self flags l hlf
                                      obtain ⟨rv, hrv, _⟩ := hrec_self flags r hrf
                                      simp only [hlv, hrv, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                      refine ⟨some (repeatText lv rv), rfl, fun base heq => ?_⟩
                                      injection heq with hbEq; subst hbEq
                                      have hrl := repeatText_length_le lv rv
                                      refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                                        fun hgf => (by
                                          unfold baseGuaranteedHashFree at hgf
                                          simp only [hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrp,
                                            Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hgf
                                          split at hgf
                                          · cases hgf
                                          · split at hgf <;> cases hgf),
                                        fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                        fun ha _ => (by rw [hAf] at ha; cases ha),
                                        fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                        fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hrp] at hp,
                                        fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hrp] at hp⟩
                                      unfold keyBaseBound
                                      simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrp,
                                        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                      exact Nat.le_trans hrl (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                  · have hrpf := bool_eq_false_of_ne_true hrp
                                    simp only [hrpf, Bool.false_eq_true, ↓reduceIte] at hord ⊢
                                    by_cases hneg : (sh.hasNegate || sh.hasDoubleNegate) = true
                                    · simp only [hneg, ↓reduceIte] at hord ⊢
                                      obtain ⟨tv, htv, _⟩ := hrec_self flags body hord
                                      simp only [htv, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                      refine ⟨some _, rfl, fun base heq => ?_⟩
                                      injection heq with hbEq; subst hbEq
                                      have hbl1 : (boolean (truth tv != sh.hasNegate)).length ≤ 1 := by
                                        cases (truth tv != sh.hasNegate) <;> decide
                                      refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                                        fun _ => boolean_no_hash _,
                                        fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                        fun ha _ => (by rw [hAf] at ha; cases ha),
                                        fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                        fun _ _ _ hp _ => by
                                          unfold isPureLookupBase at hp
                                          rcases Bool.or_eq_true _ _ |>.mp hneg with h1 | h1 <;> simp [h1] at hp,
                                        fun hp => by
                                          unfold isPlainLookupOrI isPureLookupBase at hp
                                          rcases Bool.or_eq_true _ _ |>.mp hneg with h1 | h1 <;> simp [hshIf, h1] at hp⟩
                                      unfold keyBaseBound
                                      simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                      have hneg_or : ((sh.hasNegate || sh.hasDoubleNegate) || sh.booleanOp.isSome) = true := by
                                        rw [hneg]; rfl
                                      rw [hneg_or]; simp only [↓reduceIte]
                                      exact Nat.le_trans hbl1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                    · have hnegf := bool_eq_false_of_ne_true hneg
                                      have hneg1f : sh.hasNegate = false := (Bool.or_eq_false_iff.mp hnegf).1
                                      have hneg2f : sh.hasDoubleNegate = false := (Bool.or_eq_false_iff.mp hnegf).2
                                      simp only [hnegf, Bool.false_eq_true, ↓reduceIte] at hord ⊢
                                      cases hbo : sh.booleanOp with
                                      | some conj =>
                                        simp only [hbo, Option.isSome_some, ↓reduceIte] at hord ⊢
                                        obtain ⟨out, hout, hbl1, hnh⟩ := booleanFold_total_bound
                                          (expandAt sources depth scope locals flags ancestors) conj (splitVisible body)
                                          (fun p hp => let ⟨v, hv, _⟩ := hrec_self flags p (hord p hp); ⟨v, hv⟩)
                                        simp only [hout, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                        refine ⟨some out, rfl, fun base heq => ?_⟩
                                        injection heq with hbEq; subst hbEq
                                        refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                                          fun _ => hnh,
                                          fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                          fun ha _ => (by rw [hAf] at ha; cases ha),
                                          fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                          fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hbo] at hp,
                                          fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hbo] at hp⟩
                                        unfold keyBaseBound
                                        simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                          hneg1f, hneg2f, hbo, Option.isSome_some, Bool.false_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
                                        exact Nat.le_trans hbl1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                      | none =>
                                        simp only [hbo, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hord ⊢
                                        cases hcm : sh.compareOp with
                                        | some cm =>
                                          cases hcm' : set.compareOp with
                                          | none => rw [hcm, hcm'] at hCmp; cases hCmp
                                          | some cm' =>
                                            rw [hcm, hcm'] at hCmp
                                            simp only [hcm] at hord
                                            cases hch : choose body with
                                            | none => exact ⟨none, rfl, fun _ h => nomatch h⟩
                                            | some pair =>
                                              obtain ⟨l, r⟩ := pair
                                              obtain ⟨hlf, hrf, hrc⟩ := hord l r hch
                                              obtain ⟨lv, hlv, _⟩ := hrec_self flags l hlf
                                              obtain ⟨rv, hrv, hrvb⟩ := hrec_self flags r hrf
                                              obtain ⟨out, hout, hnf_ok, hlen_ok⟩ := compareValues_rich_total caps sources flags
                                                maxObs maxLoop depth cm cm' l r lv rv hCmp hrc hlv hrv
                                                hav.2.2.2.1 hav.2.2.2.2.1 (fun hrx => (hrvb (Or.inr hrx)).1)
                                              simp only [hlv, hrv, hout, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                              refine ⟨some out, rfl, fun base heq => ?_⟩
                                              injection heq with hbEq; subst hbEq
                                              refine ⟨fun hbr => ?_, fun hgf => ?_,
                                                fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                                fun ha _ => (by rw [hAf] at ha; cases ha),
                                                fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                                fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hcm] at hp,
                                                fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hcm] at hp⟩
                                              · have hrl := (hrvb hbr).1
                                                have hrl2 : rv.length ≤ innerB mLen :=
                                                  Nat.le_trans (hrvb hbr).2
                                                    (richLengthBound_mono maxObs maxLoop depth
                                                      (Nat.le_trans (choose_length_le body l r hch).2 hbody_len))
                                                refine ⟨?_, by dsimp only [baseCap]; omega⟩
                                                unfold keyBaseBound
                                                simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                  hneg1f, hneg2f, hbo, hcm, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                                by_cases hnf : compareIsNonFuzzy depth flags cm = true
                                                · simp only [hnf, ↓reduceIte]
                                                  exact Nat.le_trans (hnf_ok hnf).1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                                · have hnff := bool_eq_false_of_ne_true hnf
                                                  simp only [hnff, hch, Bool.false_eq_true, ↓reduceIte]
                                                  have : out.length ≤ max 11 (22 * exprBound maxObs maxLoop flags depth r) := by omega
                                                  exact Nat.le_trans this (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                              · unfold baseGuaranteedHashFree at hgf
                                                simp only [hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                  hneg1f, hneg2f, hbo, hcm, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hgf
                                                split at hgf
                                                · cases hgf
                                                · split at hgf
                                                  · cases hgf
                                                  · exact (hnf_ok hgf).2
                                        | none =>
                                          cases hcm' : set.compareOp with
                                          | some _ => rw [hcm, hcm'] at hCmp; cases hCmp
                                          | none =>
                                            simp only [hcm] at hord
                                            by_cases h63 : (body.head? == some 63) = true
                                            · simp only [h63, ↓reduceIte] at hord ⊢
                                              have hcond_ok :
                                                  ∃ out, conditional (lookupValue sources scope locals set)
                                                    (expandAt sources depth scope locals flags ancestors) (splitVisible body.tail) = .ok out ∧
                                                    ((bounded = true ∨ caps.regex = true) →
                                                      out.length ≤ (splitVisible body.tail).foldl
                                                        (fun acc p => max acc (exprBound maxObs maxLoop flags depth p)) 0 ∧
                                                      out.length ≤ innerB mLen) := by
                                                have hobs : ∀ k, name k →
                                                    (RichTimeLookup caps sh) →
                                                    ∃ v, lookupValue sources scope locals set k = .ok v := by
                                                  intro k hk htok
                                                  obtain ⟨v, hv, _⟩ := lookupValue_total_bound sources scope locals set k sh maxObs
                                                    hTime hTimeSafe (shapeSound_lookupBound hsh0 maxObs)
                                                    (hav.1 scope locals .refl k hk) (htime_bound k hk htok)
                                                  exact ⟨v, hv⟩
                                                by_cases hbr : bounded = true ∨ caps.regex = true
                                                · obtain ⟨out, hout, hb1, hb2⟩ := conditional_total_bound
                                                    (lookupValue sources scope locals set)
                                                    (expandAt sources depth scope locals flags ancestors)
                                                    (RichFormat caps flags name maxObs maxLoop ancestors depth) name
                                                    (RichTimeLookup caps sh)
                                                    (fun p => exprBound maxObs maxLoop flags depth p)
                                                    (fun p => richLengthBound maxObs maxLoop depth p.length)
                                                    hobs
                                                    (fun s hs => let ⟨v, hv, hvb⟩ := hrec_self flags s hs; ⟨v, hv, (hvb hbr).1, (hvb hbr).2⟩)
                                                    (splitVisible body.tail) hord
                                                  refine ⟨out, hout, fun _ => ⟨hb1, hb2 (innerB mLen) fun p hp => ?_⟩⟩
                                                  have hpl : p.length ≤ mLen :=
                                                    Nat.le_trans (splitVisible_length_le body.tail p hp)
                                                      (Nat.le_trans (by simp only [List.length_tail]; omega) hbody_len)
                                                  exact richLengthBound_mono maxObs maxLoop depth hpl
                                                · let outLen := fun s => (expandAt sources depth scope locals flags ancestors s).toOption.elim 0 List.length
                                                  obtain ⟨out, hout, _, _⟩ := conditional_total_bound
                                                    (lookupValue sources scope locals set)
                                                    (expandAt sources depth scope locals flags ancestors)
                                                    (RichFormat caps flags name maxObs maxLoop ancestors depth) name
                                                    (RichTimeLookup caps sh)
                                                    outLen outLen
                                                    hobs
                                                    (fun s hs => let ⟨v, hv, _⟩ := hrec_self flags s hs; ⟨v, hv, by simp [outLen, hv, Except.toOption], by simp [outLen, hv, Except.toOption]⟩)
                                                    (splitVisible body.tail) hord
                                                  exact ⟨out, hout, fun h => absurd h hbr⟩
                                              obtain ⟨out, hout, hlen⟩ := hcond_ok
                                              simp only [hout, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                              refine ⟨some out, rfl, fun base heq => ?_⟩
                                              injection heq with hbEq; subst hbEq
                                              refine ⟨fun hbr => ?_, fun hgf => (by
                                                unfold baseGuaranteedHashFree at hgf
                                                simp only [hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                  hneg1f, hneg2f, hbo, hcm, h63, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hgf
                                                split at hgf
                                                · cases hgf
                                                · split at hgf <;> cases hgf),
                                                fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                                fun ha _ => (by rw [hAf] at ha; cases ha),
                                                fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                                fun _ _ _ hp _ => by
                                                  unfold isPureLookupBase at hp
                                                  have : (body.head? != some 63) = false := by simp [bne, h63]
                                                  simp [this] at hp,
                                                fun hp => by
                                                  unfold isPlainLookupOrI isPureLookupBase at hp
                                                  have : (body.head? != some 63) = false := by simp [bne, h63]
                                                  simp [hshIf, this] at hp⟩
                                              obtain ⟨h1, h2⟩ := hlen hbr
                                              refine ⟨?_, by dsimp only [baseCap]; omega⟩
                                              unfold keyBaseBound
                                              simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                hneg1f, hneg2f, hbo, hcm, h63, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                              exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                            · have h63f := bool_eq_false_of_ne_true h63
                                              simp only [h63f, Bool.false_eq_true, ↓reduceIte] at hord ⊢
                                              cases hex : set.expression with
                                              | some expr =>
                                                have hex_sh : sh.expression.isSome = true := by rw [← hExpr, hex]; rfl
                                                simp only [hex_sh, ↓reduceIte] at hord
                                                obtain ⟨out, hout, h444⟩ := arithmetic_total_bound
                                                  (expandAt sources depth scope locals flags ancestors) expr body
                                                  (fun l r hch =>
                                                    let ⟨lv, hlv, _⟩ := hrec_self flags l (hord l r hch).1
                                                    let ⟨rv, hrv, _⟩ := hrec_self flags r (hord l r hch).2
                                                    ⟨⟨lv, hlv⟩, ⟨rv, hrv⟩⟩)
                                                have hnh : out.contains 35 = false := arithmetic_no_hash hout
                                                simp only [hout, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                                refine ⟨some out, rfl, fun base heq => ?_⟩
                                                injection heq with hbEq; subst hbEq
                                                have hex_nf : sh.expression.isNone = false := by
                                                  cases hc : sh.expression <;> simp [hc] at hex_sh ⊢
                                                refine ⟨fun _ => ⟨?_, by dsimp only [baseCap]; omega⟩,
                                                  fun _ => hnh,
                                                  fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                                  fun ha _ => (by rw [hAf] at ha; cases ha),
                                                  fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                                  fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hex_nf] at hp,
                                                  fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hex_nf] at hp⟩
                                                unfold keyBaseBound
                                                simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                  hneg1f, hneg2f, hbo, hcm, h63f, hex_sh, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                                exact Nat.le_trans h444 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                              | none =>
                                                have hex_sh : sh.expression.isSome = false := by rw [← hExpr, hex]; rfl
                                                simp only [hex_sh, Bool.false_eq_true, ↓reduceIte] at hord
                                                by_cases hct : containsTemplate body = true
                                                · simp only [hct, ↓reduceIte] at hord ⊢
                                                  obtain ⟨out, hout, hlen⟩ := hrec_self flags body hord
                                                  simp only [hout, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                                  refine ⟨some out, rfl, fun base heq => ?_⟩
                                                  injection heq with hbEq; subst hbEq
                                                  refine ⟨fun hbr => ?_, fun hgf => (by
                                                    unfold baseGuaranteedHashFree at hgf
                                                    simp only [hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                      hneg1f, hneg2f, hbo, hcm, h63f, hex_sh, hct, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hgf
                                                    split at hgf
                                                    · cases hgf
                                                    · split at hgf <;> cases hgf),
                                                    fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                                    fun ha _ => (by rw [hAf] at ha; cases ha),
                                                    fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                                    fun _ _ _ hp _ => by unfold isPureLookupBase at hp; simp [hct] at hp,
                                                    fun hp => by unfold isPlainLookupOrI isPureLookupBase at hp; simp [hshIf, hct] at hp⟩
                                                  obtain ⟨h1, h2⟩ := hlen hbr
                                                  have h2' : out.length ≤ innerB mLen :=
                                                    Nat.le_trans h2 (richLengthBound_mono maxObs maxLoop depth hbody_len)
                                                  refine ⟨?_, by dsimp only [baseCap]; omega⟩
                                                  unfold keyBaseBound
                                                  simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                    hneg1f, hneg2f, hbo, hcm, h63f, hex_sh, hct, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                                  exact Nat.le_trans h1 (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                                · have hctf := bool_eq_false_of_ne_true hct
                                                  simp only [hctf, Bool.false_eq_true, ↓reduceIte] at hord ⊢
                                                  obtain ⟨hnameB, htok⟩ := hord
                                                  obtain ⟨lk, hlk, hlk_len⟩ := lookupValue_total_bound sources scope locals set body sh maxObs
                                                    hTime hTimeSafe (shapeSound_lookupBound hsh0 maxObs)
                                                    (hav.1 scope locals .refl body hnameB) (htime_bound body hnameB htok)
                                                  simp only [hlk, Bind.bind, Except.bind, Pure.pure, Except.pure]
                                                  refine ⟨some (lk.getD []), rfl, fun base heq => ?_⟩
                                                  injection heq with hbEq; subst hbEq
                                                  refine ⟨fun hbr => ?_, fun hgf => ?_,
                                                    fun hl _ _ => (by rw [hLf] at hl; cases hl),
                                                    fun ha _ => (by rw [hAf] at ha; cases ha),
                                                    fun hc _ _ _ => (by rw [hChf] at hc; cases hc),
                                                    fun hqst hqa htf _ _ => ?_,
                                                    fun hp => ?_⟩
                                                  · have hlenB : (lk.getD []).length ≤ if sh.hasTime then 511 else shapeLookupBound sh maxObs := by
                                                      cases lk with
                                                      | none => exact Nat.zero_le _
                                                      | some v => exact hlk_len v ((hbd hbr).1 scope locals .refl body hnameB) rfl
                                                    have hlin : (if sh.hasTime then 511 else shapeLookupBound sh maxObs) ≤ baseCap := by
                                                      have := shapeLookupBound_le_linear sh maxObs
                                                      dsimp only [baseCap]; split <;> omega
                                                    refine ⟨?_, Nat.le_trans hlenB hlin⟩
                                                    unfold keyBaseBound
                                                    simp only [hshIf, hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                      hneg1f, hneg2f, hbo, hcm, h63f, hex_sh, hctf, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                                                    exact Nat.le_trans hlenB (Nat.le_trans (hbaseB_eq_I _) (hbaseB_eq_N _))
                                                  · unfold baseGuaranteedHashFree at hgf
                                                    simp only [hAf, hLf, hChf, hCof, hSf, hWf, hPf, hClf, hOf, hEf, hshNf, hpsf, hrpf,
                                                      hneg1f, hneg2f, hbo, hcm, h63f, hex_sh, hctf, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hgf
                                                    have ⟨ht_true, hfmt_true⟩ : sh.hasTime = true ∧ sh.customTimeNoHash = true := by
                                                      split at hgf
                                                      · cases hgf
                                                      · split at hgf
                                                        · cases hgf
                                                        · exact Bool.and_eq_true _ _ |>.mp hgf
                                                    cases lk with
                                                    | none => rfl
                                                    | some v =>
                                                      unfold lookupValue at hlk
                                                      rw [hTime, ht_true] at hlk
                                                      simp only [↓reduceIte] at hlk
                                                      cases hlu : sources.lookup scope .withoutEnvironment locals body with
                                                      | outside _ => simp [hlu] at hlk
                                                      | missing | text _ | time _ =>
                                                        simp only [hlu] at hlk
                                                        rcases (htime_obs body hnameB htok ht_true).2 with hsafe | ⟨zone, known, hashFree, _⟩
                                                        · have hsr := hTimeSafe hsafe
                                                          unfold lookupTime at hlk
                                                          generalize htv_e : timeValue _ = tvOpt at hlk
                                                          cases tvOpt with
                                                          | none => simp [Pure.pure, Except.pure] at hlk
                                                          | some secs =>
                                                            dsimp only at hlk
                                                            by_cases hrel : set.has .relativeTime = true
                                                            · simp only [hrel, ↓reduceIte] at hlk
                                                              split at hlk
                                                              · simp [Pure.pure, Except.pure] at hlk
                                                              · simp only [Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hlk
                                                                subst hlk; exact relativeTime_no_hash _
                                                            · have hrelf := bool_eq_false_of_ne_true hrel
                                                              have hdiff : set.has .timeDifference = true := by
                                                                rcases hsr with h1 | h2
                                                                · exact absurd h1 hrel
                                                                · exact h2
                                                              simp only [hrelf, Bool.false_eq_true, ↓reduceIte, hdiff, Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hlk
                                                              subst hlk; exact decimal_no_hash _
                                                        · rw [hlu] at known
                                                          rw [known] at hlk
                                                          exact lookupTime_no_hash sources.now set _ (some zone)
                                                            (fun z hz => Option.some.inj hz ▸ hashFree) (hTimeFmt hfmt_true) v hlk
                                                  · have hqs_t : set.has .quoteStyle = true := hQst hqst
                                                    have hqa_f : set.has .quoteArgument = false := by
                                                      cases h : set.has .quoteArgument with
                                                      | false => rfl
                                                      | true => rw [hQa h] at hqa; cases hqa
                                                    have hle_qs := quoteStyle_length_ge
                                                    cases lk with
                                                    | none => exact ⟨[], rfl, Nat.le_refl 0⟩
                                                    | some v =>
                                                      unfold lookupValue at hlk
                                                      rw [hTime, htf] at hlk
                                                      simp only [Bool.false_eq_true, ↓reduceIte] at hlk
                                                      cases hlu : sources.lookup scope .ordinary locals body with
                                                      | outside _ => simp [hlu] at hlk
                                                      | missing => simp [hlu] at hlk
                                                      | text s =>
                                                        simp only [hlu, show (Value.text s == Value.missing || Value.text s == Value.time 0) = false from rfl,
                                                          Bool.false_eq_true, ↓reduceIte, hqs_t, hqa_f, Except.ok.injEq, Option.some.injEq] at hlk
                                                        subst hlk
                                                        exact ⟨_, rfl, hle_qs _⟩
                                                      | time secs =>
                                                        by_cases h0 : secs = 0
                                                        · subst h0; simp [hlu] at hlk
                                                        · have h0f : (Value.time secs == Value.missing || Value.time secs == Value.time 0) = false := by simp [h0]
                                                          simp only [hlu, h0f, Bool.false_eq_true, ↓reduceIte, hqs_t, hqa_f, Except.ok.injEq, Option.some.injEq] at hlk
                                                          subst hlk
                                                          exact ⟨_, rfl, hle_qs _⟩
                                                  · unfold isPlainLookupOrI at hp
                                                    simp only [hshIf, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hp
                                                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, htf⟩, hbf⟩, hdf⟩, hqsf⟩, hqsif⟩, hqstf⟩, hqaf⟩, hmqf⟩ := hp
                                                    obtain ⟨hq1, hq2, hq3, hq4⟩ := hQ hmqf
                                                    rw [hqsf] at hq1; rw [hqsif] at hq2; rw [hqstf] at hq3; rw [hqaf] at hq4
                                                    rw [hbf] at hBas; rw [hdf] at hDir
                                                    unfold lookupValue at hlk
                                                    rw [hTime, htf] at hlk
                                                    simp only [Bool.false_eq_true, ↓reduceIte] at hlk
                                                    cases hlu : sources.lookup scope .ordinary locals body with
                                                    | outside _ => simp [hlu] at hlk
                                                    | missing =>
                                                      simp only [hlu, beq_self_eq_true, Bool.true_or, ↓reduceIte, Except.ok.injEq] at hlk
                                                      subst hlk; exact Or.inr ⟨hnameB, rfl⟩
                                                    | text s =>
                                                      simp only [hlu, show (Value.text s == Value.missing || Value.text s == Value.time 0) = false from rfl,
                                                        Bool.false_eq_true, ↓reduceIte, hBas, hDir, hq1, hq2, hq3, hq4, Except.ok.injEq] at hlk
                                                      subst hlk; exact Or.inr ⟨hnameB, rfl⟩
                                                    | time secs =>
                                                      by_cases h0 : secs = 0
                                                      · subst h0
                                                        simp only [hlu, beq_self_eq_true, Bool.or_true, ↓reduceIte, Except.ok.injEq] at hlk
                                                        subst hlk; exact Or.inr ⟨hnameB, rfl⟩
                                                      · have h0f : (Value.time secs == Value.missing || Value.time secs == Value.time 0) = false := by simp [h0]
                                                        simp only [hlu, h0f, Bool.false_eq_true, ↓reduceIte, hBas, hDir, hq1, hq2, hq3, hq4, Except.ok.injEq] at hlk
                                                        subst hlk; exact Or.inr ⟨hnameB, rfl⟩
      obtain ⟨bOpt, hbOpt, hbaseProps⟩ := hbase_ok
      simp only [hbOpt, Bind.bind, Except.bind]
      cases bOpt with
      | none => exact ⟨none, rfl, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
      | some base =>
        obtain ⟨hbaseLen, hbaseNH, hbaseLit, hbaseAnim, hbaseChar, hbaseQS, hbasePlain⟩ := hbaseProps base rfl
        obtain ⟨hTime, hTimeSafe, hTimeFmt, hDefI, hMayI, hAnim, hLit, hChar, hCol, hSess, hWin, hPan, hCli, hOpt, hEnv,
          hDefN, hMayN, hPS, hRep, hNeg, hDNeg, hBool, hCmp, hExpr, hSub, hLim, hMark, hPad, hExp, hExpT, hBL, hDW,
          hBas, hDir, hQ, hQst, hQa⟩ := hsh
        have hrescan_ok : ∃ rval,
            (match rescanFlags set flags with
              | none => Except.ok base
              | some next => expandAt sources depth scope locals next ancestors base) = .ok rval ∧
            ((bounded = true ∨ caps.regex = true) →
              rval.length ≤ keyRescanBound maxObs maxLoop flags depth (fun f s => exprBound maxObs maxLoop f depth s) sh body ∧
              rval.length ≤ rescanCap) := by
          unfold rescanFlags
          rw [hExp, hExpT]
          by_cases hexp : (sh.hasExpand = true ∨ sh.hasExpandTime = true)
          · have hnotboth : (!sh.hasExpand && !sh.hasExpandTime) = false := by
              rcases hexp with h | h <;> simp [h]
            have hrf_eq : (if sh.hasExpand = true then some flags else if sh.hasExpandTime = true then some { flags with time := true } else none) =
                some (if sh.hasExpand then flags else { flags with time := true }) := by
              rcases hexp with h | h
              · simp [h]
              · by_cases h1 : sh.hasExpand = true <;> simp [h1, h]
            rw [hrf_eq]
            let nextFlags := if sh.hasExpand then flags else { flags with time := true }
            rcases hrescanProp hexp with h0 | ⟨htm, hcases⟩
            · subst h0
              refine ⟨[], rfl, fun _ => ?_⟩
              exact ⟨Nat.zero_le _, Nat.zero_le _⟩
            · cases depth with
              | zero => exact ⟨[], rfl, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
              | succ d =>
                have htime_cond : nextFlags.time = false ∨
                    ∃ zone, sources.zone = some zone ∧ (cString zone.abbreviation).contains 35 = false := by
                  rcases htm with hnf | hct
                  · exact Or.inl hnf
                  · exact Or.inr (hav.2.1 hct).1
                have htime_cond_cs : ∀ s : Bytes,
                    (nextFlags.time && (cString s).contains 37) = false ∨
                    ∃ zone, sources.zone = some zone ∧ (cString zone.abbreviation).contains 35 = false := by
                  intro s
                  rcases htime_cond with hnf | hz
                  · exact Or.inl (by simp [hnf])
                  · exact Or.inr hz
                rcases hcases with ⟨hL, hMI, hA, hfmtL⟩ | ⟨hA, hMI, hfmtA⟩ | ⟨hCh, hMI, hA, hL⟩ | hgf | ⟨hqst, hqa, htf, hntf, hpl, hMI⟩ | ⟨hcr, hplain⟩
                · have hbeq := hbaseLit hL hMI hA
                  rw [hbeq]
                  obtain ⟨out, hout, hlen⟩ := hrec_self nextFlags (unescape 0 body) hfmtL
                  refine ⟨out, hout, fun hbr => ?_⟩
                  obtain ⟨h1, h2⟩ := hlen hbr
                  have hul := Nat.le_trans (unescape_length_le 0 body) hbody_len
                  have h2' : out.length ≤ innerB mLen :=
                    Nat.le_trans h2 (richLengthBound_mono maxObs maxLoop (d + 1) hul)
                  refine ⟨?_, by dsimp only [rescanCap, baseCap]; omega⟩
                  unfold keyRescanBound
                  simp only [hnotboth, hL, hMI, hA, Bool.not_false, Bool.and_true, Bool.false_eq_true,
                    Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
                  exact h1
                · rcases hbaseAnim hA hMI with hnil | hmemF
                  · rw [hnil]
                    have hnil_ok : expandAt sources (d + 1) scope locals nextFlags ancestors [] = .ok [] := by
                      rw [expandAt_admitted _ _ _ _ _ _ _ (by simp [cString])]; rw [scan.eq_def]; rfl
                    exact ⟨[], hnil_ok, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
                  · obtain ⟨out, hout, hlen⟩ := hrec_self nextFlags base (hfmtA base hmemF)
                    refine ⟨out, hout, fun hbr => ?_⟩
                    obtain ⟨h1, h2⟩ := hlen hbr
                    have hfl : base.length ≤ mLen := Nat.le_trans (splitOn_elem_length_le 44 body base hmemF) hbody_len
                    have h2' : out.length ≤ innerB mLen :=
                      Nat.le_trans h2 (richLengthBound_mono maxObs maxLoop (d + 1) hfl)
                    refine ⟨?_, by dsimp only [rescanCap, baseCap]; omega⟩
                    unfold keyRescanBound
                    simp only [hnotboth, hA, hMI, Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true,
                      Bool.false_eq_true, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
                    exact Nat.le_trans h1 ((foldl_max_le (fun f => exprBound maxObs maxLoop nextFlags (d + 1) f) (body.splitOn 44) 0).2 base hmemF)
                · have hlen1 := hbaseChar hCh hMI hA hL
                  obtain ⟨out, hout, hlen⟩ := expandAt_single_byte_total_bound sources d scope locals nextFlags ancestors base hlen1 htime_cond
                  refine ⟨out, hout, fun _ => ?_⟩
                  refine ⟨?_, by dsimp only [rescanCap]; omega⟩
                  unfold keyRescanBound
                  simp only [hnotboth, hCh, hMI, hA, hL, Bool.not_false, Bool.and_true,
                    Bool.false_eq_true, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
                  exact hlen
                · have hnh := hbaseNH hgf
                  have hcs_nh : (cString base).contains 35 = false := by
                    rw [contains_eq_false_iff_not_mem] at hnh ⊢
                    intro hm; exact hnh (mem_takeWhile_mem hm)
                  obtain ⟨out, hout, hlen⟩ := expandAt_hashFree sources d scope locals nextFlags ancestors base hcs_nh (htime_cond_cs base)
                  refine ⟨out, hout, fun hbr => ?_⟩
                  obtain ⟨h1, h2⟩ := hbaseLen hbr
                  have hcl := cString_length_le base
                  refine ⟨?_, by dsimp only [rescanCap]; omega⟩
                  unfold keyRescanBound
                  have hmi_f : sh.maybeI = false := by
                    cases hm1 : sh.maybeI with
                    | false => rfl
                    | true => unfold baseGuaranteedHashFree at hgf; simp [hm1] at hgf
                  have ha_f : sh.hasAnimate = false := by
                    cases h1a : sh.hasAnimate with
                    | false => rfl
                    | true => unfold baseGuaranteedHashFree at hgf; simp [hmi_f, h1a] at hgf
                  have hl_f : sh.hasLiteral = false := by
                    cases h1l : sh.hasLiteral with
                    | false => rfl
                    | true => unfold baseGuaranteedHashFree at hgf; simp [hmi_f, h1l] at hgf
                  have hc_f : sh.hasCharacter = false := by
                    cases h1c : sh.hasCharacter with
                    | false => rfl
                    | true => unfold baseGuaranteedHashFree at hgf; simp [hmi_f, h1c] at hgf
                  simp only [hnotboth, hmi_f, ha_f, hl_f, hc_f, hgf, Bool.false_and, Bool.false_eq_true,
                    Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
                  omega
                · obtain ⟨raw, hraw, hraw_le⟩ := hbaseQS hqst hqa htf hpl hMI
                  rw [hraw]
                  obtain ⟨out, hout, hlen⟩ := expandAt_quoteStyle_total_bound sources d scope locals nextFlags ancestors raw
                    (by dsimp only [nextFlags]; simp only [hntf, Bool.false_and])
                  refine ⟨out, hout, fun hbr => ?_⟩
                  obtain ⟨h1, h2⟩ := hbaseLen hbr
                  rw [hraw] at h1 h2 hraw_le
                  have hl_f : sh.hasLiteral = false := by
                    cases h1l : sh.hasLiteral with
                    | false => rfl
                    | true => unfold isPureLookupBase at hpl; simp [h1l] at hpl
                  have ha_f : sh.hasAnimate = false := by
                    cases h1a : sh.hasAnimate with
                    | false => rfl
                    | true => unfold isPureLookupBase at hpl; simp [h1a] at hpl
                  have hc_f : sh.hasCharacter = false := by
                    cases h1c : sh.hasCharacter with
                    | false => rfl
                    | true => unfold isPureLookupBase at hpl; simp [h1c] at hpl
                  have hno_gf : baseGuaranteedHashFree (d + 1) flags sh body = false := by
                    unfold isPureLookupBase at hpl
                    unfold baseGuaranteedHashFree
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpl
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha⟩, hl⟩, hch⟩, hco⟩, hs⟩, hw⟩, hp⟩, hcl⟩, ho⟩, he⟩, hn⟩, hmn⟩, hps⟩, hrp⟩, hng⟩, hdng⟩, hbo⟩, hcm⟩, h63⟩, hex⟩, hct⟩ := hpl
                    have h63f : (body.head? == some 63) = false := by cases hc : (body.head? == some 63) <;> simp [bne, hc] at h63 ⊢
                    have hbof : sh.booleanOp.isSome = false := by cases hc : sh.booleanOp <;> simp [hc] at hbo ⊢
                    have hex_f : sh.expression.isSome = false := by cases hc : sh.expression <;> simp [hc] at hex ⊢
                    cases hcm_c : sh.compareOp with
                    | some _ => rw [hcm_c] at hcm; cases hcm
                    | none =>
                      simp only [hMI, ha, hl, hch, hco, hs, hw, hp, hcl, ho, he, hn, hmn, hps, hrp, hng, hdng,
                        hbof, h63f, hex_f, hct, htf, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨?_, by dsimp only [rescanCap]; omega⟩
                  unfold keyRescanBound
                  simp only [hnotboth, hl_f, ha_f, hc_f, hno_gf, hqst, hqa, htf, hntf, hpl, hMI,
                    Bool.not_false, Bool.and_true, Bool.false_eq_true, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
                  omega
                · have hbase_fmt : RichFormat caps nextFlags name maxObs maxLoop ancestors (d + 1) base ∧
                      ((bounded = true ∨ caps.regex = true) → base.length ≤ maxObs) := by
                    obtain ⟨hr_lu, hr_q⟩ := hav.2.2.2.2.2.2.2.1 hcr scope locals .refl
                    have htm_imp : nextFlags.time = true → caps.time = true := by
                      intro ht; rcases htm with hnf | hct
                      · rw [ht] at hnf; cases hnf
                      · exact hct
                    rcases hbasePlain hplain with ⟨q, rfl⟩ | ⟨hnameB, rfl⟩
                    · exact ⟨hr_q q body (d + 1) (Nat.lt_succ_self _) nextFlags ancestors htm_imp,
                        fun hbr => (hbd hbr).2.1 scope locals .refl q body⟩
                    · exact ⟨hr_lu body hnameB (d + 1) (Nat.lt_succ_self _) nextFlags ancestors htm_imp,
                        fun hbr => (hbd hbr).1 scope locals .refl body hnameB⟩
                  obtain ⟨out, hout, hlen⟩ := hrec_self nextFlags base hbase_fmt.1
                  refine ⟨out, hout, fun hbr => ?_⟩
                  obtain ⟨h1, h2⟩ := hlen hbr
                  have h2' : out.length ≤ innerB maxObs :=
                    Nat.le_trans h2 (richLengthBound_mono maxObs maxLoop (d + 1) (hbase_fmt.2 hbr))
                  refine ⟨?_, by dsimp only [rescanCap]; omega⟩
                  unfold keyRescanBound
                  have hno_l : (sh.hasLiteral && !sh.maybeI && !sh.hasAnimate) = false := by
                    unfold isPlainLookupOrI at hplain
                    rcases Bool.or_eq_true _ _ |>.mp hplain with hi | hrest
                    · have hmi : sh.maybeI = true := hMayI (hDefI hi); simp [hmi]
                    · simp only [Bool.and_eq_true] at hrest
                      have hpure := hrest.1.1.1.1.1.1.1.1
                      cases h1l : sh.hasLiteral with
                      | false => rfl
                      | true => unfold isPureLookupBase at hpure; simp [h1l] at hpure
                  have hno_a : (sh.hasAnimate && !sh.maybeI) = false := by
                    unfold isPlainLookupOrI at hplain
                    rcases Bool.or_eq_true _ _ |>.mp hplain with hi | hrest
                    · have hmi : sh.maybeI = true := hMayI (hDefI hi); simp [hmi]
                    · simp only [Bool.and_eq_true] at hrest
                      have hpure := hrest.1.1.1.1.1.1.1.1
                      cases h1a : sh.hasAnimate with
                      | false => rfl
                      | true => unfold isPureLookupBase at hpure; simp [h1a] at hpure
                  have hno_c : (sh.hasCharacter && !sh.maybeI && !sh.hasAnimate && !sh.hasLiteral) = false := by
                    unfold isPlainLookupOrI at hplain
                    rcases Bool.or_eq_true _ _ |>.mp hplain with hi | hrest
                    · have hmi : sh.maybeI = true := hMayI (hDefI hi); simp [hmi]
                    · simp only [Bool.and_eq_true] at hrest
                      have hpure := hrest.1.1.1.1.1.1.1.1
                      cases h1c : sh.hasCharacter with
                      | false => rfl
                      | true => unfold isPureLookupBase at hpure; simp [h1c] at hpure
                  have hno_gf : baseGuaranteedHashFree (d + 1) flags sh body = false := by
                    unfold isPlainLookupOrI at hplain
                    rcases Bool.or_eq_true _ _ |>.mp hplain with hi | hrest
                    · have hmi : sh.maybeI = true := hMayI (hDefI hi)
                      unfold baseGuaranteedHashFree; simp [hmi]
                    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpure, htf⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hrest
                      unfold isPureLookupBase at hpure
                      unfold baseGuaranteedHashFree
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpure
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha⟩, hl⟩, hch⟩, hco⟩, hs⟩, hw⟩, hp⟩, hcl⟩, ho⟩, he⟩, hn⟩, hmn⟩, hps⟩, hrp⟩, hng⟩, hdng⟩, hbo⟩, hcm⟩, h63⟩, hex⟩, hct⟩ := hpure
                      have h63f : (body.head? == some 63) = false := by cases hc : (body.head? == some 63) <;> simp [bne, hc] at h63 ⊢
                      have hbof : sh.booleanOp.isSome = false := by cases hc : sh.booleanOp <;> simp [hc] at hbo ⊢
                      have hex_f : sh.expression.isSome = false := by cases hc : sh.expression <;> simp [hc] at hex ⊢
                      cases hcm_c : sh.compareOp with
                      | some _ => rw [hcm_c] at hcm; cases hcm
                      | none =>
                        by_cases hmi : sh.maybeI = true
                        · simp [hmi]
                        · have hmif := bool_eq_false_of_ne_true hmi
                          simp only [hmif, ha, hl, hch, hco, hs, hw, hp, hcl, ho, he, hn, hmn, hps, hrp, hng, hdng,
                            hbof, h63f, hex_f, hct, htf, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  have hno_qs : (sh.hasQuoteStyleStatic && !sh.maybeQuoteArg && !sh.hasTime &&
                      !nextFlags.time && isPureLookupBase sh body && !sh.maybeI) = false := by
                    unfold isPlainLookupOrI isPureLookupBase at hplain
                    rcases Bool.or_eq_true _ _ |>.mp hplain with hi | hrest
                    · have hmi : sh.maybeI = true := hMayI (hDefI hi); simp [hmi]
                    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
                      have hqs_f : sh.hasQuoteStyle = false := hrest.1.1.2
                      have hmq_f : sh.maybeQuote = false := hrest.2
                      have hqst_f : sh.hasQuoteStyleStatic = false := by
                        cases h : sh.hasQuoteStyleStatic with
                        | false => rfl
                        | true =>
                          have h1 := hQst h
                          have h2 := (hQ hmq_f).2.2.1
                          rw [hqs_f] at h2; rw [h2] at h1; cases h1
                      simp [hqst_f]
                  dsimp only [nextFlags] at hno_qs
                  simp only [hnotboth, hno_l, hno_a, hno_c, hno_gf, hno_qs, Bool.false_eq_true, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
                  exact h2'
          · have h1 := bool_eq_false_of_ne_true (fun h => hexp (Or.inl h))
            have h2 := bool_eq_false_of_ne_true (fun h => hexp (Or.inr h))
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
            refine ⟨base, rfl, fun hbr => ?_⟩
            obtain ⟨hl1, hl2⟩ := hbaseLen hbr
            refine ⟨?_, by dsimp only [rescanCap]; omega⟩
            unfold keyRescanBound
            simp only [h1, h2, Bool.not_false, Bool.and_true, ↓reduceIte]
            exact hl1
        obtain ⟨rval, hrval, hrval_len⟩ := hrescan_ok
        have hsub_ok : ∃ sval,
            set.substitutions.reverse.foldlM (fun value modifier => do
              let pattern ← expandAt sources depth scope locals flags ancestors (modifier.args.headD [])
              let withText ← expandAt sources depth scope locals flags ancestors (modifier.args[1]?.getD [])
              Regex.substitute sources.characters ((modifier.args[2]?.getD []).contains 105) pattern withText value) rval = .ok sval ∧
            ((bounded = true ∨ caps.regex = true) →
              sval.length ≤ substChainBound depth
                (keyRescanBound maxObs maxLoop flags depth (fun f s => exprBound maxObs maxLoop f depth s) sh body)
                sh.substitutions.reverse ∧
              sval.length ≤ substCap) := by
          cases hsemp : sh.substitutions.isEmpty with
          | true =>
            have hsnil : sh.substitutions = [] := List.isEmpty_iff.mp hsemp
            have hsnil' : set.substitutions = [] := by
              have hlen := hSub.length_eq
              rw [hsnil] at hlen
              exact List.eq_nil_of_length_eq_zero hlen
            rw [hsnil, hsnil']
            refine ⟨rval, rfl, fun hbr => ?_⟩
            obtain ⟨h1, h2⟩ := hrval_len hbr
            exact ⟨h1, Nat.le_trans h2 (Nat.le_max_left _ _)⟩
          | false =>
            obtain ⟨hch, hrx, hchain⟩ := hsubstProp hsemp
            have hrlen := (hrval_len (Or.inr hrx)).1
            have hsub_rev := evalModList_reverse hSub
            have hsubs_rev_len : ∀ m ∈ sh.substitutions.reverse, ∀ a ∈ m.args, a.length ≤ mLen :=
              fun m hm => hsubs_len m (List.mem_reverse.mp hm)
            obtain ⟨sval, hsval, hsb1, _⟩ := substChain_total_bound depth
              (fun f s => expandAt sources depth scope locals f ancestors s) flags
              sources.characters (hav.2.2.2.2.1 hch) (hstat flags)
              (fun h0 s => by subst h0; rfl)
              (fun d hd s his => by subst hd; exact expandAt_static sources d scope locals flags ancestors s his)
              mLen sh.substitutions.reverse set.substitutions.reverse _ rval
              hsub_rev hsubs_rev_len hchain hrlen
            refine ⟨sval, hsval, fun hbr => ⟨hsb1, ?_⟩⟩
            exact substChain_cap_bound depth
              (fun f s => expandAt sources depth scope locals f ancestors s) flags
              sources.characters (hav.2.2.2.2.1 hch) (hstat flags)
              (fun h0 s => by subst h0; rfl)
              (fun d hd s his => by subst hd; exact expandAt_static sources d scope locals flags ancestors s his)
              mLen rescanCap sh.substitutions.reverse set.substitutions.reverse _ rval
              hsub_rev hsubs_rev_len hchain hrlen (hrval_len hbr).2 sval hsval
        obtain ⟨sval, hsval, hsval_len⟩ := hsub_ok
        dsimp only
        rw [postprocess_step (eval := fun mode => expandAt sources depth scope locals mode ancestors) (widths := sources.width) hrval hsval]
        have hmk_len : (bounded = true ∨ caps.regex = true) →
            set.marker.length ≤ sh.limitMarkers.foldl (fun acc a => max acc (exprBound maxObs maxLoop flags depth a)) 0 ∧
            set.marker.length ≤ innerB mLen := by
          intro hbr
          rcases hMark with hnil | ⟨a, ha, hev⟩
          · rw [hnil]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          · obtain ⟨hfa, hal⟩ := hmarkers_ok a ha
            obtain ⟨v, hv, hvb⟩ := hrec_self flags a hfa
            rw [hv] at hev; injection hev with hEq; subst hEq
            exact ⟨Nat.le_trans (hvb hbr).1
              ((foldl_max_le (fun s => exprBound maxObs maxLoop flags depth s) sh.limitMarkers 0).2 a ha),
              Nat.le_trans (hvb hbr).2 (richLengthBound_mono maxObs maxLoop depth hal)⟩
        obtain ⟨out, hout, hout_len⟩ := postprocess_tail_total_bound
          hLim hPad hBL hDW (collect_padding_bound evalMods {} (by decide))
          (fun h => hav.2.2.2.1 (hwidProp h)) hsval_len hmk_len
        rw [hout]
        simp only [Pure.pure, Except.pure]
        exact ⟨some out, rfl, hout_len⟩
    have hscan_ok : ∃ s_out,
        scan (replace sources (expandAt sources depth) scope locals flags ancestors) flags (cString input) none = .ok s_out ∧
        ((bounded = true ∨ caps.regex = true) →
          s_out.length ≤ (cString input).length +
            (keys.map fun key =>
              let (mods, body) := (parseModifiersSyntax key).2.getD ([], key)
              let sh := mods.foldl (collectShape depth flags) {}
              keyPostBound maxObs maxLoop flags depth (fun f s => exprBound maxObs maxLoop f depth s) sh body).sum ∧
          s_out.length ≤ input.length + input.length * keyCap) := by
      by_cases hbr : bounded = true ∨ caps.regex = true
      · obtain ⟨out, hout, hlen⟩ := scan_keys_total_bound
          (replace sources (expandAt sources depth) scope locals flags ancestors) flags
          (fun key =>
            let (mods, body) := (parseModifiersSyntax key).2.getD ([], key)
            let sh := mods.foldl (collectShape depth flags) {}
            keyPostBound maxObs maxLoop flags depth (fun f s => exprBound maxObs maxLoop f depth s) sh body)
          (cString input) none keys hsk
          (fun k hk => let ⟨v, hv, hvb⟩ := hkey_ok k hk; ⟨v, hv, (hvb hbr).1⟩)
        obtain ⟨out2, hout2, hlen2⟩ := scan_keys_total_bound
          (replace sources (expandAt sources depth) scope locals flags ancestors) flags
          (fun _ => keyCap)
          (cString input) none keys hsk
          (fun k hk => let ⟨v, hv, hvb⟩ := hkey_ok k hk; ⟨v, hv, (hvb hbr).2⟩)
        rw [hout] at hout2; injection hout2 with heq; subst heq
        have hsum_cap : ∀ (ks : List Bytes), (ks.map (fun _ => keyCap)).sum = ks.length * keyCap := by
          intro ks
          induction ks with
          | nil => simp
          | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
        have hklen : keys.length ≤ input.length :=
          Nat.le_trans (scanKeys_stats flags (cString input) none keys hsk).1 (cString_length_le input)
        have hcl := cString_length_le input
        have hprod := Nat.mul_le_mul_right keyCap hklen
        rw [hsum_cap keys] at hlen2
        exact ⟨out, hout, fun _ => ⟨hlen, by omega⟩⟩
      · obtain ⟨out, hout⟩ := scan_keys_total
          (replace sources (expandAt sources depth) scope locals flags ancestors) flags
          (cString input) none keys hsk
          (fun k hk => let ⟨v, hv, _⟩ := hkey_ok k hk; ⟨v, hv⟩)
        exact ⟨out, hout, fun h => absurd h hbr⟩
    rcases htime with hnotime | ⟨hct, h35 | hsep⟩
    · rw [expandAt_admitted _ _ _ _ _ _ _ hnotime]
      obtain ⟨out, hout, hlen⟩ := hscan_ok
      refine ⟨out, hout, fun hbr => ?_⟩
      obtain ⟨h1, h2⟩ := hlen hbr
      refine ⟨?_, ?_⟩
      · unfold exprBound
        simp only [hsk, hnotime, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact h1
      · unfold richLengthBound
        dsimp only [innerB, mLen, baseCap, rescanCap, substCap, keyCap] at h2 ⊢
        omega
    · obtain ⟨⟨zone, hzone, habbr⟩, _⟩ := hav.2.1 hct
      obtain ⟨out, hout, hlen⟩ := expandAt_hashFree sources depth scope locals flags ancestors input h35
        (Or.inr ⟨zone, hzone, habbr⟩)
      refine ⟨out, hout, fun hbr => ?_⟩
      have hcl := cString_length_le input
      refine ⟨?_, ?_⟩
      · unfold exprBound
        simp only [hsk]
        by_cases hact : (flags.time && (cString input).contains 37) = true
        · simp only [hact, ↓reduceIte]; omega
        · have hactf := bool_eq_false_of_ne_true hact
          rw [expandAt_admitted _ _ _ _ _ _ _ hactf, scan_hashFree _ flags (cString input) none h35] at hout
          injection hout with hEq; subst hEq
          simp only [hactf, Bool.false_eq_true, ↓reduceIte]; omega
      · unfold richLengthBound
        dsimp only
        omega
    · obtain ⟨⟨zone, hzone, habbr⟩, _⟩ := hav.2.1 hct
      obtain ⟨s_out, hs_out, hs_len⟩ := hscan_ok
      obtain ⟨out, hout, hout_len⟩ := timePass_separated_scan sources flags input zone hzone habbr hsep
        (replace sources (expandAt sources depth) scope locals flags ancestors)
        ⟨s_out, hs_out, fun B hB => hB s_out hs_out⟩
      refine ⟨out, hout, fun hbr => ?_⟩
      obtain ⟨h1, h2⟩ := hs_len hbr
      refine ⟨?_, ?_⟩
      · unfold exprBound
        simp only [hsk]
        by_cases hact : (flags.time && (cString input).contains 37) = true
        · simp only [hact, ↓reduceIte]
          have h := hout_len _ fun s' hs' => by rw [hs_out] at hs'; injection hs' with heq; subst heq; exact h1
          rw [← Nat.add_assoc] at h
          exact h
        · have hactf := bool_eq_false_of_ne_true hact
          simp only [hactf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          change expandAt sources (depth + 1) scope locals flags ancestors input = .ok out at hout
          rw [expandAt_admitted sources scope locals flags ancestors depth input hactf] at hout
          rw [hs_out] at hout; injection hout with heq; subst heq; exact h1
      · unfold richLengthBound
        have h3 := hout_len _ fun s' hs' => by rw [hs_out] at hs'; injection hs' with heq; subst heq; exact h2
        dsimp only [innerB, mLen, baseCap, rescanCap, substCap, keyCap] at h3 ⊢
        omega

theorem expand_rich_total (caps : Caps) (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (name : Bytes → Prop) (maxObs maxLoop : Nat)
    (safe : RichFormat caps flags name maxObs maxLoop [] depthLimit input)
    (available : RichAvailable caps sources scope [] name maxObs maxLoop depthLimit) :
    ∃ output, expand sources scope flags input = .ok output := by
  have hb : (false = true ∨ caps.regex = true) → RichBounded caps sources scope [] name maxObs maxLoop := by
    rintro (h | h)
    · cases h
    · exact available.2.2.2.2.2.2.2.2.1 h
  obtain ⟨out, hout, _⟩ := expandAt_rich_core caps sources name maxObs maxLoop false
    depthLimit scope [] flags [] input available safe hb
  exact ⟨out, expand_of_core_ok hout⟩

theorem expand_rich_length_bound (caps : Caps) (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (name : Bytes → Prop) (maxObs maxLoop : Nat)
    (safe : RichFormat caps flags name maxObs maxLoop [] depthLimit input)
    (available : RichAvailable caps sources scope [] name maxObs maxLoop depthLimit)
    (bounded : RichBounded caps sources scope [] name maxObs maxLoop) :
    ∃ output, expand sources scope flags input = .ok output ∧
      output.length ≤ richLengthBound maxObs maxLoop depthLimit input.length := by
  obtain ⟨out, hout, hlen⟩ := expandAt_rich_core caps sources name maxObs maxLoop true
    depthLimit scope [] flags [] input available safe (fun _ => bounded)
  exact ⟨out, expand_of_core_ok hout, (hlen (Or.inl rfl)).2⟩

theorem expand_rich_exact_bound (caps : Caps) (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (name : Bytes → Prop) (maxObs maxLoop : Nat)
    (safe : RichFormat caps flags name maxObs maxLoop [] depthLimit input)
    (available : RichAvailable caps sources scope [] name maxObs maxLoop depthLimit)
    (bounded : RichBounded caps sources scope [] name maxObs maxLoop) :
    ∃ output, expand sources scope flags input = .ok output ∧
      output.length ≤ exprBound maxObs maxLoop flags depthLimit input := by
  obtain ⟨out, hout, hlen⟩ := expandAt_rich_core caps sources name maxObs maxLoop true
    depthLimit scope [] flags [] input available safe (fun _ => bounded)
  exact ⟨out, expand_of_core_ok hout, (hlen (Or.inl rfl)).1⟩

theorem parseModifiersSyntax_unmodified (key : Bytes) (h : unmodified key = true) :
    parseModifiersSyntax key = ([], none) := by
  cases key with
  | nil => rw [parseModifiersSyntax.eq_def]
  | cons first tail =>
    rw [parseModifiersSyntax.eq_def]
    cases step : modifierPass first tail <;> simp_all [unmodified]

theorem flatKey_implies_richKey (flags : Flags) (name : Bytes → Prop) (depth : Nat)
    (key : Bytes) (hk : FlatKey name key) :
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args, RichFormat {} flags name 0 0 [] depth (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape depth flags) {}
    RichKeyBody {} flags name 0 0 [] depth
      (fun f anc s => RichFormat {} f name 0 0 anc depth s) sh body := by
  rcases hk with ⟨hplain, hname⟩ | ⟨body, rfl⟩
  · have hu : unmodified key = true := by simp_all [plainName, Bool.and_eq_true]
    have hq : (key.head? == some 63) = false := by simp_all [plainName, Bool.and_eq_true]
    have ht : containsTemplate key = false := by simp_all [plainName, Bool.and_eq_true]
    rw [parseModifiersSyntax_unmodified key hu]
    dsimp only [Option.getD_none, List.foldl_nil]
    refine ⟨fun _ hm => (by cases hm), ?_, fun h => (by rcases h with h | h <;> cases h),
      fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    simp only [hq, ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hname, fun h => (by cases h)⟩
  · have hpm_lit : parseModifiersSyntax (108 :: 58 :: body) = ([⟨[108], []⟩], some ([⟨[108], []⟩], body)) := by
      rw [parseModifiersSyntax.eq_def]
      have h1 : modifierPass 108 (58 :: body) = .step ⟨[108], []⟩ 0 := by
        simp only [modifierPass, modifierPrefix, modifierStep, List.headD_cons, List.tail_cons,
          show modifierEnd 58 = true from rfl,
          show (["||", "&&", "!!", "!=", "==", "<=", ">="].map bytes).contains [108, 58] = false from by decide +kernel,
          show (bytes "labdnwETSWPOVL!<>A").contains 108 = true from by decide +kernel]
        rfl
      have h2 : parseModifiersSyntax (58 :: body) = ([], some ([], body)) := by
        rw [parseModifiersSyntax.eq_def]; rfl
      simp [h1, h2]
    rw [hpm_lit]
    refine ⟨fun m hm a ha => (by simp at hm; subst hm; cases ha), ?_,
      fun h => (by rcases h with h | h <;> cases h),
      fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
    trivial

theorem flatFormat_implies_rich_at (flags : Flags) (name : Bytes → Prop) (depth : Nat)
    (input : Bytes) (hf : FlatFormat flags name input) :
    RichFormat {} flags name 0 0 [] (depth + 1) input := by
  obtain ⟨htime, keys, hsk, hkeys⟩ := hf
  exact ⟨Or.inl htime, keys, hsk, fun k hk => flatKey_implies_richKey flags name depth k (hkeys k hk)⟩

theorem flatFormat_implies_rich (flags : Flags) (name : Bytes → Prop)
    (input : Bytes) (hf : FlatFormat flags name input) :
    RichFormat {} flags name 0 0 [] depthLimit input :=
  flatFormat_implies_rich_at flags name 99 input hf

theorem richAvailable_empty (sources : Given σ) (scope : σ) (name : Bytes → Prop) (depth : Nat)
    (admitted : ∀ key, name key → ∀ reason, sources.lookup scope .ordinary [] key ≠ .outside reason) :
    RichAvailable {} sources scope [] name 0 0 depth :=
  ⟨fun sc loc hr => by
    obtain ⟨rfl, rfl⟩ := richReachable_false_eq hr
    exact admitted,
   fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
   fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
   fun h => (by cases h), fun h => (by cases h), fun h => (by rcases h with h | h <;> cases h)⟩

theorem expand_flat_format_total_of_rich (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (name : Bytes → Prop) (safe : FlatFormat flags name input)
    (admitted : ∀ key, name key → ∀ reason, sources.lookup scope .ordinary [] key ≠ .outside reason) :
    ∃ output, expand sources scope flags input = .ok output :=
  expand_rich_total {} sources scope flags input name 0 0
    (flatFormat_implies_rich flags name input safe)
    (richAvailable_empty sources scope name depthLimit admitted)

theorem branchGrammar_implies_rich {f1 f2 name : Bytes → Prop} {timeOk : Prop}
    (himp : ∀ s, f1 s → f2 s) (ht : timeOk) :
    ∀ parts, BranchGrammar f1 name parts → RichBranches f2 name timeOk parts
  | [], _ => trivial
  | [fallback], h => himp fallback h
  | _ :: _ :: rest, ⟨hn, hc, hb, hr⟩ =>
    ⟨hn, ht, himp _ hc, himp _ hb, branchGrammar_implies_rich himp ht rest hr⟩

theorem conditionalFormat_implies_rich (flags : Flags) (name : Bytes → Prop) :
    ∀ depth input, ConditionalFormat flags name depth input →
      RichFormat {} flags name 0 0 [] depth input
  | 0, _, _ => trivial
  | depth + 1, input, ⟨htime, keys, hsk, hkeys⟩ => by
    refine ⟨Or.inl htime, keys, hsk, fun key hk => ?_⟩
    rcases hkeys key hk with hflat | ⟨body, rfl, hbr⟩
    · exact flatKey_implies_richKey flags name depth key hflat
    · have hpm : parseModifiersSyntax (63 :: body) = ([], none) := by
        rw [parseModifiersSyntax.eq_def]; rfl
      rw [hpm]
      dsimp only [Option.getD_none, List.foldl_nil]
      refine ⟨fun _ hm => (by cases hm), ?_, fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
      refine ⟨fun h => (by cases h), fun _ => ?_⟩
      dsimp only [List.head?, beq_self_eq_true, ↓reduceIte, List.tail_cons]
      exact branchGrammar_implies_rich
        (conditionalFormat_implies_rich flags name depth)
        (fun h => by cases h) (splitVisible body) hbr

theorem expand_conditionals_total_of_rich (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (name : Bytes → Prop) (safe : ConditionalFormat flags name depthLimit input)
    (available : ∀ key, name key → ∀ reason, sources.lookup scope .ordinary [] key ≠ .outside reason) :
    ∃ output, expand sources scope flags input = .ok output :=
  expand_rich_total {} sources scope flags input name 0 0
    (conditionalFormat_implies_rich flags name depthLimit input safe)
    (richAvailable_empty sources scope name depthLimit available)

end Tmuxspec.Format
