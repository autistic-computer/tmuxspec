import Tmuxspec.Format.Operators

namespace Tmuxspec.Format

variable {σ : Type}

def LoopReady (sources : Given σ) (scope : σ) (ancestors : List LoopKind) (kind : LoopKind) : Prop :=
  (kind = .windows → sources.hasObject scope .session = true) ∧
  (kind = .panes → sources.hasObject scope .window = true) ∧
  (kind = .options .session ∨ kind = .environment .session → sources.hasObject scope .session = true) ∧
  (kind = .options .window → sources.hasObject scope .window = true) ∧
  (kind = .options .pane → sources.hasObject scope .pane = true) ∧
  (kind.sortScratch = true → kind ∉ ancestors)

def loopTemplate (kind : LoopKind) (current : Bool) (body : Bytes) : Bytes :=
  match if kind.activeTemplate then choose body else none with
  | some (normal, active) => if current then active else normal
  | none => body

def renderRows (eval : Evaluate σ) (flags : Flags) (ancestors : List LoopKind)
    (kind : LoopKind) (rows : List (LoopItem σ)) (body : Bytes) : Result :=
  (rows.zipIdx.mapM fun pair : LoopItem σ × Nat =>
    eval pair.1.scope (rowLocals kind rows.toArray pair.2 ++ pair.1.entries) flags (kind :: ancestors)
      (loopTemplate kind pair.1.current body)).map List.flatten

theorem renderRows_total (eval : Evaluate σ) (flags : Flags) (ancestors : List LoopKind)
    (kind : LoopKind) (rows : List (LoopItem σ)) (body : Bytes)
    (eachRow : ∀ pair ∈ rows.zipIdx, ∃ out,
      eval pair.1.scope (rowLocals kind rows.toArray pair.2 ++ pair.1.entries) flags (kind :: ancestors)
        (loopTemplate kind pair.1.current body) = .ok out) :
    ∃ output, renderRows eval flags ancestors kind rows body = .ok output := by
  let render (pair : LoopItem σ × Nat) :=
    eval pair.1.scope (rowLocals kind rows.toArray pair.2 ++ pair.1.entries) flags (kind :: ancestors)
      (loopTemplate kind pair.1.current body)
  have allRows (items : List (LoopItem σ × Nat))
      (each : ∀ pair ∈ items, ∃ out, render pair = .ok out) :
      ∃ outputs, items.mapM render = .ok outputs := by
    induction items with
    | nil => exact ⟨[], rfl⟩
    | cons item rest ih =>
      obtain ⟨out, hout⟩ := each item (by simp)
      obtain ⟨outputs, houtputs⟩ := ih (fun pair member => each pair (by simp [member]))
      exact ⟨out :: outputs, by simp [List.mapM_cons, hout, houtputs, Bind.bind, Except.bind,
        Pure.pure, Except.pure]⟩
  obtain ⟨outputs, houtputs⟩ := allRows rows.zipIdx eachRow
  refine ⟨outputs.flatten, ?_⟩
  change (rows.zipIdx.mapM render).map List.flatten = .ok outputs.flatten
  simp [houtputs, Except.map]

theorem expandLoop_rows (sources : Given σ) (eval : Evaluate σ) (scope : σ)
    (flags : Flags) (ancestors : List LoopKind) (set : Settings) (kind : LoopKind) (body : Bytes)
    (ready : LoopReady sources scope ancestors kind)
    (observed : sources.loopError scope kind set.sort = none) :
    expandLoop sources eval scope flags ancestors set kind body =
      (renderRows eval flags ancestors kind (sources.loopRows scope kind set.sort) body).map some := by
  have suppress (k : LoopKind) (object : ObjectKind)
      (needed : kind = k → sources.hasObject scope object = true) :
      (kind == k && !sources.hasObject scope object) = false := by
    by_cases eq : kind = k <;> simp [eq, needed]
  obtain ⟨session, window, sessionEntries, winOptions, paneOptions, reentry⟩ := ready
  have optSession := suppress (.options .session) .session (fun h => sessionEntries (.inl h))
  have envSession := suppress (.environment .session) .session (fun h => sessionEntries (.inr h))
  have both : ((kind == .options .session || kind == .environment .session) &&
      !sources.hasObject scope .session) = false := by
    cases h : sources.hasObject scope .session
    · simp only [h, Bool.not_false, Bool.and_true] at optSession envSession ⊢
      rw [optSession, envSession]
      rfl
    · simp [h]
  have scratch : (kind.sortScratch && ancestors.contains kind) = false := by
    cases h : kind.sortScratch <;> simp_all
  unfold expandLoop
  rw [suppress .windows .session session, suppress .panes .window window, both,
    suppress (.options .window) .window winOptions, suppress (.options .pane) .pane paneOptions,
    scratch, observed]
  simp only [Bool.or_self, Bool.false_eq_true, ite_false]
  have finish (values : Except Reason (List Bytes)) :
      (do let items ← values; pure (some items.flatten)) = (values.map List.flatten).map some := by
    cases values <;> rfl
  unfold renderRows loopTemplate
  generalize (if kind.activeTemplate then choose body else none) = templates
  cases templates with
  | none => simpa using finish _
  | some pair => cases pair; simpa using finish _

def loopToken : LoopKind → UInt8
  | .sessions => 83
  | .windows => 87
  | .panes => 80
  | .clients => 76
  | .options _ => 79
  | .environment _ => 86

def LoopSelection (kind : LoopKind) (args : List Bytes) : Prop :=
  match kind with
  | .options selected => optionScope (if args.length == 1 then args.headD [] else []) = some selected
  | .environment selected => environmentScope (if args.length == 1 then args.headD [] else []) = some selected
  | _ => True

theorem replace_loop (sources : Given σ) (eval : Evaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (kind : LoopKind) (key body : Bytes)
    (args : List Bytes)
    (parsed : parseModifiers (eval scope locals flags ancestors) key =
      .ok (some ([⟨[loopToken kind], args⟩], body)))
    (selected : LoopSelection kind args) :
    replace sources eval scope locals flags ancestors key =
      expandLoop sources eval scope flags ancestors (collect {} ⟨[loopToken kind], args⟩) kind body := by
  rw [replace_single _ _ _ _ _ _ _ _ _ parsed]
  let modifier : Modifier := ⟨[loopToken kind], args⟩
  let set := collect {} modifier
  have base : baseValue sources eval scope locals flags ancestors set body =
      expandLoop sources eval scope flags ancestors set kind body := by
    subst set modifier
    cases kind with
    | sessions => rfl
    | windows => rfl
    | panes => rfl
    | clients => rfl
    | options option =>
      by_cases length : args.length = 1 <;>
        simp only [LoopSelection, beq_iff_eq, length, ite_true, ite_false] at selected <;>
        simp [baseValue, loopToken, collect, Settings.has, Settings.withSwitch, length, selected] <;>
        rw [show optionScope (args.head?.getD []) = some option from by simpa using selected]
    | environment environment =>
      by_cases length : args.length = 1 <;>
        simp only [LoopSelection, beq_iff_eq, length, ite_true, ite_false] at selected <;>
        simp [baseValue, loopToken, collect, Settings.has, Settings.withSwitch, length, selected] <;>
        rw [show environmentScope (args.head?.getD []) = some environment from by simpa using selected]
  have post (value : Bytes) :
      postprocess (fun mode => eval scope locals mode ancestors) flags set value sources.width sources.characters = .ok value := by
    subst set modifier
    by_cases length : args.length = 1 <;> cases kind <;>
      simp [loopToken, collect, Settings.has, Settings.withSwitch, length, postprocess, rescanFlags,
        trim, pad, bind, Except.bind, pure, Except.pure]
  change ((baseValue sources eval scope locals flags ancestors set body).bind _) = _
  rw [base]
  cases result : expandLoop sources eval scope flags ancestors set kind body with
  | error reason => rfl
  | ok value =>
    cases value with
    | none => rfl
    | some value =>
      change (postprocess (fun mode => eval scope locals mode ancestors) flags set value sources.width sources.characters).map some = _
      rw [post]
      rfl

theorem loop_spec_with_scratch (sources : Given σ) (scope : σ) (flags : Flags)
    (kind : LoopKind) (key body : Bytes) (args : List Bytes)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[loopToken kind], args⟩], body)))
    (selected : LoopSelection kind args) (ready : LoopReady sources scope [] kind)
    (observed : sources.loopError scope kind (collect {} ⟨[loopToken kind], args⟩).sort = none) :
    expand sources scope flags (braces key) =
      resumeScratch sources scope flags (braces key) (renderRows (expandAt sources 99) flags [] kind
        (sources.loopRows scope kind (collect {} ⟨[loopToken kind], args⟩).sort) body) := by
  apply expand_of_core_result
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_loop _ _ _ _ _ _ _ _ _ _ parsed selected,
    expandLoop_rows _ _ _ _ _ _ _ _ ready observed]
  cases renderRows _ _ _ _ _ _ <;> rfl

theorem loop_spec (sources : Given σ) (scope : σ) (flags : Flags)
    (kind : LoopKind) (key body : Bytes) (args : List Bytes)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[loopToken kind], args⟩], body)))
    (selected : LoopSelection kind args) (ready : LoopReady sources scope [] kind)
    (observed : sources.loopError scope kind (collect {} ⟨[loopToken kind], args⟩).sort = none)
    (disabled : sources.sortScratchEnabled = false := by rfl) :
    expand sources scope flags (braces key) =
      renderRows (expandAt sources 99) flags [] kind
        (sources.loopRows scope kind (collect {} ⟨[loopToken kind], args⟩).sort) body := by
  rw [loop_spec_with_scratch _ _ _ _ _ _ _ frame time parsed selected ready observed,
    resumeScratch_disabled _ _ _ _ _ disabled]

end Tmuxspec.Format
