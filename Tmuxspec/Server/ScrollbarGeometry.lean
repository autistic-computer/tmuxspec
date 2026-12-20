import Tmuxspec.Server.FormatsScope
import Tmuxspec.Options.Style

namespace Tmuxspec.Server.ScrollbarGeometry

open Parse (bytes)

def effectiveStyle (ctx : Formats.Context) (st : State) (w : Window) (p : Pane) : Bytes :=
  let name := bytes "pane-scrollbars-style"
  let read := Options.options_get_string ctx.catalog st.options
  ((read (.pane p.id) name).toOption.orElse fun _ => (read (.window w.id) name).toOption).getD []

def dimensions (ctx : Formats.Context) (style : Bytes) : Nat × Nat :=
  if ctx.convert.styleValid style then Options.scrollbarDimensions style else (1, 0)

def cachedDimensions (ctx : Formats.Context) (st : State) (w : Window) (p : Pane) : Option (Nat × Nat) :=
  (st.scrollbarStyles.lookup p.id).orElse fun _ =>
    (Format.scan (fun _ => .error .observation) {} (effectiveStyle ctx st w p)).toOption.map (dimensions ctx)

def onLeft (ctx : Formats.Context) (st : State) (w : Window) : Bool :=
  Formats.optionNumber ctx st (.window w.id) "pane-scrollbars-position" == 1

def reserve (left : Bool) (taken : Nat) (rect : Rect) : Rect :=
  let taken := min taken (rect.w - 1)
  { rect with x := rect.x + (if left then taken else 0), w := max 1 (rect.w - taken) }

def project (ctx : Formats.Context) (st : State) (w : Window) (p : Pane) (rect : Rect) : Option Rect := do
  if Formats.optionNumber ctx st (.window w.id) "pane-scrollbars" != 2 then return rect
  let (width, pad) ← cachedDimensions ctx st w p
  return reserve (onLeft ctx st w) (width + pad) rect

def widen (ctx : Formats.Context) (st : State) (w : Window) (p : Pane) (rect : Find.Rect) : Find.Rect :=
  if Formats.optionNumber ctx st (.window w.id) "pane-scrollbars" != 2 then rect
  else
    let taken : Nat := ((cachedDimensions ctx st w p).map fun (width, pad) => width + pad).getD 0
    { rect with x := rect.x - (if onLeft ctx st w then (taken : Int) else 0), sx := rect.sx + taken }

def missingReason : String := "scrollbar style dimensions unavailable"

def extraOption (ctx : Formats.Context) (st : State) (w : Window)
    (paneId : Nat := w.focus.active) : Option Nat :=
  if Formats.optionNumber ctx st (.window w.id) "pane-scrollbars" != 2 then some 0
  else (paneIn w paneId >>= cachedDimensions ctx st w).map fun (width, pad) => width + pad

def extra (ctx : Formats.Context) (st : State) (w : Window)
    (paneId : Nat := w.focus.active) : Nat :=
  (extraOption ctx st w paneId).getD 0

theorem extraOption_congr (ctx : Formats.Context) {st₁ st₂ : State} {w₁ w₂ : Window} {p₁ p₂ : Nat}
    (hopt : st₁.options = st₂.options)
    (hstyle : st₁.scrollbarStyles.lookup p₁ = st₂.scrollbarStyles.lookup p₂)
    (hid : w₁.id = w₂.id) (hpanes : w₁.panes = w₂.panes) (hp : p₁ = p₂) :
    extraOption ctx st₁ w₁ p₁ = extraOption ctx st₂ w₂ p₂ := by
  subst hp
  unfold extraOption
  have hbars : Formats.optionNumber ctx st₁ (.window w₁.id) "pane-scrollbars" =
      Formats.optionNumber ctx st₂ (.window w₂.id) "pane-scrollbars" := by
    simp [Formats.optionNumber, hopt, hid]
  have hfind : paneIn w₁ p₁ = paneIn w₂ p₁ := by
    simp [paneIn, hpanes]
  rw [hbars, hfind]
  split
  · rfl
  · cases hpane : paneIn w₂ p₁ with
    | none => rfl
    | some p =>
      have hpid : p.id = p₁ := by
        unfold paneIn at hpane
        have hbeq := List.find?_some hpane
        exact beq_iff_eq.mp hbeq
      simp only [Bind.bind, Option.bind, cachedDimensions, effectiveStyle, hopt, hid, hpid, hstyle]

theorem extra_congr (ctx : Formats.Context) {st₁ st₂ : State} {w₁ w₂ : Window} {p₁ p₂ : Nat}
    (hopt : st₁.options = st₂.options)
    (hstyle : st₁.scrollbarStyles.lookup p₁ = st₂.scrollbarStyles.lookup p₂)
    (hid : w₁.id = w₂.id) (hpanes : w₁.panes = w₂.panes) (hp : p₁ = p₂) :
    extra ctx st₁ w₁ p₁ = extra ctx st₂ w₂ p₂ :=
  congrArg (Option.getD · 0) (extraOption_congr ctx hopt hstyle hid hpanes hp)

end Tmuxspec.Server.ScrollbarGeometry
