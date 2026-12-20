import Lean.Elab.Tactic.Basic
import Lean.Meta.Transform
import Tmuxspec.Server.BaseExample
import Tmuxspec.Options.Table

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open Lean Meta Elab Tactic

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private abbrev CheckedValue {α : Type} (expression : α) :=
  { value : α // expression = value }

local elab "check_pane_fixture_value" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (_, expression, value) := (← whnf (← goal.getType)).eq?
      | throwError "expected a checkpoint equality"
    unless value.isMVar do
      throwError "expected an unassigned checkpoint value"
    let evaluated ← withTransparency .all <| Meta.transform expression
      (pre := fun e => do
        if (← isType e) || (← isProof e) then return .done e
        let term ← whnf e
        if term.isAppOf ``Options.Scalar.string || term.isAppOf ``Options.Scalar.command then
          return .done term
        return .continue (some term))
      (skipConstInApp := true)
    value.mvarId!.assign evaluated
  evalTactic (← `(tactic| with_unfolding_all rfl))

local macro "checked_value" : tactic =>
  `(tactic|
    (refine ⟨?value, ?checked⟩
     case checked => check_pane_fixture_value))

private def seedOption (cv : Options.Convert) (cat : Options.Catalog)
    (w : Options.World) (row : Options.Row) : Options.World :=
  let w := if row.server then Options.options_default cv cat w .server row else w
  let w := if row.session then Options.options_default cv cat w .globalSession row else w
  if row.window then Options.options_default cv cat w .globalWindow row else w

private def noOptions : Options.World := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩

private def seedRange (cv : Options.Convert) (start stop : Nat) (w : Options.World) : Options.World :=
  (Options.catalog.rows.extract start stop).foldl (seedOption cv Options.catalog) w

private theorem extendOptions {cv : Options.Convert} {start stop : Nat} {prev next : Options.World}
    (built : seedRange cv 0 start noOptions = prev)
    (more : seedRange cv start stop prev = next) (ordered : start ≤ stop) :
    seedRange cv 0 stop noOptions = next := by
  have joined : Options.catalog.rows.extract 0 start ++ Options.catalog.rows.extract start stop =
      Options.catalog.rows.extract 0 stop := by
    simpa only [Nat.zero_min, Nat.max_eq_right ordered] using
      (Array.extract_append_extract (as := Options.catalog.rows) (i := 0) (j := start) (k := stop))
  have split : seedRange cv 0 stop noOptions =
      seedRange cv start stop (seedRange cv 0 start noOptions) := by
    unfold seedRange
    rw [← joined, Array.foldl_append]
  exact split.trans ((congrArg (seedRange cv start stop) built).trans more)

private def boundary (part : Nat) : Nat := part * Options.catalog.rows.size / 8

private noncomputable def part1 :
    CheckedValue (seedRange workedGiven.convert (boundary 0) (boundary 1) noOptions) := by
  checked_value

private noncomputable def part2 :
    CheckedValue (seedRange workedGiven.convert (boundary 1) (boundary 2) part1.val) := by
  checked_value

private noncomputable def part3 :
    CheckedValue (seedRange workedGiven.convert (boundary 2) (boundary 3) part2.val) := by
  checked_value

private noncomputable def part4 :
    CheckedValue (seedRange workedGiven.convert (boundary 3) (boundary 4) part3.val) := by
  checked_value

private noncomputable def part5 :
    CheckedValue (seedRange workedGiven.convert (boundary 4) (boundary 5) part4.val) := by
  checked_value

private noncomputable def part6 :
    CheckedValue (seedRange workedGiven.convert (boundary 5) (boundary 6) part5.val) := by
  checked_value

private noncomputable def part7 :
    CheckedValue (seedRange workedGiven.convert (boundary 6) (boundary 7) part6.val) := by
  checked_value

private noncomputable def part8 :
    CheckedValue (seedRange workedGiven.convert (boundary 7) (boundary 8) part7.val) := by
  checked_value

private theorem workedSeed :
    seedRange workedGiven.convert 0 (boundary 8) noOptions = part8.val := by
  have empty : seedRange workedGiven.convert 0 (boundary 0) noOptions = noOptions := rfl
  have seeded1 := extendOptions empty part1.property (by decide +kernel)
  have seeded2 := extendOptions seeded1 part2.property (by decide +kernel)
  have seeded3 := extendOptions seeded2 part3.property (by decide +kernel)
  have seeded4 := extendOptions seeded3 part4.property (by decide +kernel)
  have seeded5 := extendOptions seeded4 part5.property (by decide +kernel)
  have seeded6 := extendOptions seeded5 part6.property (by decide +kernel)
  have seeded7 := extendOptions seeded6 part7.property (by decide +kernel)
  have seeded8 := extendOptions seeded7 part8.property (by decide +kernel)
  exact seeded8

private def installWorkedShell (w : Options.World) : Options.World :=
  (Options.options_set_string workedGiven.convert Options.catalog w .globalSession
    (bytes "default-shell") workedStartup.shell false).toOption.getD w

private noncomputable def workedRoot :
    CheckedValue (installWorkedShell part8.val) := by
  checked_value

private noncomputable def workedOptions : Options.World := workedRoot.val

private theorem initial_setup (cv : Options.Convert) (cat : Options.Catalog) (shell : Bytes) :
    Options.initial cv cat ⟨shell, none⟩ =
      let seeded := cat.rows.foldl (seedOption cv cat) noOptions
      (Options.options_set_string cv cat seeded .globalSession
        (bytes "default-shell") shell false).toOption.getD seeded := rfl

private theorem workedOptions_eq :
    Options.initial workedGiven.convert Options.catalog workedStartup = workedOptions := by
  have bound : Options.catalog.rows.size ≤ boundary 8 := by decide +kernel
  have seeded : Options.catalog.rows.foldl (seedOption workedGiven.convert Options.catalog) noOptions =
      part8.val := by
    have eq := workedSeed
    unfold seedRange at eq
    rwa [Array.extract_eq_self_of_le bound] at eq
  calc
    Options.initial workedGiven.convert Options.catalog workedStartup =
        installWorkedShell (Options.catalog.rows.foldl
          (seedOption workedGiven.convert Options.catalog) noOptions) := initial_setup _ _ _
    _ = installWorkedShell part8.val := congrArg installWorkedShell seeded
    _ = workedOptions := workedRoot.property

noncomputable def checkedPaneFixture : State :=
  { initial workedGiven workedStartup with
    options := { workedOptions with sessions := [], windows := [], panes := [] } }

theorem initial_checkedPaneFixture (g : Given)
    (catalogue : g.catalog = Options.catalog) (conversion : g.convert = workedGiven.convert) :
    initial g workedStartup = checkedPaneFixture := by
  simp only [checkedPaneFixture, initial, catalogue, conversion, workedOptions_eq]

theorem foldlM_observe_prefix (step : β → α → Option β) (initial : β) (setup more : List α)
    (observe : β → β → Option γ) :
    (do
      let before ← setup.foldlM step initial
      let after ← (setup ++ more).foldlM step initial
      observe before after) =
    (do
      let before ← setup.foldlM step initial
      let after ← more.foldlM step before
      observe before after) := by
  rw [List.foldlM_append]
  cases setup.foldlM step initial <;> rfl

end Tmuxspec.Server.Panes
