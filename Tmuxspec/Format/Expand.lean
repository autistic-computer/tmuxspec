import Tmuxspec.Format.Reentry

namespace Tmuxspec.Format

def expand (sources : Given σ) (scope : σ) (flags : Flags) (input : Bytes) : Result :=
  expandWithScratch sources scope flags input

theorem expand_of_core_ok {sources : Given σ} {scope : σ} {flags : Flags} {input output : Bytes}
    (h : expandWithoutScratch sources scope flags input = .ok output) :
    expand sources scope flags input = .ok output := by
  simp [expand, expandWithScratch, h, resumeScratch]

theorem expand_of_core_result {sources : Given σ} {scope : σ} {flags : Flags} {input : Bytes}
    {result : Result} (h : expandWithoutScratch sources scope flags input = result) :
    expand sources scope flags input = resumeScratch sources scope flags input result := by
  rw [expand, expandWithScratch, h]

theorem resumeScratch_disabled (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (result : Result) (disabled : sources.sortScratchEnabled = false) :
    resumeScratch sources scope flags input result = result := by
  cases result with
  | ok output => rfl
  | error reason => cases reason <;> simp [resumeScratch, disabled]

end Tmuxspec.Format
