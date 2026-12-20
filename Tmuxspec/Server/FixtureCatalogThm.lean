import Tmuxspec.Server.ExecState
import Tmuxspec.Options.Table

namespace Tmuxspec.Server.Exec

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem catalog_filter_indices (rows : Array α) [Inhabited α] (p : α → Bool) (indices : List Nat)
    (selected : ((rows.toList.zipIdx.filter fun x => p x.1).map Prod.snd) = indices) :
    rows.filter p = (indices.map fun i => rows[i]!).toArray := by
  let kept := rows.toList.zipIdx.filter fun x => p x.1
  have list : rows.toList.filter p = kept.map Prod.fst := by
    change rows.toList.filter p = (rows.toList.zipIdx.filter (p ∘ Prod.fst)).map Prod.fst
    rw [← List.filter_map, List.zipIdx_map_fst]
  have mapped : kept.map Prod.fst = kept.map (fun x => rows[x.2]!) := by
    apply List.map_congr_left
    intro x member
    have found := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp member).1
    simpa only [Array.getElem!_toList] using (List.getElem!_of_getElem? found).symm
  apply Array.toList_inj.mp
  rewrite [Array.toList_filter, list, mapped, List.toList_toArray, ← selected]
  change kept.map _ = (kept.map Prod.snd).map _
  rewrite [List.map_map]
  rfl

private def rows := Options.catalog.rows

def serverDiffOption (r : Options.Row) : Bool :=
  (["after-new-window", "automatic-rename", "default-shell", "default-size",
    "update-environment", "window-size"].map bytes).contains r.name

def serverDiffRows : Array Options.Row :=
  #[rows[58]!, rows[59]!, rows[104]!, rows[114]!, rows[171]!, rows[198]!]

theorem serverDiffRows_checked : Options.catalog.rows.filter serverDiffOption = serverDiffRows :=
  catalog_filter_indices rows serverDiffOption [58, 59, 104, 114, 171, 198] (by decide +kernel)

def paneNotesOption (r : Options.Row) : Bool :=
  ([
    "automatic-rename", "default-shell", "default-size",
    "main-pane-height", "main-pane-width",
    "other-pane-height", "other-pane-width",
    "pane-base-index", "pane-border-lines", "pane-border-status",
    "pane-floating-border", "window-size"
  ].map bytes).contains r.name

def paneNotesRows : Array Options.Row :=
  #[rows[58]!, rows[59]!, rows[114]!, rows[134]!, rows[135]!, rows[141]!,
    rows[142]!, rows[144]!, rows[147]!, rows[148]!, rows[171]!]

theorem paneNotesRows_checked : Options.catalog.rows.filter paneNotesOption = paneNotesRows :=
  catalog_filter_indices rows paneNotesOption [58, 59, 114, 134, 135, 141, 142, 144, 147, 148, 171] (by decide +kernel)

end Tmuxspec.Server.Exec
