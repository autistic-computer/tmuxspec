import Tmuxspec.Server.FixtureCatalogThm
import Tmuxspec.Server.ExecFormatListingCases.Fixtures

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def listingOption (row : Options.Row) : Bool :=
  (["automatic-rename", "default-shell", "default-size", "detach-on-destroy",
    "update-environment", "window-size"].map bytes).contains row.name

def listingRows : Array Options.Row :=
  let rows := Options.catalog.rows
  #[rows[58]!, rows[59]!, rows[61]!, rows[104]!, rows[114]!, rows[171]!]

private theorem listingRows_checked : Options.catalog.rows.filter listingOption = listingRows :=
  catalog_filter_indices Options.catalog.rows listingOption
    [58, 59, 61, 104, 114, 171] (by decide +kernel)

theorem listingParams_checked :
    params = { catalog := { rows := listingRows, renames := [] } } :=
  congrArg (fun rows => ({ catalog := { rows, renames := [] } } : Params)) listingRows_checked

end Tmuxspec.Server.Exec.FormatListingCases
