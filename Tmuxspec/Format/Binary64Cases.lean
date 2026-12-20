import Tmuxspec.Format.Fixture

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

example : fixed "#{e|+|f|17|:0.1,0.2}" = .ok (bytes "0.30000000000000004") := by decide +kernel

example : fixed "#{e|*|f|:1e308,10}" = .ok (bytes "inf") := by decide +kernel

example : Binary64.parse (bytes "5e-324") = some (.finite false 0 1) := by decide +kernel

example : ((Binary64.parse (bytes "5e-324")).getD Binary64.zero).div (Binary64.fromInt 2) =
    Binary64.zero := by decide +kernel

example : fixed "#{e|*|f|:-0.0,1}" = .ok (bytes "-0.00") := by decide +kernel

example : fixed "#{e|m|f|:-7,2}" = .ok (bytes "-1.00") := by decide +kernel

example : fixed "#{e|+|f|0|:2.5,0} #{e|+|f|0|:3.5,0}" = .ok (bytes "2 4") := by decide +kernel

example : fixed "#{e|-|f|:-NaN(42),1}" = .ok (bytes "-nan") := by decide +kernel

example : fixed "#{e|+|f|:0x1.8p3,0}" = .ok (bytes "12.00") := by decide +kernel

example : fixed "x#{e|+|f|:12junk,1}y" = .ok (bytes "xy") := by decide +kernel

example : fixed "#{e|==|f|:0,1e-9}/#{e|!=|f|:0,1e-9}" =
    .ok (bytes "0.00/0.00") := by decide +kernel

end Tmuxspec.Format
