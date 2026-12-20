import Tmuxspec.Format.Strftime

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

example : strftime .utc 1709197443 511
    (bytes "%a|%A|%b|%B|%c|%C|%d|%D|%e|%F|%g|%G|%h|%H|%I|%j|%k|%l|%m|%M") =
    (bytes "Thu|Thursday|Feb|February|Thu Feb 29 09:04:03 2024|20|29|02/29/24|29|2024-02-29|24|2024|Feb|09|09|060| 9| 9|02|04", true) := by decide +kernel

example : strftime .utc 1709197443 511
    (bytes "%n|%p|%P|%r|%R|%s|%S|%t|%T|%u|%U|%V|%w|%W|%x|%X|%y|%Y|%z|%Z|%%|%+|%q|%") =
    (bytes "\n|AM|am|09:04:03 AM|09:04|1709197443|03|\t|09:04:03|4|08|09|4|09|02/29/24|09:04:03|24|2024|+0000|UTC|%|%+|%q|%", true) := by decide +kernel

example : strftime .utc 1709197443 511
    (bytes "%-d|%_H|%010Y|%^a|%#Z|%Ec|%Od|%_12m|%-5d|%5z|%05z|%O%|%5Q|%^q|%:z") =
    (bytes "29| 9|0000002024|THU|utc|Thu Feb 29 09:04:03 2024|29|           2|   29|    +00000|0000+00000|%|  %5Q|%^Q|%:z", true) := by decide +kernel

example : strftime .utc 1798761843 511
    (bytes "%a|%A|%b|%B|%c|%C|%d|%D|%e|%F|%g|%G|%h|%H|%I|%j|%k|%l|%m|%M") =
    (bytes "Fri|Friday|Jan|January|Fri Jan  1 00:04:03 2027|20|01|01/01/27| 1|2027-01-01|26|2026|Jan|00|12|001| 0|12|01|04", true) := by decide +kernel

example : strftime .utc 1798761843 511
    (bytes "%n|%p|%P|%r|%R|%s|%S|%t|%T|%u|%U|%V|%w|%W|%x|%X|%y|%Y|%z|%Z|%%|%+|%q|%") =
    (bytes "\n|AM|am|12:04:03 AM|00:04|1798761843|03|\t|00:04:03|5|00|53|5|00|01/01/27|00:04:03|27|2027|+0000|UTC|%|%+|%q|%", true) := by decide +kernel

example : strftime .utc 1798761843 511
    (bytes "%-d|%_H|%010Y|%^a|%#Z|%Ec|%Od|%_12m|%-5d|%5z|%05z|%O%|%5Q|%^q|%:z") =
    (bytes "1| 0|0000002027|FRI|utc|Fri Jan  1 00:04:03 2027|01|           1|    1|    +00000|0000+00000|%|  %5Q|%^Q|%:z", true) := by decide +kernel

example : strftime .utc 1798758000 511
    (bytes "%a|%A|%b|%B|%c|%C|%d|%D|%e|%F|%g|%G|%h|%H|%I|%j|%k|%l|%m|%M") =
    (bytes "Thu|Thursday|Dec|December|Thu Dec 31 23:00:00 2026|20|31|12/31/26|31|2026-12-31|26|2026|Dec|23|11|365|23|11|12|00", true) := by decide +kernel

example : strftime .utc 1798758000 511
    (bytes "%n|%p|%P|%r|%R|%s|%S|%t|%T|%u|%U|%V|%w|%W|%x|%X|%y|%Y|%z|%Z|%%|%+|%q|%") =
    (bytes "\n|PM|pm|11:00:00 PM|23:00|1798758000|00|\t|23:00:00|4|52|53|4|52|12/31/26|23:00:00|26|2026|+0000|UTC|%|%+|%q|%", true) := by decide +kernel

example : strftime .utc 1798758000 511
    (bytes "%-d|%_H|%010Y|%^a|%#Z|%Ec|%Od|%_12m|%-5d|%5z|%05z|%O%|%5Q|%^q|%:z") =
    (bytes "31|23|0000002026|THU|utc|Thu Dec 31 23:00:00 2026|31|          12|   31|    +00000|0000+00000|%|  %5Q|%^Q|%:z", true) := by decide +kernel

example : strftime ⟨20700, bytes "NPT"⟩ 1709240643 511
    (bytes "%a|%A|%b|%B|%c|%C|%d|%D|%e|%F|%g|%G|%h|%H|%I|%j|%k|%l|%m|%M") =
    (bytes "Fri|Friday|Mar|March|Fri Mar  1 02:49:03 2024|20|01|03/01/24| 1|2024-03-01|24|2024|Mar|02|02|061| 2| 2|03|49", true) := by decide +kernel

example : strftime ⟨20700, bytes "NPT"⟩ 1709240643 511
    (bytes "%n|%p|%P|%r|%R|%s|%S|%t|%T|%u|%U|%V|%w|%W|%x|%X|%y|%Y|%z|%Z|%%|%+|%q|%") =
    (bytes "\n|AM|am|02:49:03 AM|02:49|1709240643|03|\t|02:49:03|5|08|09|5|09|03/01/24|02:49:03|24|2024|+0545|NPT|%|%+|%q|%", true) := by decide +kernel

example : strftime ⟨20700, bytes "NPT"⟩ 1709240643 511
    (bytes "%-d|%_H|%010Y|%^a|%#Z|%Ec|%Od|%_12m|%-5d|%5z|%05z|%O%|%5Q|%^q|%:z") =
    (bytes "1| 2|0000002024|FRI|npt|Fri Mar  1 02:49:03 2024|01|           3|    1|    +00545|0000+00545|%|  %5Q|%^Q|%:z", true) := by decide +kernel

example : strftime .utc 67767976233532800 511 (bytes "%Y %C %y %G %g %V") =
    (bytes "-2147483648 -21474837 48 -2147483648 52 01", true) := by decide +kernel

example : strftime .utc 1709164923 511 (bytes "%511Y") =
    (List.replicate 507 48 ++ bytes "2024", true) := by decide +kernel

example : strftime .utc 1709164923 511 (bytes "pre%600Y") =
    (bytes "pre", false) := by decide +kernel

example : strftime .utc 1709164923 8191 (bytes "%8200Y") =
    ([], false) := by decide +kernel

end Tmuxspec.Format
