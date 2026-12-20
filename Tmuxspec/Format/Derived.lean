import Tmuxspec.Format.Fixture
import Tmuxspec.Format.Binary64Cases
import Tmuxspec.Format.StrftimeCases

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

example : fixed "plain text" = .ok (bytes "plain text") := by decide +kernel
example : fixed "trail#" = .ok (bytes "trail") := by decide +kernel
example : fixed "##" = .ok (bytes "#") := by decide +kernel
example : fixed "###" = .ok (bytes "#") := by decide +kernel
example : fixed "#####" = .ok (bytes "##") := by decide +kernel
example : fixed "##W/###W" = .ok (bytes "#W/#main") := by decide +kernel
example : fixed "#,/#}/#: /#] /#q" = .ok (bytes ",/}/#: /#] /#q") := by decide +kernel
example : fixed "#D/#F/#H/#I/#P/#S/#T/#W/#h" = .ok (bytes "%3/*/box.example/2/0/zed/sh/main/box") := by decide +kernel
example : fixed "#{missing}.after" = .ok (bytes ".after") := by decide +kernel
example : fixed "#{}.after" = .ok (bytes ".after") := by decide +kernel
example : fixed "#{sigil}" = .ok (bytes "#{yes}") := by decide +kernel
example : fixed "x#{#{yes}}y" = .ok (bytes "x1y") := by decide +kernel
example : fixed "#{##{yes}}" = .ok (bytes "#{yes}") := by decide +kernel
example : fixed "#{:yes}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{;l:ok}" = .ok (bytes "ok") := by decide +kernel
example : fixed "#{l;;:yes}!" = .ok (bytes "!") := by decide +kernel
example : fixed "#{junk:#{yes}}" = .ok (bytes "junk:1") := by decide +kernel
example : fixed "p#{yes" = .ok (bytes "p") := by decide +kernel
example : fixed "p#{yes#}q" = .ok (bytes "p") := by decide +kernel
example : fixed "p#(a(b)c)q" = .ok (bytes "pq") := by decide +kernel
example : fixed "p#(a(b)q" = .ok (bytes "p") := by decide +kernel
example : fixed "p##(q)r" = .ok (bytes "p#(q)r") := by decide +kernel
example : fixed "p#(')')q" = .ok (bytes "p')q") := by decide +kernel
example : fixed "#[fg=#W]#W" = .ok (bytes "#[fg=#W]main") := by decide +kernel
example : fixed "##[fg=#W]#W" = .ok (bytes "##[fg=#W]main") := by decide +kernel
example : fixed "###[fg=#{l:red}]x" = .ok (bytes "###[fg=red]x") := by decide +kernel
example : fixed "#[unterminated:#W" = .ok (bytes "#[unterminated:main") := by decide +kernel
example : fixed "#[x#(ignored)y]" = .ok (bytes "#[xy]") := by decide +kernel
example : fixed "#[fg=#{l:x]y}]#W" = .ok (bytes "#[fg=x]y]main") := by decide +kernel
example : fixed "#{l:a##b#,c#}d#:e}" = .ok (bytes "a#b,c}d:e") := by decide +kernel
example : fixed "#{l:#{yes}}" = .ok (bytes "#{yes}") := by decide +kernel
example : fixed "#{l:x##}" = .ok (bytes "x#") := by decide +kernel
example : fixed "#{?yes,Y,N}" = .ok (bytes "Y") := by decide +kernel
example : fixed "#{?no,Y,N}" = .ok (bytes "N") := by decide +kernel
example : fixed "#{?empty,Y,N}" = .ok (bytes "N") := by decide +kernel
example : fixed "#{?1,Y,N}" = .ok (bytes "N") := by decide +kernel
example : fixed "#{?00,Y,N}" = .ok (bytes "N") := by decide +kernel
example : fixed "#{?#{l:1},Y,N}" = .ok (bytes "Y") := by decide +kernel
example : fixed "#{?#{l:0},Y,N}" = .ok (bytes "N") := by decide +kernel
example : fixed "#{?no,A,yes,B,missing,C,D}" = .ok (bytes "B") := by decide +kernel
example : fixed "#{?no,A,missing,B,D}" = .ok (bytes "D") := by decide +kernel
example : fixed "x#{?no,A}y" = .ok (bytes "xy") := by decide +kernel
example : fixed "#{?yes,A}" = .ok (bytes "A") := by decide +kernel
example : fixed "#{?fallback}" = .ok (bytes "fallback") := by decide +kernel
example : fixed "#{?yes,a{b#},z}" = .ok (bytes "a{b}") := by decide +kernel
example : fixed "#{?yes,x#{l:#,}y,z}" = .ok (bytes "x,y") := by decide +kernel
example : fixed "#{?yes,a#,b,z}" = .ok (bytes "a,b") := by decide +kernel
example : fixed "#{?no,A,#{?yes,B,C}}" = .ok (bytes "B") := by decide +kernel
example : fixed "#{?yes,#[fg=red,bg=blue]x,else}" = .ok (bytes "#[fg=red") := by decide +kernel
example : fixed "#{==:a#,b,a#,b}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{==:x,x,y}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{==:,}" = .ok (bytes "1") := by decide +kernel
example : fixed "x#{==:nosplit}y" = .ok (bytes "x") := by decide +kernel
example : fixed "#{!=:a,A}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{<:10,2}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{>:10,2}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{<=:10,10}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{>=:b,aa}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{!:#{no}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{!:no}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{!!:00}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{!!:}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{||:0,,00,#{R:bad}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{&&:1,2,00}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{&&:1,0,#{R:bad}}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{&&:1,}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{||:x}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{m:A*a,#{word}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{m:a*a,#{word}}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{mi:a*a,#{word}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{mr:b+,#{word}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{mri:^aba,#{word}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{mr:[,#{word}}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{mz:bb,#{word}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{mp:bb,#{word}}" = .ok (bytes "1,3") := by decide +kernel
example : fixed "#{mp:A,#{word}}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{mp:absent,#{word}}" = .ok (bytes "") := by decide +kernel
example : fixed "#{mz:,#{word}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{C:alp}" = .error .paneSearch := by decide +kernel
example : fixed "#{Ci:aLP}" = .error .paneSearch := by decide +kernel
example : fixed "#{Cr:^Alpha$}" = .error .paneSearch := by decide +kernel
example : fixed "#{Cr:[}" = .error .paneSearch := by decide +kernel
example : fixed "#{C:}" = .error .paneSearch := by decide +kernel
example : noContext "#{C:Alpha}" = .ok (bytes "0") := by decide +kernel
example : fixed "#{s/b/X:word}" = .ok (bytes "AXaXa") := by decide +kernel
example : fixed "#{s/(b)/<\\1>/i:word}" = .ok (bytes "A<b>a<b>a") := by decide +kernel
example : fixed "#{s/a/X/i;s/X/Y/:word}" = .ok (bytes "YbYbY") := by decide +kernel
example : fixed "#{s/[/Q/:word}" = .ok (bytes "Ababa") := by decide +kernel
example : fixed "#{s/a:word}" = .ok (bytes "Ababa") := by decide +kernel
example : fixed "#{s//X/:word}" = .ok (bytes "Ababa") := by decide +kernel
example : fixed "#{s/#{subpat}/X/:word}" = .ok (bytes "AXaXa") := by decide +kernel
example : fixed "#{s/^/X/:word}" = .ok (bytes "XAbaba") := by decide +kernel
example : fixed "#{s/$/X/:word}" = .ok (bytes "AbabaX") := by decide +kernel
example : fixed "#{s/b*/X/:word}" = .ok (bytes "AXaXaX") := by decide +kernel
example : fixed "#{e/+/f/2:1.25,2.5}" = .ok (bytes "3.75") := by decide +kernel
example : fixed "#{e/-/:2.9,5.2}" = .ok (bytes "-3") := by decide +kernel
example : fixed "#{e/*/:3,4}" = .ok (bytes "12") := by decide +kernel
example : fixed "#{e@/@:7,2}" = .ok (bytes "3") := by decide +kernel
example : fixed "#{e/%/:7,2}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{e/m/:7,2}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{e/==/f:1,1.0000000001}" = .ok (bytes "1.00") := by decide +kernel
example : fixed "#{e/>/:10,2}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{e/+/:,2}" = .ok (bytes "2") := by decide +kernel
example : fixed "#{e/+/:1,2 }X" = .ok (bytes "X") := by decide +kernel
example : fixed "#{e/x/:1,2}X" = .ok (bytes "X") := by decide +kernel
example : fixed "#{e/+/f/101:1,2}X" = .ok (bytes "X") := by decide +kernel
example : fixed "#{e/+//2:1,2}" = .ok (bytes "3.00") := by decide +kernel
example : fixed "#{e/+/f/-1:1,2}" = .ok (bytes "3.000000") := by decide +kernel
example : fixed "#{e:yes}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{e/+/f/2/extra:yes}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{b:path}/#{d:path}" = .ok (bytes "file.txt//one/two") := by decide +kernel
example : fixed "#{d;b:path}" = .ok (bytes ".") := by decide +kernel
example : fixed "#{b;l:/a/b}" = .ok (bytes "/a/b") := by decide +kernel
example : fixed "#{q:shell}" = .ok (bytes "a\\ b\\#c]") := by decide +kernel
example : fixed "#{qs:apost}" = .ok (bytes "'O'\\''Reilly'") := by decide +kernel
example : fixed "#{qs:empty}" = .ok (bytes "''") := by decide +kernel
example : fixed "#{qe:sigil}" = .ok (bytes "##{yes}") := by decide +kernel
example : fixed "#{qh:shell}" = .ok (bytes "a b##c]") := by decide +kernel
example : fixed "#{qa:shell}" = .ok (bytes "\"a b#c]\"") := by decide +kernel
example : fixed "#{qz:shell}" = .ok (bytes "a b#c]") := by decide +kernel
example : fixed "#{E:sigil}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{E;l:#{yes}}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{E;l:pre#{==:bad}after}tail" = .ok (bytes "pretail") := by decide +kernel
example : fixed "#{E:self}" = .ok ((List.replicate 99 (bytes "pre")).flatten ++ (List.replicate 99 (bytes "post")).flatten) := by decide +kernel
example : fixed "#{T:clockfmt}" = .ok (bytes "2024 %") := by decide +kernel
example : fixed "#{T;E:clockfmt}" = .ok (bytes "%Y %%") := by decide +kernel
example : timeEntry "%Y:%S:#{yes}" = .ok (bytes "2024:01:1") := by decide +kernel
example : fixed "#{stamp}" = .ok (bytes "1704067200") := by decide +kernel
example : fixed "#{t:stamp}" = .ok (bytes "Mon Jan  1 00:00:00 2024") := by decide +kernel
example : fixed "#{tp:stamp}" = .ok (bytes "00:00") := by decide +kernel
example : fixed "#{tr:stamp}" = .ok (bytes "1m1s") := by decide +kernel
example : fixed "#{td:future}" = .ok (bytes "-61") := by decide +kernel
example : fixed "#{tr:future}x" = .ok (bytes "x") := by decide +kernel
example : fixed "#{td;tr;tp:stamp}" = .ok (bytes "1m1s") := by decide +kernel
example : fixed "#{t/f/%H#:%M/:stamp}" = .ok (bytes "00:00") := by decide +kernel
example : fixed "#{t/f/#{datefmt}/:stamp}" = .ok (bytes "2024,01") := by decide +kernel
example : fixed "#{t:WALL}" = .ok (bytes "") := by decide +kernel
example : fixed "#{a:65}" = .ok (bytes "A") := by decide +kernel
example : fixed "#{a:31}x" = .ok (bytes "x") := by decide +kernel
example : fixed "#{a:#{l:126}}" = .ok (bytes "~") := by decide +kernel
example : fixed "#{c:red}/#{c:brightred}" = .ok (bytes "800000/ff0000") := by decide +kernel
example : fixed "#{c:default}x" = .ok (bytes "x") := by decide +kernel
example : fixed "#{cf:colour42}" = .ok [27, 91, 51, 56, 59, 53, 59, 52, 50, 109] := by decide +kernel
example : fixed "#{cbf:none}" = .ok [27, 91, 48, 109] := by decide +kernel
example : fixed "#{cbf:blue}" = .ok [27, 91, 52, 52, 109] := by decide +kernel
example : fixed "#{R:ha,3}" = .ok (bytes "hahaha") := by decide +kernel
example : fixed "#{R:a#,b,2}" = .ok (bytes "a,ba,b") := by decide +kernel
example : fixed "a#{R:ha,10001}z" = .ok (bytes "az") := by decide +kernel
example : fixed "a#{R:ha}z" = .ok (bytes "a") := by decide +kernel
example : fixed "a#{R:1234567,10000}z" = .ok (bytes "az") := by decide +kernel
example : fixed "#{A:one,two,three}" = .ok (bytes "") := by decide +kernel
example : status "#{A:one,two,three}" = .ok (bytes "three") := by decide +kernel
example : status "#{A2:one,#{l:x},three}" = .ok (bytes "#{l:x}") := by decide +kernel
example : status "#{A2:one,has#,comma,three}" = .ok (bytes "has#") := by decide +kernel
example : fixed "#{n:wide}/#{w:wide}/#{w;n:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{n:sty}/#{w:sty}" = .ok (bytes "22/3") := by decide +kernel
example : fixed "#{w:escsty}/#{w:badsty}" = .ok (bytes "4/0") := by decide +kernel
example : fixed "#{=2:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{=3:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{=-3:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{=-4:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{=/2/+/:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{=/-3/+/:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{=10001:wide}" = .ok (bytes "A界éZ") := by decide +kernel
example : fixed "#{=bogus:word}" = .ok (bytes "Ababa") := by decide +kernel
example : fixed "#{=1:sty}" = .ok (bytes "#[fg=red]A") := by decide +kernel
example : fixed "#{=-1:sty}" = .ok (bytes "#[fg=red]#[default]C") := by decide +kernel
example : fixed "#{=/2/!/:badsty}" = .ok (bytes "A!") := by decide +kernel
example : fixed "#{=-1:badsty}" = .ok (bytes "A#[bad") := by decide +kernel
example : fixed "#{=/9/!/:hash3}" = .ok (bytes "####x!") := by decide +kernel
example : fixed "#{=1:hash3}" = .ok (bytes "##") := by decide +kernel
example : fixed "#{=1:comb}" = .ok (bytes "e") := by decide +kernel
example : fixed "#{=-1:comb}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{w:badutf8}" = .ok (bytes "1") := by decide +kernel
example : fixed "#{=1:badutf8}" = .ok (bytes "A") := by decide +kernel
example : fixed "#{=-1:badutf8}" = .ok [194, 65, 33] := by decide +kernel
example : fixed "#{p6:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{p-6:wide}" = .error .nonAsciiWidth := by decide +kernel
example : fixed "#{p5:sty}" = .ok (bytes "#[fg=red]AB#[default]C") := by decide +kernel
example : fixed "#{p5;=2:word}" = .ok (bytes "Ab   ") := by decide +kernel
example : fixed "#{p5;=2;n:word}" = .ok (bytes "5") := by decide +kernel
example : fixed "#{=/2/!;=3:word}" = .ok (bytes "Aba!") := by decide +kernel
example : fixed "#{p4;s/b/xx/;=2:word}" = .ok (bytes "Ax  ") := by decide +kernel
example : fixed "#{@shadow}" = .ok (bytes "server") := by decide +kernel
example : fixed "#{status}" = .ok (bytes "on") := by decide +kernel
example : fixed "#{user-keys}" = .ok (bytes "two ten letter") := by decide +kernel
example : fixed "#{user-keys[002]}/#{user-keys[aa]}" = .ok (bytes "two/letter") := by decide +kernel
example : fixed "#{user-keys[3]}/#{status[x]}" = .ok (bytes "/on") := by decide +kernel
example : fixed "#{FOO}/#{SECRET}/#{WALL}" = .ok (bytes "/hidden/1704067200") := by decide +kernel
example : fixed "#{Ic:cup}/#{Ic:absent}/#{If:utf8}" = .ok (bytes "1/0/1") := by decide +kernel
example : fixed "#{Iecf:TERM}" = .ok (bytes "xterm-test") := by decide +kernel
example : fixed "#{I:yes}" = .ok (bytes "1") := by decide +kernel
example : noContext "x#{Ie:TERM}y" = .ok (bytes "xy") := by decide +kernel
example : fixed "#{N:main}/#{Nw:zed}/#{Ns:alpha}" = .ok (bytes "1/0/1") := by decide +kernel
example : noContext "x#{N:main}y" = .ok (bytes "x") := by decide +kernel
example : fixed "#{S:<#S>,[#S]}" = .ok (bytes "[zed]<alpha>") := by decide +kernel
example : fixed "#{Sn:<#S>,[#S]}" = .ok (bytes "<alpha>[zed]") := by decide +kernel
example : fixed "#{Snr:#{loop_index}:#S,#{loop_index}:#S!}" = .ok (bytes "0:zed!1:alpha") := by decide +kernel
example : fixed "#{S:(#{yes})}" = .ok (bytes "()()") := by decide +kernel
example : fixed "#{W:<#I>,[#I]}" = .ok (bytes "[2]<7>") := by decide +kernel
example : fixed "#{Wn:#{window_before_active}/#{window_after_active}/#{next_window_index}/#{prev_window_index}.}" = .ok (bytes "1/0/2/.0/0//7.") := by decide +kernel
example : fixed "#{W:#{next_@tag}/#{prev_@tag}.}" = .ok (bytes "B/./A.") := by decide +kernel
example : noContext "x#{W:#W}y" = .ok (bytes "x") := by decide +kernel
example : fixed "#{P:<#D>,[#D]}" = .ok (bytes "<%1>[%3]") := by decide +kernel
example : fixed "#{Pi:#D.}" = .ok (bytes "%3.%1.") := by decide +kernel
example : fixed "#{Pzr:#D.}" = .ok (bytes "%3.%1.") := by decide +kernel
example : noContext "x#{P:#D}y" = .ok (bytes "x") := by decide +kernel
example : fixed "#{L:#{client_name},}" = .ok (bytes "zoe,ann,") := by decide +kernel
example : fixed "#{Ln:#{client_name}:#{loop_last_flag};}" = .ok (bytes "ann:0;zoe:1;") := by decide +kernel
example : fixed "#{O:#{option_name}=#{option_value}:#{loop_last_flag}}" = .ok (bytes "@local=local:1") := by decide +kernel
example : fixed "#{Ogp:#{option_name}}" = .ok (bytes "") := by decide +kernel
example : fixed "#{Ov:#{?#{==:#{option_name},user-keys},#{option_array_key}/#{option_array_count}.,}}" = .ok (bytes "2/3.10/3.aa/3.") := by decide +kernel
example : fixed "#{V:#{environ_name}:#{environ_value}:#{environ_hidden}#{environ_removed};}" = .ok (bytes "FOO::01;SECRET:hidden:10;VISIBLE:visible:00;") := by decide +kernel
example : fixed "#{Vc:#{environ_name}=#{environ_value}}" = .ok (bytes "JOB=origin") := by decide +kernel
example : fixed "#{Vsg:#{environ_name}}" = .ok (bytes "") := by decide +kernel
example : fixed "#{Vc:#{environ_name}=#D/#F/#H/#I/#P/#S/#T/#W/#h/#{yes}/#{SECRET}}" = .ok (bytes "JOB=%3/*/box.example/2/0/zed/sh/main/box/1/hidden") := by decide +kernel
example : fixed "#{O:#{option_name}=#D/#F/#H/#I/#P/#S/#T/#W/#h/#{yes}/#{SECRET}}" = .ok (bytes "@local=%3/*/box.example/2/0/zed/sh/main/box/1/hidden") := by decide +kernel

def widthFixture (input : Bytes) : Given Unit where
  lookup _ _ _ name := if name == bytes "@sample" then .text input else .missing
  width point := ([(0xe9, 1), (0x754c, 2), (0x301, 0), (0x200d, 0),
    (0x1f4bb, 2), (0x110000, 1)] : List (Nat × Nat)).lookup point

def widthCheck (input : Bytes) (format : String) : Result :=
  expand (widthFixture input) () {} (bytes format)

def widthChecks (input : Bytes) : List Result :=
  ["=2", "=-2", "p9", "p-9", "w", "n"].map fun modifier =>
    widthCheck input ("#{" ++ modifier ++ ":@sample}")

example : widthChecks (bytes "AéZ") =
    [bytes "Aé", bytes "éZ", bytes "AéZ      ", bytes "      AéZ", bytes "3", bytes "4"].map Except.ok := by decide +kernel

example : widthChecks (bytes "A界Z") =
    [bytes "A", bytes "Z", bytes "A界Z     ", bytes "     A界Z", bytes "4", bytes "5"].map Except.ok := by decide +kernel

example : widthChecks (bytes "AéZ") =
    [bytes "Ae", bytes "éZ", bytes "AéZ      ", bytes "      AéZ", bytes "3", bytes "5"].map Except.ok := by decide +kernel

example : widthChecks (bytes "A👩‍💻Z") =
    [bytes "A", bytes "Z", bytes "A👩‍💻Z   ", bytes "   A👩‍💻Z", bytes "6", bytes "13"].map Except.ok := by decide +kernel

example : widthChecks (bytes "A🇺🇸Z") =
    [bytes "A🇺", bytes "🇸Z", bytes "A🇺🇸Z     ", bytes "     A🇺🇸Z", bytes "4", bytes "10"].map Except.ok := by decide +kernel

example : widthChecks (bytes "A☝Z") =
    [bytes "A", bytes "Z", bytes "A☝Z     ", bytes "     A☝Z", bytes "4", bytes "5"].map Except.ok := by decide +kernel

example : widthChecks [65, 194, 65, 90] =
    [bytes "AA", [65, 194, 65, 90], [65, 194, 65, 90, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 65, 194, 65, 90], bytes "2", bytes "4"].map Except.ok := by decide +kernel

example : widthChecks [65, 226, 65, 90] =
    [bytes "AA", [65, 226, 65, 90], [65, 226, 65, 90, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 65, 226, 65, 90], bytes "1", bytes "4"].map Except.ok := by decide +kernel

example : widthChecks [65, 226, 130, 90] =
    [bytes "AZ", [65, 226, 130, 90], [65, 226, 130, 90, 32, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 32, 65, 226, 130, 90], bytes "1", bytes "4"].map Except.ok := by decide +kernel

example : widthChecks [65, 224, 128, 128, 90] =
    [bytes "AZ", [65, 224, 128, 128, 90], [65, 224, 128, 128, 90, 32, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 32, 65, 224, 128, 128, 90], bytes "2", bytes "5"].map Except.ok := by decide +kernel

example : widthChecks [65, 237, 160, 128, 90] =
    [bytes "AZ", [65, 237, 160, 128, 90], [65, 237, 160, 128, 90, 32, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 32, 65, 237, 160, 128, 90], bytes "2", bytes "5"].map Except.ok := by decide +kernel

example : widthChecks [65, 244, 144, 128, 128, 90] =
    [[65, 244, 144, 128, 128], [244, 144, 128, 128, 90], [65, 244, 144, 128, 128, 90, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 65, 244, 144, 128, 128, 90], bytes "3", bytes "6"].map Except.ok := by decide +kernel

example : widthChecks [65, 128, 90] =
    [bytes "AZ", [65, 128, 90], [65, 128, 90, 32, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 32, 65, 128, 90], bytes "2", bytes "3"].map Except.ok := by decide +kernel

example : widthChecks (bytes "AZ") =
    [bytes "AZ", bytes "AZ", bytes "AZ       ", bytes "       AZ", bytes "2", bytes "4"].map Except.ok := by decide +kernel

example : widthChecks (bytes "é#[fg=red]界") =
    [bytes "é#[fg=red]", bytes "#[fg=red]界", bytes "é#[fg=red]界", bytes "é#[fg=red]界", bytes "3", bytes "14"].map Except.ok := by decide +kernel

example : widthChecks [226, 130] =
    [bytes "", [226, 130], [226, 130, 32, 32, 32, 32, 32, 32, 32, 32, 32], [32, 32, 32, 32, 32, 32, 32, 32, 32, 226, 130], bytes "0", bytes "2"].map Except.ok := by decide +kernel

example : widthCheck (bytes "A界Z") "#{mp:界,#{@sample}}" =
    .ok (bytes "1,2") := by decide +kernel

example : widthCheck (bytes "A界Z") "#{mp:Z,#{@sample}}" =
    .ok (bytes "3") := by decide +kernel

example : widthCheck (bytes "A#[align=right]界Z") "#{mp:界,#{@sample}}" =
    .ok (bytes "1,2") := by decide +kernel

example : widthCheck (bytes "A#[align=right]界Z") "#{mp:Z,#{@sample}}" =
    .ok (bytes "3") := by decide +kernel

example : widthCheck (bytes "A👩‍💻Z") "#{mp:Z,#{@sample}}" =
    .ok (bytes "5") := by decide +kernel

example : widthCheck (bytes "A👩‍💻Z") "#{mp:💻,#{@sample}}" =
    .ok (bytes "3,4") := by decide +kernel

example : widthCheck (bytes "A#[align=right]éZ") "#{mp:Z,#{@sample}}" =
    .ok (bytes "2") := by decide +kernel

end Tmuxspec.Format
