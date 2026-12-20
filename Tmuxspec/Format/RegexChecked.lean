import Tmuxspec.Format.Fixture
import Tmuxspec.Format.ExpandThm

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def regexFixture (input : Bytes) : Result :=
  expand fixture .root { noJobs := true } input

example : regexFixture (bytes "#{s/a|ab/[\\0]/;l:ab}") = .ok (bytes "[ab]") := by decide +kernel
example : regexFixture (bytes "#{s/bc|ab/[\\0]/;l:abc}") = .ok (bytes "[ab]c") := by decide +kernel
example : regexFixture (bytes "#{s/a*?/[\\0]/;l:aa}") = .ok (bytes "[aa]") := by decide +kernel
example : regexFixture (bytes "#{s/(a|ab)(c|bc)/\\1-\\2/;l:abc}") = .ok (bytes "a-bc") := by decide +kernel
example : regexFixture (bytes "#{s/(ab|a)(c|bc)/\\1-\\2/;l:abc}") = .ok (bytes "ab-c") := by decide +kernel
example : regexFixture (bytes "#{s/(a|ab)(c|bcd)(d*)/\\1-\\2-\\3/;l:abcd}") = .ok (bytes "a-bcd-3") := by decide +kernel
example : regexFixture (bytes "#{s/(a+)(a+)/\\1-\\2/;l:aaaa}") = .ok (bytes "aaa-a") := by decide +kernel
example : regexFixture (bytes "#{s/(a*)(a*)/\\1-\\2/;l:aa}") = .ok (bytes "aa-2") := by decide +kernel
example : regexFixture (bytes "#{s/((a)|b)+/\\1-\\2/;l:ab}") = .ok (bytes "b-a") := by decide +kernel
example : regexFixture (bytes "#{s/(|a)(|a)/\\1-\\2/;l:a}") = .ok (bytes "a-2") := by decide +kernel
example : regexFixture (bytes "#{s/(a|b?){2#}/\\1/;l:a}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:^(()|a)+x\\2$,ax}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{s/(a()+)*/\\1/;l:aaa}") = .ok (bytes "aaa") := by decide +kernel
example : regexFixture (bytes "#{m/r:^a{#,2#}$,aa}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:^a{#,#}$,aaa}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:^a{2#}{3#}$,aaaaaa}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{s/a{32768#}|b/X/;l:b}") = .ok (bytes "b") := by decide +kernel
example : regexFixture (bytes "#{m/r:a{2#,1#},aa}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:),a)b}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:a^b,ab}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:^b,a\nb}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:.,\n}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{s/(^a)+/X/;l:aa}") = .ok (bytes "aa") := by decide +kernel
example : regexFixture (bytes "#{m/r:[\\]],\\]}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:[[=a=]],á}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:[[:combining:]],a}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:(a|)x\\1,x}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:(a)|\\1,a}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:(a*){2#}\\1,aa}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{s/(a*){2#}\\1/X/;l:aa}") = .ok (bytes "aa") := by decide +kernel
example : regexFixture (bytes "#{m/r:([abcde]){0#,5#}\\1,abb}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:([abcde]){0#,5#}\\1,abcdee}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:^.$,é}") = .ok (bytes "1") := by decide +kernel
example : regexFixture [35, 123, 109, 47, 114, 58, 46, 44, 128, 125] = .ok (bytes "0") := by decide +kernel
example : regexFixture [35, 123, 109, 47, 114, 58, 195, 44, 195, 169, 125] = .ok (bytes "1") := by decide +kernel
example : regexFixture [35, 123, 109, 47, 114, 58, 94, 46, 36, 44, 237, 160, 128, 125] = .ok (bytes "1") := by decide +kernel
example : regexFixture [35, 123, 109, 47, 114, 58, 94, 46, 36, 44, 248, 136, 128, 128, 128, 125] = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{s/a*/X/;l:é}") = .ok [195, 88, 169, 88] := by decide +kernel
example : regexFixture (bytes "#{s/^a|b/X/;l:xbb}") = .ok (bytes "xXb") := by decide +kernel
example : regexFixture (bytes "#{s/(^)/X/;l:ab}") = .ok (bytes "aXbX") := by decide +kernel
example : regexFixture (bytes "#{s/a*/X/;l:b}") = .ok (bytes "bX") := by decide +kernel
example : regexFixture (bytes "#{s/\\</X/;l:a}") = .ok (bytes "") := by decide +kernel
example : regexFixture (bytes "#{s/\\b/X/;l:a }") = .ok (bytes " ") := by decide +kernel
example : regexFixture (bytes "#{s/(a)?(b)/\\1-\\2/;l:b}") = .ok (bytes "1-b") := by decide +kernel
example : regexFixture (bytes "#{s/$/\\0/;l:a}") = .ok (bytes "a0") := by decide +kernel
example : regexFixture (bytes "#{s/a/X\\/;l:a}") = .ok (bytes "X\\") := by decide +kernel
example : regexFixture (bytes "#{s/a\\/b/c/;l:a/b}") = .ok (bytes "a/b") := by decide +kernel
example : regexFixture (bytes "#{s/########/X/;l:##}") = .ok (bytes "X") := by decide +kernel
example : regexFixture (bytes "#{s/a/X/#{a:105}/;l:A}") = .ok (bytes "X") := by decide +kernel
example : regexFixture (bytes "#{s/a#:b/X/;l:a:b}") = .ok (bytes "X") := by decide +kernel
example : regexFixture (bytes "#{s/a/b/;s/b/c/;l:a}") = .ok (bytes "c") := by decide +kernel
example : regexFixture (bytes "#{m/rp:a,a}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "PREFIX#{s/[a/X/;l:a}TAIL") = .ok (bytes "PREFIXaTAIL") := by decide +kernel
example : regexFixture (bytes "PREFIX#{m/r:a}TAIL") = .ok (bytes "PREFIX") := by decide +kernel

def regexCharacters : Tmuxspec.Find.CharacterTable
  | 0x00c9 => some ⟨0x00e9, 0x00c9, 1187⟩
  | 0x00e9 => some ⟨0x00e9, 0x00c9, 227⟩
  | 0x0131 => some ⟨0x0131, 73, 227⟩
  | 0x03a3 => some ⟨0x03c3, 0x03a3, 1187⟩
  | 0x03c2 => some ⟨0x03c2, 0x03a3, 227⟩
  | 0x03c3 => some ⟨0x03c3, 0x03a3, 227⟩
  | 0x05d0 => some ⟨0x05d0, 0x05d0, 163⟩
  | 0x1f600 => some ⟨0x1f600, 0x1f600, 416⟩
  | 0x212a => some ⟨107, 0x212a, 1187⟩
  | _ => none

def regexLocaleFixture (input : String) : Result :=
  expand {fixture with characters := regexCharacters} .root {noJobs := true} (bytes input)

example : regexLocaleFixture "#{m/ri:ı,I}" = .ok (bytes "1") := by decide +kernel
example : regexLocaleFixture "#{m/ri:ς,σ}" = .ok (bytes "1") := by decide +kernel
example : regexLocaleFixture "#{m/ri:K,k}" = .ok (bytes "0") := by decide +kernel
example : regexLocaleFixture "#{m/ri:[[:lower:]],א}" = .ok (bytes "1") := by decide +kernel
example : regexLocaleFixture "#{s/(ı)\\1/X/i;l:ıI}" = .ok (bytes "X") := by decide +kernel
example : regexLocaleFixture "#{mi:K,k}" = .ok (bytes "1") := by decide +kernel
example : regexLocaleFixture "#{m:[[:alpha:]],א}" = .ok (bytes "1") := by decide +kernel

example : regexFixture (bytes "#{m/r:(a|aa){2#}\\1,aaa}") =
    .error .regex := by decide +kernel

example : regexFixture (bytes "#{m/r:[[:alpha:]-z],a}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:[a-b-c],a}") = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:[[=a=]-z],m}") = .ok (bytes "0") := by decide +kernel

example : regexFixture [35, 123, 109, 47, 114, 58, 128, 44, 240, 159, 152, 128, 125] = .ok (bytes "1") := by decide +kernel
example : expand {fixture with characters := regexCharacters} .root {}
    [35, 123, 109, 47, 114, 105, 58, 128, 44, 240, 159, 152, 128, 125] = .ok (bytes "0") := by decide +kernel
example : regexFixture [35, 123, 109, 47, 114, 58, 91, 128, 93, 44, 128, 125] = .ok (bytes "0") := by decide +kernel
example : regexFixture [35, 123, 109, 47, 114, 58, 195, 91, 169, 93, 44, 195, 169, 125] = .ok (bytes "0") := by decide +kernel
example : regexFixture (bytes "#{m/r:(.*)*,hello world}") = .ok (bytes "1") := by decide +kernel
example : regexFixture (bytes "#{m/r:(é{0#,0#}|\\S*)*,hello world}") = .ok (bytes "1") := by decide +kernel

example : regexFixture
    [35, 123, 115, 47, 92, 83, 123, 50, 35, 125, 124, 128, 47, 92, 92, 92, 49, 47, 120, 59, 108, 58, 248, 136, 128, 128, 128, 125] =
    .ok [248, 136, 128, 128, 128] := by decide +kernel

example : regexFixture [35, 123, 115, 47, 128, 47, 88, 47, 59, 108, 58, 248, 136, 128, 128, 128, 125] =
    .ok [248, 136, 88, 88, 88] := by decide +kernel

example : regexFixture [35, 123, 109, 47, 114, 58, 92, 83, 123, 48, 35, 125, 120, 124, 128, 44, 248, 136, 128, 128, 128, 125] =
    .ok [49] := by decide +kernel

example : regexFixture [35, 123, 109, 47, 114, 58, 91, 128, 93, 44, 194, 128, 125] =
    .ok [48] := by decide +kernel

theorem regex_repeat_dot_1_3_0_2_abc :
    regexFixture (bytes "#{s/(.{1#,3#}){#,2#}/\\\\\\1/;l:abc}") = .ok (bytes "\\c") := by decide +kernel

theorem regex_repeat_dot_1_3_0_2_a :
    regexFixture (bytes "#{s/(.{1#,3#}){#,2#}/\\\\\\1/;l:a}") = .ok (bytes "\\a") := by decide +kernel

theorem regex_repeat_dot_1_3_0_2_ab :
    regexFixture (bytes "#{s/(.{1#,3#}){#,2#}/\\\\\\1/;l:ab}") = .ok (bytes "\\b") := by decide +kernel

theorem regex_repeat_dot_1_3_0_2_abcd :
    regexFixture (bytes "#{s/(.{1#,3#}){#,2#}/\\\\\\1/;l:abcd}") = .ok (bytes "\\d") := by decide +kernel

theorem regex_repeat_dot_1_3_0_2_abcde :
    regexFixture (bytes "#{s/(.{1#,3#}){#,2#}/\\\\\\1/;l:abcde}") = .ok (bytes "\\de") := by decide +kernel

theorem regex_repeat_dot_1_3_0_2_abcdef :
    regexFixture (bytes "#{s/(.{1#,3#}){#,2#}/\\\\\\1/;l:abcdef}") = .ok (bytes "\\def") := by decide +kernel

theorem regex_repeat_dot_1_3_1_2_abc :
    regexFixture (bytes "#{s/(.{1#,3#}){1#,2#}/\\\\\\1/;l:abc}") = .ok (bytes "\\abc") := by decide +kernel

theorem regex_repeat_dot_1_3_1_3_abc :
    regexFixture (bytes "#{s/(.{1#,3#}){1#,3#}/\\\\\\1/;l:abc}") = .ok (bytes "\\abc") := by decide +kernel

theorem regex_repeat_dot_1_3_1_3_abcde :
    regexFixture (bytes "#{s/(.{1#,3#}){1#,3#}/\\\\\\1/;l:abcde}") = .ok (bytes "\\e") := by decide +kernel

theorem regex_repeat_dot_1_3_0_3_abcdef :
    regexFixture (bytes "#{s/(.{1#,3#}){#,3#}/\\\\\\1/;l:abcdef}") = .ok (bytes "\\f") := by decide +kernel

theorem regex_repeat_dot_1_3_star_abc :
    regexFixture (bytes "#{s/(.{1#,3#})*/\\\\\\1/;l:abc}") = .ok (bytes "\\abc") := by decide +kernel

theorem regex_repeat_dot_1_3_star_abcde :
    regexFixture (bytes "#{s/(.{1#,3#})*/\\\\\\1/;l:abcde}") = .ok (bytes "\\de") := by decide +kernel

theorem regex_capture_alt_non_posix :
    regexFixture (bytes "#{s/(a|ab)(c|bcd)(d*)/\\1-\\2-\\3/;l:abcd}") = .ok (bytes "a-bcd-3") := by decide +kernel

theorem regex_repeat_dot_star_abc :
    regexFixture (bytes "#{s/(.)*/\\1/;l:abc}") = .ok (bytes "c") := by decide +kernel

theorem regex_repeat_astar_star_aa :
    regexFixture (bytes "#{s/(a*)*/\\1/;l:aa}") = .ok (bytes "aa") := by decide +kernel

theorem regex_repeat_alt_star_c_abac :
    regexFixture (bytes "#{s/(a|b)*c/\\1/;l:abac}") = .ok (bytes "a") := by decide +kernel

theorem regex_repeat_alt_star_c_abc :
    regexFixture (bytes "#{s/(a|b)*c/\\1/;l:abc}") = .ok (bytes "b") := by decide +kernel

theorem regex_repeat_nested_alt_star_ab :
    regexFixture (bytes "#{s/((a)|b)*/\\1-\\2/;l:ab}") = .ok (bytes "b-a") := by decide +kernel

theorem regex_repeat_nested_alt_star_aba :
    regexFixture (bytes "#{s/((a)|b)*/\\1-\\2/;l:aba}") = .ok (bytes "a-a") := by decide +kernel

theorem regex_repeat_astar_0_2_aa :
    regexFixture (bytes "#{s/(a*){#,2#}/\\1/;l:aa}") = .ok (bytes "1") := by decide +kernel

theorem regex_repeat_astar_1_2_aa :
    regexFixture (bytes "#{s/(a*){1#,2#}/\\1/;l:aa}") = .ok (bytes "aa") := by decide +kernel

theorem regex_repeat_aopt_0_2_a :
    regexFixture (bytes "#{s/(a?){#,2#}/\\1/;l:a}") = .ok (bytes "1") := by decide +kernel

theorem regex_repeat_aopt_1_2_a :
    regexFixture (bytes "#{s/(a?){1#,2#}/\\1/;l:a}") = .ok (bytes "a") := by decide +kernel

theorem regex_repeat_aopt_2_3_a :
    regexFixture (bytes "#{s/(a?){2#,3#}/\\1/;l:a}") = .ok (bytes "a") := by decide +kernel

theorem regex_repeat_aopt_1_3_a :
    regexFixture (bytes "#{s/(a?){1#,3#}/\\1/;l:a}") = .ok (bytes "1") := by decide +kernel

theorem regex_repeat_aopt_2_unbounded_a :
    regexFixture (bytes "#{s/(a?){2#,#}/\\1/;l:a}") = .ok (bytes "a") := by decide +kernel

theorem regex_repeat_nested_multi_0_3_abc :
    regexFixture (bytes "#{s/((ab)|a|b|(bc)|c){#,3#}/\\1-\\2-\\3/;l:abc}") = .ok (bytes "c-2-3") := by decide +kernel

theorem regex_repeat_nested_multi_1_3_abc :
    regexFixture (bytes "#{s/((ab)|a|b|(bc)|c){1#,3#}/\\1-\\2-\\3/;l:abc}") = .ok (bytes "c-ab-3") := by decide +kernel

theorem regex_repeat_nullable_loop_seed11 :
    regexFixture (bytes "#{s/((x*|a+?){2#})+?/\\1-\\2/;l:abc}") = .ok (bytes "a-2b1-2c1-2") := by decide +kernel

theorem regex_repeat_nullable_pair_a :
    regexFixture (bytes "#{s/((x*|a)(y*|a))+/\\1-\\2-\\3/;l:a}") = .ok (bytes "a-a-3") := by decide +kernel

theorem regex_repeat_nullable_pair_aa :
    regexFixture (bytes "#{s/((x*|a)(y*|a))+/\\1-\\2-\\3/;l:aa}") = .ok (bytes "a-2-a") := by decide +kernel

theorem regex_repeat_nullable_pair_aaa :
    regexFixture (bytes "#{s/((x*|a)(y*|a))+/\\1-\\2-\\3/;l:aaa}") = .ok (bytes "a-a-3") := by decide +kernel

theorem regex_repeat_left_assoc_alt_1 :
    regexFixture (bytes "#{s/(x*|a|aa)+/\\1/;l:aa}") = .ok (bytes "aa") := by decide +kernel

theorem regex_repeat_left_assoc_alt_2 :
    regexFixture (bytes "#{s/(x*|aa|a)+/\\1/;l:aa}") = .ok (bytes "a") := by decide +kernel

theorem regex_repeat_empty_group_bounded_aa :
    regexFixture (bytes "#{s/(a()+){#,2#}/\\1/;l:aa}") = .ok (bytes "a") := by decide +kernel

theorem regex_repeat_empty_group_plus_aaa :
    regexFixture (bytes "#{s/(a()+)+/\\1/;l:aaa}") = .ok (bytes "a") := by decide +kernel

theorem regex_repeat_zero_interval_alt :
    regexFixture (bytes "#{s/(a{0#,0#}|b)(b?)/\\1-\\2/;l:b}") = .ok (bytes "b-2") := by decide +kernel

theorem regex_word_boundary_latin1_invalid :
    regexFixture [35, 123, 115, 47, 92, 98, 47, 88, 47, 59, 108, 58, 231, 32, 125] =
    .ok (bytes " ") := by decide +kernel

theorem regex_word_boundary_nonword_invalid :
    regexFixture [35, 123, 115, 47, 92, 98, 47, 88, 47, 59, 108, 58, 128, 32, 125] =
    .ok [128, 32] := by decide +kernel

theorem regex_dup_trailing_dollar_seed31 :
    regexFixture
      [35, 123, 109, 47, 114, 58, 40, 128, 124, 92, 83, 36, 41, 123, 50, 35, 125, 44, 65, 98, 97, 98, 97, 125] =
    .ok (bytes "1") := by decide +kernel

theorem regex_dup_trailing_dollar_nosub :
    regexFixture (bytes "#{m/r:(a$){2#},aa}") = .ok (bytes "1") := by decide +kernel

theorem regex_dup_trailing_dollar_sub_fail :
    regexFixture (bytes "#{s/(a$){2#}/X/;l:aa}") = .ok (bytes "aa") := by decide +kernel

theorem regex_dup_trailing_split_2_4_match :
    regexFixture (bytes "#{m/r:^(a$|b){2#,4#}c$,bbabc}") = .ok (bytes "1") := by decide +kernel

theorem regex_dup_trailing_split_2_4_nomatch :
    regexFixture (bytes "#{m/r:^(a$|b){2#,4#}c$,babbc}") = .ok (bytes "0") := by decide +kernel

theorem regex_dup_bare_boundary_seed35 :
    regexFixture (bytes "#{m/r:(\\b){2#},!!!}") = .ok (bytes "0") := by decide +kernel

theorem regex_dup_sub_boundary_seed38 :
    regexLocaleFixture "#{s/(\\b.){1#,3#}/[\\0]/i;l:σΣς}" = .ok (bytes "[σΣς]") := by decide +kernel

theorem regex_dup_sub_plus_boundary_seed37 :
    regexLocaleFixture "#{s/(\\b\\S{#,2#}|[^]a]{0#,0#})+/\\\\\\1/;l:é_É}" = .ok (bytes "\\É") := by decide +kernel

theorem regex_star_empty_exit_seed31 :
    regexLocaleFixture "#{s/(é*|\\S{2#})*(.{1#,3#})?/\\\\\\1/x;l:σΣς}" = .ok (bytes "\\1") := by decide +kernel

theorem regex_star_empty_rollback_progress :
    regexFixture (bytes "#{s/(x*|a)*(.{1#,2#})/\\1-\\2/;l:aaa}") = .ok (bytes "a-aa") := by decide +kernel

theorem regex_internal_caret_newline_seed33 :
    regexFixture (bytes "#{s/[^]a]{#,2#}^/[\\0]/;l:a\nb}") = .ok (bytes "a[\n]b[0]") := by decide +kernel

theorem regex_internal_caret_vs_bufFirst :
    regexFixture (bytes "#{m/r:.\\`b,\nb}") = .ok (bytes "0") := by decide +kernel

theorem regex_internal_dollar_newline :
    regexFixture (bytes "#{s/a$./[\\0]/;l:a\nb}") = .ok (bytes "[a\n]b") := by decide +kernel

theorem regex_internal_dollar_at_end_fail :
    regexFixture (bytes "#{m/r:a$,a\nb}") = .ok (bytes "0") := by decide +kernel

theorem regex_internal_dollar_vs_bufLast :
    regexFixture (bytes "#{m/r:a\\'\n,a\nb}") = .ok (bytes "0") := by decide +kernel

theorem regex_trailing_assertion_tiebreak_seed35 :
    regexLocaleFixture "#{s/(.{#,2#})+\\b|\\w|a{2#}|.+?/\\\\\\1/i;l:é_É}" = .ok (bytes "\\1") := by decide +kernel

theorem regex_trailing_assertion_vs_plain :
    regexFixture (bytes "#{s/(a)\\b|a/\\1/;l:a}") = .ok (bytes "1") := by decide +kernel

theorem regex_trailing_assertion_cleared_by_char :
    regexFixture (bytes "#{s/((a)\\b|a)-/\\2/;l:a-}") = .ok (bytes "a") := by decide +kernel

theorem regex_dead_backref_optional_star_seed37 :
    regexFixture (bytes "#{s/(a*){2#}\\1*/X/;l:aa}") = .ok (bytes "X") := by decide +kernel

theorem regex_dead_backref_optional_qmark_seed38 :
    regexFixture (bytes "#{s/(a*){2#}\\1?/X/;l:|a}") = .ok (bytes "|X") := by decide +kernel

theorem regex_dup_start_nullable_seed39 :
    regexFixture (bytes "#{s/(^.+?){1#,3#}/[\\0]/x;l:abc}") = .ok (bytes "abc") := by decide +kernel

theorem regex_dup_start_nullable_seed40 :
    regexLocaleFixture "#{s/(^a?\\S+?){2#}/[\\0]/x;l:σΣς}" = .ok (bytes "σΣς") := by decide +kernel

theorem regex_dup_start_unused_alt :
    regexFixture (bytes "#{s/((^a)|b?){1#,2#}/\\1-\\2/;l:a}") = .ok (bytes "a-a") := by decide +kernel

theorem regex_sift_mb_nested_dollar_seed51 :
    regexFixture (bytes "#{s/(($)|(.?){1#,3#}){1#,3#}/\\1-\\2/;l:界😀}") = .ok (bytes "界😀-2") := by decide +kernel

theorem regex_sift_mb_nested_dollar_ascii :
    regexFixture (bytes "#{s/(($)|(.?){1#,3#}){1#,3#}/\\1-\\2/;l:ab}") = .ok (bytes "1-2") := by decide +kernel

theorem regex_sift_mb_nested_dollar_after_ascii :
    regexFixture (bytes "#{s/(($)|(.?){1#,2#}){1#,3#}/\\1-\\2/;l:ab界}") = .ok (bytes "界-2") := by decide +kernel

theorem regex_sift_mb_without_dollar :
    regexFixture (bytes "#{s/((.?){1#,3#}){1#,3#}/\\1-\\2/;l:界😀}") = .ok (bytes "1-2") := by decide +kernel

theorem regex_sift_mb_one_level_mb_vs_ascii :
    regexFixture (bytes "#{s/(($)|(.?)){1#,3#}/\\1-\\2/;l:éé}") = .ok (bytes "é-2") ∧
    regexFixture (bytes "#{s/(($)|(.?)){1#,3#}/\\1-\\2/;l:ab}") = .ok (bytes "1-2") := by decide +kernel

theorem regex_sift_mb_atom_vs_literal :
    regexFixture (bytes "#{s/((a)$|a)./\\1-\\2/;l:aé}") = .ok (bytes "a-a") ∧
    regexFixture (bytes "#{s/((a)$|a)./\\1-\\2/;l:aa}") = .ok (bytes "a-2") ∧
    regexFixture (bytes "#{s/((a)$|a)é/\\1-\\2/;l:aé}") = .ok (bytes "a-2") ∧
    regexFixture (bytes "#{s/((a)$|a)[é]/\\1-\\2/;l:aé}") = .ok (bytes "a-a") := by decide +kernel

theorem regex_sift_mb_icase_length_fold :
    regexLocaleFixture "#{s/((a)$|a)./\\1-\\2/i;l:aé}" = .ok (bytes "a-a") ∧
    regexLocaleFixture "#{s/((a)$|a)./\\1-\\2/i;l:aı}" = .ok (bytes "a-2") := by decide +kernel

section RepeatCapture

open Regex

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem captureSearch_of_phases (table : Tmuxspec.Find.CharacterTable) (fold : Bool)
    (expr : Expr) (input : Bytes) (first : Hit) (allowed : List (List Nat)) (best : Cursor)
    (firstChecked : search table fold expr input = .ok (some first))
    (firstAdmitted : first.cursor.visited.contains [1] = false)
    (needsSift : (!expr.hasNextAssertion || !expr.hasMbAtom ||
      !(subject input (fold || expr.needsMultibyte)).hasMb) = false)
    (allowedChecked :
      ((evalWith table fold (subject input (fold || expr.needsMultibyte)) .record expr
        ⟨first.start, [], []⟩).run' matchBudget).map (fun cursors =>
          (mbAllowed cursors first.cursor.position).eraseDups) = .ok allowed)
    (nonempty : allowed.isEmpty = false)
    (bestChecked :
      ((evalWith table fold (subject input (fold || expr.needsMultibyte)) (.sift allowed) expr
        ⟨first.start, [], []⟩).run' matchBudget).map (fun cursors =>
          (cursors.filter fun (c : Cursor) => c.position == first.cursor.position).head?) = .ok (some best))
    (bestAdmitted : best.visited.contains [1] = false) :
    captureSearch table fold expr input = .ok (some ⟨first.start, best⟩) := by
  let subj := subject input (fold || expr.needsMultibyte)
  unfold captureSearch
  rw [firstChecked]
  simp only [Bind.bind, Except.bind, firstAdmitted, needsSift, Bool.false_eq_true, ite_false]
  change (do
    let recorded ← (evalWith table fold subj .record expr ⟨first.start, [], []⟩).run' matchBudget
    let permitted := (mbAllowed recorded first.cursor.position).eraseDups
    if permitted.isEmpty then return some first
    let sifted ← (evalWith table fold subj (.sift permitted) expr ⟨first.start, [], []⟩).run' matchBudget
    match (sifted.filter fun (c : Cursor) => c.position == first.cursor.position).head? with
    | some c => return if c.visited.contains [1] then none else some ⟨first.start, c⟩
    | none => return some first) = _
  cases recordResult : (evalWith table fold subj .record expr ⟨first.start, [], []⟩).run' matchBudget with
  | error reason =>
    change ((evalWith table fold subj .record expr ⟨first.start, [], []⟩).run' matchBudget).map _ = _
      at allowedChecked
    simp only [recordResult, Except.map] at allowedChecked
    cases allowedChecked
  | ok cursors =>
    change ((evalWith table fold subj .record expr ⟨first.start, [], []⟩).run' matchBudget).map _ = _
      at allowedChecked
    have same : (mbAllowed cursors first.cursor.position).eraseDups = allowed := by
      simpa only [recordResult, Except.map, Except.ok.injEq] using allowedChecked
    simp only [Bind.bind, Except.bind, same, nonempty, Bool.false_eq_true, ite_false]
    cases siftResult :
        (evalWith table fold subj (.sift allowed) expr ⟨first.start, [], []⟩).run' matchBudget with
    | error reason =>
      change ((evalWith table fold subj (.sift allowed) expr ⟨first.start, [], []⟩).run' matchBudget).map _ = _
        at bestChecked
      simp only [siftResult, Except.map] at bestChecked
      cases bestChecked
    | ok candidates =>
      change ((evalWith table fold subj (.sift allowed) expr ⟨first.start, [], []⟩).run' matchBudget).map _ = _
        at bestChecked
      have selected : (candidates.filter fun (c : Cursor) => c.position == first.cursor.position).head? = some best := by
        simpa only [siftResult, Except.map, Except.ok.injEq] using bestChecked
      simp only [selected, bestAdmitted, Bool.false_eq_true, ite_false]
      all_goals rfl

private def noChars : Tmuxspec.Find.CharacterTable := fun _ => none
private def pattern := bytes "((a$)|(.?){1,3}){1,3}"
private def subjectText := bytes "a界😀"

private def compiledPattern : Expr := (compile noChars false pattern).getD .never
private def capturePattern : Expr := intervalReferences true compiledPattern.references compiledPattern

private def first : Hit := ⟨0, ⟨8,
  [(1, 8, 8), (3, 8, 8), (3, 8, 8), (3, 8, 8), (1, 0, 8), (3, 4, 8), (3, 1, 4), (3, 0, 1)],
  [[3, 0, 3], [3, 0, 1]]⟩⟩

private def allowed : List (List Nat) :=
  [[8, 1, 0, 1, 3, 0, 0], [4, 1, 0, 1, 3, 0, 0], [8, 1, 0, 0, 3, 0, 1],
   [8, 1, 0, 1, 3, 0, 1], [4, 1, 0, 0, 3, 0, 1], [4, 1, 0, 1, 3, 0, 1]]

private def selected : Cursor := ⟨8,
  [(1, 8, 8), (3, 8, 8), (3, 8, 8), (3, 8, 8), (1, 1, 8),
   (3, 8, 8), (3, 4, 8), (3, 1, 4), (1, 0, 1), (2, 0, 1)], [[3, 0, 3]]⟩

private theorem first_checked : search noChars false capturePattern subjectText = .ok (some first) :=
  by decide +kernel

private theorem allowed_checked :
    ((evalWith noChars false (subject subjectText capturePattern.needsMultibyte) .record capturePattern
      ⟨first.start, [], []⟩).run' matchBudget).map (fun cursors =>
        (mbAllowed cursors first.cursor.position).eraseDups) = .ok allowed := by decide +kernel

private theorem sift_checked :
    ((evalWith noChars false (subject subjectText capturePattern.needsMultibyte) (.sift allowed) capturePattern
      ⟨first.start, [], []⟩).run' matchBudget).map (fun cursors =>
        (cursors.filter fun (c : Cursor) => c.position == first.cursor.position).head?) =
      .ok (some selected) := by decide +kernel

private theorem capture_checked :
    captureSearch noChars false capturePattern subjectText = .ok (some ⟨first.start, selected⟩) :=
  captureSearch_of_phases noChars false capturePattern subjectText first allowed selected
    first_checked rfl (by decide +kernel) allowed_checked rfl sift_checked rfl

private def replacementText := bytes "\\1-\\2"
private def expected := bytes "1-a"

private theorem substituteAfterParse (table : Tmuxspec.Find.CharacterTable) (fold : Bool)
    (pat replacement input : Bytes) (e : Expr)
    (nonempty : (input.isEmpty || pat.isEmpty) = false)
    (bounded : (decide (pat.length > 512) || decide (input.length > 4096)) = false)
    (compiled : compile table fold pat = some e)
    (characters : checkCharacterInfo table fold e pat input = .ok ())
    (unambiguous : ambiguousInterval e.references e = false) :
    substitute table fold pat replacement input =
      (substituteFrom (captureSearch table fold (intervalReferences true e.references e))
        (pat.head? == some 94) replacement input 0 false).map Prod.fst := by
  simp only [substitute, nonempty, bounded, compiled, characters, unambiguous, Bool.false_eq_true,
    ite_false, Bind.bind, Except.bind]

private theorem substituteFrom_first (find : Matcher) (replacement input : Bytes) (hit : Hit)
    (tail : Bytes) (count : Nat)
    (matched : find input = .ok (some hit))
    (valid : ¬ hit.cursor.position < hit.start)
    (moves : hit.cursor.position ≠ 0)
    (next : substituteFrom find false replacement input hit.cursor.position false = .ok (tail, count)) :
    substituteFrom find false replacement input 0 false =
      .ok (input.take hit.start ++ Regex.replacement input hit replacement ++ tail, count + 1) := by
  rw [substituteFrom.eq_def]
  simp only [Nat.not_lt_zero, dite_false, List.drop_zero, matched, Bind.bind, Except.bind, valid,
    Nat.zero_add, Nat.sub_zero, Bool.false_eq_true, ite_false, moves, next]
  all_goals rfl

private def firstMatcher : Matcher := captureSearch noChars false capturePattern
private def firstSelected : Hit := ⟨first.start, selected⟩

private theorem substitution_checked :
    substitute noChars false pattern replacementText subjectText = .ok expected := by
  have compiled : compile noChars false pattern = some compiledPattern := by with_unfolding_all rfl
  have unfolded := substituteAfterParse noChars false pattern replacementText subjectText compiledPattern
    (by decide +kernel) (by decide +kernel) compiled (by decide +kernel) (by decide +kernel)
  have noAnchor : (pattern.head? == some 94) = false := by decide +kernel
  rw [noAnchor] at unfolded
  have parsed :
      substitute noChars false pattern replacementText subjectText =
        (substituteFrom firstMatcher false replacementText subjectText 0 false).map Prod.fst := unfolded
  have next : substituteFrom firstMatcher false replacementText subjectText firstSelected.cursor.position false =
      .ok ([], 1) := by decide +kernel
  have consumed := substituteFrom_first firstMatcher replacementText subjectText firstSelected [] 1
    capture_checked (by decide +kernel) (by decide +kernel) next
  have output : subjectText.take firstSelected.start ++ Regex.replacement subjectText firstSelected replacementText ++
      [] = expected := by decide +kernel
  rewrite [parsed, consumed]
  change (Except.ok (subjectText.take firstSelected.start ++
    Regex.replacement subjectText firstSelected replacementText ++ []) : Result) = _
  rw [output]

private def exampleKey := bytes "s/((a$)|(.?){1#,3#}){1#,3#}/\\1-\\2/;l:a界😀"

private theorem frameExample : Framed exampleKey := by
  unfold Framed
  decide +kernel

private theorem postprocess_one
    (eval : Flags → Bytes → Result) (flags : Flags) (pat replacement input : Bytes)
    (widths : Widths) (characters : Tmuxspec.Find.CharacterTable)
    (patternArg : eval flags pat = .ok pat) (replacementArg : eval flags replacement = .ok replacement) :
    postprocess eval flags { switches := [.literal], substitutions := [⟨[115], [pat, replacement]⟩] }
      input widths characters = substitute characters false pat replacement input := by
  let cfg : Settings := { switches := [.literal], substitutions := [⟨[115], [pat, replacement]⟩] }
  change postprocess eval flags cfg input widths characters = _
  have noRescan : rescanFlags cfg flags = none := rfl
  have order : cfg.substitutions.reverse = [⟨[115], [pat, replacement]⟩] := rfl
  have noWidth : cfg.has .displayWidth = false := rfl
  have noLength : cfg.has .byteLength = false := rfl
  unfold postprocess
  rw [noRescan, order]
  simp only [Pure.pure, Except.pure, Bind.bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
  simp only [List.headD_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
    Option.getD_some, Option.getD_none, List.contains_nil, patternArg, replacementArg, noLength,
    noWidth, Bool.false_eq_true, ite_false]
  cases substitute characters false pat replacement input <;> rfl

private theorem expand_framed_replaced (g : Given σ) (scope : σ) (flags : Flags)
    (key output : Bytes) (framed : Framed key)
    (noTimePass : (flags.time && (cString (braces key)).contains 37) = false)
    (replaced : replace g (expandAt g 99) scope [] flags [] key = .ok (some output)) :
    expand g scope flags (braces key) = .ok output := by
  apply expand_of_core_ok
  rewrite [expandWithoutScratch, depthLimit, expandAt_admitted _ _ _ _ _ _ _ noTimePass, framed.1]
  exact scan_framed _ _ _ _ framed replaced

private theorem replace_parsed (g : Given σ) (eval : Evaluate σ) (scope : σ) (flags : Flags)
    (key body input output : Bytes) (mods : List Modifier) (settings : Settings)
    (parsed : parseModifiers (eval scope [] flags []) key = .ok (some (mods, body)))
    (collected : mods.foldl collect {} = settings)
    (based : baseValue g eval scope [] flags [] settings body = .ok (some input))
    (processed : postprocess (fun mode => eval scope [] mode []) flags settings input g.width g.characters =
      .ok output) :
    replace g eval scope [] flags [] key = .ok (some output) := by
  simp only [replace, parsed, Bind.bind, Except.bind, Option.getD_some, collected, based, processed]
  all_goals rfl

private theorem renderExample (g : Given Fixture) (out : Bytes)
    (checked : substitute g.characters false pattern replacementText subjectText = .ok out) :
    expand g .root { noJobs := true } (braces exampleKey) = .ok out := by
  let flags : Flags := { noJobs := true }
  let eval := fun flags => expandAt g 99 .root [] flags []
  let mods : List Modifier := [⟨[115], [pattern, replacementText]⟩, ⟨[108], []⟩]
  let cfg : Settings := { switches := [.literal], substitutions := [⟨[115], [pattern, replacementText]⟩] }
  have parsed : parseModifiers (eval flags) exampleKey = .ok (some (mods, subjectText)) :=
    by with_unfolding_all rfl
  have settings : mods.foldl collect {} = cfg := rfl
  have base : baseValue g (expandAt g 99) .root [] flags [] cfg subjectText = .ok (some subjectText) :=
    by with_unfolding_all rfl
  have patArg : eval flags pattern = .ok pattern := by with_unfolding_all rfl
  have repArg : eval flags replacementText = .ok replacementText := by with_unfolding_all rfl
  have processed : postprocess eval flags cfg subjectText g.width g.characters = .ok out :=
    (postprocess_one _ _ _ _ _ _ _ patArg repArg).trans checked
  exact expand_framed_replaced g .root flags exampleKey out frameExample rfl
    (replace_parsed g (expandAt g 99) .root flags exampleKey subjectText subjectText out mods cfg
      parsed settings base processed)

private theorem repeatFixture_checked :
    regexFixture (bytes "#{s/((a$)|(.?){1#,3#}){1#,3#}/\\1-\\2/;l:a界😀}") = .ok (bytes "1-a") := by
  unfold regexFixture
  have frame : bytes "#{s/((a$)|(.?){1#,3#}){1#,3#}/\\1-\\2/;l:a界😀}" = braces exampleKey :=
    by decide +kernel
  rewrite [frame]
  have checked : substitute fixture.characters false pattern replacementText subjectText = .ok expected := by
    rewrite [show fixture.characters = noChars from rfl]
    exact substitution_checked
  exact renderExample fixture expected checked

theorem regex_sift_mb_nonempty_repeat :
    regexFixture (bytes "#{s/((a$)|(.?){1#,3#}){1#,3#}/\\1-\\2/;l:a界😀}") = .ok (bytes "1-a") ∧
    regexFixture (bytes "#{s/((a$)|(.?){1#,3#}){1#,3#}/\\1-\\2/;l:aa}") = .ok (bytes "1-2") ∧
    regexFixture (bytes "#{s/((a)$|.){1#,2#}/\\1-\\2/;l:aé}") = .ok (bytes "é-a") ∧
    regexFixture (bytes "#{s/((a)$|.){1#,2#}/\\1-\\2/;l:aa}") = .ok (bytes "a-2") := by
  refine ⟨repeatFixture_checked, ?_, ?_, ?_⟩ <;> decide +kernel

end RepeatCapture

def regexCapturePair (pat txt : String) : List (List Nat) :=
  match Regex.compile (fun _ => none) false (bytes pat) with
  | some e =>
    match Regex.captureSearch (fun _ => none) false e (bytes txt) with
    | .ok (some h) =>
      let spanList : Option Regex.Span → List Nat
        | none => []
        | some (a, b) => [a, b]
      [spanList (h.cursor.captures.lookup 1), spanList (h.cursor.captures.lookup 2)]
    | _ => []
  | none => []

theorem regex_sift_mb_bounds_and_rollback :
    regexCapturePair "(($)|(.?){1,3}){1,3}" "界😀" = [[0, 7], [0, 0]] ∧
    regexCapturePair "(($)|(.?){1,3}){1,3}" "ab" = [[2, 2], []] ∧
    regexCapturePair "(($)|.){0,3}" "é" = [[0, 2], [0, 0]] ∧
    regexCapturePair "(($)|.){1,3}" "é" = [[0, 2], []] ∧
    regexCapturePair "(($)|.){1,3}" "éé" = [[2, 4], []] ∧
    regexCapturePair "(($)|.){1,4}" "éé" = [[2, 4], [2, 2]] ∧
    regexCapturePair "(a|()|b){1,3}" "ab" = [[1, 2], []] ∧
    regexCapturePair "(a|()|b){1,4}" "ab" = [[1, 2], [1, 1]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Tmuxspec.Format
