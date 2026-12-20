import Tmuxspec.Format.Witness

namespace Tmuxspec.Format.Witness

open Tmuxspec.Parse (bytes)
open Tmuxspec.Server (State Session Window Winlink Pane Client WellFormed
  TargetExists paneOwners)
open Tmuxspec.Server.Formats (Context Scope given scopeOf expandIn expandFor
  CatalogDisjoint OptionNamesValid BuiltinObservations ModelledBuiltin
  optionValue builtin lookup loopRows loopError builtinClassification
  natText objectId paneBaseIndex panePosition)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem expandAt_admitted_hypotheses_hold :
    (({ time := true } : Flags).time && (cString (bytes "pane=#{pane_id}")).contains 37) = false := by
  decide +kernel

theorem expandAt_admitted_witness :
    expandAt richSource 100 .root [] { time := true } [] (bytes "pane=#{pane_id}") =
      .ok (bytes "pane=%2") := by
  rw [expandAt_admitted richSource .root [] { time := true } [] 99 _ expandAt_admitted_hypotheses_hold]
  decide +kernel

theorem cString_nonzero_hypotheses_hold : (0 : UInt8) ∉ bytes "status:dev" := by
  decide +kernel

theorem cString_nonzero_witness :
    cString (bytes "status:dev") = bytes "status:dev" :=
  cString_nonzero _ cString_nonzero_hypotheses_hold

theorem expand_plain_hypotheses_hold :
    (cString (bytes "100%" ++ [0, 35, 83])).contains 35 = false ∧
    (({} : Flags).time && (cString (bytes "100%" ++ [0, 35, 83])).contains 37) = false := by
  decide +kernel

theorem expand_plain_witness :
    expand richSource .root {} (bytes "100%" ++ [0, 35, 83]) = .ok (bytes "100%") :=
  (expand_plain richSource .root {} _ expand_plain_hypotheses_hold.1
    expand_plain_hypotheses_hold.2).trans (by decide +kernel)

theorem expand_hash_hash_witness :
    expand richSource .root {} (bytes "#####") = .ok (bytes "##") := by
  rw [show bytes "#####" = List.replicate 5 35 by decide +kernel]
  exact (expand_hash_hash richSource .root {} 5).trans (by decide +kernel)

theorem scan_hash_style_witness :
    scan (replace richSource (expandAt richSource 99) .root [] {} []) {}
      (bytes "##[fg=red,#S]") none = .ok (bytes "##[fg=red,#S]") := by
  have h := scan_hash_style (replace richSource (expandAt richSource 99) .root [] {} []) {} 1
    (bytes "fg=red,#S]") none
  have hbytes : List.replicate 2 (35 : UInt8) ++ 91 :: bytes "fg=red,#S]" = bytes "##[fg=red,#S]" := by
    decide +kernel
  have hbound : (seek [93] 0 (bytes "##[fg=red,#S]")).map ((bytes "##[fg=red,#S]").length - ·) = some 1 := by
    decide +kernel
  rw [hbytes, hbound] at h
  have hrest : scan (replace richSource (expandAt richSource 99) .root [] {} []) {}
      (bytes "fg=red,#S]") (some 1) = .ok (bytes "fg=red,#S]") := by
    decide +kernel
  rw [hrest] at h
  exact h.trans (by decide +kernel)

theorem scan_even_hashes_hypotheses_hold :
    (bytes "pane").head? ≠ some 35 ∧ (bytes "pane").head? ≠ some 91 := by
  decide +kernel

theorem scan_even_hashes_witness :
    scan (replace richSource (expandAt richSource 99) .root [] {} []) {}
      (bytes "####pane") none = .ok (bytes "##pane") := by
  have h := scan_even_hashes (replace richSource (expandAt richSource 99) .root [] {} []) {} 2
    (bytes "pane") none scan_even_hashes_hypotheses_hold.1 scan_even_hashes_hypotheses_hold.2
  rw [show List.replicate (2 * 2) (35 : UInt8) ++ bytes "pane" = bytes "####pane" by
    decide +kernel] at h
  exact h.trans (by decide +kernel)

theorem expand_hash_hash_prefix_hypotheses_hold :
    (cString (bytes "pane=#{pane_id}")).head? ≠ some 35 ∧
    (cString (bytes "pane=#{pane_id}")).head? ≠ some 91 ∧
    (({} : Flags).time && (cString (bytes "pane=#{pane_id}")).contains 37) = false := by
  decide +kernel

theorem expand_hash_hash_prefix_witness :
    expand richSource .root {} (bytes "##pane=#{pane_id}") = .ok (bytes "#pane=%2") := by
  rw [show bytes "##pane=#{pane_id}" = 35 :: 35 :: bytes "pane=#{pane_id}" by decide +kernel]
  exact (expand_hash_hash_prefix richSource .root {} (bytes "pane=#{pane_id}")
    expand_hash_hash_prefix_hypotheses_hold.1 expand_hash_hash_prefix_hypotheses_hold.2.1
    expand_hash_hash_prefix_hypotheses_hold.2.2).trans (by decide +kernel)

theorem style_ordinary_hash_hypotheses_hold :
    ((83 : UInt8) ≠ 40 ∧ (83 : UInt8) ≠ 123 ∧ (83 : UInt8) ≠ 91 ∧ (83 : UInt8) ≠ 35 ∧
      (83 : UInt8) ≠ 44 ∧ (83 : UInt8) ≠ 125) ∧
    (1 : Nat) ≤ (bytes "]").length := by
  decide +kernel

theorem style_ordinary_hash_witness :
    hashStep {} (some 1) (83 :: bytes "]") = .ok (.next [35, 83] 1 (some 1)) :=
  style_ordinary_hash {} 1 83 (bytes "]") style_ordinary_hash_hypotheses_hold.1
    style_ordinary_hash_hypotheses_hold.2

theorem alias_spec_witness :
    expand richSource .root {} (bytes "#S") = .ok (bytes "dev") ∧
    expand richSource .root {} (bytes "#D") = .ok (bytes "%2") := by
  have hs := alias_spec richSource .root {} (83, bytes "session_name") (by decide +kernel)
  have hd := alias_spec richSource .root {} (68, bytes "pane_id") (by decide +kernel)
  rw [show [35, (83 : UInt8)] = bytes "#S" by decide +kernel] at hs
  rw [show [35, (68 : UInt8)] = bytes "#D" by decide +kernel] at hd
  exact ⟨hs.trans (by decide +kernel), hd.trans (by decide +kernel)⟩

theorem framed_session_name : Framed (bytes "session_name") :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem scan_framed_result_witness :
    scan (replace richSource (expandAt richSource 99) .root [] {} []) {}
      (braces (bytes "session_name")) = .ok (bytes "dev") :=
  (scan_framed_result _ {} _ framed_session_name).trans (by decide +kernel)

theorem expandAt_framed_witness :
    expandAt richSource 100 .root [] {} [] (braces (bytes "session_name")) = .ok (bytes "dev") :=
  (expandAt_framed richSource .root [] {} [] 99 _ framed_session_name rfl).trans (by decide +kernel)

theorem expand_lookup_hypotheses_hold :
    plainName (bytes "session_name") = true ∧ Framed (bytes "session_name") ∧
    (({} : Flags).time && (braces (bytes "session_name")).contains 37) = false :=
  ⟨by decide +kernel, framed_session_name, rfl⟩

theorem expand_lookup_witness :
    expand richSource .root {} (bytes "#{session_name}") = .ok (bytes "dev") := by
  rw [show bytes "#{session_name}" = braces (bytes "session_name") by decide +kernel]
  exact (expand_lookup richSource .root {} _ expand_lookup_hypotheses_hold.1
    expand_lookup_hypotheses_hold.2.1 expand_lookup_hypotheses_hold.2.2).trans (by decide +kernel)

theorem expand_literal_hypotheses_hold :
    Framed (108 :: 58 :: bytes "a#,b##c") ∧
    (({} : Flags).time && (braces (108 :: 58 :: bytes "a#,b##c")).contains 37) = false :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, rfl⟩

theorem expand_literal_witness :
    expand richSource .root {} (bytes "#{l:a#,b##c}") = .ok (bytes "a,b#c") := by
  rw [show bytes "#{l:a#,b##c}" = braces (108 :: 58 :: bytes "a#,b##c") by decide +kernel]
  exact (expand_literal richSource .root {} _ expand_literal_hypotheses_hold.1
    expand_literal_hypotheses_hold.2).trans (by decide +kernel)

theorem truth_iff_witness :
    truth (bytes "00") = true ∧ truth (bytes "0") = false ∧ truth [] = false := by
  refine ⟨(truth_iff (bytes "00")).mpr (by decide +kernel), ?_, ?_⟩
  · cases h : truth (bytes "0") with
    | false => rfl
    | true => exact (((truth_iff (bytes "0")).mp h).2 (by decide +kernel)).elim
  · cases h : truth [] with
    | false => rfl
    | true => exact (((truth_iff []).mp h).1 rfl).elim

theorem conditional_found_hypotheses_hold :
    lookupValue richSource .root [] {} (bytes "pane_active") = .ok (some (bytes "1")) := by
  decide +kernel

theorem conditional_found_witness :
    conditional (lookupValue richSource .root [] {}) (expandAt richSource 99 .root [] {} [])
      [bytes "pane_active", bytes "#{session_name}", bytes "off"] = .ok (bytes "dev") :=
  (conditional_found _ _ _ _ _ _ conditional_found_hypotheses_hold).trans (by decide +kernel)

theorem conditional_missing_hypotheses_hold :
    lookupValue richSource .root [] {} (bytes "missing_flag") = .ok none ∧
    expandAt richSource 99 .root [] {} [] (bytes "missing_flag") = .ok (bytes "missing_flag") := by
  decide +kernel

theorem conditional_missing_witness :
    conditional (lookupValue richSource .root [] {}) (expandAt richSource 99 .root [] {} [])
      [bytes "missing_flag", bytes "hit", bytes "#{pane_active}", bytes "active", bytes "idle"] =
      .ok (bytes "active") := by
  rw [conditional_missing _ _ _ _ _ _ conditional_missing_hypotheses_hold.1
    conditional_missing_hypotheses_hold.2]
  decide +kernel

theorem expand_conditional_hypotheses_hold :
    Framed (63 :: bytes "missing_flag,hit,#{pane_active},active,idle") ∧
    (({} : Flags).time &&
      (braces (63 :: bytes "missing_flag,hit,#{pane_active},active,idle")).contains 37) = false :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, rfl⟩

theorem expand_conditional_witness :
    expand richSource .root {} (bytes "#{?missing_flag,hit,#{pane_active},active,idle}") =
      .ok (bytes "active") := by
  rw [show bytes "#{?missing_flag,hit,#{pane_active},active,idle}" =
      braces (63 :: bytes "missing_flag,hit,#{pane_active},active,idle") by decide +kernel]
  exact (expand_conditional richSource .root {} _ expand_conditional_hypotheses_hold.1
    expand_conditional_hypotheses_hold.2).trans (by decide +kernel)

theorem conditional_select_witness :
    selectBranch (lookupValue richSource .root [] {}) (expandAt richSource 99 .root [] {} [])
      [bytes "missing_flag", bytes "hit", bytes "#{pane_active}", bytes "active", bytes "idle"] =
      .ok (some (bytes "active")) ∧
    conditional (lookupValue richSource .root [] {}) (expandAt richSource 99 .root [] {} [])
      [bytes "missing_flag", bytes "hit", bytes "#{pane_active}", bytes "active", bytes "idle"] =
      .ok (bytes "active") := by
  refine ⟨by decide +kernel, ?_⟩
  rw [conditional_select]
  decide +kernel

theorem parse_single_modifier_hypotheses_hold :
    modifierPass 112 (bytes "6:session_name") = .step ⟨[112], [bytes "6"]⟩ 1 ∧
    (bytes "6:session_name").drop 1 = 58 :: bytes "session_name" := by
  refine ⟨?_, by decide +kernel⟩
  have htail : bytes "6:session_name" = 54 :: 58 :: bytes "session_name" := by decide +kernel
  have hsix : bytes "6" = [54] := by decide +kernel
  have hseek : seek [58, 59] 0 (54 :: 58 :: bytes "session_name") = some 1 := by decide +kernel
  rw [htail, hsix]
  simp only [modifierPass, modifierPrefix, modifierStep, List.headD_cons, List.tail_cons,
    show modifierEnd 54 = false by decide,
    show punctuation 54 = false by decide,
    show (["||", "&&", "!!", "!=", "==", "<=", ">="].map bytes).contains [112, 54] = false by decide +kernel,
    show (bytes "labdnwETSWPOVL!<>A").contains 112 = false by decide +kernel,
    show (bytes "ImCLNPSOVst=pReqWcA").contains 112 = true by decide +kernel,
    hseek, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, List.take_succ_cons, List.take_zero]
  rfl

theorem parse_single_modifier_witness :
    parseModifiers (expandAt richSource 99 .root [] {} []) (bytes "p6:session_name") =
      .ok (some ([⟨[112], [bytes "6"]⟩], bytes "session_name")) := by
  rw [show bytes "p6:session_name" = 112 :: bytes "6:session_name" by decide +kernel]
  exact (parse_single_modifier _ _ _ _ _ _ parse_single_modifier_hypotheses_hold.1
    parse_single_modifier_hypotheses_hold.2).trans (by decide +kernel)

theorem parse_bare_witness :
    parseModifiers (expandAt richSource 99 .root [] {} []) (bytes "b:pane_current_path") =
      .ok (some ([⟨[98], []⟩], bytes "pane_current_path")) := by
  rw [show bytes "b:pane_current_path" = [98] ++ 58 :: bytes "pane_current_path" by decide +kernel]
  exact parse_bare _ [98] (bytes "pane_current_path") (by decide +kernel)

theorem replace_single_witness :
    replace richSource (expandAt richSource 99) .root [] {} [] (bytes "b:pane_current_path") =
      .ok (some (bytes "app.c")) :=
  (replace_single richSource (expandAt richSource 99) .root [] {} []
    (bytes "b:pane_current_path") (bytes "pane_current_path") ⟨[98], []⟩
    parse_bare_witness).trans (by decide +kernel)

theorem byteCompare_witness :
    List.Lex (· < ·) (bytes "alpha") (bytes "zeta") ∧
    byteCompare (bytes "dev") (bytes "dev") = .eq :=
  ⟨(byteCompare_lt (bytes "alpha") (bytes "zeta")).mp (by decide +kernel),
   (byteCompare_eq (bytes "dev") (bytes "dev")).mpr rfl⟩

theorem expand_comparison_hypotheses_hold :
    ([60] : Bytes) ∈ ([[61, 61], [33, 61], [60], [62], [60, 61], [62, 61]] : List Bytes) ∧
    Framed ([60] ++ 58 :: bytes "#{window_name},zz") ∧
    (({} : Flags).time && (braces ([60] ++ 58 :: bytes "#{window_name},zz")).contains 37) = false ∧
    choose (bytes "#{window_name},zz") = some (bytes "#{window_name}", bytes "zz") :=
  ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel⟩

theorem expand_comparison_witness :
    expand richSource .root {} (bytes "#{<:#{window_name},zz}") = .ok (bytes "1") := by
  rw [show bytes "#{<:#{window_name},zz}" = braces ([60] ++ 58 :: bytes "#{window_name},zz") by
    decide +kernel]
  exact (expand_comparison richSource .root {} [60] (bytes "#{window_name},zz")
    (bytes "#{window_name}") (bytes "zz")
    expand_comparison_hypotheses_hold.1 expand_comparison_hypotheses_hold.2.1
    expand_comparison_hypotheses_hold.2.2.1 expand_comparison_hypotheses_hold.2.2.2).trans
    (by decide +kernel)

theorem expand_negation_hypotheses_hold :
    Framed (33 :: 58 :: bytes "#{pane_dead}") ∧
    (({} : Flags).time && (braces (33 :: 58 :: bytes "#{pane_dead}")).contains 37) = false :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, rfl⟩

theorem expand_negation_witness :
    expand richSource .root {} (bytes "#{!:#{pane_dead}}") = .ok (bytes "1") := by
  rw [show bytes "#{!:#{pane_dead}}" = braces (33 :: 58 :: bytes "#{pane_dead}") by decide +kernel]
  exact (expand_negation richSource .root {} _ expand_negation_hypotheses_hold.1
    expand_negation_hypotheses_hold.2).trans (by decide +kernel)

theorem expand_boolean_hypotheses_hold :
    Framed (booleanToken true ++ 58 :: bytes "#{session_attached},#{pane_active}") ∧
    (({} : Flags).time &&
      (braces (booleanToken true ++ 58 :: bytes "#{session_attached},#{pane_active}")).contains 37) = false :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, rfl⟩

theorem expand_boolean_witness :
    expand richSource .root {} (bytes "#{&&:#{session_attached},#{pane_active}}") = .ok (bytes "1") ∧
    booleanFold (expandAt richSource 99 .root [] {} []) false
      [bytes "#{pane_dead}", bytes "#{pane_active}"] = .ok (bytes "1") := by
  constructor
  · rw [show bytes "#{&&:#{session_attached},#{pane_active}}" =
        braces (booleanToken true ++ 58 :: bytes "#{session_attached},#{pane_active}") by decide +kernel]
    exact (expand_boolean richSource .root {} true _ expand_boolean_hypotheses_hold.1
      expand_boolean_hypotheses_hold.2).trans (by decide +kernel)
  · rw [booleanFold_sequence]
    decide +kernel

theorem expand_lookup_transform_hypotheses_hold :
    ((98 : UInt8) = 98 ∨ (98 : UInt8) = 100 ∨ (98 : UInt8) = 113) ∧
    plainName (bytes "pane_current_path") = true ∧
    Framed (98 :: 58 :: bytes "pane_current_path") ∧
    (({} : Flags).time && (braces (98 :: 58 :: bytes "pane_current_path")).contains 37) = false ∧
    richSource.lookup .root .ordinary [] (bytes "pane_current_path") =
      .text (bytes "/home/dev/proj/app.c") :=
  ⟨Or.inl rfl, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel⟩

theorem expand_lookup_transform_witness :
    expand richSource .root {} (bytes "#{b:pane_current_path}") = .ok (bytes "app.c") ∧
    expand richSource .root {} (bytes "#{d:pane_current_path}") = .ok (bytes "/home/dev/proj") ∧
    expand richSource .root {} (bytes "#{q:pane_title}") = .ok (bytes "vim\\ a\\ b") := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show bytes "#{b:pane_current_path}" = braces (98 :: 58 :: bytes "pane_current_path") by
      decide +kernel]
    exact (expand_lookup_transform richSource .root {} 98 _ _
      expand_lookup_transform_hypotheses_hold.1 expand_lookup_transform_hypotheses_hold.2.1
      expand_lookup_transform_hypotheses_hold.2.2.1 expand_lookup_transform_hypotheses_hold.2.2.2.1
      expand_lookup_transform_hypotheses_hold.2.2.2.2).trans (by decide +kernel)
  · rw [show bytes "#{d:pane_current_path}" = braces (100 :: 58 :: bytes "pane_current_path") by
      decide +kernel]
    exact (expand_lookup_transform richSource .root {} 100 (bytes "pane_current_path")
      (bytes "/home/dev/proj/app.c") (Or.inr (Or.inl rfl))
      (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel)).trans
      (by decide +kernel)
  · rw [show bytes "#{q:pane_title}" = braces (113 :: 58 :: bytes "pane_title") by decide +kernel]
    exact (expand_lookup_transform richSource .root {} 113 (bytes "pane_title")
      (bytes "vim a b") (Or.inr (Or.inr rfl))
      (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel)).trans
      (by decide +kernel)

theorem expand_rescan_hypotheses_hold :
    plainName (bytes "banner") = true ∧
    Framed (rescanToken false :: 58 :: bytes "banner") ∧
    (({} : Flags).time && (braces (rescanToken false :: 58 :: bytes "banner")).contains 37) = false ∧
    richSource.lookup .root .ordinary [] (bytes "banner") =
      .text (bytes "#{session_name}:#{window_name}") :=
  ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel⟩

theorem expand_rescan_witness :
    expand richSource .root {} (bytes "#{E:banner}") = .ok (bytes "dev:zeta") ∧
    expand richSource .root {} (bytes "#{T:clock_fmt}") = .ok (bytes "00:01 dev") := by
  constructor
  · rw [show bytes "#{E:banner}" = braces (rescanToken false :: 58 :: bytes "banner") by decide +kernel]
    exact (expand_rescan richSource .root {} false _ _
      expand_rescan_hypotheses_hold.1 expand_rescan_hypotheses_hold.2.1
      expand_rescan_hypotheses_hold.2.2.1 expand_rescan_hypotheses_hold.2.2.2).trans
      (by decide +kernel)
  · rw [show bytes "#{T:clock_fmt}" = braces (rescanToken true :: 58 :: bytes "clock_fmt") by
      decide +kernel]
    exact (expand_rescan richSource .root {} true (bytes "clock_fmt")
      (bytes "%H:%M #{session_name}") (by decide +kernel)
      ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel)).trans (by decide +kernel)

theorem time_pass_outside_hypotheses_hold :
    (cString (bytes "%H:%M")).contains 37 = true ∧ noZoneSource.zone = none :=
  ⟨by decide +kernel, rfl⟩

theorem time_pass_outside_witness :
    expandAt noZoneSource 100 .root [] { time := true } [] (bytes "%H:%M") = .error .strftime :=
  time_pass_outside noZoneSource .root [] {} [] 99 (bytes "%H:%M")
    time_pass_outside_hypotheses_hold.1 time_pass_outside_hypotheses_hold.2 (by decide +kernel)

theorem expand_integer_hypotheses_hold :
    Framed (bytes "e|/|:#{window_width},3") ∧
    (({} : Flags).time && (braces (bytes "e|/|:#{window_width},3")).contains 37) = false ∧
    parseModifiers (expandAt richSource 99 .root [] {} []) (bytes "e|/|:#{window_width},3") =
      .ok (some ([⟨[101], [bytes "/"]⟩], bytes "#{window_width},3")) ∧
    (bytes "#{window_width},3").head? ≠ some 63 ∧
    arithmeticOp (bytes "/") = some .divide ∧
    choose (bytes "#{window_width},3") = some (bytes "#{window_width}", bytes "3") ∧
    expandAt richSource 99 .root [] {} [] (bytes "#{window_width}") = .ok (bytes "80") ∧
    expandAt richSource 99 .root [] {} [] (bytes "3") = .ok (bytes "3") ∧
    Binary64.parse (bytes "80") = some (Binary64.fromInt 80) ∧
    Binary64.parse (bytes "3") = some (Binary64.fromInt 3) :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem expand_integer_witness :
    expand richSource .root {} (bytes "#{e|/|:#{window_width},3}") = .ok (bytes "26") := by
  obtain ⟨hframe, htime, hparse, hplain, hop, hparts, hlhs, hrhs, hpa, hpb⟩ :=
    expand_integer_hypotheses_hold
  rw [show bytes "#{e|/|:#{window_width},3}" = braces (bytes "e|/|:#{window_width},3") by
    decide +kernel]
  exact (expand_integer richSource .root {} _ _ _ _ _ _ _ _ _ _
    hframe htime hparse hplain hop hparts hlhs hrhs hpa hpb).trans (by decide +kernel)

theorem arithmetic_integer_witness :
    arithmetic (expandAt richSource 99 .root [] {} []) ⟨[101], [bytes "/"]⟩
      (bytes "#{window_width},3") = .ok (bytes "26") := by
  obtain ⟨_, _, _, _, hop, hparts, hlhs, hrhs, hpa, hpb⟩ := expand_integer_hypotheses_hold
  exact (arithmetic_integer _ _ _ _ _ _ _ _ _ _ hop hparts hlhs hrhs hpa hpb).trans
    (by decide +kernel)

theorem expand_colour_hypotheses_hold :
    Framed (99 :: 58 :: bytes "#{colour_fg}") ∧
    (({} : Flags).time && (braces (99 :: 58 :: bytes "#{colour_fg}")).contains 37) = false :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, rfl⟩

theorem expand_colour_witness :
    expand richSource .root {} (bytes "#{c:#{colour_fg}}") = .ok (bytes "ff0000") := by
  rw [show bytes "#{c:#{colour_fg}}" = braces (99 :: 58 :: bytes "#{colour_fg}") by decide +kernel]
  rw [expand_colour richSource .root {} _ expand_colour_hypotheses_hold.1
    expand_colour_hypotheses_hold.2]
  have hbody : expandAt richSource 99 .root [] {} [] (bytes "#{colour_fg}") =
      .ok (bytes "colour196") := by decide +kernel
  rw [hbody]
  have hcol : ((Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames
      (bytes "colour196")).map forceRgb).getD [] = bytes "ff0000" := by decide +kernel
  change resumeScratch richSource .root {} _ (.ok (((Tmuxspec.Options.colourFromString
    Tmuxspec.Options.colourNames (bytes "colour196")).map forceRgb).getD [])) = .ok (bytes "ff0000")
  rw [hcol]
  rfl

theorem sceneLookup_no_outside (sc : SceneScope) (mode : LookupMode) (loc : Locals)
    (key : Bytes) (reason : Reason) :
    richSource.lookup sc mode loc key ≠ .outside reason := by
  change sceneLookup sc mode loc key ≠ .outside reason
  unfold sceneLookup
  split
  · exact Value.noConfusion
  · split
    · exact Value.noConfusion
    · split
      · exact Value.noConfusion
      · split <;> exact Value.noConfusion

theorem flatFormat_hypotheses_hold :
    FlatFormat {} sceneNames flatInput ∧
    ∀ key, sceneNames key → ∀ reason, richSource.lookup .root .ordinary [] key ≠ .outside reason := by
  refine ⟨⟨rfl, [bytes "session_name", bytes "l:a#,b", bytes "window_name"], by decide +kernel, ?_⟩,
    fun key _ reason => sceneLookup_no_outside .root .ordinary [] key reason⟩
  intro key hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact Or.inl ⟨by decide +kernel, by simp [sceneNames]⟩
  · exact Or.inr ⟨bytes "a#,b", by decide +kernel⟩
  · exact Or.inl ⟨by decide +kernel, by simp [sceneNames]⟩

theorem expand_flat_format_total_witness :
    (∃ out, expand richSource .root {} flatInput = .ok out) ∧
    expand richSource .root {} flatInput = .ok (bytes "[dev] a,b zeta") :=
  ⟨expand_flat_format_total richSource .root {} flatInput sceneNames
    flatFormat_hypotheses_hold.1 flatFormat_hypotheses_hold.2, by decide +kernel⟩

theorem scan_keys_total_witness :
    ∃ out, scan (replace richSource (expandAt richSource 99) .root [] {} []) {}
      (cString flatInput) none = .ok out := by
  obtain ⟨⟨_, keys, hscan, hkeys⟩, havail⟩ := flatFormat_hypotheses_hold
  exact scan_keys_total _ {} _ none keys hscan fun k hk =>
    replace_flat_total _ _ _ _ _ _ sceneNames havail k (hkeys k hk)

theorem conditionalFormat_hypotheses_hold :
    ConditionalFormat {} sceneNames depthLimit conditionalInput ∧
    ∀ key, sceneNames key → ∀ reason, richSource.lookup .root .ordinary [] key ≠ .outside reason := by
  refine ⟨⟨rfl, [bytes "?session_attached,#{?pane_active,#{pane_id},#{l:bg}},#{l:detached}"],
    by decide +kernel, ?_⟩,
    fun key _ reason => sceneLookup_no_outside .root .ordinary [] key reason⟩
  intro key hmem
  simp only [List.mem_singleton] at hmem
  subst key
  right
  refine ⟨bytes "session_attached,#{?pane_active,#{pane_id},#{l:bg}},#{l:detached}",
    by decide +kernel, ?_⟩
  rw [show splitVisible (bytes "session_attached,#{?pane_active,#{pane_id},#{l:bg}},#{l:detached}") =
      [bytes "session_attached", bytes "#{?pane_active,#{pane_id},#{l:bg}}", bytes "#{l:detached}"]
      by decide +kernel]
  refine ⟨by simp [sceneNames], ⟨rfl, [], by decide +kernel, by simp⟩, ?_, ?_⟩
  · refine ⟨rfl, [bytes "?pane_active,#{pane_id},#{l:bg}"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    right
    refine ⟨bytes "pane_active,#{pane_id},#{l:bg}", by decide +kernel, ?_⟩
    rw [show splitVisible (bytes "pane_active,#{pane_id},#{l:bg}") =
        [bytes "pane_active", bytes "#{pane_id}", bytes "#{l:bg}"] by decide +kernel]
    refine ⟨by simp [sceneNames], ⟨rfl, [], by decide +kernel, by simp⟩, ?_, ?_⟩
    · refine ⟨rfl, [bytes "pane_id"], by decide +kernel, ?_⟩
      intro k' hk'
      simp only [List.mem_singleton] at hk'
      subst k'
      exact Or.inl (Or.inl ⟨by decide +kernel, by simp [sceneNames]⟩)
    · refine ⟨rfl, [bytes "l:bg"], by decide +kernel, ?_⟩
      intro k' hk'
      simp only [List.mem_singleton] at hk'
      subst k'
      exact Or.inl (Or.inr ⟨bytes "bg", by decide +kernel⟩)
  · refine ⟨rfl, [bytes "l:detached"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    exact Or.inl (Or.inr ⟨bytes "detached", by decide +kernel⟩)

theorem expand_conditionals_total_witness :
    (∃ out, expand richSource .root {} conditionalInput = .ok out) ∧
    expand richSource .root {} conditionalInput = .ok (bytes "%2") :=
  ⟨expand_conditionals_total richSource .root {} conditionalInput sceneNames
    conditionalFormat_hypotheses_hold.1 conditionalFormat_hypotheses_hold.2, by decide +kernel⟩

theorem expandAt_conditionals_total_witness :
    ∃ out, expandAt richSource depthLimit .root [] {} [] conditionalInput = .ok out :=
  expandAt_conditionals_total richSource .root [] {} [] sceneNames
    conditionalFormat_hypotheses_hold.2 depthLimit conditionalInput
    conditionalFormat_hypotheses_hold.1

theorem conditional_total_witness :
    ∃ out, conditional (lookupValue richSource .root [] {}) (expandAt richSource 99 .root [] {} [])
      [bytes "pane_active", bytes "#{pane_id}", bytes "#{l:bg}"] = .ok out := by
  refine conditional_total _ _ (ConditionalFormat {} sceneNames 99) sceneNames
    (fun key _ => by
      cases h : richSource.lookup .root .ordinary [] key with
      | missing => exact ⟨none, by simp [lookupValue, Settings.has, h]⟩
      | text v => exact ⟨some (cString v), by simp [lookupValue, Settings.has, h, valueText]⟩
      | time s =>
        by_cases hz : s = 0
        · exact ⟨none, by simp [lookupValue, Settings.has, h, hz]⟩
        · exact ⟨some (decimal s), by simp [lookupValue, Settings.has, h, hz, valueText]⟩
      | outside r => exact (sceneLookup_no_outside .root .ordinary [] key r h).elim)
    (expandAt_conditionals_total richSource .root [] {} [] sceneNames
      conditionalFormat_hypotheses_hold.2 99)
    [bytes "pane_active", bytes "#{pane_id}", bytes "#{l:bg}"] ?_
  refine ⟨by simp [sceneNames], ⟨rfl, [], by decide +kernel, by simp⟩, ?_, ?_⟩
  · refine ⟨rfl, [bytes "pane_id"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    exact Or.inl (Or.inl ⟨by decide +kernel, by simp [sceneNames]⟩)
  · refine ⟨rfl, [bytes "l:bg"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    exact Or.inl (Or.inr ⟨bytes "bg", by decide +kernel⟩)

theorem richSource_validWidths : ValidWidths richSource.width := by
  intro cp
  by_cases h : cp = 0x754c
  · exact ⟨2, by simp [richSource, sceneWidth, h], by decide⟩
  · exact ⟨1, by simp [richSource, sceneWidth, h], by decide⟩

theorem richSource_completeCharacters : Regex.CompleteCharacters richSource.characters := by
  intro cp _
  change (sceneCharacters cp).isSome = true
  unfold sceneCharacters
  split <;> rfl

theorem sceneScopeTexts_bounded (sc : SceneScope) :
    ∀ pair ∈ sceneScopeTexts sc, pair.2.length ≤ richMaxObs := by
  cases sc <;> decide +kernel

theorem lookup_mem_of_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup_cons] at h
    by_cases hk : k = a
    · subst hk
      simp only [beq_self_eq_true] at h
      injection h with hv
      subst hv
      exact List.mem_cons_self
    · have hne : (k == a) = false := beq_false_of_ne hk
      rw [hne] at h
      exact List.mem_cons_of_mem _ (lookup_mem_of_some h)

theorem richSource_bounded :
    RichBounded richCaps richSource .root [] sceneNames richMaxObs richMaxLoop := by
  refine ⟨?_, ?_, ?_⟩
  · intro sc loc _ key _
    change (valueText (sceneLookup sc .ordinary loc key)).length ≤ richMaxObs
    unfold sceneLookup
    cases h1 : (sceneScopeTexts sc).lookup key with
    | some v =>
      have hmem := lookup_mem_of_some h1
      have hlen := sceneScopeTexts_bounded sc (key, v) hmem
      exact Nat.le_trans (cString_length_le v) hlen
    | none =>
      simp only
      cases h2 : loc.lookup key with
      | some v =>
        have hcap : (capBytes v).length ≤ richMaxObs := by
          simp only [capBytes, List.length_take]
          exact Nat.min_le_left _ _
        exact Nat.le_trans (cString_length_le (capBytes v)) hcap
      | none =>
        simp only
        split
        · decide +kernel
        · split
          · decide +kernel
          · decide
  · intro sc loc _ q key
    change (cString (richSource.clientQuery sc q key)).length ≤ richMaxObs
    cases q with
    | capability =>
      dsimp only [richSource]
      cases (key == bytes "cup") <;> decide +kernel
    | feature =>
      dsimp only [richSource]
      cases (key == bytes "utf8") <;> decide +kernel
    | environment =>
      dsimp only [richSource]
      by_cases h : key == bytes "TERM"
      · simp only [h, ↓reduceIte]; decide +kernel
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; decide
  · intro _ sc loc _ kind sort _
    change (sceneLoopRows sc kind sort).length ≤ richMaxLoop
    have hsc : sceneLoopRows sc kind sort = sceneLoopRows .root kind sort := rfl
    rw [hsc]
    cases kind with
    | sessions | windows | panes | clients =>
      cases sort with
      | mk ord rev => cases ord <;> cases rev <;> decide +kernel
    | options opt =>
      cases opt <;> cases sort with
      | mk ord rev => cases ord <;> cases rev <;> decide +kernel
    | environment env =>
      cases env <;> cases sort with
      | mk ord rev => cases ord <;> cases rev <;> decide +kernel

theorem richSource_available :
    RichAvailable richCaps richSource .root [] sceneNames richMaxObs richMaxLoop depthLimit := by
  refine ⟨fun sc loc _ k _ r => sceneLookup_no_outside sc .ordinary loc k r,
    fun _ => ⟨⟨clockZone, rfl, by decide +kernel⟩,
      fun sc loc _ k _ r => sceneLookup_no_outside sc .withoutEnvironment loc k r⟩,
    fun _ sc loc _ k _ r => sceneLookup_no_outside sc .withoutEnvironment loc k r,
    fun _ => richSource_validWidths,
    fun _ => richSource_completeCharacters,
    fun h => (by cases h),
    fun _ _ _ _ _ _ _ => rfl,
    fun h => (by cases h),
    fun _ => richSource_bounded, ?_⟩
  intro _ sc loc _ key _ set _ admitted
  refine ⟨sceneLookup_no_outside sc .withoutEnvironment loc key, clockZone,
    by simp [Given.timestampZone, richSource], by decide +kernel, ?_⟩
  intro _ _ _ _ format _ custom _
  have impossible := admitted format custom
  cases impossible

theorem rich_plain_lookup_format (d : Nat) (anc : List LoopKind) (nm : Bytes)
    (hplain : plainName nm = true) (hnm : sceneNames nm)
    (hscan : scanKeys {} (cString (braces nm)) = some [nm]) :
    RichFormat richCaps {} sceneNames richMaxObs richMaxLoop anc (d + 1) (braces nm) := by
  refine ⟨Or.inl rfl, [nm], hscan, ?_⟩
  intro k hk
  simp only [List.mem_singleton] at hk
  subst k
  have hu : unmodified nm = true := by simp_all [plainName, Bool.and_eq_true]
  have hq : (nm.head? == some 63) = false := by simp_all [plainName, Bool.and_eq_true]
  have ht : containsTemplate nm = false := by simp_all [plainName, Bool.and_eq_true]
  rw [parseModifiersSyntax_unmodified nm hu]
  refine ⟨fun _ h => (by cases h), ?_, fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
  refine ⟨fun h => (by cases h), fun _ => ?_⟩
  simp only [hq, ht, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hnm, fun h => (by cases h)⟩

theorem richKey_sessions :
    let key := bytes "S:#{session_name}="
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "S:#{session_name}=") =
      ([⟨[83], []⟩], some ([⟨[83], []⟩], bytes "#{session_name}=")) := by decide +kernel
  have hsh : ([⟨[83], []⟩] : List Modifier).foldl (collectShape 99 {}) {} =
      { hasSessions := true } := rfl
  dsimp only
  rw [hp]
  dsimp only [Option.getD_some]
  rw [hsh]
  refine ⟨fun m hm a ha => (by simp at hm; subst hm; cases ha), ?_,
    fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
  refine ⟨rfl, rfl, ?_⟩
  have hch : choose (bytes "#{session_name}=") = none := by decide +kernel
  rw [hch]
  dsimp only [Option.getD_none]
  have hbody : RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [.sessions] 99
      (bytes "#{session_name}=") := by
    refine ⟨Or.inl rfl, [bytes "session_name"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    have hpm : parseModifiersSyntax (bytes "session_name") = ([], none) := by decide +kernel
    rw [hpm]
    refine ⟨fun _ h => (by cases h), ?_, fun h => (by rcases h with h | h <;> cases h),
      fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hq : ((bytes "session_name").head? == some 63) = false := by decide +kernel
    have ht : containsTemplate (bytes "session_name") = false := by decide +kernel
    simp only [hq, ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [sceneNames], fun h => (by cases h)⟩
  exact ⟨hbody, hbody⟩

theorem richKey_cond_subst :
    let key := bytes "?pane_active,#{s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair},#{l:off}"
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "?pane_active,#{s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair},#{l:off}") =
      ([], none) := by decide +kernel
  dsimp only
  rw [hp]
  dsimp only [Option.getD_none, List.foldl_nil]
  refine ⟨fun _ h => (by cases h), ?_, fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
  refine ⟨fun h => (by cases h), fun _ => ?_⟩
  have hhead : ((bytes "?pane_active,#{s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair},#{l:off}").head? == some 63) = true := by
    decide +kernel
  simp only [hhead, ↓reduceIte]
  rw [show splitVisible (bytes "?pane_active,#{s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair},#{l:off}").tail =
      [bytes "pane_active", bytes "#{s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair}", bytes "#{l:off}"] by
      decide +kernel]
  refine ⟨by simp [sceneNames], fun h => (by cases h),
    ⟨Or.inl rfl, [], by decide +kernel, by simp⟩, ?_, ?_⟩
  · refine ⟨Or.inl rfl, [bytes "s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    have hps : parseModifiersSyntax (bytes "s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair") =
        ([⟨[115], [bytes "([a-z]+)-([0-9]+)", bytes "\\2@\\1"]⟩],
         some ([⟨[115], [bytes "([a-z]+)-([0-9]+)", bytes "\\2@\\1"]⟩], bytes "tag_pair")) := by
      decide +kernel
    rw [hps]
    dsimp only [Option.getD_some]
    refine ⟨?_, ?_, fun h => (by rcases h with h | h <;> cases h), ?_,
      fun h => (by rcases h with h | h | h <;> cases h)⟩
    · intro m hm a ha
      simp only [List.mem_singleton] at hm
      subst hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
      · exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
    · refine ⟨fun h => (by cases h), fun _ => ?_⟩
      have hq : ((bytes "tag_pair").head? == some 63) = false := by decide +kernel
      have ht : containsTemplate (bytes "tag_pair") = false := by decide +kernel
      simp only [collectShape, List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil,
        hq, ht, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [sceneNames], fun h => (by cases h)⟩
    · intro _
      refine ⟨rfl, rfl, ?_⟩
      have hbd : keyRescanBound richMaxObs richMaxLoop {} 98
          (fun f s => exprBound richMaxObs richMaxLoop f 98 s)
          ([⟨[115], [bytes "([a-z]+)-([0-9]+)", bytes "\\2@\\1"]⟩].foldl (collectShape 98 {}) {})
          (bytes "tag_pair") = richMaxObs := by decide +kernel
      rw [hbd]
      change RichSubstChain 98 {} richMaxObs [⟨[115], [bytes "([a-z]+)-([0-9]+)", bytes "\\2@\\1"]⟩]
      exact Or.inr ⟨by decide +kernel, by decide +kernel, Or.inr (by decide +kernel), trivial⟩
  · refine ⟨Or.inl rfl, [bytes "l:off"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    have hpl : parseModifiersSyntax (bytes "l:off") =
        ([⟨[108], []⟩], some ([⟨[108], []⟩], bytes "off")) := by decide +kernel
    rw [hpl]
    refine ⟨fun m hm a ha => (by simp at hm; subst hm; cases ha), trivial,
      fun h => (by rcases h with h | h <;> cases h),
      fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩

theorem richKey_regex_match :
    let key := bytes "m/r:^dev$,#{session_name}"
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "m/r:^dev$,#{session_name}") =
      ([⟨[109], [bytes "r"]⟩], some ([⟨[109], [bytes "r"]⟩], bytes "^dev$,#{session_name}")) := by
    decide +kernel
  dsimp only
  rw [hp]
  dsimp only [Option.getD_some]
  refine ⟨?_, ?_, fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
  · intro m hm a ha
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
  · refine ⟨fun h => (by cases h), fun _ l r hch => ?_⟩
    have hc : choose (bytes "^dev$,#{session_name}") = some (bytes "^dev$", bytes "#{session_name}") := by
      decide +kernel
    rw [hc] at hch
    injection hch with hpair
    injection hpair with hl hr
    subst hl hr
    refine ⟨⟨Or.inl rfl, [], by decide +kernel, by simp⟩,
      (by rw [show bytes "#{session_name}" = braces (bytes "session_name") by decide +kernel]
          exact rich_plain_lookup_format 98 [] (bytes "session_name") (by decide +kernel)
            (by simp [sceneNames]) (by decide +kernel)), ?_⟩
    have hsu : staticUnescape 99 {} (bytes "r") = some (bytes "r") := by decide +kernel
    change RichCompare richCaps {} richMaxObs richMaxLoop 99 ⟨[109], [bytes "r"]⟩
      (bytes "^dev$") (bytes "#{session_name}")
    unfold RichCompare
    simp only [List.headD_cons, hsu, show ([109] != ([109] : Bytes)) = false by decide,
      show (bytes "r").contains 112 = false by decide +kernel,
      show (bytes "r").contains 122 = false by decide +kernel,
      show (bytes "r").contains 114 = true by decide +kernel,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, Or.inr ⟨by decide +kernel, by decide +kernel⟩⟩

theorem richKey_arith :
    let key := bytes "e|+|:#{window_width},#{pane_width}"
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "e|+|:#{window_width},#{pane_width}") =
      ([⟨[101], [bytes "+"]⟩], some ([⟨[101], [bytes "+"]⟩], bytes "#{window_width},#{pane_width}")) := by
    decide +kernel
  dsimp only
  rw [hp]
  dsimp only [Option.getD_some]
  refine ⟨?_, ?_, fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
  · intro m hm a ha
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
  · refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hq : ((bytes "#{window_width},#{pane_width}").head? == some 63) = false := by decide +kernel
    simp only [collectShape, List.foldl_cons, List.foldl_nil, hq, Bool.false_eq_true, ↓reduceIte]
    intro l r hch
    have hc : choose (bytes "#{window_width},#{pane_width}") =
        some (bytes "#{window_width}", bytes "#{pane_width}") := by decide +kernel
    rw [hc] at hch
    injection hch with hpair
    injection hpair with hl hr
    subst hl hr
    rw [show bytes "#{window_width}" = braces (bytes "window_width") by decide +kernel,
        show bytes "#{pane_width}" = braces (bytes "pane_width") by decide +kernel]
    exact ⟨rich_plain_lookup_format 98 [] (bytes "window_width") (by decide +kernel)
        (by simp [sceneNames]) (by decide +kernel),
      rich_plain_lookup_format 98 [] (bytes "pane_width") (by decide +kernel)
        (by simp [sceneNames]) (by decide +kernel)⟩

theorem richKey_trim :
    let key := bytes "=|4|..|:ascii_label"
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "=|4|..|:ascii_label") =
      ([⟨[61], [bytes "4", bytes ".."]⟩], some ([⟨[61], [bytes "4", bytes ".."]⟩], bytes "ascii_label")) := by
    decide +kernel
  dsimp only
  rw [hp]
  dsimp only [Option.getD_some]
  refine ⟨?_, ?_, fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun _ => rfl⟩
  · intro m hm a ha
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
    · exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
  · refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hq : ((bytes "ascii_label").head? == some 63) = false := by decide +kernel
    have ht : containsTemplate (bytes "ascii_label") = false := by decide +kernel
    simp only [collectShape, List.foldl_cons, List.foldl_nil, hq, ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [sceneNames], fun h => (by cases h)⟩

theorem richKey_pad :
    let key := bytes "p6:session_name"
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "p6:session_name") =
      ([⟨[112], [bytes "6"]⟩], some ([⟨[112], [bytes "6"]⟩], bytes "session_name")) := by decide +kernel
  dsimp only
  rw [hp]
  dsimp only [Option.getD_some]
  refine ⟨?_, ?_, fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun _ => rfl⟩
  · intro m hm a ha
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
  · refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hq : ((bytes "session_name").head? == some 63) = false := by decide +kernel
    have ht : containsTemplate (bytes "session_name") = false := by decide +kernel
    simp only [collectShape, List.foldl_cons, List.foldl_nil, hq, ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [sceneNames], fun h => (by cases h)⟩

theorem richKey_time :
    let key := bytes "t/r:stamp"
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "t/r:stamp") =
      ([⟨[116], [bytes "r"]⟩], some ([⟨[116], [bytes "r"]⟩], bytes "stamp")) := by decide +kernel
  dsimp only
  rw [hp]
  dsimp only [Option.getD_some]
  refine ⟨?_, ?_, fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
  · intro m hm a ha
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
  · refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hq : ((bytes "stamp").head? == some 63) = false := by decide +kernel
    have ht : containsTemplate (bytes "stamp") = false := by decide +kernel
    simp only [collectShape, List.foldl_cons, List.foldl_nil, hq, ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [sceneNames], fun _ => Or.inl ⟨by decide +kernel, rfl⟩⟩

theorem richKey_width :
    let key := bytes "w:wide_name"
    let parsed := parseModifiersSyntax key
    (∀ m ∈ parsed.1, ∀ a ∈ m.args,
      RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] 99 (unescape 0 a)) ∧
    let (mods, body) := parsed.2.getD ([], key)
    let sh := mods.foldl (collectShape 99 {}) {}
    RichKeyBody richCaps {} sceneNames richMaxObs richMaxLoop [] 99
      (fun f anc s => RichFormat richCaps f sceneNames richMaxObs richMaxLoop anc 99 s) sh body := by
  have hp : parseModifiersSyntax (bytes "w:wide_name") =
      ([⟨[119], []⟩], some ([⟨[119], []⟩], bytes "wide_name")) := by decide +kernel
  dsimp only
  rw [hp]
  dsimp only [Option.getD_some]
  refine ⟨fun m hm a ha => (by simp at hm; subst hm; cases ha), ?_,
    fun h => (by rcases h with h | h <;> cases h), fun h => (by cases h), fun _ => rfl⟩
  refine ⟨fun h => (by cases h), fun _ => ?_⟩
  have hq : ((bytes "wide_name").head? == some 63) = false := by decide +kernel
  have ht : containsTemplate (bytes "wide_name") = false := by decide +kernel
  simp only [collectShape, List.foldl_cons, List.foldl_nil, hq, ht, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by simp [sceneNames], fun h => (by cases h)⟩

theorem richInput_safe :
    RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] depthLimit richInput := by
  refine ⟨Or.inl rfl,
    [bytes "S:#{session_name}=",
     bytes "?pane_active,#{s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair},#{l:off}",
     bytes "m/r:^dev$,#{session_name}",
     bytes "e|+|:#{window_width},#{pane_width}",
     bytes "=|4|..|:ascii_label",
     bytes "p6:session_name",
     bytes "t/r:stamp",
     bytes "w:wide_name"],
    by decide +kernel, ?_⟩
  intro key hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact richKey_sessions
  · exact richKey_cond_subst
  · exact richKey_regex_match
  · exact richKey_arith
  · exact richKey_trim
  · exact richKey_pad
  · exact richKey_time
  · exact richKey_width

theorem expand_rich_total_witness :
    (∃ out, expand richSource .root {} richInput = .ok out) ∧
    expand richSource .root {} richInput =
      .ok (bytes "ops=dev=|01@dev 02@ops|1|119|work..|dev   |1m30s|5") :=
  ⟨expand_rich_total richCaps richSource .root {} richInput sceneNames richMaxObs richMaxLoop
    richInput_safe richSource_available, by decide +kernel⟩

theorem expand_rich_exact_bound_witness :
    (∃ out, expand richSource .root {} flatInput = .ok out ∧
      out.length ≤ exprBound richMaxObs richMaxLoop {} depthLimit flatInput) ∧
    exprBound richMaxObs richMaxLoop {} depthLimit flatInput = 109 ∧
    (∃ out, expand richSource .root {} richInput = .ok out ∧
      out.length ≤ exprBound richMaxObs richMaxLoop {} depthLimit richInput) := by
  have hflat : RichFormat richCaps {} sceneNames richMaxObs richMaxLoop [] depthLimit flatInput := by
    refine ⟨Or.inl rfl, [bytes "session_name", bytes "l:a#,b", bytes "window_name"],
      by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · have hp : parseModifiersSyntax (bytes "session_name") = ([], none) := by decide +kernel
      rw [hp]
      refine ⟨fun _ h => (by cases h), ?_, fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
      refine ⟨fun h => (by cases h), fun _ => ?_⟩
      have hq : ((bytes "session_name").head? == some 63) = false := by decide +kernel
      have ht : containsTemplate (bytes "session_name") = false := by decide +kernel
      simp only [hq, ht, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [sceneNames], fun h => (by cases h)⟩
    · have hp : parseModifiersSyntax (bytes "l:a#,b") =
          ([⟨[108], []⟩], some ([⟨[108], []⟩], bytes "a#,b")) := by decide +kernel
      rw [hp]
      refine ⟨fun m hm a ha => (by simp at hm; subst hm; cases ha), trivial,
        fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
    · have hp : parseModifiersSyntax (bytes "window_name") = ([], none) := by decide +kernel
      rw [hp]
      refine ⟨fun _ h => (by cases h), ?_, fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
      refine ⟨fun h => (by cases h), fun _ => ?_⟩
      have hq : ((bytes "window_name").head? == some 63) = false := by decide +kernel
      have ht : containsTemplate (bytes "window_name") = false := by decide +kernel
      simp only [hq, ht, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [sceneNames], fun h => (by cases h)⟩
  exact ⟨expand_rich_exact_bound richCaps richSource .root {} flatInput sceneNames
      richMaxObs richMaxLoop hflat richSource_available richSource_bounded,
    by decide +kernel,
    expand_rich_exact_bound richCaps richSource .root {} richInput sceneNames
      richMaxObs richMaxLoop richInput_safe richSource_available richSource_bounded⟩

theorem expand_rich_length_bound_witness :
    ∃ out, expand richSource .root {} richInput = .ok out ∧
      out.length ≤ richLengthBound richMaxObs richMaxLoop depthLimit richInput.length :=
  expand_rich_length_bound richCaps richSource .root {} richInput sceneNames
    richMaxObs richMaxLoop richInput_safe richSource_available richSource_bounded

theorem rescanSource_available :
    RichAvailable { rescan := true } rescanSource .root [] sceneNames richMaxObs richMaxLoop depthLimit := by
  refine ⟨?_, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
    fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), ?_, fun h => (by cases h), fun h => by rcases h with h | h <;> cases h⟩
  · intro sc loc _ key _ reason
    change rescanLookup sc .ordinary loc key ≠ .outside reason
    unfold rescanLookup
    split
    · exact Value.noConfusion
    · split <;> exact Value.noConfusion
  · intro _ sc loc _
    refine ⟨?_, ?_⟩
    · intro key _ d _ f anc htime
      rcases f with ⟨ft, fnj, fst, fnc⟩
      have htf : ft = false := by
        cases ft
        · rfl
        · cases htime rfl
      subst htf
      change RichFormat { rescan := true } ⟨false, fnj, fst, fnc⟩ sceneNames richMaxObs richMaxLoop anc d
        (valueText (rescanLookup sc .ordinary loc key))
      cases d with
      | zero => trivial
      | succ d' =>
        unfold rescanLookup
        split
        · refine ⟨Or.inl rfl, [bytes "session_name"], ?_, ?_⟩
          · have hcs : cString (valueText (.text (bytes "#{session_name}"))) = bytes "#{session_name}" := by
              decide +kernel
            rw [hcs]
            cases fnj <;> cases fst <;> cases fnc <;> decide +kernel
          · intro k hk
            simp only [List.mem_singleton] at hk
            subst k
            have hp : parseModifiersSyntax (bytes "session_name") = ([], none) := by decide +kernel
            rw [hp]
            refine ⟨fun _ h => (by cases h), ?_, fun h => (by rcases h with h | h <;> cases h),
              fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
            refine ⟨fun h => (by cases h), fun _ => ?_⟩
            have hq : ((bytes "session_name").head? == some 63) = false := by decide +kernel
            have ht : containsTemplate (bytes "session_name") = false := by decide +kernel
            simp only [hq, ht, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by simp [sceneNames], fun h => (by cases h)⟩
        · split
          · refine ⟨Or.inl rfl, [], ?_, by simp⟩
            have hcs : cString (valueText (.text (bytes "dev"))) = bytes "dev" := by decide +kernel
            rw [hcs]
            cases fnj <;> cases fst <;> cases fnc <;> decide +kernel
          · refine ⟨Or.inl rfl, [], ?_, by simp⟩
            change scanKeys ⟨false, fnj, fst, fnc⟩ [] = some []
            rw [scanKeys]
    · intro q key d _ f anc htime
      rcases f with ⟨ft, fnj, fst, fnc⟩
      have htf : ft = false := by
        cases ft
        · rfl
        · cases htime rfl
      subst htf
      cases d with
      | zero => trivial
      | succ d' =>
        refine ⟨Or.inl rfl, [], ?_, by simp⟩
        change scanKeys ⟨false, fnj, fst, fnc⟩ [] = some []
        rw [scanKeys]

theorem expand_rich_rescan_witness :
    (∃ out, expand rescanSource .root {} richRescanInput = .ok out) ∧
    expand rescanSource .root {} richRescanInput = .ok (bytes "dev") := by
  have hsafe : RichFormat { rescan := true } {} sceneNames richMaxObs richMaxLoop [] depthLimit
      richRescanInput := by
    refine ⟨Or.inl rfl, [bytes "E:banner"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    have hp : parseModifiersSyntax (bytes "E:banner") =
        ([⟨[69], []⟩], some ([⟨[69], []⟩], bytes "banner")) := by decide +kernel
    rw [hp]
    refine ⟨fun m hm a ha => (by simp at hm; subst hm; cases ha), ?_, ?_,
      fun h => (by cases h), fun h => (by rcases h with h | h | h <;> cases h)⟩
    · refine ⟨fun h => (by cases h), fun _ => ?_⟩
      have hq : ((bytes "banner").head? == some 63) = false := by decide +kernel
      have ht : containsTemplate (bytes "banner") = false := by decide +kernel
      simp only [collectShape, List.foldl_cons, List.foldl_nil, hq, ht, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [sceneNames], fun h => (by cases h)⟩
    · intro _
      exact Or.inr ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide +kernel⟩))))⟩
  exact ⟨expand_rich_total { rescan := true } rescanSource .root {} richRescanInput sceneNames
    richMaxObs richMaxLoop hsafe rescanSource_available, by decide +kernel⟩

theorem expand_flat_and_conditionals_of_rich_witness :
    (∃ out, expand richSource .root {} flatInput = .ok out) ∧
    (∃ out, expand richSource .root {} conditionalInput = .ok out) :=
  ⟨expand_flat_format_total_of_rich richSource .root {} flatInput sceneNames
      flatFormat_hypotheses_hold.1 flatFormat_hypotheses_hold.2,
    expand_conditionals_total_of_rich richSource .root {} conditionalInput sceneNames
      conditionalFormat_hypotheses_hold.1 conditionalFormat_hypotheses_hold.2⟩

theorem regex_leftmost_longest_hypotheses_hold :
    ∃ expr hit, Regex.compile sceneCharacters false regexLeftmostPat = some expr ∧
      Regex.search sceneCharacters false expr regexLeftmostText = .ok (some hit) ∧
      hit.start = 1 ∧ hit.cursor.position = 3 := by
  cases hc : Regex.compile sceneCharacters false regexLeftmostPat with
  | none => exact absurd hc (by decide +kernel)
  | some expr =>
    refine ⟨expr, ⟨1, ⟨3, [], []⟩⟩, rfl, ?_, rfl, rfl⟩
    have hrun : (Regex.compile sceneCharacters false regexLeftmostPat).map
        (fun e => Regex.search sceneCharacters false e regexLeftmostText) =
        some (.ok (some ⟨1, ⟨3, [], []⟩⟩)) := by decide +kernel
    rw [hc] at hrun
    exact Option.some.inj hrun

theorem regex_leftmost_longest_witness :
    ∃ expr, ∃ hit : Regex.Hit, Regex.compile sceneCharacters false regexLeftmostPat = some expr ∧
      hit.start = 1 ∧ hit.cursor.position = 3 ∧
      (∀ earlier < hit.start, Regex.languageAt sceneCharacters false expr regexLeftmostText earlier = .ok []) ∧
      ∃ ends, Regex.languageAt sceneCharacters false expr regexLeftmostText hit.start = .ok ends ∧
        hit.cursor ∈ ends ∧ ∀ other ∈ ends, other.position ≤ hit.cursor.position := by
  obtain ⟨expr, hit, hc, hs, hst, hpos⟩ := regex_leftmost_longest_hypotheses_hold
  obtain ⟨_, hearl, hends⟩ := Regex.regex_leftmost_longest sceneCharacters false expr regexLeftmostText hit hs
  exact ⟨expr, hit, hc, hst, hpos, hearl, hends⟩

theorem longest_and_firstMatch_witness :
    Regex.longest [⟨2, [], []⟩, ⟨3, [], []⟩] = some ⟨3, [], []⟩ ∧
    (∀ other ∈ ([⟨2, [], []⟩, ⟨3, [], []⟩] : List Regex.Cursor), other.position ≤ 3) := by
  have hsel : Regex.longest [⟨2, [], []⟩, ⟨3, [], []⟩] = some ⟨3, [], []⟩ := by decide +kernel
  exact ⟨hsel, (Regex.longest_spec _ _ hsel).2⟩

theorem regsub_no_match_witness :
    Regex.substituteFrom (fun _ => .ok none) false (bytes "X") (bytes "dev-01") 0 false =
      .ok (bytes "dev-01", 1) :=
  Regex.regsub_no_match (fun _ => .ok none) false (bytes "X") (bytes "dev-01") rfl

theorem regsub_initial_bound_witness :
    ∃ expr, Regex.compile sceneCharacters false regexNullPat = some expr ∧
      ∃ out calls,
        Regex.substituteFrom (Regex.captureSearch sceneCharacters false
          (Regex.intervalReferences true expr.references expr)) false (bytes "X") regexNullText 0 false =
          .ok (out, calls) ∧
        out = bytes "bX" ∧ calls = 3 ∧
        calls ≤ Regex.substitutionCredit regexNullText 0 false ∧
        calls ≤ 2 * regexNullText.length + 2 := by
  cases hc : Regex.compile sceneCharacters false regexNullPat with
  | none => exact absurd hc (by decide +kernel)
  | some expr =>
    have hsub : Regex.substituteFrom (Regex.captureSearch sceneCharacters false
        (Regex.intervalReferences true expr.references expr)) false (bytes "X") regexNullText 0 false =
        .ok (bytes "bX", 3) := by
      have hrun : (Regex.compile sceneCharacters false regexNullPat).map (fun e =>
          Regex.substituteFrom (Regex.captureSearch sceneCharacters false
            (Regex.intervalReferences true e.references e)) false (bytes "X") regexNullText 0 false) =
          some (.ok (bytes "bX", 3)) := by decide +kernel
      rw [hc] at hrun
      exact Option.some.inj hrun
    exact ⟨expr, rfl, bytes "bX", 3, hsub, rfl, rfl,
      Regex.regsub_terminates _ false (bytes "X") regexNullText 0 false _ _ hsub,
      Regex.regsub_initial_bound _ false (bytes "X") regexNullText _ _ hsub⟩

theorem regex_test_total_hypotheses_hold :
    Regex.CompleteCharacters sceneCharacters ∧
    regexSubText.length ≤ 32 ∧
    Regex.regexPatternSafe 32 regexSubPat = true :=
  ⟨richSource_completeCharacters, by decide +kernel, by decide +kernel⟩

theorem regex_test_total_witness :
    (∃ matched, Regex.test sceneCharacters false regexSubPat regexSubText = .ok matched) ∧
    Regex.test sceneCharacters false regexSubPat regexSubText = .ok true :=
  ⟨Regex.regex_test_total sceneCharacters false regexSubPat regexSubText 32
    regex_test_total_hypotheses_hold.1 regex_test_total_hypotheses_hold.2.1
    regex_test_total_hypotheses_hold.2.2, by decide +kernel⟩

theorem regex_substitute_total_bound_witness :
    (∃ out, Regex.substitute sceneCharacters false regexSubPat regexSubRep regexSubText = .ok out ∧
      out.length ≤ Regex.substituteBound 13 regexSubRep.length (regexSubRep.contains 92)) ∧
    Regex.substitute sceneCharacters false regexSubPat regexSubRep regexSubText =
      .ok (bytes "01:dev 02:ops") ∧
    (∃ out, Regex.substitute sceneCharacters false regexSubPat (bytes "X") regexSubText = .ok out ∧
      out.length ≤ Regex.substituteBound 13 1 false) ∧
    Regex.substituteBound 13 1 false = 41 := by
  have h1 := Regex.regex_substitute_total_bound sceneCharacters false regexSubPat regexSubRep
    regexSubText 13 richSource_completeCharacters (by decide +kernel) (Or.inr (by decide +kernel))
  have h2 := Regex.regex_substitute_total_bound sceneCharacters false regexSubPat (bytes "X")
    regexSubText 13 richSource_completeCharacters (by decide +kernel) (Or.inr (by decide +kernel))
  have hne : regexSubPat.isEmpty = false := by decide +kernel
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hxlen : (bytes "X").length = 1 := by decide +kernel
  have hxbs : (bytes "X").contains 92 = false := by decide +kernel
  rw [hxlen, hxbs] at h2
  exact ⟨h1, by decide +kernel, h2, by decide +kernel⟩

theorem decode_total_witness :
    (decode wideLabel).flatMap Utf8Unit.raw = wideLabel :=
  decode_total wideLabel

theorem decode_ascii_hypotheses_hold :
    ∀ byte ∈ asciiLabel, byte < 128 := by
  decide +kernel

theorem decode_ascii_witness :
    decode asciiLabel = asciiLabel.map (fun b => ⟨[b], some b.toNat⟩) ∧
    ∀ b ∈ asciiLabel, pointWidth sceneWidth b.toNat = .ok 1 :=
  let h := decode_ascii asciiLabel decode_ascii_hypotheses_hold
  ⟨h.1, fun b hb => h.2 b hb sceneWidth⟩

theorem decode_multibyte_hypotheses_hold :
    Utf8Multibyte 0xe7 [0x95, 0x8c] 0x754c :=
  ⟨3, 224, 2048, Or.inr (Or.inl ⟨rfl, rfl, rfl, by decide, by decide⟩),
    rfl, by decide +kernel, by decide +kernel, by decide, by decide, Or.inl (by decide)⟩

theorem decode_multibyte_witness :
    decode (0xe7 :: [0x95, 0x8c] ++ bytes "éZ") =
      ⟨[0xe7, 0x95, 0x8c], some 0x754c⟩ :: decode (bytes "éZ") :=
  (decode_multibyte 0xe7 [0x95, 0x8c] (bytes "éZ") 0x754c decode_multibyte_hypotheses_hold).2

theorem width_append_hypotheses_hold :
    decode (bytes "A界" ++ bytes "éZ") = decode (bytes "A界") ++ decode (bytes "éZ") := by
  decide +kernel

theorem width_append_witness :
    unitsWidth sceneWidth (decode (bytes "A界" ++ bytes "éZ")) = .ok 5 :=
  (width_append sceneWidth (bytes "A界") (bytes "éZ") width_append_hypotheses_hold).trans
    (by decide +kernel)

theorem pad_width_hypotheses_hold :
    unitsWidth sceneWidth (decode wideLabel) = .ok 5 ∧
    (5 : Nat) < 4294967296 ∧ (8 : Int).natAbs < 4294967296 :=
  ⟨by decide +kernel, by decide, by decide⟩

theorem pad_width_witness :
    (pad 8 wideLabel sceneWidth >>= cstrWidth sceneWidth) = .ok 8 :=
  pad_width sceneWidth wideLabel 8 5 pad_width_hypotheses_hold.1
    pad_width_hypotheses_hold.2.1 pad_width_hypotheses_hold.2.2

theorem trim_width_hypotheses_hold :
    TrimText wideLabel ∧
    unitsWidth sceneWidth (decode wideLabel) = .ok 5 ∧
    (5 : Nat) < 4294967296 ∧ (3 : Int) ≠ 0 := by
  refine ⟨?_, by decide +kernel, by decide, by decide⟩
  unfold TrimText
  rw [show decode wideLabel =
      [⟨[65], some 65⟩, ⟨[0xe7, 0x95, 0x8c], some 0x754c⟩,
       ⟨[0xc3, 0xa9], some 0xe9⟩, ⟨[90], some 90⟩] by decide +kernel]
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨65, rfl, Or.inr (by decide)⟩
  · exact ⟨0x754c, rfl, Or.inl (by decide)⟩
  · exact ⟨0xe9, rfl, Or.inl (by decide)⟩
  · exact ⟨90, rfl, Or.inr (by decide)⟩

theorem trim_width_witness :
    (∃ k measured,
      let retained := (decode wideLabel).take k
      trim 3 [] wideLabel sceneWidth = .ok (retained.flatMap Utf8Unit.raw) ∧
      unitsWidth sceneWidth retained = .ok measured ∧ measured ≤ 3) ∧
    trim 3 [] wideLabel sceneWidth = .ok (bytes "A界") ∧
    trim (-3) [] wideLabel sceneWidth = .ok (bytes "éZ") := by
  have hpos := trim_width sceneWidth wideLabel 3 5 trim_width_hypotheses_hold.1
    trim_width_hypotheses_hold.2.1 trim_width_hypotheses_hold.2.2.1
    trim_width_hypotheses_hold.2.2.2
  simp only [show (3 : Int) > 0 by decide, ↓reduceIte] at hpos
  exact ⟨hpos, by decide +kernel, by decide +kernel⟩

theorem singleCell_asciiLabel : SingleCellText asciiLabel := by
  intro b hb
  have hall : asciiLabel.all (fun x => asciiPrintable x && x != 35) = true := by decide +kernel
  have h := List.all_eq_true.mp hall b hb
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h

theorem singleCell_operations_witness :
    trimPrefix 4 asciiLabel sceneWidth = .ok (bytes "work") ∧
    trimSuffix 5 asciiLabel sceneWidth = .ok (bytes "pane") ∧
    displayWidth asciiLabel 0 sceneWidth = .ok 9 ∧
    trim (-4) (bytes "..") asciiLabel sceneWidth = .ok (bytes "..pane") :=
  ⟨(trimPrefix_singleCell asciiLabel 4 singleCell_asciiLabel sceneWidth).trans (by decide +kernel),
   (trimSuffix_singleCell asciiLabel 5 singleCell_asciiLabel sceneWidth).trans (by decide +kernel),
   (displayWidth_singleCell asciiLabel 0 singleCell_asciiLabel (by decide +kernel) sceneWidth).trans
     (by decide +kernel),
   (trim_singleCell asciiLabel (bytes "..") (-4) singleCell_asciiLabel (by decide +kernel)
     sceneWidth).trans (by decide +kernel)⟩

theorem printable_hashLabel : ∀ b ∈ hashLabel, asciiPrintable b = true := by
  intro b hb
  have hall : hashLabel.all asciiPrintable = true := by decide +kernel
  exact List.all_eq_true.mp hall b hb

theorem pad_printable_witness :
    pad (-9) hashLabel sceneWidth = .ok (bytes "   #1-dev") ∧
    (pad (-9) hashLabel sceneWidth).map List.length = .ok 9 :=
  ⟨(pad_printable hashLabel (-9) printable_hashLabel (by decide +kernel) sceneWidth).trans
      (by decide +kernel),
   (pad_printable_length hashLabel (-9) printable_hashLabel (by decide +kernel) sceneWidth).trans
      (by decide +kernel)⟩

theorem expand_trim_lookup_witness :
    expand richSource .root {} (bytes "#{=|3|..|:wide_name}") = .ok (bytes "A界..") := by
  have h := expand_trim_lookup richSource .root {} (bytes "=|3|..|:wide_name")
    (bytes "wide_name") wideLabel (bytes "3") (bytes "..") 3 5
    ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by rw [show cString wideLabel = wideLabel by decide +kernel]; exact trim_width_hypotheses_hold.1)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨k, _, hexp, _, _⟩ := h
  rw [show bytes "#{=|3|..|:wide_name}" = braces (bytes "=|3|..|:wide_name") by decide +kernel]
  exact hexp.trans (by
    have hval : expand richSource .root {} (braces (bytes "=|3|..|:wide_name")) = .ok (bytes "A界..") := by
      decide +kernel
    exact hexp.symm.trans hval)

theorem expand_pad_lookup_witness :
    expand richSource .root {} (bytes "#{p8:wide_name}") = .ok (bytes "A界éZ   ") ∧
    (expand richSource .root {} (bytes "#{p8:wide_name}") >>= cstrWidth richSource.width) = .ok 8 := by
  have h := expand_pad_lookup richSource .root {} (bytes "p8:wide_name")
    (bytes "wide_name") wideLabel (bytes "8") 8 5
    ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [show braces (bytes "p8:wide_name") = bytes "#{p8:wide_name}" by decide +kernel] at h
  exact ⟨h.1.trans (by decide +kernel), h.2⟩

theorem expand_trim_and_pad_ascii_witness :
    expand richSource .root {} (bytes "#{=|4|..|:ascii_label}") = .ok (bytes "work..") ∧
    expand richSource .root {} (bytes "#{p-9:hash_label}") = .ok (bytes "   #1-dev") := by
  constructor
  · rw [show bytes "#{=|4|..|:ascii_label}" = braces (bytes "=|4|..|:ascii_label") by decide +kernel]
    exact (expand_trim_lookup_ascii richSource .root {} (bytes "=|4|..|:ascii_label")
      (bytes "ascii_label") asciiLabel (bytes "4") (bytes "..") 4
      ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by rw [show cString asciiLabel = asciiLabel by decide +kernel]; exact singleCell_asciiLabel)
      (by decide +kernel)).trans (by decide +kernel)
  · rw [show bytes "#{p-9:hash_label}" = braces (bytes "p-9:hash_label") by decide +kernel]
    exact (expand_pad_lookup_ascii richSource .root {} (bytes "p-9:hash_label")
      (bytes "hash_label") hashLabel (bytes "-9") (-9)
      ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by rw [show cString hashLabel = hashLabel by decide +kernel]; exact printable_hashLabel)
      (by decide +kernel)).trans (by decide +kernel)

theorem trim_all_inputs_witness :
    trim (-4) (bytes "..") asciiLabel sceneWidth = .ok (bytes "..pane") :=
  (trim_all_inputs sceneWidth (-4) (bytes "..") asciiLabel).trans (by decide +kernel)

theorem renderTime_bounded_witness :
    (renderTime 10 (strftimeChunks clockZone clockEpoch (calendar clockEpoch) clockCustom)).1.length ≤ 10 ∧
    (strftime clockZone clockEpoch 64 clockCustom) = (bytes "2025-01-01 00:00 UTC", true) :=
  ⟨renderTime_bounded 10 _, by decide +kernel⟩

theorem strftime_total_hypotheses_hold :
    clockEpoch ≠ 0 ∧
    ({ switches := [.time], customTime := some clockCustom } : Settings).has .relativeTime = false ∧
    ({ switches := [.time], customTime := some clockCustom } : Settings).has .timeDifference = false ∧
    ({ switches := [.time], customTime := some clockCustom } : Settings).has .prettyTime = false ∧
    ({ switches := [.time], customTime := some clockCustom } : Settings).customTime = some clockCustom ∧
    calendarValid (calendar (clockEpoch + clockZone.offset)) = true := by
  decide +kernel

theorem strftime_total_witness :
    (∃ output, lookupTime clockNow { switches := [.time], customTime := some clockCustom }
      (.time clockEpoch) (some clockZone) = .ok (some output) ∧ output.length ≤ 511) ∧
    lookupTime clockNow { switches := [.time], customTime := some clockCustom }
      (.time clockEpoch) (some clockZone) = .ok (some (bytes "2025-01-01 00:00 UTC")) := by
  obtain ⟨complete, _⟩ := strftime_total clockZone clockEpoch clockCustom
    { switches := [.time], customTime := some clockCustom } clockNow
    strftime_total_hypotheses_hold.1 strftime_total_hypotheses_hold.2.1
    strftime_total_hypotheses_hold.2.2.1 strftime_total_hypotheses_hold.2.2.2.1
    strftime_total_hypotheses_hold.2.2.2.2.1 strftime_total_hypotheses_hold.2.2.2.2.2
  exact ⟨⟨_, complete (by decide +kernel)⟩, by decide +kernel⟩

theorem strftime_total_overflow_witness :
    lookupTime clockNow { switches := [.time], customTime := some (bytes "pre%600Y") }
      (.time clockEpoch) (some clockZone) = .error .unspecifiedTimeRender :=
  (strftime_total clockZone clockEpoch (bytes "pre%600Y")
    { switches := [.time], customTime := some (bytes "pre%600Y") } clockNow
    (by decide +kernel) rfl rfl rfl rfl (by decide +kernel)).2.mpr (by decide +kernel)

theorem timePass_total_witness :
    (∃ out, timePass richSource { time := true } (bytes "%Y-%m-%d #{session_name}") = .ok out ∧
      out.length ≤ 8191) ∧
    timePass richSource { time := true } (bytes "%Y-%m-%d #{session_name}") =
      .ok (bytes "2025-01-01 #{session_name}") := by
  obtain ⟨out, hok, hlen⟩ := timePass_total richSource { time := true }
    (bytes "%Y-%m-%d #{session_name}") clockZone rfl
  exact ⟨⟨out, hok, hlen (by decide +kernel)⟩, by decide +kernel⟩

theorem lookupValue_time_total_witness :
    (∃ out, lookupValue richSource .root [] { switches := [.time, .timeDifference] }
      (bytes "stamp") = .ok out) ∧
    lookupValue richSource .root [] { switches := [.time, .timeDifference] }
      (bytes "stamp") = .ok (some (bytes "90")) ∧
    lookupTime clockNow { switches := [.time, .relativeTime] }
      (.time clockEpoch) (some clockZone) = .ok (some (bytes "1m30s")) :=
  ⟨lookupValue_time_total richSource .root [] { switches := [.time, .timeDifference] }
      (bytes "stamp") clockZone rfl (by decide)
      (fun r => sceneLookup_no_outside .root .withoutEnvironment [] (bytes "stamp") r)
      (fun _ impossible => by cases impossible),
    by decide +kernel,
    (lookupTime_cases clockNow { switches := [.time, .relativeTime] }
      (.time clockEpoch) (some clockZone)).trans (by decide +kernel)⟩

def utcFallbackValue : Value := .text (bytes "1700000000")

def utcFallbackSource : Given Unit :=
  { lookup := fun _ _ _ _ => utcFallbackValue, utcTimestamps := true }

def utcFallbackFormat : Bytes := bytes "%Y-%m-%d"

def utcFallbackModifier : Modifier := ⟨[116], [bytes "f", utcFallbackFormat]⟩

def utcFallbackSettings : Settings := collect {} utcFallbackModifier

def utcFallbackShape : ModShape := collectShape 99 {} {} utcFallbackModifier

def utcFallbackCaps : Caps := { timestamp := true, timeFormats := some [utcFallbackFormat] }

def utcFallbackInput : Bytes := bytes "#{t/f/%Y-%m-%d/:stamp}"

theorem utcFallback_render_fits : TimeRenderFits utcFallbackSettings utcFallbackValue .utc := by
  intro _ _ _ epoch format value custom _
  have epoch_eq := Option.some.inj ((show timeValue utcFallbackValue = some 1700000000 by decide +kernel).symm.trans value)
  have format_eq := Option.some.inj ((show utcFallbackSettings.customTime = some utcFallbackFormat by decide +kernel).symm.trans custom)
  subst epoch
  subst format
  decide +kernel

theorem utcFallback_lookup_witness :
    utcFallbackSource.zone = none ∧
    (∃ output, lookupTime 0 utcFallbackSettings utcFallbackValue (some .utc) = .ok output) ∧
    (∃ output, lookupTime 0 utcFallbackSettings utcFallbackValue (some .utc) = .ok output ∧
      ∀ b, output = some b → b.length ≤ 511) ∧
    (∃ output, lookupValue utcFallbackSource () [] utcFallbackSettings (bytes "stamp") = .ok output) ∧
    (∃ output, lookupValue utcFallbackSource () [] utcFallbackSettings (bytes "stamp") = .ok output ∧
      (∀ b, (valueText utcFallbackValue).length ≤ 10 → output = some b → b.length ≤ 511)) := by
  have timestamp : utcFallbackSource.timestampZone utcFallbackSettings utcFallbackValue = some .utc := by
    decide +kernel
  have available : ∀ reason, utcFallbackValue ≠ .outside reason := fun _ h => Value.noConfusion h
  refine ⟨rfl, lookupTime_total 0 _ _ _ utcFallback_render_fits,
    lookupTime_total_bound 0 _ _ _ utcFallback_render_fits,
    lookupValue_time_total utcFallbackSource () [] utcFallbackSettings (bytes "stamp") .utc
      timestamp (by decide +kernel) available utcFallback_render_fits, ?_⟩
  exact lookupValue_total_bound utcFallbackSource () [] utcFallbackSettings (bytes "stamp") utcFallbackShape 10
    (by decide +kernel) (fun h => by
      rw [show utcFallbackShape.timeSafeWithoutZone = false by decide +kernel] at h
      cases h) (by decide +kernel) available
    (fun _ => ⟨available, Or.inr ⟨.utc, timestamp, utcFallback_render_fits⟩⟩)

theorem utcFallback_rich_bounded :
    RichBounded utcFallbackCaps utcFallbackSource () [] (fun _ => True) 10 0 := by
  refine ⟨?_, fun _ _ _ _ _ => Nat.zero_le _, fun h => by cases h⟩
  intro _ _ _ _ _
  change (valueText utcFallbackValue).length ≤ 10
  decide +kernel

theorem utcFallback_rich_available :
    RichAvailable utcFallbackCaps utcFallbackSource () [] (fun _ => True) 10 0 depthLimit := by
  refine ⟨(fun _ _ _ _ _ _ h => Value.noConfusion h), (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), ?_⟩
  intro _ _ _ _ _ _ set pretty formats
  have noPretty := pretty.resolve_left (by decide)
  refine ⟨(fun _ h => Value.noConfusion h), .utc,
    by simp [Given.timestampZone, utcFallbackSource, utcFallbackValue, noPretty],
    by decide +kernel, ?_⟩
  intro _ _ _ epoch format value custom _
  have allowed := formats format custom
  change [utcFallbackFormat].contains format = true at allowed
  have format_eq : format = utcFallbackFormat := by simpa using allowed
  have epoch_eq := Option.some.inj ((show timeValue utcFallbackValue = some 1700000000 by decide +kernel).symm.trans value)
  subst epoch
  subst format
  decide +kernel

theorem utcFallback_rich_safe :
    RichFormat utcFallbackCaps {} (fun _ => True) 10 0 [] depthLimit utcFallbackInput := by
  let key := bytes "t/f/%Y-%m-%d/:stamp"
  refine ⟨Or.inl rfl, [key], by decide +kernel, ?_⟩
  intro part member
  rw [List.mem_singleton] at member
  subst part
  have parsed : parseModifiersSyntax key = ([utcFallbackModifier], some ([utcFallbackModifier], bytes "stamp")) := by
    decide +kernel
  rw [parsed]
  refine ⟨?_, ?_⟩
  · intro m hm arg ha
    rw [List.mem_singleton] at hm
    subst m
    change arg ∈ [bytes "f", utcFallbackFormat] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨Or.inl rfl, [], by decide +kernel, by simp⟩
  · change RichKeyBody utcFallbackCaps {} (fun _ => True) 10 0 [] 99 _ utcFallbackShape (bytes "stamp")
    refine ⟨⟨(fun h => by cases h), fun _ => ?_⟩, (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h), (fun h => by rcases h with h | h | h <;> cases h)⟩
    have notQuestion : ((bytes "stamp").head? == some 63) = false := by decide +kernel
    have notExpression : utcFallbackShape.expression.isSome = false := by decide +kernel
    have notTemplate : containsTemplate (bytes "stamp") = false := by decide +kernel
    simp only [notQuestion, notExpression, notTemplate, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun _ => Or.inr ⟨Or.inr ⟨rfl, by decide +kernel⟩, ?_⟩⟩
    intro format certified
    rw [show utcFallbackShape.timeModifiers.custom = some (some utcFallbackFormat) by decide +kernel,
      Option.all_some] at certified
    have equal := Option.some.inj (eq_of_beq certified)
    subst format
    decide +kernel

theorem utcFallback_rich_witness :
    expand utcFallbackSource () {} utcFallbackInput = .ok (bytes "2023-11-14") ∧
    (∃ out, expand utcFallbackSource () {} utcFallbackInput = .ok out) ∧
    (∃ out, expand utcFallbackSource () {} utcFallbackInput = .ok out ∧
      out.length ≤ richLengthBound 10 0 depthLimit utcFallbackInput.length) ∧
    (∃ out, expand utcFallbackSource () {} utcFallbackInput = .ok out ∧
      out.length ≤ exprBound 10 0 {} depthLimit utcFallbackInput) :=
  ⟨by decide +kernel,
    expand_rich_total utcFallbackCaps utcFallbackSource () {} utcFallbackInput (fun _ => True) 10 0
      utcFallback_rich_safe utcFallback_rich_available,
    expand_rich_length_bound utcFallbackCaps utcFallbackSource () {} utcFallbackInput (fun _ => True) 10 0
      utcFallback_rich_safe utcFallback_rich_available utcFallback_rich_bounded,
    expand_rich_exact_bound utcFallbackCaps utcFallbackSource () {} utcFallbackInput (fun _ => True) 10 0
      utcFallback_rich_safe utcFallback_rich_available utcFallback_rich_bounded⟩

example : RichAvailable utcFallbackCaps utcFallbackSource () [] (fun _ => True) 10 0 99 :=
  richAvailable_down (by decide) (richAvailable_loop (Nat.le_refl _) .refl utcFallback_rich_available)

example : RichAvailable {} utcFallbackSource () [] (fun _ => True) 0 0 99 :=
  richAvailable_empty utcFallbackSource () (fun _ => True) 99 (fun _ _ _ h => Value.noConfusion h)

example : ∃ out, expandAt utcFallbackSource depthLimit () [] {} [] utcFallbackInput = .ok out ∧
    (true = true ∨ utcFallbackCaps.regex = true →
      out.length ≤ exprBound 10 0 {} depthLimit utcFallbackInput ∧
      out.length ≤ richLengthBound 10 0 depthLimit utcFallbackInput.length) :=
  expandAt_rich_core utcFallbackCaps utcFallbackSource (fun _ => True) 10 0 true
    depthLimit () [] {} [] utcFallbackInput utcFallback_rich_available utcFallback_rich_safe
    (fun _ => utcFallback_rich_bounded)

example : expand utcFallbackSource () {} (bytes "#{t/f/pre%600Y/:stamp}") =
    .error .unspecifiedTimeRender := by decide +kernel

example : timePass richSource { time := true } (bytes "pre%8200Y") = .ok [] := by
  rw [timePass_size_spec]
  decide +kernel

theorem strftime_lone_percent_witness :
    strftime clockZone clockEpoch 0 [37] = ([], false) ∧
    strftime clockZone clockEpoch 4 [37] = ([37], true) :=
  ⟨strftime_lone_percent clockZone clockEpoch 0, strftime_lone_percent clockZone clockEpoch 4⟩

theorem ctime_year_overflow_hypotheses_hold :
    (calendar overflowEpoch).year < -999 ∨ (calendar overflowEpoch).year > 9999 := by
  decide +kernel

theorem ctime_year_overflow_witness : ctime overflowEpoch = none :=
  ctime_year_overflow overflowEpoch ctime_year_overflow_hypotheses_hold

theorem strftime_plain_hypotheses_hold :
    (cString (bytes "dev:zeta")).contains 37 = false ∧
    (cString (bytes "dev:zeta")).length ≤ 8 := by
  decide +kernel

theorem strftime_plain_witness :
    strftime clockZone clockEpoch 8 (bytes "dev:zeta") = (bytes "dev:zeta", true) :=
  (strftime_plain clockZone clockEpoch (bytes "dev:zeta") 8
    strftime_plain_hypotheses_hold.1 strftime_plain_hypotheses_hold.2).trans (by decide +kernel)

theorem binary64_round_nearest_witness :
    Binary64.round false 1 10 = .finite false 1018 7205759403792794 ∧
    Binary64.distance (1 <<< 1074) (10 * (7205759403792794 <<< 1018)) ≤
      Binary64.distance (1 <<< 1074) (10 * (7205759403792793 <<< 1018)) ∧
    Binary64.signedDistance false false (1 <<< 1074) (10 * (7205759403792794 <<< 1018)) ≤
      Binary64.signedDistance false true (1 <<< 1074) (10 * (7205759403792794 <<< 1018)) := by
  have hfin : Binary64.round false 1 10 = .finite false 1018 7205759403792794 := by decide +kernel
  exact ⟨hfin,
    Binary64.round_nearest false 1 10 1018 7205759403792794 1018 7205759403792793
      (by decide) hfin (by decide),
    Binary64.round_nearest_signed false true 1 10 1018 7205759403792794 1018 7205759403792794
      (by decide) hfin (by decide)⟩

theorem binary64_overflow_underflow_ties_witness :
    Binary64.round false topTieNum 1 = .infinity false ∧
    Binary64.round false 1 bottomTieDen = Binary64.zero false ∧
    Binary64.round false tieNum 2 = .finite false 1074 4503599627370498 ∧
    (4503599627370498 : Nat) % 2 = 0 := by
  have htop : topTieNum <<< 1074 = 1 * Binary64.overflowCoefficient := by
    have h2044 : 970 + 1074 = 2044 := rfl
    rw [topTieNum, Binary64.overflowCoefficient, Nat.one_mul, Nat.shiftLeft_eq, Nat.mul_assoc,
      ← Nat.pow_add, h2044]
  have hbot : 2 * (1 <<< 1074) = bottomTieDen := by
    rw [bottomTieDen, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm, ← Nat.pow_succ]
  have htieFin : Binary64.round false tieNum 2 = .finite false 1074 4503599627370498 := by
    decide +kernel
  have htieCond : let d := 2 <<< Binary64.quantizationShift tieNum 2
      d = 2 * ((tieNum <<< 1074) % d) := by decide +kernel
  exact ⟨Binary64.round_top_tie false topTieNum 1 (by decide) htop,
    Binary64.round_bottom_tie false 1 bottomTieDen (Nat.two_pow_pos 1075) hbot,
    htieFin,
    Binary64.round_finite_ties_even false tieNum 2 1074 4503599627370498 htieFin htieCond⟩

theorem binary64_arithmetic_and_fmod_witness :
    Binary64.div floatFiveHalf floatTwo = .finite false 1023 6192449487634432 ∧
    Binary64.add floatNormal (.nan false 0) = .nan false 0 ∧
    Binary64.div floatNormal (Binary64.zero false) = .infinity false ∧
    (Binary64.fmod floatFiveHalf floatTwo).coefficient = some (6755399441055744 <<< 1022) ∧
    ∃ e m, Binary64.fmod floatFiveHalf floatTwo = .finite false e m ∧
      e ≤ 2045 ∧ m < 2 ^ 53 ∧ (e = 0 ∨ 2 ^ 52 ≤ m) := by
  have hdiv := Binary64.div_correct false false 1024 1023 6192449487634432 4503599627370496
    (by decide)
  have hnan := (Binary64.nan_arithmetic_right false 0 floatNormal (fun _ _ h => by cases h)).1
  have hzero := Binary64.div_finite_zero false false 1023 7318349394477056 (by decide)
  have hfmod := Binary64.fmod_exact false false 1024 1023 6192449487634432 4503599627370496
    (by decide)
  have hfrep := Binary64.fmod_representable false false 1024 1023 6192449487634432 4503599627370496
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hdiv.trans (by decide +kernel), hnan, hzero, hfmod.trans (by decide +kernel), hfrep⟩

theorem binary64_strtod_hypotheses_hold :
    Binary64.readLiteral (Binary64.readSign ((cString strtodSample).dropWhile Binary64.spaces)).1
      10 Binary64.decimalDigit 101
      ((Binary64.readSign ((cString strtodSample).dropWhile Binary64.spaces)).2.map
        Tmuxspec.Options.Colour.asciiLower) =
      some (⟨true, 325, 10, -2⟩, bytes "px") ∧
    let raw := (Binary64.readSign ((cString strtodSample).dropWhile Binary64.spaces)).2.map
      Tmuxspec.Options.Colour.asciiLower
    raw.take 2 ≠ [48, 120] ∧ raw.take 3 ≠ [105, 110, 102] ∧ raw.take 3 ≠ [110, 97, 110] := by
  refine ⟨?_, by decide +kernel⟩
  rw [show strtodSample = [32, 32, 45, 51, 46, 50, 53, 112, 120] by decide +kernel,
    show bytes "px" = [112, 120] by decide +kernel]
  rfl

theorem binary64_strtod_witness :
    (Binary64.strtod strtodSample).1 = .finite true 1023 7318349394477056 ∧
    (cString strtodSample).drop ((cString strtodSample).length - (Binary64.strtod strtodSample).2.length) =
      bytes "px" :=
  ⟨(Binary64.strtod_decimal_exact strtodSample (bytes "px") true 325 (-2)
      binary64_strtod_hypotheses_hold.1 binary64_strtod_hypotheses_hold.2).trans (by decide +kernel),
    (Binary64.strtod_rest strtodSample).trans (by decide +kernel)⟩

theorem binary64_print_parse_hypotheses_hold :
    324 ≤ 324 ∧ 1023 ≤ 2045 ∧ (7318349394477056 : Nat) < 2 ^ 53 ∧
    (1023 = 0 ∨ 2 ^ 52 ≤ (7318349394477056 : Nat)) := by
  decide

theorem binary64_print_parse_witness :
    Binary64.parse (Binary64.print 324 floatNormal) = some floatNormal ∧
    Binary64.parse (Binary64.print 324 floatSubnormalMin) = some floatSubnormalMin ∧
    Binary64.parse (Binary64.print 323 floatSubnormalMin) = some (Binary64.zero false) ∧
    Binary64.parse (Binary64.print 324 floatUnnormOne) = some (.finite false 1022 (2 ^ 52)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Binary64.print_parse false 1023 7318349394477056 324
      binary64_print_parse_hypotheses_hold.1 binary64_print_parse_hypotheses_hold.2.1
      binary64_print_parse_hypotheses_hold.2.2.1 binary64_print_parse_hypotheses_hold.2.2.2
  · exact Binary64.print_parse false 0 1 324 (by decide) (by decide) (by decide) (Or.inl rfl)
  · exact Binary64.print_parse_minimum false 323 (by decide)
  · exact (Binary64.print_parse_normalize false 1074 1 324 (by decide) (by decide) (by decide)).trans
      (by decide +kernel)

theorem binary64_printed_ratio_roundtrip_witness :
    Binary64.round false (Binary64.roundEven ((7318349394477056 <<< 1023) * 10 ^ 1074)
      Binary64.denominator) (10 ^ 1074) = floatNormal ∧
    Binary64.round false (Binary64.roundEven ((1 <<< 0) * 10 ^ 324)
      Binary64.denominator) (10 ^ 324) = floatSubnormalMin :=
  ⟨Binary64.printed_ratio_roundtrip false 1023 7318349394477056 1074 (by decide) (by decide)
      (by decide) (Or.inr (by decide)),
    Binary64.printed_ratio_roundtrip_324 false 0 1 324 (by decide) (by decide)
      (by decide) (Or.inl rfl)⟩

theorem loop_spec_hypotheses_hold :
    Framed (bytes "S:#S(#{loop_index})") ∧
    (({} : Flags).time && (braces (bytes "S:#S(#{loop_index})")).contains 37) = false ∧
    parseModifiers (expandAt richSource 99 .root [] {} []) (bytes "S:#S(#{loop_index})") =
      .ok (some ([⟨[loopToken .sessions], []⟩], bytes "#S(#{loop_index})")) ∧
    LoopSelection .sessions [] ∧
    LoopReady richSource .root [] .sessions ∧
    richSource.loopError .root .sessions (collect {} ⟨[loopToken .sessions], []⟩).sort = none :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel, trivial,
    ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by rcases h with h | h <;> cases h),
      fun h => (by cases h), fun h => (by cases h), fun _ => (by decide)⟩, rfl⟩

theorem loop_spec_witness :
    expand richSource .root {} (bytes "#{S:#S(#{loop_index})}") = .ok (bytes "ops(0)dev(1)") ∧
    expand richSource .root {} (bytes "#{W:#W,#W*}") = .ok (bytes "zeta*alpha") ∧
    expand richSource .root {} (bytes "#{Os:#{option_name}=#{option_value}}") = .ok (bytes "@role=api") ∧
    expand richSource .root {} (bytes "#{Vs:#{environ_name}=#{environ_value}}") = .ok (bytes "ENV=staging") := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show bytes "#{S:#S(#{loop_index})}" = braces (bytes "S:#S(#{loop_index})") by decide +kernel]
    exact (loop_spec richSource .root {} .sessions (bytes "S:#S(#{loop_index})")
      (bytes "#S(#{loop_index})") []
      loop_spec_hypotheses_hold.1 loop_spec_hypotheses_hold.2.1 loop_spec_hypotheses_hold.2.2.1
      loop_spec_hypotheses_hold.2.2.2.1 loop_spec_hypotheses_hold.2.2.2.2.1
      loop_spec_hypotheses_hold.2.2.2.2.2).trans (by decide +kernel)
  · rw [show bytes "#{W:#W,#W*}" = braces (bytes "W:#W,#W*") by decide +kernel]
    exact (loop_spec richSource .root {} .windows (bytes "W:#W,#W*") (bytes "#W,#W*") []
      ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) trivial
      ⟨fun _ => rfl, fun h => (by cases h), fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by cases h), fun _ => (by decide)⟩ rfl).trans
      (by decide +kernel)
  · rw [show bytes "#{Os:#{option_name}=#{option_value}}" =
        braces (bytes "Os:#{option_name}=#{option_value}") by decide +kernel]
    exact (loop_spec richSource .root {} (.options .session)
      (bytes "Os:#{option_name}=#{option_value}") (bytes "#{option_name}=#{option_value}") [bytes "s"]
      ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel)
      (by unfold LoopSelection; decide +kernel)
      ⟨fun h => (by cases h), fun h => (by cases h), fun _ => rfl,
        fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩ rfl).trans
      (by decide +kernel)
  · rw [show bytes "#{Vs:#{environ_name}=#{environ_value}}" =
        braces (bytes "Vs:#{environ_name}=#{environ_value}") by decide +kernel]
    exact (loop_spec richSource .root {} (.environment .session)
      (bytes "Vs:#{environ_name}=#{environ_value}") (bytes "#{environ_name}=#{environ_value}") [bytes "s"]
      ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel)
      (by unfold LoopSelection; decide +kernel)
      ⟨fun h => (by cases h), fun h => (by cases h), fun _ => rfl,
        fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩ rfl).trans
      (by decide +kernel)

theorem expandLoop_rows_and_replace_loop_witness :
    expandLoop richSource (expandAt richSource 99) .root {} [] {} .windows (bytes "#W,#W*") =
      .ok (some (bytes "zeta*alpha")) ∧
    replace richSource (expandAt richSource 99) .root [] {} [] (bytes "Os:#{option_name}=#{option_value}") =
      .ok (some (bytes "@role=api")) :=
  ⟨(expandLoop_rows richSource (expandAt richSource 99) .root {} [] {} .windows (bytes "#W,#W*")
      ⟨fun _ => rfl, fun h => (by cases h), fun h => (by rcases h with h | h <;> cases h),
        fun h => (by cases h), fun h => (by cases h), fun _ => (by decide)⟩ rfl).trans
      (by decide +kernel),
    (replace_loop richSource (expandAt richSource 99) .root [] {} [] (.options .session)
      (bytes "Os:#{option_name}=#{option_value}") (bytes "#{option_name}=#{option_value}") [bytes "s"]
      (by decide +kernel) (by unfold LoopSelection; decide +kernel)).trans (by decide +kernel)⟩

theorem loop_spec_with_scratch_witness :
    expand (given serverContext serverState) serverScope {} (bytes "#{S:#S;}") =
      .ok (bytes "ops;dev;") := by
  rw [show bytes "#{S:#S;}" = braces (bytes "S:#S;") by decide +kernel]
  exact (loop_spec_with_scratch (given serverContext serverState) serverScope {} .sessions
    (bytes "S:#S;") (bytes "#S;") [] ⟨by decide +kernel, by decide +kernel⟩ rfl
    (by decide +kernel) trivial
    ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by rcases h with h | h <;> cases h),
      fun h => (by cases h), fun h => (by cases h), fun _ => (by decide)⟩ rfl).trans
    (by decide +kernel)

theorem codeWindow_valid : codeWindow.Valid := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · exact List.Perm.refl _
  · constructor
    · decide
    · change ∀ id ∈ [1, 0], id ∈ [0, 2, 1]
      simp

theorem logsWindow_valid : logsWindow.Valid :=
  ⟨by decide, by decide, List.Perm.refl _, by decide, ⟨by decide, by simp [logsWindow]⟩⟩

theorem opsWindow_valid : opsWindow.Valid := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · exact List.Perm.refl _
  · constructor
    · decide
    · change ∀ id ∈ [4], id ∈ [4, 5]
      simp

theorem alphaDupWindow_valid : alphaDupWindow.Valid :=
  ⟨by decide, by decide, List.Perm.refl _, by decide, ⟨by decide, by simp [alphaDupWindow]⟩⟩

theorem devSession_valid : devSession.Valid :=
  ⟨by decide, ⟨⟨0, 0⟩, by decide, rfl⟩, ⟨by decide, by simp [devSession]⟩⟩

theorem opsSession_valid : opsSession.Valid :=
  ⟨by decide, ⟨⟨1, 2⟩, by decide, rfl⟩, ⟨by decide, by simp [opsSession]⟩⟩

theorem serverState_wellFormed : WellFormed serverState := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · decide +kernel
    · decide
    · decide +kernel
    · exact List.Pairwise.cons (fun s hs => by
        have h := List.mem_singleton.mp hs
        subst h
        rw [show devSession.name = [100, 101, 118] by decide +kernel,
          show opsSession.name = [111, 112, 115] by decide +kernel]
        exact List.Lex.rel (by decide)) (List.Pairwise.cons (by simp) .nil)
    · decide
    · intro s hs
      simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> decide
    · intro w hw
      simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> decide
    · change ∀ id ∈ ([0, 2, 1, 3, 4, 5, 6] : List Nat), id < 7
      simp
    · intro s hs
      simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact devSession_valid
      · exact opsSession_valid
    · intro w hw
      simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact codeWindow_valid
      · exact logsWindow_valid
      · exact opsWindow_valid
      · exact alphaDupWindow_valid
  · constructor
    · intro s hs l hl
      simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp only [devSession, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact ⟨codeWindow, by simp [serverState], rfl⟩
        · exact ⟨logsWindow, by simp [serverState], rfl⟩
        · exact ⟨alphaDupWindow, by simp [serverState], rfl⟩
      · simp only [opsSession, List.mem_singleton] at hl
        subst hl
        exact ⟨opsWindow, by simp [serverState], rfl⟩
    · intro w hw
      simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨devSession, by simp [serverState], ⟨0, 0⟩, by simp [devSession], rfl⟩
      · exact ⟨devSession, by simp [serverState], ⟨2, 1⟩, by simp [devSession], rfl⟩
      · exact ⟨opsSession, by simp [serverState], ⟨1, 2⟩, by simp [opsSession], rfl⟩
      · exact ⟨devSession, by simp [serverState], ⟨4, 3⟩, by simp [devSession], rfl⟩
    · intro c hc id heq
      simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · cases heq; exact ⟨opsSession, by simp [serverState], rfl⟩
      · cases heq; exact ⟨devSession, by simp [serverState], rfl⟩
      · cases heq; exact ⟨opsSession, by simp [serverState], rfl⟩
      · cases heq
    · intro m heq
      change some (⟨1, 0, 2⟩ : Tmuxspec.Server.Mark) = some m at heq
      cases heq
      exact ⟨devSession, by simp [serverState], ⟨0, 0⟩, by simp [devSession],
        codeWindow, by simp [serverState], rfl, rfl, rfl, by decide⟩
  · constructor
    · change ([0, 1] : List Nat).Perm [1, 0]
      exact List.Perm.swap 1 0 []
    · change ([3, 2, 1, 0] : List Nat).Perm [0, 1, 2, 3]
      have h : ([3, 2, 1, 0] : List Nat) = ([0, 1, 2, 3] : List Nat).reverse := rfl
      rw [h]
      exact List.reverse_perm _
    · change ([(6, 3), (5, 2), (4, 2), (3, 1), (1, 0), (2, 0), (0, 0)] : List (Nat × Nat)).Perm
        [(0, 0), (2, 0), (1, 0), (3, 1), (4, 2), (5, 2), (6, 3)]
      have h : ([(6, 3), (5, 2), (4, 2), (3, 1), (1, 0), (2, 0), (0, 0)] : List (Nat × Nat)) =
          ([(0, 0), (2, 0), (1, 0), (3, 1), (4, 2), (5, 2), (6, 3)] : List (Nat × Nat)).reverse := rfl
      rw [h]
      exact List.reverse_perm _

theorem serverCatalog_disjoint : CatalogDisjoint serverCatalog := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro name hmem row hrow heq
    have hall : Tmuxspec.Server.Formats.builtinNames.all (fun n =>
        serverCatalog.rows.toList.all (fun r => r.name != bytes n)) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall name hmem
    have h2 := List.all_eq_true.mp h1 row hrow
    simp [heq] at h2
  · intro name hmem
    have hall : Tmuxspec.Server.Formats.builtinNames.all (fun n =>
        Options.options_map_name serverCatalog (bytes n) == bytes n) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp hall name hmem)

theorem serverOptions_valid : OptionNamesValid serverCatalog serverState.options := by
  intro node entry hmem
  cases node with
  | server =>
    have he : Options.options_entries serverState.options .server = [] := by decide +kernel
    rw [he] at hmem
    cases hmem
  | globalSession =>
    have he : Options.options_entries serverState.options .globalSession = [] := by decide +kernel
    rw [he] at hmem
    cases hmem
  | globalWindow =>
    have he : Options.options_entries serverState.options .globalWindow = [] := by decide +kernel
    rw [he] at hmem
    cases hmem
  | session sid =>
    have hall : serverState.options.sessions.all (fun pair =>
        pair.2.entries.all (fun e => Options.isUser e.name ||
          serverCatalog.rows.toList.any (fun r => r.name == e.name))) = true := by decide +kernel
    simp only [Options.options_entries, Options.nodeTree] at hmem
    cases hf : serverState.options.sessions.find? (fun p => p.1 == sid) with
    | none => simp [hf] at hmem
    | some p =>
      simp [hf] at hmem
      have hp := List.mem_of_find?_eq_some hf
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall p hp) entry hmem
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h1
      exact h1
  | window wid =>
    have hall : serverState.options.windows.all (fun pair =>
        pair.2.entries.all (fun e => Options.isUser e.name ||
          serverCatalog.rows.toList.any (fun r => r.name == e.name))) = true := by decide +kernel
    simp only [Options.options_entries, Options.nodeTree] at hmem
    cases hf : serverState.options.windows.find? (fun p => p.1 == wid) with
    | none => simp [hf] at hmem
    | some p =>
      simp [hf] at hmem
      have hp := List.mem_of_find?_eq_some hf
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall p hp) entry hmem
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h1
      exact h1
  | pane pid =>
    have hall : serverState.options.panes.all (fun pair =>
        pair.tree.entries.all (fun e => Options.isUser e.name ||
          serverCatalog.rows.toList.any (fun r => r.name == e.name))) = true := by decide +kernel
    simp only [Options.options_entries, Options.nodeTree, Options.paneRecord] at hmem
    cases hf : serverState.options.panes.find? (fun p => p.id == pid) with
    | none => simp [hf] at hmem
    | some p =>
      simp [hf] at hmem
      have hp := List.mem_of_find?_eq_some hf
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall p hp) entry hmem
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h1
      exact h1

theorem serverTarget_exists : TargetExists serverState serverTarget :=
  ⟨⟨devSession, by simp [serverState], ⟨0, 0⟩, by simp [devSession],
    codeWindow, by simp [serverState], codePane2, by simp [codeWindow],
    rfl, rfl, rfl, rfl, rfl⟩⟩

theorem serverScope_slots :
    serverScope.session = some devSession ∧
    serverScope.link = some (devSession, ⟨0, 0⟩) ∧
    serverScope.window = some codeWindow ∧
    serverScope.pane = some (codeWindow, codePane2) ∧
    serverScope.client = some zoeClient := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem serverScope_observations : BuiltinObservations serverContext serverState serverScope := by
  obtain ⟨hs, hl, hw, hp, hc⟩ := serverScope_slots
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s h; rw [hs] at h; injection h with h; subst h; decide +kernel
  · intro s l h; rw [hl] at h; injection h with h; injection h with h1 h2; subst h1 h2; decide +kernel
  · intro s l h; rw [hl] at h; injection h with h; injection h with h1 h2; subst h1 h2
    unfold Tmuxspec.Server.Formats.SamePrintedNames; decide +kernel
  · intro s l h; rw [hl] at h; injection h with h; injection h with h1 h2; subst h1 h2
    unfold Tmuxspec.Server.Formats.SamePrintedNames; decide +kernel
  · intro w h hws; rw [hw] at h; injection h with h; subst h
    have hno : Tmuxspec.Server.Formats.optionNumber serverContext serverState (.window codeWindow.id) "window-size" = 0 := by
      decide +kernel
    rw [hno] at hws; cases hws
  · intro s h; rw [hs] at h; injection h with h; subst h; decide +kernel
  · intro w p h; rw [hp] at h; injection h with h; injection h with h1 h2; subst h1 h2; decide +kernel
  · intro w p h; rw [hp] at h; injection h with h; injection h with h1 h2; subst h1 h2; decide +kernel
  · intro w p h; rw [hp] at h; injection h with h; injection h with h1 h2; subst h1 h2; decide +kernel
  · intro w p h; rw [hp] at h; injection h with h; injection h with h1 h2; subst h1 h2; decide +kernel
  · intro c h; rw [hc] at h; injection h with h; subst h; rfl

theorem session_loop_orders_witness :
    expandIn serverContext serverState serverScope (bytes "#{S:#S;}") = some (bytes "ops;dev;") ∧
    expandIn serverContext serverState serverScope (bytes "#{Sn:#S;}") = some (bytes "dev;ops;") ∧
    expandIn serverContext serverState serverScope (bytes "#{St:#S;}") = some (bytes "dev;ops;") ∧
    (loopRows serverContext serverState serverScope .sessions ⟨.name, false⟩).filterMap
      (·.scope.session) = serverState.sessions ∧
    ((loopRows serverContext serverState serverScope .sessions ⟨.index, false⟩).filterMap
      (·.scope.session)).Pairwise (SessionStrictOrder .index) ∧
    ((loopRows serverContext serverState serverScope .sessions ⟨.activity, false⟩).filterMap
      (·.scope.session)).Pairwise (SessionOrder .activity) := by
  have h1 := expand_session_loop_order serverContext serverState serverScope [] (bytes "#S;")
    serverState_wellFormed (by simp [PlainLoopFlags]) ⟨by decide +kernel, by decide +kernel⟩
  have h2 := expand_session_loop_order serverContext serverState serverScope (bytes "n") (bytes "#S;")
    serverState_wellFormed
    (by intro b hb; rw [show bytes "n" = [110] by decide +kernel] at hb; simp at hb; subst hb; left; decide)
    ⟨by decide +kernel, by decide +kernel⟩
  have h3 := expand_session_loop_order serverContext serverState serverScope (bytes "t") (bytes "#S;")
    serverState_wellFormed
    (by intro b hb; rw [show bytes "t" = [116] by decide +kernel] at hb; simp at hb; subst hb; left; decide)
    ⟨by decide +kernel, by decide +kernel⟩
  have hname := session_loop_wf_name_exact serverContext serverState serverScope false
    serverState_wellFormed
  have hord := (session_loop_order serverContext serverState serverScope ⟨.activity, false⟩
    (by decide)).2
  exact ⟨(by rw [show bytes "#{S:#S;}" = braces (83 :: ([] ++ 58 :: bytes "#S;")) by decide +kernel]
             exact h1.1.trans (by decide +kernel)),
    (by rw [show bytes "#{Sn:#S;}" = braces (83 :: (bytes "n" ++ 58 :: bytes "#S;")) by decide +kernel]
        exact h2.1.trans (by decide +kernel)),
    (by rw [show bytes "#{St:#S;}" = braces (83 :: (bytes "t" ++ 58 :: bytes "#S;")) by decide +kernel]
        exact h3.1.trans (by decide +kernel)),
    hname, h1.2.2, hord⟩

theorem window_loop_orders_witness :
    expandIn serverContext serverState serverScope (bytes "#{W:#I:#W;}") =
      some (bytes "0:zeta;2:alpha;4:alpha;") ∧
    expandIn serverContext serverState serverScope (bytes "#{Wn:#I:#W;}") =
      some (bytes "2:alpha;4:alpha;0:zeta;") ∧
    expandIn serverContext serverState serverScope (bytes "#{Wnr:#I:#W;}") =
      some (bytes "0:zeta;2:alpha;4:alpha;") ∧
    loopError serverState serverScope .windows ⟨.activity, false⟩ = some .observation ∧
    ((loopRows serverContext serverState serverScope .windows ⟨.name, true⟩).filterMap
      (fun r => r.scope.link.map Prod.snd)).Pairwise (fun a b =>
        let na := (Tmuxspec.Server.windowById serverState a.window).map Window.name
        let nb := (Tmuxspec.Server.windowById serverState b.window).map Window.name
        RevIf true OptBytesLt na nb ∨ (na = nb ∧ a.index < b.index)) := by
  have hmem : devSession ∈ serverState.sessions := by simp [serverState]
  have hses : serverScope.session = some devSession := serverScope_slots.1
  have h1 := expand_window_loop_order serverContext serverState serverScope devSession []
    (bytes "#I:#W;") serverState_wellFormed hmem hses (by simp [PlainLoopFlags])
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
  have h2 := expand_window_loop_order serverContext serverState serverScope devSession (bytes "n")
    (bytes "#I:#W;") serverState_wellFormed hmem hses
    (by intro b hb; rw [show bytes "n" = [110] by decide +kernel] at hb; simp at hb; subst hb; left; decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
  have h3 := expand_window_loop_order serverContext serverState serverScope devSession (bytes "nr")
    (bytes "#I:#W;") serverState_wellFormed hmem hses
    (by intro b hb; simp only [show bytes "nr" = [110, 114] by decide +kernel,
          List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> left <;> decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
  have hout := window_loop_activity_outside serverState serverScope devSession false hses
    (by decide +kernel)
  have hstab := (window_loop_name_stable serverContext serverState serverScope devSession true
    serverState_wellFormed hmem hses).2
  exact ⟨(by rw [show bytes "#{W:#I:#W;}" = braces (87 :: ([] ++ 58 :: bytes "#I:#W;")) by decide +kernel]
             exact h1.1.trans (by decide +kernel)),
    (by rw [show bytes "#{Wn:#I:#W;}" = braces (87 :: (bytes "n" ++ 58 :: bytes "#I:#W;")) by decide +kernel]
        exact h2.1.trans (by decide +kernel)),
    (by rw [show bytes "#{Wnr:#I:#W;}" = braces (87 :: (bytes "nr" ++ 58 :: bytes "#I:#W;")) by decide +kernel]
        exact h3.1.trans (by decide +kernel)),
    hout, hstab⟩

theorem pane_loop_orders_witness :
    expandIn serverContext serverState serverScope (bytes "#{P:#D}") = some (bytes "%0%1%2") ∧
    expandIn serverContext serverState serverScope (bytes "#{Pi:#D}") = some (bytes "%0%2%1") ∧
    expandIn serverContext serverState serverScope (bytes "#{Pz:#D}") = some (bytes "%1%0%2") ∧
    loopError serverState opsScope .panes ⟨.zIndex, false⟩ = some .observation ∧
    ((loopRows serverContext serverState serverScope .panes ⟨.creation, false⟩).filterMap
      (fun r => r.scope.pane.map Prod.snd)).Pairwise (fun a b => a.id < b.id) ∧
    (loopRows serverContext serverState serverScope .panes ⟨.index, false⟩).map
      (fun r => r.scope.pane.map (·.2.id)) = codeWindow.layout.paneIds.map some := by
  have hmem : codeWindow ∈ serverState.windows := by simp [serverState]
  have hwin : serverScope.window = some codeWindow := serverScope_slots.2.2.1
  have h1 := expand_pane_loop_order serverContext serverState serverScope codeWindow []
    (bytes "#D") hwin (by simp [PlainLoopFlags]) ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel)
  have h2 := expand_pane_loop_order serverContext serverState serverScope codeWindow (bytes "i")
    (bytes "#D") hwin
    (by intro b hb; rw [show bytes "i" = [105] by decide +kernel] at hb; simp at hb; subst hb; left; decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
  have h3 := expand_pane_loop_order serverContext serverState serverScope codeWindow (bytes "z")
    (bytes "#D") hwin
    (by intro b hb; rw [show bytes "z" = [122] by decide +kernel] at hb; simp at hb; subst hb; left; decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
  have hout := (pane_loop_z_outside serverState opsScope opsWindow false rfl).2
    ⟨opsPane5, by simp [opsWindow], rfl, opsPane4, by simp [opsWindow], by decide +kernel, rfl⟩
  have hstrict := (pane_loop_wf_creation_strict serverContext serverState serverScope codeWindow
    false serverState_wellFormed hmem hwin).2
  have hexact := (pane_loop_wf_index_exact serverContext serverState serverScope codeWindow
    false serverState_wellFormed hmem hwin).2
  exact ⟨(by rw [show bytes "#{P:#D}" = braces (80 :: ([] ++ 58 :: bytes "#D")) by decide +kernel]
             exact h1.1.trans (by decide +kernel)),
    (by rw [show bytes "#{Pi:#D}" = braces (80 :: (bytes "i" ++ 58 :: bytes "#D")) by decide +kernel]
        exact h2.1.trans (by decide +kernel)),
    (by rw [show bytes "#{Pz:#D}" = braces (80 :: (bytes "z" ++ 58 :: bytes "#D")) by decide +kernel]
        exact h3.1.trans (by decide +kernel)),
    hout, hstrict, hexact⟩

theorem client_loop_orders_witness :
    expandIn serverContext serverState serverScope (bytes "#{L:#{client_session},}") =
      some (bytes "ops,dev,ops,") ∧
    ((loopRows serverContext serverState serverScope .clients ⟨.natural, false⟩).filterMap
      (·.scope.client)).map Client.name = [bytes "mid", bytes "zoe", bytes "ann"] ∧
    ((loopRows serverContext serverState serverScope .clients ⟨.name, false⟩).filterMap
      (·.scope.client)).map Client.name = [bytes "ann", bytes "mid", bytes "zoe"] ∧
    ((loopRows serverContext serverState serverScope .clients ⟨.activity, false⟩).filterMap
      (·.scope.client)).map Client.name = [bytes "zoe", bytes "mid", bytes "ann"] ∧
    loopError serverState serverScope .clients ⟨.creation, false⟩ = none := by
  have h1 := expand_client_loop_order serverContext serverState serverScope []
    (bytes "#{client_session},") (by simp [PlainLoopFlags]) ⟨by decide +kernel, by decide +kernel⟩
  have hnat := client_loop_natural_order serverContext serverState serverScope false
  have hname := client_loop_order serverContext serverState serverScope ⟨.name, false⟩ (by decide)
  have hact := client_loop_order serverContext serverState serverScope ⟨.activity, false⟩ (by decide)
  have _ := hname.2
  have _ := hact.2
  exact ⟨by rw [show bytes "#{L:#{client_session},}" =
              braces (76 :: ([] ++ 58 :: bytes "#{client_session},")) by decide +kernel]
            exact h1.1.trans (by decide +kernel),
    by rw [hnat]; decide +kernel,
    by decide +kernel,
    by decide +kernel,
    client_loop_available serverState serverScope ⟨.creation, false⟩⟩

theorem server_formats_loop_thm_witness :
    ((loopRows serverContext serverState serverScope .windows {}).map LoopItem.index).Pairwise (· < ·) ∧
    expandIn serverContext serverState serverScope (bytes "#{W:#I;}") = some (bytes "0;2;4;") ∧
    (loopRows serverContext serverState serverScope .panes {}).map
      (fun r => r.scope.pane.map (·.2.id)) = [some 0, some 2, some 1] ∧
    expandIn serverContext serverState serverScope (bytes "#{P:#D}") = some (bytes "%0%1%2") ∧
    expandIn serverContext serverState serverScope (bytes "#{S:#S;}") = some (bytes "ops;dev;") := by
  have hwi := Tmuxspec.Server.Formats.window_loop_index_order serverContext serverState serverScope
    devSession serverState_wellFormed (by simp [serverState]) serverScope_slots.1
  have hws := Tmuxspec.Server.Formats.window_loop_spec serverContext serverState serverScope
    devSession (bytes "#I;") ⟨by decide +kernel, by decide +kernel⟩ serverScope_slots.1
  have hpr := Tmuxspec.Server.Formats.pane_rows_registry_order serverContext serverState serverScope
    codeWindow serverState_wellFormed (by simp [serverState]) serverScope_slots.2.2.1
  have hpc := Tmuxspec.Server.Formats.pane_loop_creation serverContext serverState serverScope
    (bytes "#D") ⟨by decide +kernel, by decide +kernel⟩ (by rw [serverScope_slots.2.2.1]; rfl)
  have hss := Tmuxspec.Server.Formats.session_loop_spec serverContext serverState serverScope
    (bytes "#S;") ⟨by decide +kernel, by decide +kernel⟩
  exact ⟨hwi.2,
    (by rw [show bytes "#{W:#I;}" = braces (87 :: 58 :: bytes "#I;") by decide +kernel]
        exact hws.trans (by decide +kernel)),
    hpr.trans (by decide +kernel),
    (by rw [show bytes "#{P:#D}" = braces (80 :: 58 :: bytes "#D") by decide +kernel]
        exact hpc.trans (by decide +kernel)),
    (by rw [show bytes "#{S:#S;}" = braces (83 :: 58 :: bytes "#S;") by decide +kernel]
        exact hss.trans (by decide +kernel))⟩

theorem lookup_order_witness :
    lookup serverContext serverState serverScope .ordinary
      [(bytes "@env", bytes "ignored")] (bytes "@env") = .text (bytes "prod") ∧
    lookup serverContext serverState serverScope .ordinary
      [(bytes "session_name", bytes "ignored")] (bytes "session_name") = .text (bytes "dev") ∧
    lookup serverContext serverState serverScope .ordinary
      [(bytes "custom_loc", bytes "from-local")] (bytes "custom_loc") = .text (bytes "from-local") ∧
    lookup serverContext serverState serverScope .ordinary [] (bytes "EDITOR") = .text (bytes "nvim") ∧
    lookup serverContext serverState serverScope .withoutEnvironment [] (bytes "EDITOR") = .missing := by
  have h1 := (Tmuxspec.Server.Formats.lookup_order serverContext serverState serverScope
    .ordinary [(bytes "@env", bytes "ignored")] (bytes "@env")).1 (bytes "prod") (by decide +kernel)
  have h2 := (Tmuxspec.Server.Formats.lookup_order serverContext serverState serverScope
    .ordinary [(bytes "session_name", bytes "ignored")] (bytes "session_name")).2.1
    (Tmuxspec.Server.Formats.option_builtin_absent serverContext serverState serverScope
      "session_name" (by decide +kernel) serverCatalog_disjoint serverOptions_valid)
    (.text (bytes "dev")) (by decide +kernel)
  have h3 := (Tmuxspec.Server.Formats.lookup_order serverContext serverState serverScope
    .ordinary [(bytes "custom_loc", bytes "from-local")] (bytes "custom_loc")).2.2.1
    (by decide +kernel) (by decide +kernel) (bytes "from-local") (by decide +kernel)
  have h4 := (Tmuxspec.Server.Formats.lookup_order serverContext serverState serverScope
    .ordinary [] (bytes "EDITOR")).2.2.2 (by decide +kernel) (by decide +kernel) rfl
  have h5 := (Tmuxspec.Server.Formats.lookup_order serverContext serverState serverScope
    .withoutEnvironment [] (bytes "EDITOR")).2.2.2 (by decide +kernel) (by decide +kernel) rfl
  exact ⟨h1, h2, h3, h4.trans (by decide +kernel), h5⟩

theorem builtin_defined_and_outside_witness :
    (∃ v, builtin serverContext serverState serverScope (bytes "pane_width") = some v ∧
      Tmuxspec.Server.Formats.Observable v) ∧
    builtin serverContext serverState serverScope (bytes "pane_width") = some (.text (bytes "39")) ∧
    builtin serverContext serverState serverScope (bytes "pane_pid") = some (.outside .observation) := by
  obtain ⟨value, found, observable, _⟩ := Tmuxspec.Server.Formats.builtin_defined
    serverContext serverState serverScope "pane_width" .conditional (by decide +kernel) rfl
    (serverScope_observations.forKey "pane_width")
  exact ⟨⟨value, found, observable⟩, by decide +kernel,
    Tmuxspec.Server.Formats.builtin_outside serverContext serverState serverScope
      "pane_pid" .paneRuntime (by decide +kernel) rfl (by decide +kernel)⟩

theorem scoped_pane_id_nonmissing :
    builtin serverContext serverState serverScope (bytes "pane_id") = some (.text (bytes "%2")) := by
  decide +kernel

theorem executable_builtin_scope_witnesses :
    let scope := { serverScope with
      pane := some (codeWindow, { codePane2 with startPath := [47] })
      client := some { zoeClient with control := false } }
    let engine := Server.Exec.formatEngine serverContext serverState
    engine.lookup scope .ordinary [] (bytes "pane_id") = .text (bytes "%2") ∧
      engine.lookup scope .ordinary [] (bytes "client_name") = .text zoeClient.name ∧
      engine.lookup {} .ordinary [] (bytes "pane_id") = .missing ∧
      engine.lookup scope .ordinary [] (bytes "window_modal_pane") = .missing := by
  let scope := { serverScope with
    pane := some (codeWindow, { codePane2 with startPath := [47] })
    client := some { zoeClient with control := false } }
  have supported := Server.Formats.builtin_defined serverContext serverState scope "pane_id" .modelled
    (by decide +kernel) rfl (.paneId _ _ _)
  exact ⟨
    (Server.Formats.executable_pane_id serverContext serverState scope .ordinary []).trans (by decide +kernel),
    (Server.Formats.executable_client_name serverContext serverState scope .ordinary []).trans (by decide +kernel),
    (Server.Formats.executable_pane_id serverContext serverState {} .ordinary []).trans (by decide +kernel),
    (Server.Formats.executable_window_modal_pane serverContext serverState scope .ordinary []).trans (by decide +kernel)⟩

example :
    let session := Server.Formats.sessionVariables[15]'(by decide +kernel)
    let link := Server.Formats.linkVariables[0]'(by decide +kernel)
    let pane := Server.Formats.paneVariables[10]'(by decide +kernel)
    let client := Server.Formats.clientVariables[0]'(by decide +kernel)
    let missing := fun (entry : String × Server.Formats.Variable) =>
      entry.2 serverContext serverState serverScope = .missing ↔
        (!Server.Formats.builtinScopePresent serverScope entry.1 ||
          Server.Formats.builtinScopedMissing serverContext serverState serverScope entry.1) = true
    missing (Server.Formats.sessionVariable session) ∧
      missing (Server.Formats.linkVariable link) ∧ missing (Server.Formats.paneVariable pane) ∧
      missing client ∧ Server.Formats.Observable (client.2 serverContext serverState serverScope) ∧
      missing client := by
  let session := Server.Formats.sessionVariables[15]'(by decide +kernel)
  let link := Server.Formats.linkVariables[0]'(by decide +kernel)
  let pane := Server.Formats.paneVariables[10]'(by decide +kernel)
  let client := Server.Formats.clientVariables[0]'(by decide +kernel)
  have hs : session ∈ Server.Formats.sessionVariables := List.getElem_mem _
  have hl : link ∈ Server.Formats.linkVariables := List.getElem_mem _
  have hp : pane ∈ Server.Formats.paneVariables := List.getElem_mem _
  have hc : client ∈ Server.Formats.clientVariables := List.getElem_mem _
  have registered := List.mem_append_right Server.Formats.stateVariables hc
  exact ⟨Server.Formats.sessionCallbacks_missing _ _ _ session (serverScope_observations.forKey _) hs,
    Server.Formats.linkCallbacks_missing _ _ _ link (serverScope_observations.forKey _) hl,
    Server.Formats.paneCallbacks_missing _ _ _ pane hp,
    Server.Formats.clientCallbacks_missing _ _ _ client (serverScope_observations.forKey _) hc,
    Server.Formats.callbacks_observable _ _ _ client (serverScope_observations.forKey _) registered,
    Server.Formats.callbacks_missing _ _ _ client (serverScope_observations.forKey _) registered⟩

theorem expandFor_target_fields_witness :
    expandFor serverContext serverState serverInv serverTarget (bytes "#{session_name}") =
      some (bytes "dev") ∧
    expandFor serverContext serverState serverInv serverTarget (bytes "#{session_id}") =
      some (bytes "$1") ∧
    expandFor serverContext serverState serverInv serverTarget (bytes "#{window_index}") =
      some (bytes "0") ∧
    expandFor serverContext serverState serverInv serverTarget (bytes "#{window_id}") =
      some (bytes "@0") ∧
    expandFor serverContext serverState serverInv serverTarget (bytes "#{pane_id}") =
      some (bytes "%2") ∧
    expandFor serverContext serverState serverInv serverTarget (bytes "#{pane_index}") =
      some (bytes "2") := by
  obtain ⟨s, sm, l, lm, w, wm, p, pm, pos, ts, tl, tw, tp, hpos,
    hsn, hsi, hwi, hwid, hpi, hpidx⟩ :=
    Tmuxspec.Server.Formats.expandFor_target_fields serverContext serverState serverInv serverTarget
      serverState_wellFormed serverTarget_exists serverCatalog_disjoint serverOptions_valid
  have hs : s = devSession := by
    simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at sm
    rcases sm with rfl | rfl
    · rfl
    · simp [serverTarget, opsSession] at ts
  subst hs
  have hl : l = ⟨0, 0⟩ := by
    simp only [devSession, List.mem_cons, List.not_mem_nil, or_false] at lm
    rcases lm with rfl | rfl | rfl
    · rfl
    · simp [serverTarget] at tl
    · simp [serverTarget] at tl
  subst hl
  have hw : w = codeWindow := by
    simp only [serverState, List.mem_cons, List.not_mem_nil, or_false] at wm
    rcases wm with rfl | rfl | rfl | rfl
    · rfl
    · simp [serverTarget, logsWindow] at tw
    · simp [serverTarget, opsWindow] at tw
    · simp [serverTarget, alphaDupWindow] at tw
  subst hw
  have hp : p = codePane2 := by
    simp only [codeWindow, List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl | rfl
    · simp [serverTarget, codePane0, Tmuxspec.Server.paneWithProcess] at tp
    · rfl
    · simp [serverTarget, codePane1, Tmuxspec.Server.paneWithProcess] at tp
  subst hp
  have hpos1 : pos = 1 := Option.some.inj (hpos.symm.trans (by decide +kernel))
  subst hpos1
  exact ⟨hsn.trans (by decide +kernel), hsi.trans (by decide +kernel),
    hwi.trans (by decide +kernel), hwid.trans (by decide +kernel),
    hpi.trans (by decide +kernel), hpidx.trans (by decide +kernel)⟩

theorem expandFor_conditionals_total_witness :
    (∃ out, expandFor serverContext serverState serverInv serverTarget
      (bytes "#{?pane_active,#{session_name},#{window_name}}") = some out) ∧
    expandFor serverContext serverState serverInv serverTarget
      (bytes "#{?pane_active,#{session_name},#{window_name}}") = some (bytes "dev") := by
  have hgram : ConditionalFormat {} ModelledBuiltin depthLimit
      (bytes "#{?pane_active,#{session_name},#{window_name}}") := by
    refine ⟨rfl, [bytes "?pane_active,#{session_name},#{window_name}"], by decide +kernel, ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    right
    refine ⟨bytes "pane_active,#{session_name},#{window_name}", by decide +kernel, ?_⟩
    rw [show splitVisible (bytes "pane_active,#{session_name},#{window_name}") =
        [bytes "pane_active", bytes "#{session_name}", bytes "#{window_name}"] by decide +kernel]
    refine ⟨⟨"pane_active", .modelled, by decide +kernel, rfl, rfl⟩,
      ⟨rfl, [], by decide +kernel, by simp⟩, ?_, ?_⟩
    · refine ⟨rfl, [bytes "session_name"], by decide +kernel, ?_⟩
      intro k' hk'
      simp only [List.mem_singleton] at hk'
      subst k'
      exact Or.inl (Or.inl ⟨by decide +kernel,
        ⟨"session_name", .modelled, by decide +kernel, rfl, rfl⟩⟩)
    · refine ⟨rfl, [bytes "window_name"], by decide +kernel, ?_⟩
      intro k' hk'
      simp only [List.mem_singleton] at hk'
      subst k'
      exact Or.inl (Or.inl ⟨by decide +kernel,
        ⟨"window_name", .modelled, by decide +kernel, rfl, rfl⟩⟩)
  exact ⟨Tmuxspec.Server.Formats.expandFor_conditionals_total serverContext serverState serverInv
      serverTarget _ hgram serverScope_observations, by decide +kernel⟩

theorem expandFor_plain_witness :
    expandFor serverContext serverState serverInv serverTarget (bytes "plain-status") =
      some (bytes "plain-status") :=
  Tmuxspec.Server.Formats.expandFor_plain_nonzero serverContext serverState serverInv serverTarget
    (bytes "plain-status") (by decide +kernel) (by decide +kernel)

end Tmuxspec.Format.Witness
