import Tmuxspec.Format.Modifiers

namespace Tmuxspec.Format

theorem TimeChunk.render_length (chunk : TimeChunk) : chunk.render.length = chunk.length := by
  simp [TimeChunk.render, TimeChunk.length]
  omega

theorem renderTime_bounded (budget : Nat) (chunks : List TimeChunk) :
    (renderTime budget chunks).1.length ≤ budget := by
  induction chunks generalizing budget with
  | nil => simp [renderTime]
  | cons chunk rest ih =>
    rw [renderTime]
    split
    · simp
    · simp only [List.length_append, TimeChunk.render_length]
      have remains := ih (budget - chunk.length)
      omega

theorem renderTime_complete (budget : Nat) (chunks : List TimeChunk) :
    (renderTime budget chunks).2 = decide ((chunks.map TimeChunk.length).sum ≤ budget) ∧
    ((renderTime budget chunks).2 = true →
      (renderTime budget chunks).1 = chunks.flatMap TimeChunk.render) := by
  induction chunks generalizing budget with
  | nil => simp [renderTime]
  | cons chunk rest ih =>
    rw [renderTime]
    split
    · rename_i tooWide
      have overflow : ¬ (chunk.length + (rest.map TimeChunk.length).sum ≤ budget) := by omega
      simp [overflow]
    · rename_i fits
      obtain ⟨done, rendered⟩ := ih (budget - chunk.length)
      have within : (rest.map TimeChunk.length).sum ≤ budget - chunk.length ↔
          chunk.length + (rest.map TimeChunk.length).sum ≤ budget := by omega
      exact ⟨by simpa [within] using done, fun complete => by simp [rendered complete]⟩

def fullTimeRender (zone : TimeZone) (epoch : Int) (input : Bytes) : List TimeChunk :=
  strftimeChunks zone epoch (calendar (epoch + zone.offset)) (cString input)

theorem strftime_total (zone : TimeZone) (epoch : Int) (input : Bytes) (set : Settings)
    (now : Int) (nonzero : epoch ≠ 0)
    (relative : set.has .relativeTime = false) (difference : set.has .timeDifference = false)
    (pretty : set.has .prettyTime = false) (custom : set.customTime = some input)
    (valid : calendarValid (calendar (epoch + zone.offset)) = true) :
    let chunks := fullTimeRender zone epoch input
    let length := (chunks.map TimeChunk.length).sum
    let render := lookupTime now set (.time epoch) (some zone)
    (length ≤ 511 → render = .ok (some (chunks.flatMap TimeChunk.render)) ∧
      (chunks.flatMap TimeChunk.render).length ≤ 511) ∧
    (render = .error .unspecifiedTimeRender ↔ 511 < length) := by
  dsimp only
  let chunks := fullTimeRender zone epoch input
  change ((chunks.map TimeChunk.length).sum ≤ 511 →
    lookupTime now set (.time epoch) (some zone) = .ok (some (chunks.flatMap TimeChunk.render)) ∧
      (chunks.flatMap TimeChunk.render).length ≤ 511) ∧
    (lookupTime now set (.time epoch) (some zone) = .error .unspecifiedTimeRender ↔
      511 < (chunks.map TimeChunk.length).sum)
  have rendered : lookupTime now set (.time epoch) (some zone) =
      (if (renderTime 511 chunks).2 then .ok (some (renderTime 511 chunks).1)
        else .error .unspecifiedTimeRender) := by
    simp [lookupTime, timeValue, nonzero, relative, difference, pretty, custom, valid,
      Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      strftime, chunks, fullTimeRender] <;> rfl
  rw [rendered]
  obtain ⟨done, output⟩ := renderTime_complete 511 chunks
  by_cases fits : (chunks.map TimeChunk.length).sum ≤ 511
  · have complete : (renderTime 511 chunks).2 = true := by simp [done, fits]
    have bound := renderTime_bounded 511 chunks
    rw [output complete] at bound
    exact ⟨fun _ => ⟨by simp [complete, output complete], bound⟩,
      by simp [complete, Nat.not_lt.mpr fits]⟩
  · have incomplete : (renderTime 511 chunks).2 = false := by simp [done, fits]
    have exceeds := Nat.lt_of_not_ge fits
    simp [incomplete, fits, exceeds]

theorem timePass_spec (sources : Given σ) (flags : Flags) (input : Bytes) :
    timePass sources flags input =
      if flags.time && input.contains 37 then
        match sources.zone with
        | none => timePassWithoutClock input
        | some zone =>
          let result := strftime zone sources.now 8191 input
          .ok (if calendarValid (calendar (sources.now + zone.offset)) && result.2
            then result.1 else [])
      else .ok input := by
  cases timed : flags.time <;> cases contains : input.contains 37 <;>
    cases zone : sources.zone <;> simp only [timePass, timed, contains, zone,
      Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  all_goals try rfl
  split <;> simp_all

theorem timePass_size_spec (sources : Given σ) (flags : Flags) (input : Bytes) :
    timePass sources flags input =
      if flags.time && input.contains 37 then
        match sources.zone with
        | none => timePassWithoutClock input
        | some zone =>
          let chunks := fullTimeRender zone sources.now input
          .ok (if calendarValid (calendar (sources.now + zone.offset)) &&
              decide ((chunks.map TimeChunk.length).sum ≤ 8191)
            then chunks.flatMap TimeChunk.render else [])
      else .ok input := by
  rw [timePass_spec]
  by_cases active : (flags.time && input.contains 37) = true
  · simp only [active, ↓reduceIte]
    cases sources.zone with
    | none => rfl
    | some zone =>
      let chunks := fullTimeRender zone sources.now input
      obtain ⟨completion, full⟩ := renderTime_complete 8191 chunks
      change Except.ok (if calendarValid (calendar (sources.now + zone.offset)) &&
        (renderTime 8191 chunks).2 then (renderTime 8191 chunks).1 else []) =
        (Except.ok (if calendarValid (calendar (sources.now + zone.offset)) &&
          decide ((chunks.map TimeChunk.length).sum ≤ 8191) then chunks.flatMap TimeChunk.render else []) : Result)
      by_cases fits : (chunks.map TimeChunk.length).sum ≤ 8191
      · have done : (renderTime 8191 chunks).2 = true := completion.trans (decide_eq_true fits)
        simp only [done, full done, decide_eq_true fits]
      · have done : (renderTime 8191 chunks).2 = false := completion.trans (decide_eq_false fits)
        simp only [done, decide_eq_false fits, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [active, Bool.false_eq_true, ↓reduceIte]

theorem timePass_total (sources : Given σ) (flags : Flags) (input : Bytes) (zone : TimeZone)
    (known : sources.zone = some zone) :
    ∃ out, timePass sources flags input = .ok out ∧
      ((flags.time && input.contains 37) = true → out.length ≤ 8191) := by
  rw [timePass_spec, known]
  by_cases active : (flags.time && input.contains 37) = true
  · simp only [active, ↓reduceIte, true_implies]
    split
    · exact ⟨_, rfl, renderTime_bounded _ _⟩
    · exact ⟨[], rfl, by decide⟩
  · exact ⟨input, if_neg active, fun h => (active h).elim⟩

theorem timePass_without_clock_total (sources : Given σ) (flags : Flags) (input : Bytes)
    (unknown : sources.zone = none) (independent : needsTime (cString input) = false) :
    ∃ out, timePass sources flags input = .ok out := by
  rw [timePass_spec, unknown]
  split
  · simp [timePassWithoutClock, independent]
  · exact ⟨input, rfl⟩

theorem lookupTime_cases (now : Int) (set : Settings) (value : Value) (timezone : Option TimeZone) :
    lookupTime now set value timezone =
      match timeValue value with
      | none => .ok none
      | some epoch =>
        if set.has .relativeTime then
          .ok (if now < epoch then none else some (relativeTime (signedTimeDifference now epoch)))
        else if set.has .timeDifference then
          .ok (some (decimal (signedTimeDifference now epoch)))
        else match timezone with
        | none => .error .strftime
        | some zone =>
          let atLocal := epoch + zone.offset
          if set.has .prettyTime then .ok (some (prettyTime (now + zone.offset) atLocal))
          else match set.customTime with
          | none => .ok (ctime atLocal)
          | some format =>
            if calendarValid (calendar atLocal) then
              let (output, complete) := strftime zone epoch 511 format
              if complete then .ok (some output) else .error .unspecifiedTimeRender
            else .ok none := by
  cases valueTime : timeValue value <;> cases relative : set.has .relativeTime <;>
    cases difference : set.has .timeDifference <;> cases timezone <;>
    cases pretty : set.has .prettyTime <;> cases custom : set.customTime <;>
    simp [lookupTime, valueTime, relative, difference, pretty, custom, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  all_goals first | rfl | (split <;> simp_all)

def TimeRenderFits (set : Settings) (value : Value) (zone : TimeZone) : Prop :=
  set.has .relativeTime = false → set.has .timeDifference = false →
  set.has .prettyTime = false →
  ∀ epoch format, timeValue value = some epoch → set.customTime = some format →
    calendarValid (calendar (epoch + zone.offset)) = true →
    ((fullTimeRender zone epoch format).map TimeChunk.length).sum ≤ 511

theorem strftime_complete_iff (zone : TimeZone) (epoch : Int) (budget : Nat) (format : Bytes) :
    (strftime zone epoch budget format).2 = true ↔
      ((fullTimeRender zone epoch format).map TimeChunk.length).sum ≤ budget := by
  change (renderTime budget (fullTimeRender zone epoch format)).2 = true ↔ _
  rw [(renderTime_complete budget (fullTimeRender zone epoch format)).1, decide_eq_true_eq]

theorem lookupTime_total (now : Int) (set : Settings) (value : Value) (zone : TimeZone)
    (fits : TimeRenderFits set value zone) :
    ∃ out, lookupTime now set value (some zone) = .ok out := by
  rw [lookupTime_cases]
  cases hvalue : timeValue value
  · exact ⟨none, rfl⟩
  · rename_i epoch
    dsimp only
    by_cases relative : set.has .relativeTime = true
    · simp only [relative, ↓reduceIte]; exact ⟨_, rfl⟩
    · by_cases difference : set.has .timeDifference = true
      · simp only [relative, difference, ↓reduceIte]; exact ⟨_, rfl⟩
      · by_cases pretty : set.has .prettyTime = true
        · simp only [relative, difference, pretty, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [relative, difference, pretty, ↓reduceIte]
          cases custom : set.customTime
          · exact ⟨_, rfl⟩
          · by_cases valid : calendarValid (calendar (epoch + zone.offset)) = true
            · have complete := (strftime_complete_iff zone epoch 511 _).2
                (fits (by simpa using relative) (by simpa using difference)
                  (by simpa using pretty) _ _ hvalue custom valid)
              simp only [valid, complete, ↓reduceIte]
              exact ⟨_, rfl⟩
            · simp only [valid, ↓reduceIte]
              exact ⟨_, rfl⟩

theorem lookupValue_time_total (sources : Given σ) (scope : σ) (locals : Locals) (set : Settings)
    (name : Bytes) (zone : TimeZone)
    (known : sources.timestampZone set (sources.lookup scope .withoutEnvironment locals name) = some zone)
    (time : set.has .time = true)
    (available : ∀ reason, sources.lookup scope .withoutEnvironment locals name ≠ .outside reason)
    (fits : TimeRenderFits set (sources.lookup scope .withoutEnvironment locals name) zone) :
    ∃ out, lookupValue sources scope locals set name = .ok out := by
  unfold lookupValue
  simp only [time, ↓reduceIte]
  cases h : sources.lookup scope .withoutEnvironment locals name with
  | outside reason => exact (available reason h).elim
  | missing => exact ⟨none, rfl⟩
  | time _ | text _ =>
    rw [h] at known fits
    rw [known]
    exact lookupTime_total sources.now set _ zone fits

theorem strftime_lone_percent (zone : TimeZone) (epoch : Int) (budget : Nat) :
    strftime zone epoch budget [37] =
      if budget = 0 then ([], false) else ([37], true) := by
  have chunks : strftimeChunks zone epoch (calendar (epoch + zone.offset)) [37] =
      [⟨[37], 0, 32, []⟩] := by
    rw [strftimeChunks.eq_def]
    change _ ++ strftimeChunks zone epoch (calendar (epoch + zone.offset)) [] = _
    rw [strftimeChunks.eq_def _ _ _ []]
    rfl
  unfold strftime
  change renderTime budget (strftimeChunks zone epoch (calendar (epoch + zone.offset)) [37]) = _
  rw [chunks]
  cases budget <;> simp [renderTime, TimeChunk.length, TimeChunk.render]

theorem ctime_year_overflow (seconds : Int)
    (overflow : (calendar seconds).year < -999 ∨ (calendar seconds).year > 9999) :
    ctime seconds = none := by
  unfold ctime
  rcases overflow with below | above
  · simp [below]
  · simp [above]

example : lookupTime 1704067261 {switches := [.time]} (.time 253402300800) (some .utc) =
    .ok none := by decide +kernel

example : lookupTime 0 {switches := [.timeDifference]} (.time (-9223372036854775808)) (some .utc) =
    .ok (some (Tmuxspec.Parse.bytes "-9223372036854775808")) := by decide +kernel

theorem strftime_chunks_plain (zone : TimeZone) (epoch : Int) (date : Calendar)
    (input : Bytes) (budget : Nat) (plain : input.contains 37 = false)
    (fits : input.length ≤ budget) :
    renderTime budget (strftimeChunks zone epoch date input) = (input, true) := by
  induction input generalizing budget with
  | nil => rw [strftimeChunks.eq_def]; rfl
  | cons byte rest ih =>
    have tailPlain : rest.contains 37 = false := by
      cases h : rest.contains 37 <;> simp_all [List.contains_cons]
    have ordinary : byte ≠ 37 := by
      intro eq
      simp [eq] at plain
    rw [strftimeChunks.eq_def]
    split
    · contradiction
    · rename_i eq
      exact (ordinary (List.cons.inj eq).1).elim
    · rename_i eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have available : budget ≠ 0 := by simp at fits; omega
      have remaining : rest.length ≤ budget - 1 := by simp at fits; omega
      simp [renderTime, TimeChunk.render, TimeChunk.length, available,
        ih (budget - 1) tailPlain remaining]

theorem strftime_plain (zone : TimeZone) (epoch : Int) (input : Bytes) (budget : Nat)
    (plain : (cString input).contains 37 = false) (fits : (cString input).length ≤ budget) :
    strftime zone epoch budget input = (cString input, true) :=
  strftime_chunks_plain zone epoch _ (cString input) budget plain fits

end Tmuxspec.Format
