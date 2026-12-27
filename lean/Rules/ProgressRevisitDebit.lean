import Rules.ProgressRevisitGraph

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

open Rule.Progress (SameReading)

theorem first_same {s t} (verified : verify program = .ok ())
    (before : Complete program.schema (snapshot s)) (after : Complete program.schema (snapshot t))
    (fixed : SameReading s t) : firstUser s = firstUser t := by
  have eq : (atPoint s 200).now.lookup "leader" = (atPoint t 200).now.lookup "leader" :=
    (visible200 s (by decide)).trans ((fixed "leader" (by decide)).symm.trans
      (visible200 t (by decide)).symm)
  exact Except.ok.inj ((((leader_read (real_sample verified before)).1).symm.trans
    (rotate_agrees eq _)).trans (leader_read (real_sample verified after)).1)

theorem owner_at {s p pt} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (owner : Owner s p)
    (phase : grant program.schema pt .now "phase" = some Casting.textT)
    (leader : grant program.schema pt .now "leader" = some (.opt Deal.seatT)) (env : Row) :
    eval program.library (atPoint s pt) env actorSeat = .ok p := by
  rcases owner with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [actorSeat,chooser,eval.eq_6,E.eq,eval.eq_5,field_now ((visible_lookup phase _).trans a)]
    have ne : (V.key "文本" "5" == V.key "文本" "6") = false := by simp
    simp only [txt,seat,E.key,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,
      ne,Bool.false_eq_true,if_false]
  · rw [actorSeat,chooser,eval.eq_6,E.eq,eval.eq_5,field_now ((visible_lookup phase _).trans a)]
    simp only [txt,E.key,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,
      beq_self_eq_true,if_true]
    exact leader_actual (real_sample verified full) rfl leader env

theorem stage_same {s t} (fixed : SameReading s t) : stampOf t.now = stampOf s.now ∧
    dayAt t.now = dayAt s.now := by
  simp only [dayAt,stampOf,fieldAt,fixed "phase" (by decide),fixed "loop" (by decide),
    fixed "day" (by decide),and_self]

theorem continued {s t} (verified : verify program = .ok ())
    (before : Complete program.schema (snapshot s)) (after : Complete program.schema (snapshot t))
    (fixed : SameReading s t) (unchanged : t.now.lookup "friendUses" = s.now.lookup "friendUses")
    (granted : Granted s t) : Granted t t := by
  obtain ⟨p,key,data,owner,⟨valid,fresh⟩,held⟩ := granted
  refine ⟨p,key,data,?_,⟨valid,?_⟩,held⟩
  · rwa [Owner,fixed "phase" (by decide),← first_same verified before after fixed]
  · simpa only [available,(stage_same fixed).1,Invariant.items,unchanged] using fresh

theorem charge_row {s : State} {env val}
    (full : Complete program.schema (snapshot s))
    (run : eval program.library (atPoint s 0) env nextUses = .ok val) :
    ∃ row, val = .many .seq recordT (Invariant.items s.now "friendUses" ++ [row]) ∧
      eval program.library (atPoint s 0) env useRecord = .ok row := by
  have g : grant program.schema 0 .now "friendUses" = some (seqT recordT) := by decide +kernel
  obtain ⟨_,read,valid⟩ := Rule.Progress.state_read full g
  obtain ⟨xs,rfl,_⟩ := typed_many valid
  rw [nextUses,E.cat,eval.eq_5,field_now ((visible_lookup g _).trans read),Flow.grantOne,
    E.one,eval.eq_4] at run
  simp only [Bind.bind,Except.bind] at run
  cases test : eval program.library (atPoint s 0) env useRecord with
  | error e => rw [test] at run;cases run
  | ok row =>
    rw [test] at run
    cases run
    exact ⟨_,by rw [Invariant.items,read];rfl,rfl⟩



theorem exact_row {s : State} {env row p key data} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (owner : Owner s p)
    (held : s.now.lookup "activeUse" = some (.just (.pair key data)))
    (run : eval program.library (atPoint s 0) env useRecord = .ok row) :
    row = (stampOf s.now).pair (p.pair key) := by
  have phase : grant program.schema 0 .now "phase" = some Casting.textT := by decide +kernel
  have lead : grant program.schema 0 .now "leader" = some (.opt Deal.seatT) := by decide +kernel
  have loop : grant program.schema 0 .now "loop" = some .nat := by decide +kernel
  have day : grant program.schema 0 .now "day" = some .nat := by decide +kernel
  have gift : grant program.schema 0 .now "activeUse" = some (.opt useT) := by decide +kernel
  obtain ⟨l,rl,_⟩ := Rule.Progress.state_read full loop
  obtain ⟨d,rd,_⟩ := Rule.Progress.state_read full day
  obtain ⟨q,rq,_⟩ := Rule.Progress.state_read full phase
  have stampEval : eval program.library (atPoint s 0) env stamp = .ok (stampOf s.now) := by
    simp only [stamp,E.pair,eval.eq_5,field_now (s := atPoint s 0) ((visible_lookup loop _).trans rl),
      field_now (s := atPoint s 0) ((visible_lookup day _).trans rd),field_now (s := atPoint s 0) ((visible_lookup phase _).trans rq),
      stampOf,fieldAt,rl,rd,rq,Option.getD_some]
    rfl
  have act := owner_at verified full owner phase lead env
  rw [useRecord,E.pair,eval.eq_5,stampEval,E.pair,eval.eq_5,act,E.first,eval.eq_4,active,Casting.get,
    eval.eq_5,field_now ((visible_lookup gift _).trans held)] at run
  cases deflt : eval program.library (atPoint s 0) env emptyUse with
  | error _ => rw [deflt] at run; cases run
  | ok _ => rw [deflt] at run;cases run;rfl

def Entries (s t : State) (r : V) := Invariant.items t.now "friendUses" =
    Invariant.items s.now "friendUses" ++ [r]

theorem no_growth {s t : State} (fixed : SameReading s t)
    (mono : ∀ r ∈ Invariant.items s.now "friendUses", r ∈ Invariant.items t.now "friendUses") :
    (possibleKeys.filter (available t.now)).Sublist (possibleKeys.filter (available s.now)) := by
  have keep : ∀ k, available t.now k → available s.now k := by
    intro k
    simp only [available,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,(stage_same fixed).1]
    intro unused used
    exact unused (mono _ used)
  have eq : possibleKeys.filter (available t.now) =
      (possibleKeys.filter (available s.now)).filter (available t.now) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    cases q : available t.now k
    · simp
    · simp [keep k q]
  rw [eq]
  exact List.filter_sublist

theorem drop_one {s t : State} {p key} (fixed : SameReading s t)
    (fresh : Fresh s p key)
    (append : Entries s t ((stampOf s.now).pair (p.pair key))) :
    openSlots t.now < openSlots s.now := by
  unfold Entries at append
  have keep : ∀ k, available t.now k → available s.now k := by
    intro k
    simp only [available,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,
      (stage_same fixed).1,append]
    intro unused used
    exact unused (List.mem_append_left _ used)
  have eq : possibleKeys.filter (available t.now) =
      (possibleKeys.filter (available s.now)).filter (available t.now) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    cases q : available t.now k
    · simp
    · simp [keep k q]
  rw [openSlots,openSlots,eq]
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨_,List.mem_filter.mpr fresh,?_⟩
  simp [available,append,(stage_same fixed).1]

theorem reduced {s t l n env g out} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s))
    (fixed : SameReading s t) (e : Transit s t l n env g out)
    (added : addUses n.node g)
    (tree : t.now.lookup "friendTree" = s.now.lookup "friendTree") :
    giftSlots t ≤ giftSlots s ∧ (Granted s s → giftSlots t < giftSlots s) := by
  obtain ⟨_,ev,actual⟩ := added_uses e added
  obtain ⟨row,rfl,used⟩ := charge_row full ev
  have append : Entries s t row := by rw [Entries,Invariant.items,actual]
  have same : treeSlots t.now = treeSlots s.now := by
    rw [treeSlots,treeSlots,(stage_same fixed).2,Invariant.items,Invariant.items,tree]
  rw [giftSlots,giftSlots,same]
  constructor
  · exact Nat.add_le_add_left (no_growth fixed (fun _ m => by
      rw [show Invariant.items _ _ = _ from append]; exact List.mem_append_left _ m)).length_le _
  · rintro ⟨p,key,data,owner,fresh,held⟩
    rw [exact_row verified full owner held used] at append
    exact Nat.add_lt_add_left (drop_one fixed fresh append) _

theorem count_stable {s t : State} (fixed : SameReading s t)
    (uses : t.now.lookup "friendUses" = s.now.lookup "friendUses")
    (tree : t.now.lookup "friendTree" = s.now.lookup "friendTree") :
    giftSlots t = giftSlots s := by
  have avail : available t.now = available s.now := by
    funext k
    simp only [available,(stage_same fixed).1,Invariant.items,uses]
  simp only [giftSlots,treeSlots,(stage_same fixed).2,Invariant.items,tree,openSlots,avail]

end Rule.Friendly.Evidence.Gift
