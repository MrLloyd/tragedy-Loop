import Protagonist.ModuleUseDeny

/-! 201 的真实发动卡与回复选项使用同一授权身份。被明令接受的三种人物不可出现在拒绝行。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Delta
def replyLib := Rule.Progress.after Round.program.library "G7.回应"
def canDeny (c : Scope) (p : Panel) (a : String) (x : Slot) :=
  (c.ignores p a (c.current p a x)).1 && !["局外人","模仿犯","护士"].contains a

theorem neither {x y}
    (run : eval lib snap env (either x y) = .ok (.b false)) :
    eval lib snap env x = .ok (.b false) ∧ eval lib snap env y = .ok (.b false) := by
  rcases Rule.Progress.or_cond run with ⟨_,bad⟩|both
  · rw [E.b,eval.eq_1] at bad; cases bad
  exact both

theorem held_by (lookup : s.now.lookup "activeUse" = some (.just ((holder key).pair raw))) :
    eval lib (Source.view (snapshot s)) env Friendly.actor = .ok (.key "卡" key.1) := by
  have access : grant Round.program.schema 310 .now "activeUse" = some (.opt useT) := by decide +kernel
  have visible : (Source.view (snapshot s)).now.lookup "activeUse" = _ :=
    (visible_lookup access _).trans lookup
  rw [Friendly.actor,E.first,E.first,eval.eq_4,eval.eq_4,Friendly.active,Casting.get,eval.eq_5,
    field_now visible]
  simp only [emptyUse,Casting.card,Deal.area,txt,Round.args0,E.empty,E.key,E.pair,E.n,
    eval.eq_1,eval.eq_5]
  rfl

theorem reply_flags (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (pre : Reach Round.program root s)
    (b : Board seed g d s.now p (Source.view (snapshot s)))
    (mem : Real.host key.1 ∈ g.names)
    (lookup : s.now.lookup "activeUse" = some (.just ((holder key).pair raw)))
    (off : eval Round.program.library (Source.view (snapshot s)) [] Gift.opts ≠ .ok Gift.accepted) :
    canDeny (exactScope seed g d) p key.1 (Real.slot g d key.1) = true := by
  have code : expect Round.program firstNode [] "" Gift.opts (seqT Round.optionT) = .ok () := rfl
  obtain ⟨_,checked⟩ := verify_checked Invariant.installed_verify first_mem
  obtain ⟨_,ran,_⟩ := checked_eval checked (Invariant.reachable_layout init.1 pre).1 (vacuous []) code
  rw [actual_view first_mem] at ran
  have body := ran
  rw [Gift.opts,Rule.Progress.unit_call (body:=response) ⟨_,_,rfl,rfl,rfl⟩,response,eval.eq_7] at body
  obtain ⟨flags,used,decision⟩ := ok_bind body
  rcases Rule.Progress.or_cond decision with ⟨_,yes⟩|⟨test,_⟩
  · simp only [Round.singleton,Flow.grantOne,E.one,Round.act,txt,E.key,E.pair,Round.args0,E.empty,
      eval.eq_4,eval.eq_5,eval.eq_1] at yes
    cases yes
    exact False.elim (off ran)
  obtain ⟨except,tail⟩ := neither (neither (neither test).2).2
  obtain ⟨yes,force,puppet,rfl,positive,_⟩ := flag_call dec init pre b
    (show FlagLink replyLib from rfl) mem (held_by lookup) used
  have selected := unnot (neither tail).1
  rw [E.first,eval.eq_4,v,eval.eq_2] at selected
  have allow : yes = .b true := Except.ok.inj selected
  refine Bool.and_eq_true_iff.mpr ⟨positive allow,?_⟩
  rw [E.has,eval.eq_5,klist,eval.eq_1,held_by lookup] at except
  have no : ¬key.1 ∈ ["护士","局外人","模仿犯"] := by
    intro h
    have valid := List.contains_iff_mem.mpr (List.mem_map_of_mem (f:=V.key "卡") h)
    exact Bool.noConfusion (valid.symm.trans (V.b.inj (Except.ok.inj except)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at no
  simpa only [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,false_or,or_assoc,or_comm,or_left_comm] using no

end Joint.ModuleSupport.Notice.Use
