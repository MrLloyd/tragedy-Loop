import Protagonist.ModulePlacedUpdate

/-! 友好揭示一旦命中，即按同一快照的轮、日与上限写入。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage Rule.Event.Evidence Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 1900000

variable {s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

def writesKey (test : E) :=
  (f "keyDays").cat (Friendly.dateMark (both test (lt (f "day") (f "days"))) Dusk.tomorrow)

def marked (s t : State) (key : Prop) :=
  ∀ k ≤ daysN s, gotKey t k ↔ gotKey s k ∨ (loopN s ≤ 2 ∧ key ∧ dayN s + 1 = k)

theorem marked_on {b test v}
    (clock : CalendarAt s snap) (flag : eval lib snap env test = .ok (.b b))
    (read : eval lib snap env (writesKey test) = .ok v)
    (result : t.now.lookup "keyDays" = some v) : marked s t (b = true) := by
  have less : eval lib snap env (lt (f "day") (f "days")) =
      .ok (.b (decide (dayN s < daysN s))) :=
    Death.eval_at_bin .lt (field_now clock.day) (field_now clock.days)
  have bound : eval lib snap env (Casting.le (f "loop") (.n 2)) =
      .ok (.b (decide (loopN s ≤ 2))) := by
    rw [Casting.le,eval.eq_5,field_now clock.loop,E.n,eval.eq_1];rfl
  have tomorrow : eval lib snap env Dusk.tomorrow = .ok (.n (dayN s + 1)) := by
    rw [Dusk.tomorrow,inc,eval.eq_5,field_now clock.day,E.n,eval.eq_1];rfl
  rw [writesKey,E.cat,eval.eq_5,field_now clock.keys,Friendly.dateMark,both,both,
    eval.eq_6,eval.eq_6,eval.eq_6,flag] at read
  intro k small
  unfold gotKey
  by_cases next : dayN s < daysN s <;> by_cases active : loopN s ≤ 2 <;> cases b <;>
    simp only [less,bound,next,active,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,
      E.b,eval.eq_1,eval.eq_6,E.empty,Flow.grantOne,E.one,eval.eq_4,tomorrow,Bind.bind,
      Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply] at read <;> cases read <;>
    simp [Invariant.items,result,V.pack,arrange,active,eq_comm] <;> omega

theorem revealed {x y name}
    (run : eval lib snap env (Friendly.announce x y) = .ok raw)
    (decode : messages raw = .ok old) (role : eval lib snap env y = .ok (.key "身份" name)) :
    ∃ first, eval lib snap env x = .ok (.key "文本" first) ∧ old = [⟨who,"揭示",[first,name]⟩] := by
  have tag : eval lib snap env (Deal.text y) = .ok (.key "文本" name) := by
    rw [Deal.text,eval.eq_4,role];rfl
  rw [Friendly.announce,Finale.publicMsg,E.one,eval.eq_4] at run
  obtain ⟨obj,pair,one⟩ := ok_bind run
  cases one
  obtain ⟨u,v,head,more,rfl⟩ := Event.Routes.pair_run pair
  obtain ⟨w,fst,nameRun,fieldsRun,rfl⟩ := Event.Routes.pair_run more
  rw [Deal.seats,eval.eq_1] at head;cases head
  rw [txt,E.key,eval.eq_1] at nameRun;cases nameRun
  simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,eval.eq_5,E.one,E.empty,eval.eq_4,eval.eq_1] at fieldsRun
  obtain ⟨left,hx,rest⟩ := ok_bind fieldsRun
  obtain ⟨arg,xArg,created⟩ := ok_bind hx
  cases created
  have checked := tag
  rw [checked] at rest
  cases rest
  cases arg <;> try contradiction
  rename_i sort first
  have accepted : sort = "文本" := by
    apply Decidable.byContradiction
    intro wrong
    simp [messages,Machine.keys,List.mapM_cons,wrong,Bind.bind,Except.bind,Pure.pure,Except.pure,V.ty,V.pack,arrange,Ne.symm wrong,Machine.seats,Constants.seats] at decode
  subst sort
  exact ⟨first,xArg,(Except.ok.inj decode).symm⟩

theorem fake_role {out}
    (full : Complete program.schema mid)
    (read : eval program.library (Rule.Source.view mid) env Friendly.fakeRole = .ok out) :
    ∃ name, out = .key "身份" name := by
  have code : expect program firstNode [] "" ninjaNames (seqT roleT) = .ok () := rfl
  obtain ⟨_,checked⟩ := verify_checked Invariant.installed_verify first_mem
  obtain ⟨_,ran,ty⟩ := checked_eval checked full (vacuous env) code
  rw [Rule.Source.actual_view first_mem] at ran
  obtain ⟨xs,rfl,terms⟩ := typed_many ty
  rw [Friendly.fakeRole,Friendly.typed,eval.eq_8,ran] at read
  obtain ⟨_,hit,z⟩ := ok_bind read
  cases hit
  simp only at z
  obtain ⟨_,start,fold⟩ := ok_bind z
  rw [role,E.key,eval.eq_1] at start;cases start
  apply Agree.accumulates (fun x => ∃ name, x = .key "身份" name) ⟨_,rfl⟩ fold
  intro prev x v mem before part
  rcases Event.Bound.cond_result part with yes|no
  · rw [Casting.v,eval.eq_2] at yes
    cases yes
    exact typed_key (terms _ mem)
  · rw [Casting.v,eval.eq_2] at no
    cases no
    exact before

def KeyNinja (snap : Snapshot) (env : Row) (old : List Message) :=
  ∃ a k, eval program.library snap env Friendly.disclosureName = .ok (.key "文本" a) ∧
    eval program.library snap env Friendly.fakeRole = .ok (.key "身份" k) ∧
    old = [⟨who,"揭示",[a,k]⟩]

theorem ninja_mark (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 207)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) :
    KeyNinja (Rule.Source.view mid) env old ∧ marked s t (rawKey a old) := by
  have shape : n.node ∈ program.nodes.filter (·.point == 207) :=
    List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩
  change n.node ∈ [Rule.Progress.row "忍者替换" 0] at shape
  have eq := List.mem_singleton.mp shape
  have clock := (time_usable h full (by rw [eq];decide +kernel)).1
  obtain ⟨_,written,next⟩ := patch_at h ran (k := "keyDays")
    (x := writesKey (Friendly.fakeRole.eq (role "密钥"))) (by rw [eq];exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have run := h.read
  rw [Rule.Source.actual_view h.node,eq] at run
  change eval _ _ _ (Friendly.announce Friendly.disclosureName Friendly.fakeRole) = _ at run
  have direct := written; rw [writesKey,E.cat,eval.eq_5] at written
  obtain ⟨_,left,rest⟩ := ok_bind written
  obtain ⟨_,mark,_⟩ := ok_bind rest
  rw [Friendly.dateMark,eval.eq_6,both,eval.eq_6,both,eval.eq_6,E.eq,eval.eq_5] at mark
  obtain ⟨_,test,_⟩ := ok_bind mark
  obtain ⟨_,test,_⟩ := ok_bind test
  obtain ⟨_,test,_⟩ := ok_bind test
  obtain ⟨_,claimed,_⟩ := ok_bind test
  obtain ⟨_,_,inst⟩ := h.before
  obtain ⟨name,rfl⟩ := fake_role (install_complete full inst) claimed
  obtain ⟨whoName,actor,msg⟩ := revealed run h.decoded claimed
  refine ⟨⟨whoName,name,actor,claimed,msg⟩,?_⟩
  have bit : eval program.library (Rule.Source.view mid) env (Friendly.fakeRole.eq (role "密钥")) =
      .ok (.b (name == "密钥")) := by
    rw [E.eq,eval.eq_5,claimed,role,E.key,eval.eq_1]
    simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [show rawKey a old = ((name == "密钥") = true) by simp [rawKey,msg,auth]]
  exact marked_on clock bit direct next

end Joint.ModuleSupport.Delta
