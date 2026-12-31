import Protagonist.ModuleEventScoped

/-! 对正式 G8.分量的键与段号分派做反演。失效序号保留空行；
    命中分支时，证明计算使用同一条未消费轨和当事序。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source

theorem ordinal_at (held : Stored P snap.now)
    (index : eval lib snap env Event.slot = .ok (.n i)) (absent : P "") :
    ∃ x, P x.1 ∧ eval lib snap env Event.ordinal = .ok (stageV x) := by
  obtain ⟨_,saved,ys,rfl,cells⟩ := held
  have get : eval lib snap env tracks = .ok (.many .seq planT ys) := field_now saved
  have none : eval lib snap env noPlan = .ok (planV []) := by rw [noPlan,E.empty,eval];rfl
  have one : eval lib snap env track = .ok (ys[i]?.getD (planV [])) := index_exact get index none
  have valid : OnCell P (ys[i]?.getD (planV [])) := by
    cases eq : ys[i]? with
    | none => exact ⟨[],rfl,fun _ h => by contradiction⟩
    | some y => exact cells y (List.mem_of_getElem? eq)
  obtain ⟨xs,eq,stored⟩ := valid
  rw [eq] at one
  cases xs with
  | nil =>
    refine ⟨("",0),absent,?_⟩
    simp only [Event.ordinal,head,Casting.get,nth,E.n,E.pair,missing,Casting.event,E.key,eval,one];rfl
  | cons x xs =>
    refine ⟨x,stored x List.mem_cons_self,?_⟩
    simp only [Event.ordinal,head,Casting.get,nth,E.n,E.pair,missing,Casting.event,E.key,eval,one];rfl

def choices (zs : List (Formula × Nat)) :=
  zs.foldr (fun (b,i) rest =>
    E.cond (Event.ordinal.second.eq (.n i)) (.call b.key Event.slot) rest) Event.skip

def route (rs : List Recipe) :=
  rs.foldr (fun r tail => E.cond (test Event.ordinal.first r.keys)
    (choices r.formulae.zipIdx) tail) Event.skip

theorem chosen_at {zs : List (Formula × Nat)} {x : Event.Stage}
    (read : eval lib snap env Event.ordinal = .ok (stageV x))
    (run : eval lib snap env (choices zs) = .ok out) :
    eval lib snap env Event.skip = .ok out ∨
     ∃ b, (b,x.2) ∈ zs ∧ eval lib snap env (.call b.key Event.slot) = .ok out := by
  induction zs with
  | nil => exact .inl run
  | cons a zs ih =>
    obtain ⟨b,j⟩ := a
    have value : eval lib snap env (Event.ordinal.second.eq (.n j)) = .ok (.b (V.n x.2 == V.n j)) := by
      rw [E.eq,eval.eq_5,E.second,eval.eq_4,read,E.n,eval.eq_1];rfl
    rw [choices,List.foldr_cons,Death.eval_cond value] at run
    split at run
    · rename_i h
      cases V.n.inj (beq_iff_eq.mp h)
      exact .inr ⟨b,List.mem_cons_self,run⟩
    rcases ih run with h|⟨c,m,h⟩
    · exact .inl h
    exact .inr ⟨c,List.mem_cons_of_mem _ m,h⟩

theorem route_at {rs : List Recipe} {x : Event.Stage}
    (read : eval lib snap env Event.ordinal = .ok (stageV x))
    (run : eval lib snap env (route rs) = .ok out) :
    eval lib snap env Event.skip = .ok out ∨
      ∃ r ∈ rs, x.1 ∈ r.keys ∧ ∃ b, r.formulae[x.2]? = some b ∧
        eval lib snap env (.call b.key Event.slot) = .ok out := by
  induction rs with
  | nil => exact .inl run
  | cons a rs ih =>
    have code : eval lib snap env Event.ordinal.first = .ok (.key "事件" x.1) := by
      rw [E.first,eval.eq_4,read];rfl
    rw [route,List.foldr_cons,test,Death.eval_cond (in_list code a.keys)] at run
    split at run
    · rename_i h
      rcases chosen_at read run with fall|⟨b,m,exec⟩
      · exact .inl fall
      exact .inr ⟨a,List.mem_cons_self,List.contains_iff_mem.mp h,
        b,List.mem_zipIdx_iff_getElem?.mp m,exec⟩
    rcases ih run with fall|⟨c,m,h⟩
    · exact .inl fall
    exact .inr ⟨c,List.mem_cons_of_mem _ m,h⟩

end Joint.ModuleSupport.Origin.Track
