import Protagonist.ModuleHeader
import Rules.EventKeyWritten
/-! 检查 310 选中的每个效果段写入的消息标签。尾列按正式 Impact.data
    的 18 个分量逐层投影，包含自动、手选、孤守合并及插入的段。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
open Rule.Casting
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def kindPath : List Way := [.each,.right,.left]
def payloadPath := List.replicate 18 Way.right ++ kindPath
def trackPath := Way.each :: Way.right :: payloadPath
def tag : E → List Way → Bool
 | .lit (.key _ k),[] => k != "事件" && k != "盘面"
 | _,_ => false
def outer (d : Formula) : Bool :=
  match d.body with
  | .bind _ raw _ => Rule.Source.inspect tag raw trackPath
  | _ => false

def Safe : V → Prop
  | .key _ k => k ≠ "事件" ∧ k ≠ "盘面"
  | _ => False

theorem inspected {e ds lib s env u} (h : Rule.Source.inspect tag e ds = true)
    (ran : eval lib s env e = .ok u) : InPath Safe ds u := by
  apply inspect_ok (valid := fun _ => True) _ _ h trivial ran
  · intros;trivial
  · intro r _ x path matchTag val read
    unfold tag at matchTag
    split at matchTag <;> try contradiction
    rw [eval.eq_1] at read
    cases read
    simpa only [Bool.and_eq_true,bne_iff_ne] using matchTag

theorem all_entries : Rule.Source.scope.all outer = true := by decide +kernel

theorem lookup_entry {k : String} {lib : Library} {d tail}
    (pos : locate k (lib ++ following) = some (d,tail)) (has : k ∈ lib.map Formula.key) :
    d ∈ lib := by
  induction lib with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.cons_append,locate] at pos
    split at pos
    · cases pos; exact List.mem_cons_self ..
    · rename_i ne
      exact List.mem_cons_of_mem _ (ih pos ((List.mem_cons.mp has).resolve_left
        (fun eq => ne (beq_iff_eq.mpr eq.symm))))

theorem actual_entry {k : String} (key : k ∈ Rule.Source.scope.map Formula.key) :
    ∃ d tail, locate k stageLib = some (d,tail) ∧ wrapped d = true ∧ outer d = true := by
  obtain ⟨d,tail,pos,form,_⟩ := recipe_link key
  refine ⟨d,tail,pos,form,List.all_eq_true.mp all_entries _ (lookup_entry (tail := tail) ?_ key)⟩
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp key
  have valid := List.all_eq_true.mp Rule.Source.all_entries _ mem
  simp only [validEntry,Bool.and_eq_true,bne_iff_ne] at valid
  unfold stageLib leaves at pos
  simp only [List.cons_append,List.nil_append,locate,beq_iff_eq,
    if_neg (Ne.symm valid.1.1.1.2),if_neg (Ne.symm valid.1.1.2),if_neg (Ne.symm valid.1.2)] at pos
  exact pos

theorem formula {d lib s env u} (form : wrapped d = true) (ok : outer d = true)
    (ran : eval lib s env d.body = .ok u) : InPath Safe trackPath u := by
  have h := (Bool.and_eq_true_iff.mp form).2
  split at h <;> try contradiction
  rename_i name raw rest body
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [body,h.1.1,sameE_eq h.1.2,eval.eq_7] at ran
  obtain ⟨r,made,b⟩ := ok_bind ran
  rw [fallbackBody] at b
  rcases Event.Bound.cond_result b with stop|active
  · exact inspected (e := Event.skip) (by decide +kernel) stop
  · rw [v,eval.eq_2] at active
    cases active
    simp only [outer,body] at ok
    exact inspected ok made

theorem stage {s env x out} (ok : branches x = true)
    (run : eval stageLib s env x = .ok out) : InPath Safe trackPath out := by
  induction x using branches.induct with
  | case1 _ a b ia ib =>
    rw [branches,Bool.and_eq_true] at ok
    rcases Event.Bound.cond_result run with yes|no
    · exact ia ok.1 yes
    · exact ib ok.2 no
  | case2 k name =>
    simp only [branches,Bool.and_eq_true,List.contains_iff_mem] at ok
    obtain ⟨_,_,link,form,checked⟩ := actual_entry ok.2
    rw [eval.eq_9,link] at run
    obtain ⟨_,_,exec⟩ := ok_bind run
    exact formula form checked exec
  | case3 e _ =>
    have fallback : sameE e Event.skip = true := by
      rw [branches] at ok
      exact ok
      all_goals assumption
    rw [sameE_eq fallback] at run
    exact inspected (by decide +kernel) run

theorem groups {s env out} (run : eval eventLib s env strata = .ok out) :
    InPath Safe (.each :: trackPath) out := by
  obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected run
  rintro y ⟨_,_,_,e,m⟩
  cases e
  obtain ⟨_,_,_,call⟩ := back y m
  obtain ⟨_,_,step⟩ := Event.Bound.call_result stage_link call
  exact stage menu_valid step

theorem choice {s env q xs} (pick : Event.Evidence.Pick q)
    (selected : eval Round.program.library s env q = .ok xs) :
    InPath Safe trackPath xs := by
  rcases pick with offered | rfl
  · rcases event_pick offered selected with rfl|⟨_,table,m⟩
    · rintro x ⟨_,_,_,eq,h⟩
      cases eq; contradiction
    change eval Round.program.library s env (expr "G8.组合") = _ at table
    rw [expr,eval.eq_9,actual_table] at table
    obtain ⟨a,_,run⟩ := ok_bind table
    change eval eventLib s [("_单位",a)] Event.table.body = _ at run
    unfold Event.table pureDef at run
    obtain ⟨_,_,source,seen,_⟩ := kept run m
    exact product_tagged (factors := strata) (fun _ r => groups r) source xs seen
  · rw [Event.isolationChoice,eval.eq_7] at selected
    obtain ⟨table,_,row⟩ := ok_bind selected
    change eval Round.program.library s (("已选路径",table)::env)
      (collect "各自" Event.othersByActor Event.partT Event.Routes.item) = _ at row
    obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected row
    rintro part ⟨_,_,_,eq,hit⟩
    cases eq
    obtain ⟨_,_,_,item⟩ := back part hit
    exact inspected (by decide +kernel) item

theorem payload {lib s env src xs out} (good : InPath Safe trackPath xs)
    (held : eval lib s env src = .ok xs)
    (run : eval lib s env (Rule.Joint.payloads Event.impactT src) = .ok out) :
    InPath Safe (.each::payloadPath) out := by
  obtain ⟨_,_,_,e,rfl,back⟩ := Event.Routes.each_collected run
  cases Except.ok.inj (held.symm.trans e)
  rintro x ⟨_,_,_,eq,m⟩
  cases eq
  obtain ⟨part,h,_,p⟩ := back x m
  have key := good part ⟨_,_,_,rfl,h⟩
  rw [E.second,eval.eq_4,v,eval.eq_2] at p
  change Unary.apply .snd part = _ at p
  cases part <;> try contradiction
  cases p
  exact key _ _ rfl

end Joint.ModuleSupport.Origin
