import Protagonist.ModuleRawName

/-! 从正式消息回查生成节点。逐项检查事件组合中的 18 层尾投影，
    这里的终点是 311 而非作出选择的 310。保留 G8 自白的揭示与封锁。 -/
namespace Joint.ModuleSupport.Tagged
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
open Rule.Casting
open Joint.ModuleSupport.Origin (trackPath lookup_entry)
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000

def allowed (point : Nat) : String → Bool
  | "同时" | "盘面" => false
  | "字母" => point == 4
  | "揭示" => [109,503,510,80,312,203,207,216,218,222,311].contains point
  | "拒绝" => point == 201
  | "友好声明" => [53,200,205].contains point
  | "公开X" => point == 208
  | "X" => point == 81
  | "同身份" | "当事人" => point == 203
  | "终局" => [90,92,93,58,36,40,44,47,48,49,83].contains point
  | "授予" => point == 6
  | "主人公死亡" => [108,113,42,51,502,509,311,215,221].contains point
  | "失败" => [108,109,503,510,80,312,216,222].contains point
  | "事件" => point == 301
  | "封锁" => point == 311
  | "商议" => point == 5
  | _ => true

def AtPoint (point : Nat) : V → Prop
  | .key _ k => allowed point k = true
  | _ => False

abbrev Safe := AtPoint 311

def tag : E → List Way → Bool
 | .lit (.key _ k),[] => allowed 311 k
 | _,_ => false
def outer (d : Formula) : Bool :=
  match d.body with
  | .bind _ raw _ => Rule.Source.inspect tag raw trackPath
  | _ => false

theorem inspected {e ds lib s env u} (h : Rule.Source.inspect tag e ds = true)
    (ran : eval lib s env e = .ok u) : InPath Safe ds u := by
  apply inspect_ok (valid := fun _ => True) _ _ h trivial ran
  · intros;trivial
  · intro r _ x path matchTag val read
    unfold tag at matchTag
    split at matchTag <;> try contradiction
    rw [eval.eq_1] at read
    cases read
    exact matchTag

theorem all_entries : Rule.Source.scope.all outer = true := by decide +kernel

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
    InPath Safe (.each::Origin.payloadPath) out := by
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

end Joint.ModuleSupport.Tagged
