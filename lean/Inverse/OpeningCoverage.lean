import Inverse.OpeningRun
import Inverse.OpeningDomain
import Inverse.DistributionTotal
import Inverse.PlanCoverage
import Inverse.Cutoff

/-! 所有结论都固定 round = none。先消去分页和早停，再分离结构覆盖义务。
    对照 docs/inverse/shared-checks.md。 -/
namespace Inverse.Opening
open Lean Rule OpeningProof

def OnPages (a : Audience) (h : String) (n : Nat) (key : String) : Prop :=
  ∃ i p xs, query a h (i*n) n none = .ok (p,xs) ∧ key ∈ keys xs

def Indexed (b : Board) (bs : List Block) (w : String) : Prop :=
  ∃ block ∈ bs, ∃ j < block.size, ∃ c,
    configuration b block j = some c ∧ c.compress = w

/-- 同一份制作和同一条标签列必须作证全部授权席。 -/
def Matches (a : Audience) (h : String) (b : Board) (w key : String) : Prop :=
  ∃ c r s t, ∃ labels ∈ b.paths, Json.parse w = .ok c ∧
    Casting.decode c = .ok r ∧ Casting.Valid r ∧ start c = .ok s ∧
    Machine.replay Round.program s labels = .ok t ∧ observeHistory a c t = .ok h ∧
    familyKey r = key

theorem plain_query {a h b offset n p}
    (hb : board a h = .ok b) (hp : page b offset n = .ok p) :
    query a h offset n none = .ok (p,direct a h b p) := by
  simp [query,hb,hp,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- 任何直接命中都来自原始证人，此方向不需要任何页无错或已穷尽的假设。 -/
theorem direct_sound {a h b p key} (m : key ∈ keys (direct a h b p)) :
    ProjectedSolution familyKey a h key := by
  obtain ⟨x,mx,r,hr,hk⟩ := projected_iff.mp m
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mx
  obtain ⟨w,r',s,t,hw,hr',hs,ht,hv,_⟩ := verify_witness hit
  rw [hr] at hr'
  cases hr'
  obtain ⟨hd,valid⟩ := (Casting.legal_iff _ _).mp hr
  exact ⟨w,x.config,r,s,t,hw,hd,valid,hs,ht,hv,hk⟩

theorem onPages_sound {a h n key} (answer : OnPages a h n key) :
    ProjectedSolution familyKey a h key := by
  obtain ⟨i,p,xs,hq,hit⟩ := answer
  cases hb : board a h with
  | error => simp [query,hb,Bind.bind,Except.bind] at hq
  | ok b =>
    cases hp : page b (i*n) n with
    | error => simp [query,hb,hp,Bind.bind,Except.bind] at hq
    | ok p' =>
      rw [plain_query hb hp] at hq
      cases hq
      exact direct_sound hit

/-- 只要求分页、初始化及观察无错误，允许候选不合法或某些整页无命中。 -/
structure Readable (a : Audience) (h : String) (b : Board) (n : Nat) : Prop where
  input : board a h = .ok b
  positive : 0 < n
  pages : ∀ i, ∃ p, page b (i*n) n = .ok p
  clean : ∀ i p, page b (i*n) n = .ok p → ∀ e, Except.error e ∉ direct a h b p

/-- 成功解析得到的板已经满足不重名约束，正页长不会读到缺失的候选下标。 -/
theorem all_pages {a h b n bs} (input : board a h = .ok b) (hb : blocks b = .ok bs)
    (hn : 0 < n) : ∀ i, ∃ p, page b (i*n) n = .ok p :=
  pages_ready hb (fun _ hr => roster_nodup input hr) hn

theorem onPages_iff {a h b n bs key} (read : Readable a h b n)
    (hb : blocks b = .ok bs) :
    OnPages a h n key ↔ ∃ w, Indexed b bs w ∧ Matches a h b w key := by
  constructor
  · rintro ⟨i,p,xs,hq,hit⟩
    obtain ⟨p',hp⟩ := read.pages i
    rw [plain_query read.input hp] at hq
    cases hq
    obtain ⟨w,mw,matchW⟩ := (default_page b _ (read.clean i _ hp)).mp hit
    exact ⟨w,(pages_iff hb read.positive read.pages).mp ⟨i,_,hp,mw⟩,matchW⟩
  · rintro ⟨w,hw,matchW⟩
    obtain ⟨i,p,hp,mw⟩ := (pages_iff hb read.positive read.pages).mpr hw
    exact ⟨i,p,_,plain_query read.input hp,
      (default_page b p (read.clean i p hp)).mpr ⟨w,mw,matchW⟩⟩

/-- 任何两个可无错遍历的正页长产生相同的族集合。 -/
theorem width_iff {a h b n m bs key} (r : Readable a h b n)
    (s : Readable a h b m) (hb : blocks b = .ok bs) :
    OnPages a h n key ↔ OnPages a h m key := by
  rw [onPages_iff r hb,onPages_iff s hb]

/-- 对任意原始制作证人，只需找到同族的可构造代表及正常开局路径。
    这里不限制原证人的写法、限度、路径长度或是否带静默后缀。 -/
def RepresentativeCover (a : Audience) (h : String) (b : Board) (bs : List Block) : Prop :=
  ∀ w c r s t, Json.parse w = .ok c → Casting.decode c = .ok r → Casting.Valid r →
    start c = .ok s → Machine.Reach Round.program s t → observeHistory a c t = .ok h →
    ∃ u, Indexed b bs u ∧ Matches a h b u (familyKey r)

theorem direct_exact_iff {a h b n bs} (read : Readable a h b n) (hb : blocks b = .ok bs) :
    (∀ key, OnPages a h n key ↔ ProjectedSolution familyKey a h key) ↔
    RepresentativeCover a h b bs := by
  constructor
  · intro exactAll w c r s t hw hd hv hs ht ho
    exact (onPages_iff read hb).mp ((exactAll _).mpr ⟨w,c,r,s,t,hw,hd,hv,hs,ht,ho,rfl⟩)
  · intro cover key
    refine ⟨onPages_sound,?_⟩
    rintro ⟨w,c,r,s,t,hw,hd,hv,hs,ht,ho,rfl⟩
    exact (onPages_iff read hb).mpr (cover w c r s t hw hd hv hs ht ho)

/-- 实际请求入口，不给可选对角线。 -/
def Emitted (a : Audience) (h : String) (n : Nat) (key : String) : Prop :=
  ∃ i p xs, runQuery a h (i*n) n none = .ok (p,xs) ∧ key ∈ keys xs

theorem emitted_iff {a h n key} : Emitted a h n key ↔ OnPages a h n key := by
  simp only [Emitted,OnPages,runQuery_eq]

theorem emitted_sound {a h n key} (m : Emitted a h n key) :
    ProjectedSolution familyKey a h key := onPages_sound (emitted_iff.mp m)

/-- 无分页、无排列编号、无缓存的结构定义。计划顺序与未缓存的原表一致。 -/
def Choices (a : Audience) (h : String) (b : Board) (allow : CastingPlan.Plan → Prop)
    (key : String) : Prop :=
  ∃ late student, (late = true → b.places.lookup "神灵" = none ∧ 2 ≤ b.loops) ∧
    let r := rosterFor b late student
    ∃ plan, allow plan ∧ ∃ cal, Picks r.calendar cal ∧
      ∃ l < r.loops, ∃ d < r.days, ∃ t < r.territory,
      ∃ dist, CastingPlan.Selects (r.places.map Prod.fst) plan dist ∧
      ∃ c, assemble b r cal l d t dist = some c ∧ Matches a h b c.compress key

abbrev Structural (a : Audience) (h : String) (b : Board) (ps : List CastingPlan.Plan) :=
  Choices a h b (· ∈ ps)

/-- 规则与附参按目录、长度和约束描述，不引用计划表或分页程序。 -/
abbrev ByRules (a : Audience) (h : String) (b : Board) :=
  Choices a h b (PlanCoverage.Eligible b.m)

theorem structural_iff {a h b bs ps key} (input : board a h = .ok b)
    (hb : blocks b = .ok bs) (hp : CastingPlan.originalPlans b.m = .ok ps) :
    (∃ w, Indexed b bs w ∧ Matches a h b w key) ↔ Structural a h b ps key := by
  rw [← CastingPlan.plans_eq] at hp
  have equiv (w : String) := generated_iff (w := w) hb hp
  constructor
  · rintro ⟨w,hw,hit⟩
    obtain ⟨r,hr,p,hm,c,hc,rfl⟩ := (equiv w).mp hw
    obtain ⟨cal,cc,l,hl,d,hd,t,ht,dist,hdis,ha⟩ :=
      (constructed_iff (roster_nodup input hr)).mp hc
    obtain ⟨g,j,ok,rfl⟩ := (rosters_iff (board_valid input)).mp hr
    exact ⟨g,j,ok,p,hm,cal,cc,l,hl,d,hd,t,ht,dist,hdis,c,ha,hit⟩
  · rintro ⟨g,j,ok,p,hm,cal,cc,l,hl,d,hd,t,ht,dist,hdis,c,ha,hit⟩
    have hr := (rosters_iff (board_valid input)).mpr ⟨g,j,ok,rfl⟩
    exact ⟨_,(equiv _).mpr ⟨_,hr,p,hm,c,
      (constructed_iff (roster_nodup input hr)).mpr
        ⟨cal,cc,l,hl,d,hd,t,ht,dist,hdis,ha⟩,rfl⟩,hit⟩

/-- 直接页完整覆盖独立的结构定义。此处不使用原始串枚举或结构满射假设。 -/
theorem run_structural_iff {a h b n bs ps key} (input : board a h = .ok b)
    (hb : blocks b = .ok bs) (hp : CastingPlan.originalPlans b.m = .ok ps)
    (hn : 0 < n)
    (clean : ∀ i p, page b (i*n) n = .ok p → ∀ e, Except.error e ∉ shared a h b p) :
    Emitted a h n key ↔ Structural a h b ps key := by
  simp only [shared_eq] at clean
  have read : Readable a h b n := ⟨input,hn,all_pages input hb hn,clean⟩
  rw [emitted_iff,onPages_iff read hb,structural_iff input hb hp]

theorem run_rules_iff {a h b n bs ps key} (input : board a h = .ok b)
    (hb : blocks b = .ok bs) (hp : CastingPlan.plans b.m = .ok ps)
    (unique : PlanCoverage.Distinct b.m) (hn : 0 < n)
    (clean : ∀ i p, page b (i*n) n = .ok p → ∀ e, Except.error e ∉ shared a h b p) :
    Emitted a h n key ↔ ByRules a h b key := by
  have eq : (fun p => p ∈ ps) = PlanCoverage.Eligible b.m :=
    funext fun _ => propext (PlanCoverage.eligible_iff hp unique)
  rw [run_structural_iff input hb ((CastingPlan.plans_eq _).symm.trans hp) hn clean,
    Structural,eq]

/-- 原始证人归一化是独立的规则证明义务。这里既不要求原输入已规范，也不要求
    缓存、页或下标，且仅需考虑没有多余静默尾步的见证。 -/
def NormalizeWitness (a : Audience) (h : String) (b : Board) : Prop :=
  ∀ w c r s t labels, Json.parse w = .ok c → Casting.decode c = .ok r → Casting.Valid r →
    start c = .ok s → Machine.replay Round.program s labels = .ok t →
    Cutoff.Trimmed a s t → observeHistory a c t = .ok h → ByRules a h b (familyKey r)

/-- 从规则层归一化接到默认求解。完备方向不需要无重复目录的额外假设。 -/
theorem run_exact_of_normalize {a h b n bs ps key} (input : board a h = .ok b)
    (hb : blocks b = .ok bs) (hp : CastingPlan.plans b.m = .ok ps) (hn : 0 < n)
    (clean : ∀ i p, page b (i*n) n = .ok p → ∀ e, Except.error e ∉ shared a h b p)
    (normalize : NormalizeWitness a h b) :
    Emitted a h n key ↔ ProjectedSolution familyKey a h key := by
  refine ⟨emitted_sound,?_⟩
  intro sol
  obtain ⟨w,c,r,s,t,ls,hw,hd,hv,hs,ht,cut,ho,rfl⟩ := Cutoff.projected_trim_iff.mp sol
  obtain ⟨g,j,ok,p,eligible,rest⟩ := normalize w c r s t ls hw hd hv hs ht cut ho
  apply (run_structural_iff input hb ((CastingPlan.plans_eq _).symm.trans hp) hn clean).mpr
  exact ⟨g,j,ok,p,PlanCoverage.complete hp eligible,rest⟩

end Inverse.Opening
