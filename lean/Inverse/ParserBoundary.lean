import Inverse.Normalize

/-! 见 docs/inverse/shared-checks.md「文本库接口的逻辑限制」。
    检验能否只依靠解析器的类型和它在目标历史上的取值证明原始命题。
    本模块不进入 solver，也不替换任何正式定义。 -/
namespace Inverse.Opening.ParserBoundary
open Lean Rule Rule.Machine OpeningProof

abbrev Reader := String → Result Json
abbrev Parser := Std.Internal.Parsec.String.Parser

/-- 复用标准库的 run、绑定及 eof，保留两个使用 partial 定义的部件。 -/
def run (ws : Parser Unit) (core : Parser Json) : Reader :=
  Std.Internal.Parsec.String.Parser.run (do
    ws
    let x ← core
    Std.Internal.Parsec.eof
    pure x)

theorem real_reader : run Std.Internal.Parsec.String.ws Json.Parser.anyCore = Json.parse := rfl

def Hit (read : Reader) (a : Audience) (h : String) (b : Board) (w key : String) : Prop :=
  ∃ c r s t, ∃ ls ∈ b.paths, read w = .ok c ∧
    Casting.decode c = .ok r ∧ Casting.Valid r ∧ start c = .ok s ∧
    replay Round.program s ls = .ok t ∧ observeHistory a c t = .ok h ∧ familyKey r = key

def Output (read : Reader) (a : Audience) (h : String) (b : Board) (key : String) : Prop :=
  ∃ late student, (late = true → b.places.lookup "神灵" = none ∧ 2 ≤ b.loops) ∧
    let r := rosterFor b late student
    ∃ p, PlanCoverage.Eligible b.m p ∧ ∃ cal, Picks r.calendar cal ∧
      ∃ l < r.loops, ∃ d < r.days, ∃ t < r.territory,
      ∃ dist, CastingPlan.Selects (r.places.map Prod.fst) p dist ∧
      ∃ c, assemble b r cal l d t dist = some c ∧ Hit read a h b c.compress key

def Goal (read : Reader) (a : Audience) (h : String) (b : Board) : Prop :=
  ∀ w c r s t labels, read w = .ok c → Casting.decode c = .ok r → Casting.Valid r →
    start c = .ok s → replay Round.program s labels = .ok t →
    Cutoff.Trimmed a s t → observeHistory a c t = .ok h → Output read a h b (familyKey r)

/-- 真正的库实例与原命题定义相等。 -/
theorem original (a h b) :
    Goal (run Std.Internal.Parsec.String.ws Json.Parser.anyCore) a h b = NormalizeWitness a h b :=
  rfl

private theorem fresh (xs : List (Option String)) : ∃ w, some w ∉ xs := by
  have bound : ∃ n, ∀ w, some w ∈ xs → String.length w < n := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,hn⟩ := ih
      cases x with
      | none => exact ⟨n,by simpa using hn⟩
      | some y =>
        refine ⟨max n (y.length+1),?_⟩
        intro w mem
        rcases List.mem_cons.mp mem with eq|hm
        · cases eq; omega
        · exact Nat.lt_of_lt_of_le (hn w hm) (Nat.le_max_left _ _)
  obtain ⟨n,hn⟩ := bound
  refine ⟨String.mk (List.replicate n 'x'),fun mem => ?_⟩
  have lt := hn _ mem
  change (List.replicate n 'x').length < n at lt
  simp at lt

private def noSpace : Parser Unit := fun i => .success i ()
private def two (w : String) (c x : Json) : Parser Json := fun i =>
  .success "".mkIterator (if i.s = w then c else x)

private theorem two_eq (w : String) (c x : Json) (v : String) :
    run noSpace (two w c x) v = .ok (if v = w then c else x) := by rfl

private theorem output_text {read a h b key bs ps} (input : board a h = .ok b)
    (hb : blocks b = .ok bs) (hp : CastingPlan.plans b.m = .ok ps)
    (hit : Output read a h b key) : ∃ v, some v ∈ virtual b bs ∧ Hit read a h b v key := by
  obtain ⟨g,u,hg,p,allowed,cal,hc,l,hl,d,hd,t,ht,dist,sel,j,hj,ok⟩ := hit
  have hr := (rosters_iff (board_valid input)).mpr ⟨g,u,hg,rfl⟩
  refine ⟨_,virtual_mem.mpr ((generated_iff hb hp).mpr ?_),ok⟩
  exact ⟨_,hr,p,PlanCoverage.complete hp allowed,j,(constructed_iff (roster_nodup input hr)).mpr
    ⟨cal,hc,l,hl,d,hd,t,ht,dist,sel,hj⟩,rfl⟩

/-- 联合历史解析不变、保留一个原始证人，但不存在任何可命中的结构候选。
    反例针对对解析器进行全称量化的陈述，并非实际库的失败样例。 -/
theorem insufficient {h b bs ps key} (input : board .team h = .ok b)
    (hb : blocks b = .ok bs) (hp : CastingPlan.plans b.m = .ok ps)
    (sol : ProjectedSolution familyKey .team h key) :
    ∃ ws core, run ws core h = Json.parse h ∧ ¬ Goal (run ws core) .team h b := by
  obtain ⟨_,c,r,s,t,ls,_,dec,valid,init,path,cut,hist,rfl⟩ := Cutoff.projected_trim_iff.mp sol
  obtain ⟨x,_,_,hx,views,_⟩ := Wire.read_shape input
  obtain ⟨w,hw⟩ := fresh (some h :: virtual b bs)
  have hw' : h ≠ w := by rintro rfl; exact hw List.mem_cons_self
  refine ⟨noSpace,two w c x,by rw [two_eq,if_neg hw',hx],?_⟩
  intro all
  have out := all w c r s t ls (by rw [two_eq,if_pos rfl]) dec valid init path cut hist
  obtain ⟨v,mem,d,_,_,_,_,_,read,decoded,_⟩ := output_text input hb hp out
  have neq : v ≠ w := by rintro rfl; exact hw (List.mem_cons_of_mem _ mem)
  rw [two_eq,if_neg neq] at read
  cases read
  cases x <;> first | contradiction | cases views | cases decoded

end Inverse.Opening.ParserBoundary
