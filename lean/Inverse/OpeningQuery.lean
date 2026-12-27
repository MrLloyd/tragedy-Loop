import Inverse.Opening
import Inverse.OpeningProof

namespace Inverse.Opening
open Lean Rule OpeningProof

/-- 只掩掉制作时的秘密说明，不动公开名称、说明、真实事件和当事人。 -/
def maskDay : V → V
  | .pair d (.pair title (.pair note (.pair e (.pair who _)))) =>
    .pair d (.pair title (.pair note (.pair e (.pair who (.key "文本" "")))))
  | x => x

def maskField (symbolic : Bool) : String × V → String × V
  | ("title",_) => ("title",.key "文本" "")
  | ("calendar",.many k t ds) => ("calendar",.many k t (ds.map maskDay))
  | ("extra.limit",.just (.n n)) => ("extra.limit",.just (.n (if symbolic then 0 else n)))
  | entry => entry

def familyKey (r : Row) : String := scriptKey (r.map (maskField true))
def gameKey (r : Row) : String := scriptKey (r.map (maskField false))

theorem day_iff (d n p e a x d' n' p' e' a' x' : V) :
    maskDay (.pair d (.pair n (.pair p (.pair e (.pair a x))))) =
    maskDay (.pair d' (.pair n' (.pair p' (.pair e' (.pair a' x'))))) ↔
    d = d' ∧ n = n' ∧ p = p' ∧ e = e' ∧ a = a' := by
  simp [maskDay]

theorem limit_forms (n m : Nat) :
    maskField true ("extra.limit",.just (.n n)) = maskField true ("extra.limit",.just (.n m)) ∧
    maskField true ("extra.limit",.just (.n n)) ≠ maskField true ("extra.limit",.null .nat) ∧
    (maskField false ("extra.limit",.just (.n n)) =
      maskField false ("extra.limit",.just (.n m)) ↔ n = m) := by
  simp [maskField]

theorem title_ignored (mode : Bool) (v w : V) :
    maskField mode ("title",v) = maskField mode ("title",w) := by rfl

private def withoutField (j : Json) (field : String) : Result Json := do
  return Json.mkObj ((← j.getObj?).fold (fun xs k v =>
    if k == field then xs else (k,v) :: xs) [])

/-- 输出变量模板。0 只供首盘核验，绝不向后续查询暗填。 -/
def template (j : Json) : Result Json := do
  let days ← j.getObjValAs? (List Json) "calendar"
  let publicDays ← days.mapM fun d => withoutField d "secret"
  let extra ← j.getObjVal? "extra"
  let symbolic := if (extra.getObjVal? "limit").toOption.any (!·.isNull)
    then extra.setObjVal! "limit" (.str "X") else extra
  let base ← withoutField j "title"
  return (base.setObjVal! "calendar" (toJson publicDays)).setObjVal! "extra" symbolic

def checked (a : Audience) (h : String) (b : Board) (p : Page) (d : Nat) : Hits :=
  projectHits familyKey (combined a h b.paths p.texts d)

theorem checked_exact {a h key} (b : Board) (ps : Nat → Page) :
    (∃ d, key ∈ keys (checked a h b (ps d) d)) ↔ ProjectedSolution familyKey a h key :=
  projected_exact familyKey b.paths (fun d => (ps d).texts)

def direct (a : Audience) (h : String) (b : Board) (p : Page) : Hits :=
  projectHits familyKey (p.texts.flatMap (verify a h b.paths))

def query (a : Audience) (h : String) (offset limit : Nat) (d : Option Nat) : Result (Page × Hits) := do
  let b ← board a h
  let p ← page b offset limit
  match d with
  | none => return (p,direct a h b p)
  | some i => return (p,checked a h b p i)

theorem query_exact {a h offset limit b p key}
    (hb : board a h = .ok b) (hp : page b offset limit = .ok p) :
    (∃ d xs, query a h offset limit d = .ok (p,xs) ∧ key ∈ keys xs) ↔
      ProjectedSolution familyKey a h key := by
  rw [← checked_exact b (fun _ => p)]
  have eq (d : Option Nat) : query a h offset limit d =
      .ok (p,match d with | none => direct a h b p | some i => checked a h b p i) := by
    cases d <;> simp [query,hb,hp,Bind.bind,Except.bind,Pure.pure,Except.pure]
  constructor
  · rintro ⟨d,xs,e,m⟩
    rw [eq] at e
    cases e
    cases d with
    | some i => exact ⟨i,m⟩
    | none =>
      refine ⟨0,?_⟩
      obtain ⟨x,mx,r,hr,hk⟩ := projected_iff.mp m
      exact projected_iff.mpr ⟨x,List.mem_append_left _ mx,r,hr,hk⟩
  · rintro ⟨d,m⟩
    exact ⟨some d,_,eq _,m⟩

/-- 默认只核验构造页，不依赖任何原始文本遍历。 -/
theorem default_page {a h key} (b : Board) (p : Page)
    (clean : ∀ e, Except.error e ∉ direct a h b p) :
    key ∈ keys (direct a h b p) ↔
    ∃ w ∈ p.texts, ∃ c r s t, ∃ labels ∈ b.paths, Json.parse w = .ok c ∧
      Casting.decode c = .ok r ∧ Casting.Valid r ∧ start c = .ok s ∧
      Machine.replay Round.program s labels = .ok t ∧ observeHistory a c t = .ok h ∧
      familyKey r = key := by
  exact page_iff familyKey b.paths p.texts clean

end Inverse.Opening
