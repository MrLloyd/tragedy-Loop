import Protagonist.ModuleEndCounts

/-! 四条“身份且自身密谋达二”主线共享一次证明。忍者读取生者及未移除尸体，
    关键人物只读生者，全部读取原角色轴在此时点的当前面。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

def keySet (p : Scope) (b : Panel) (xs : List String) (role : String) :=
  (xs.filter (fun a => 2 ≤ b.localPlot a)).map fun a => p.atRole b a (· == role)

def keyTest (name : String) (xs : E) :=
  anyOf "条件卡" xs (both ((Deal.current (v "条件卡")).eq (role name))
    (le (.n 2) (Stock.localPlot (v "条件卡"))))

theorem role_any {lib snap env name e t src} {xs : List String}
    (ne : "累计." ++ name ≠ name)
    (read : eval lib snap env src = .ok (.many .seq t (xs.map (V.key "卡"))))
    (f : String → Bool)
    (test : ∀ a ∈ xs, iter lib snap env name e (.b false) (.key "卡" a) = .ok (.b (f a))) :
    eval lib snap env (anyOf name src e) = .ok (.b (xs.any f)) := by
  let pick : V → Bool := fun
    | .key _ a => f a
    | _ => false
  have same : (xs.map (V.key "卡")).any pick = xs.any f := by rw [List.any_map];rfl
  rw [← same]
  apply any_of ne read
  intro x m
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
  exact test _ mem

theorem AtEnd.key_test (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    {k name : String} {src : E} {xs ys : List String}
    (test : testsFor k = [keyTest name src])
    (read : Rule.eval judgements (view 80 u) (keyed k) src =
      .ok (.many .seq cardT (xs.map (V.key "卡"))))
    (perm : xs.Perm ys) (known : ∀ x ∈ ys, host x ∈ g.names) :
    RuleHit u k ↔ Selected (keySet (exactScope r g d) e.start.post ys name) := by
  have b := h.board dec init
  let p := exactScope r g d
  let isKey := fun x => p.current e.start.post x (slot g d x) == name && 2 ≤ e.start.post.localPlot x
  have run : Rule.eval judgements (view 80 u) (keyed k) (keyTest name src) =
      .ok (.b (xs.any isKey)) := by
    refine role_any (by decide) read isKey ?_
    intro x m
    have mem := known _ (perm.subset m)
    have valid := listed dec init mem
    let ctx := ("条件卡",V.key "卡" x)::("累计." ++ "条件卡",V.b false)::keyed k
    have arg : Rule.eval judgements (view 80 u) ctx (v "条件卡") = .ok (.key "卡" x) := by
      rw [v,Rule.eval.eq_2];rfl
    have key : Rule.eval judgements (view 80 u) ctx (role name) = .ok (.key "身份" name) := by
      rw [role,E.key,Rule.eval.eq_1];rfl
    have which : Rule.eval judgements (view 80 u) ctx ((Deal.current (v "条件卡")).eq (role name)) =
        .ok (.b (p.current e.start.post x (slot g d x) == name)) := by
      rw [E.eq,Death.eval_at_bin _ (b.current mem valid arg) key]
      simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
      apply Bool.eq_iff_iff.mpr
      simp [p]
    exact and_eval which (enough (b.local_plot valid (by decide) arg) 2)
  rw [hit_bool test run,List.any_eq_true]
  constructor
  · rintro ⟨x,m,ok⟩
    obtain ⟨yes,plot⟩ := Bool.and_eq_true_iff.mp ok
    have seen := perm.subset m
    refine ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,plot⟩),?_⟩
    simpa only [Scope.atRole,Scope.slot,(cast dec init).read (known _ seen),Option.any_some] using yes
  · rintro ⟨t,m,ok⟩
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨seen,plot⟩ := List.mem_filter.mp mem
    simp only [Scope.atRole,Scope.slot,(cast dec init).read (known _ seen),Option.any_some] at ok
    exact ⟨x,perm.symm.subset seen,Bool.and_eq_true_iff.mpr ⟨ok,plot⟩⟩

theorem AtEnd.key_people (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) {k : String}
    (tag : k = "BTX.R1" ∨ k = "BTX+.R1" ∨ k = "LL.R1") :
    RuleHit u k ↔ Selected (keySet (exactScope r g d) e.start.post e.start.post.living "关键人物") := by
  have b := h.board dec init
  obtain ⟨xs,read,perm⟩ := b.people init h.reach live_80 (keyed k)
  refine h.key_test dec init ?_ read perm (fun _ m => (b.sites.listed dec init h.reach).active m)
  rcases tag with rfl|rfl|rfl <;> rw [literals] <;> rfl

def residentsAt (p : Panel) := p.living ++ p.dead.filter (p.zone · != "移除")

theorem AtEnd.ninja (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "MZ.R2" ↔ Selected (keySet (exactScope r g d) e.start.post (residentsAt e.start.post) "忍者") := by
  have b := h.board dec init
  have names := b.sites.listed dec init h.reach
  obtain ⟨xs,read,perm⟩ := b.people init h.reach live_80 (keyed "MZ.R2")
  obtain ⟨zs,gone,same⟩ := b.bodies (Position.reachable_position init.1 h.reach)
    judgements (keyed "MZ.R2")
  have all : Rule.eval judgements (view 80 u) (keyed "MZ.R2") Round.residents =
      .ok (.many .seq cardT ((xs ++ zs).map (V.key "卡"))) := by
    rw [Round.residents,E.cat,Death.eval_at_bin _ read gone,List.map_append];rfl
  refine h.key_test dec init (by rw [literals];rfl) all (perm.append same) ?_
  intro x m
  rcases List.mem_append.mp m with m|m
  · exact names.active m
  · exact names.2 x (List.mem_filter.mp m).1

end Joint.ModuleSupport.Delta
