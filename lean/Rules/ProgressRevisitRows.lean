import Rules.FriendlyReviewSlots
import Space.SafetyFrame

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

/-- 拒绝不变的实质字段。在 WM 只有槽的数值可变，槽的存在性保持。 -/
def menuFields := ["phase","y","roleMap","attached","dead","loc","x","tokens",
  "friendUses","loop","day","m","calendar","territory","inLoop","zones","leader","roster"]

def menuRoots := ["F1.C","G5.生者","G7.参数","F1.规则","F1.身份","F1.A"]

def independent : E → Bool
  | .lit _ | .var _ => true
  | .field w k => w == .now && menuFields.contains k
  | .un op x => sameE (.un op x) (present (f "meter")) || independent x
  | .bin _ a b => independent a && independent b
  | .bind k a b => k != "使用者及内调" && independent a && independent b
  | .call k x => menuRoots.contains k && independent x
  | .cond g a b => sameE (.cond g a b) opposite ||
    ((sameE g (isJ userVar.first) || (independent g && independent a)) && independent b)
  | .fold i j xs z b =>
    i != "使用者及内调" && j != "使用者及内调" && independent xs && independent z && independent b

theorem menu_roots : sealedReads offersLib menuFields menuRoots := by decide +kernel
theorem stable_offered : independent offered := by decide +kernel

def OutsideJ (env : Row) := ∃ k y, k ≠ "J" ∧ env.lookup "使用者及内调" = some (.pair (.key "席" k) y)

theorem OutsideJ.extend {env k} (old : OutsideJ env) (ok : k ≠ "使用者及内调") (v : V) :
    OutsideJ ((k,v)::env) := by
  obtain ⟨u,q,h,w⟩ := old
  exact ⟨u,q,h,by simp [List.lookup_cons,show ("使用者及内调" == k) = false by simp [Ne.symm ok],w]⟩

theorem OutsideJ.notJ {env} (old : OutsideJ env) (s : Snapshot) :
    eval offersLib s env (isJ userVar.first) = .ok (.b false) := by
  obtain ⟨u,q,h,w⟩ := old
  simp [userVar,v,isJ,E.eq,E.first,seat,E.key,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,w,need,
    Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,h]

def ReadSame (s t : Snapshot) (e : E) := ∀ env, eval offersLib s env e = eval offersLib t env e

theorem menu_same {s t} (fixed : EqualOn s t menuFields)
    (meter : ReadSame s t (present (f "meter"))) (flip : ReadSame s t opposite)
    {e env} (ok : independent e) (user : OutsideJ env) :
    eval offersLib s env e = eval offersLib t env e := by
  induction e generalizing env with
  | lit x | var x => rw [eval,eval]
  | field w k =>
    simp [independent] at ok
    rw [ok.1,eval,eval,readAt,readAt,fixed _ ok.2]
  | un op x ih =>
    rcases Bool.or_eq_true_iff.mp ok with equal|check
    · rw [sameE_eq equal]; exact meter _
    · rw [eval.eq_4,eval.eq_4,ih check user]
  | bin op x y ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval.eq_5,eval.eq_5,ih a user,jh b user]
  | bind k x y ih jh =>
    simp only [independent,Bool.and_eq_true,bne_iff_ne] at ok
    simp only [eval.eq_7,ih ok.1.2 user,fun q => jh ok.2 (user.extend ok.1.1 q)]
  | fold i k x a b ih jh kh =>
    simp only [independent,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨u,v⟩,xok⟩,aok⟩,bok⟩ := ok
    simp only [eval.eq_8,ih xok user,jh aok user,fun q z => kh bok ((user.extend v q).extend u z)]
  | cond g x y ih jh kh =>
    simp only [independent,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with alt|⟨guard|⟨gc,xc⟩,yc⟩
    · rw [sameE_eq alt]; exact flip _
    · rw [sameE_eq guard,Death.eval_cond (user.notJ s),Death.eval_cond (user.notJ t)]
      exact kh yc user
    · rw [eval.eq_6,eval.eq_6,ih gc user,jh xc user,kh yc user]
  | call k arg ih =>
    obtain ⟨has,check⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval.eq_9,eval.eq_9,ih check user]
    cases e : eval offersLib t env arg with
    | error _ => rfl
    | ok v =>
      have same := frame_eval fixed _ menu_roots (.call k (.lit v)) []
        (by simpa [readsWithin,watched] using has)
      rw [eval.eq_9,eval.eq_9,eval.eq_1,eval.eq_1] at same
      exact same
end Rule.Friendly.Evidence.Gift
