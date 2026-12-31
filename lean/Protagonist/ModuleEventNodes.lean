import Protagonist.ModuleEventHold

/-! 对所有非 301 节点的原始消息证明标签排除，同时覆盖 311
    的冻结公告、授牌折叠与已定位的消息共享式。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence

def clean (allow : String → Bool) (batch : Bool) : Option String → E → Bool
  | _, .lit (.many .seq _ []) => true
  | a, .var k => a == some k
  | a, .bind k _ b => a != some k && clean allow batch a b
  | a, .cond _ y n => clean allow batch a y && clean allow batch a n
  | _, .un (.one .seq) (.bin .pair _ (.bin .pair (.lit (.key _ k)) _)) =>
      k != "事件" && k != "盘面"
  | a, .bin .append x y => clean allow batch a x && clean allow batch a y
  | _, .fold i a src (.lit (.many .seq t [])) b =>
      (batch && i == "公告" && sameE (.fold i a src (.lit (.many .seq t [])) b) notices) ||
      (i != a && clean allow batch (some a) b)
  | _, .call k _ => allow k
  | _, _ => false

def allowed (k : String) :=
  match locate k Round.program.library with
  | some (d,_) => clean (fun _ => false) false none d.body
  | none => false

def nodeOK (n : Node) := n.point == 301 ||
  clean allowed (prior n "eventBatch") none n.effect.messages

set_option maxRecDepth 21000
set_option maxHeartbeats 2700000

theorem nodes : Round.program.nodes.all nodeOK = true := by decide +kernel

def Acc (a : Option String) (r : Row) :=
  ∀ k, a = some k → ∀ x, r.lookup k = some x → InPath Safe kindPath x

theorem none_acc (r : Row) : Acc none r := by intro _ h; contradiction

theorem clean_ok {lib snap env x a allow batch out}
    (call : ∀ k, allow k = true → ∀ arg r u,
      eval lib snap r (.call k arg) = .ok u → InPath Safe kindPath u)
    (hold : batch = true → FrozenBatch snap.now) (before : Acc a env)
    (safe : clean allow batch a x = true) (run : eval lib snap env x = .ok out) :
    InPath Safe kindPath out := by
  induction a,x using clean.induct generalizing env out with
  | case1 =>
    rw [eval.eq_1] at run
    cases run
    rintro _ ⟨_,_,_,eq,h⟩
    cases eq; contradiction
  | case2 a k =>
    rw [clean,beq_iff_eq] at safe
    rw [eval.eq_2] at run
    exact before k safe out (need_hit run)
  | case3 a k _ b ih =>
    rw [clean,Bool.and_eq_true,bne_iff_ne] at safe
    rw [eval.eq_7] at run
    obtain ⟨_,_,e⟩ := ok_bind run
    refine ih ?_ safe.2 e
    intro j eq y h
    have ne : j ≠ k := by intro same; exact safe.1 (same ▸ eq)
    exact before j eq y (by simpa [List.lookup_cons,show (j == k) = false by simp [ne]] using h)
  | case4 a _ y n iy ino =>
    rw [clean,Bool.and_eq_true] at safe
    rcases Event.Bound.cond_result run with e|e
    · exact iy before safe.1 e
    · exact ino before safe.2 e
  | case5 _ _ sort k _ =>
    rw [clean,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at safe
    rw [eval.eq_4] at run
    obtain ⟨_,one,pack⟩ := ok_bind run
    cases pack
    obtain ⟨_,_,_,row,rfl⟩ := Event.Routes.pair_run one
    obtain ⟨_,_,name,_,rfl⟩ := Event.Routes.pair_run row
    rw [eval.eq_1] at name
    cases name
    rintro u ⟨_,_,_,eq,m⟩ _ _ eq1 _ _ eq2
    cases eq
    cases List.mem_singleton.mp m
    cases eq1
    cases eq2
    exact safe
  | case6 _ _ _ ix iy =>
    rw [clean,Bool.and_eq_true] at safe
    intro x h
    rcases from_cat run h with ⟨_,e,hit⟩|⟨_,e,hit⟩
    · exact ix before safe.1 e x hit
    · exact iy before safe.2 e x hit
  | case7 _ i k _ _ b ih =>
    simp only [clean,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at safe
    rcases safe with ⟨⟨on,_⟩,eq⟩|⟨ne,h⟩
    · rw [sameE_eq eq] at run
      exact readNotices (hold on) run
    rw [eval.eq_8] at run
    obtain ⟨_,_,r⟩ := ok_bind run
    split at r <;> try contradiction
    obtain ⟨_,beg,loop⟩ := ok_bind r
    rw [eval.eq_1] at beg
    cases beg
    refine accumulates (InPath Safe kindPath) ?_ loop ?_
    · rintro _ ⟨_,_,_,eq,m⟩
      cases eq; contradiction
    intro u _ z _ old step
    apply ih _ h step
    intro name same x found
    cases same
    simp only [List.lookup_cons,show (k == i) = false by simp [Ne.symm ne],beq_self_eq_true] at found
    cases found
    exact old
  | case8 _ k _ => exact call k safe _ _ _ run
  | case9 => rw [clean] at safe <;> first | contradiction | assumption

theorem library_clean {snap r k arg u}
    (ok : allowed k = true) (run : eval Round.program.library snap r (.call k arg) = .ok u) :
    InPath Safe kindPath u := by
  unfold allowed at ok
  split at ok <;> try contradiction
  rename_i d lib hit
  rw [eval.eq_9,hit] at run
  obtain ⟨_,_,body⟩ := ok_bind run
  apply clean_ok _ _ (none_acc _) ok body
  · intros; contradiction
  · intros; contradiction

end Joint.ModuleSupport.Origin
