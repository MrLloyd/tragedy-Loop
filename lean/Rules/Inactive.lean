import Rules.FriendlyMeterActual
import Rules.ProgressLetters
import Rules.EventProgressBounds

/-! F3、F8 未启用分量。按每个实际写表达的结构证明，包含预写和提交。 -/
namespace Rule.Absence
open Casting Deal Machine Round Space.Safety Space.Cost Friendly.Evidence

set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

def scopes := ["AHR","MC","WM"].map (V.key "模组")
def off (k : String) (r : Row) :=
  if k = "meter" then r.lookup "m" ∉ scopes.map some
  else r.lookup "m" ≠ some (V.key "模组" "LL")

def blank (k : String) : V :=
  if k = "meter" then .null .nat else .many .seq cardT []

def inactive (k : String) (r : Row) := off k r → r.lookup k = some (blank k)

def condition (k : String) :=
  if k = "meter" then present (f "meter") else moduleIs "LL"

def check (k : String) : E → Bool
  | .field .now a => a == k
  | .bind _ _ body => check k body
  | .cond g x y => ((sameE g (condition k) || check k x) && check k y) ||
      (k == "meter" && sameE (.cond g x y) initialMeter)
  | _ => false

def heads (k : String) :=
  if k = "meter" then Meter.heads else if k = "死亡" then ["G3.死亡标志"] else []

def legal (k : String) : E → Bool
  | .call name _ => (heads k).contains name
  | e => check k e

def keys := ["meter","死亡","沟通"]

def authorized (k : String) (n : Node) :=
  (n.effect.pre ++ n.effect.patch).all (fun w => w.1 != "m" &&
    (w.1 != k || (legal k w.2 && (grant program.schema n.point .now "m").isSome &&
      (grant program.schema n.point .now k).isSome)))

theorem nodes : keys.all (fun k => program.nodes.all (authorized k)) := by decide +kernel
theorem bodies : keys.all (fun k => program.library.all (fun d =>
    !(heads k).contains d.key || check k d.body)) := by decide +kernel


theorem absent_init {lib} {s : Snapshot} {env value} (disabled : off "meter" s.now)
    (run : eval lib s env initialMeter = .ok value) : value = .null .nat := by
  obtain ⟨b,flag,e⟩ := Log.cond_value run
  cases b
  · change eval _ _ _ (.lit (.null .nat)) = _ at e
    rw [eval.eq_1] at e
    exact (Except.ok.inj e).symm
  · cases h : s.now.lookup "m" with
    | none =>
      simp [E.has,eval.eq_5,klist,eval.eq_1,f,eval.eq_3,readAt,h,need,Bind.bind,Except.bind,Pure.pure,Except.pure] at flag
    | some a =>
      simp [E.has,eval.eq_5,klist,eval.eq_1,f,eval.eq_3,readAt,h,need,Bind.bind,Except.bind,
        Binary.apply,Pure.pure,Except.pure,List.contains_iff_mem] at flag
      simp [off,scopes,h] at disabled
      rcases flag with rfl|rfl|rfl <;> simp at disabled

theorem impossible {lib} {s : Snapshot} {env k} (disabled : off k s.now)
    (empty : s.now.lookup k = some (blank k))
    (run : eval lib s env (condition k) = .ok (.b true)) : False := by
  by_cases eq : k = "meter"
  · subst k
    rw [condition,if_pos rfl,present,eval.eq_4,f,eval.eq_3,readAt,empty] at run
    simp [blank,need,Unary.apply,Bind.bind,Except.bind] at run
  rw [condition,if_neg eq,moduleIs,E.eq,eval.eq_5,f,eval.eq_3,readAt,E.key,eval.eq_1] at run
  rw [off,if_neg eq] at disabled
  cases h : s.now.lookup "m" with
  | none => rw [h] at run; contradiction
  | some a =>
    simp [h,need,Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure] at run
    exact disabled (h.trans (congrArg some run))

theorem eval_preserves {lib} {s : Snapshot} {env k e value} (disabled : off k s.now)
    (empty : s.now.lookup k = some (blank k))
    (shape : check k e = true) (run : eval lib s env e = .ok value) : value = blank k := by
  induction e generalizing env with
  | field w a =>
    cases w <;> try cases shape
    simp only [check,beq_iff_eq] at shape
    rw [eval.eq_3,readAt,shape,empty] at run
    cases run
    rfl
  | bind a x body _ ih =>
    rw [eval.eq_7] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    exact ih shape run
  | cond g x y _ ih jh =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at shape
    rcases shape with ⟨yes,no⟩|⟨rfl,init⟩
    · obtain ⟨b,test,result⟩ := Log.cond_value run
      cases b
      · exact jh no result
      · rcases yes with guard|ok
        · rw [sameE_eq guard] at test
          exact False.elim (impossible disabled empty test)
        · exact ih ok result
    · rw [sameE_eq init] at run
      exact absent_init disabled run
  | _ => cases shape

theorem eval_blank {s : Snapshot} {env k e value} (allowed : k ∈ keys) (disabled : off k s.now)
    (empty : s.now.lookup k = some (blank k))
    (shape : legal k e = true) (run : eval program.library s env e = .ok value) : value = blank k := by
  match e with
  | .call name arg =>
    rw [eval.eq_9] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    rename_i d ds found
    have located : ∀ lib, locate name lib = some (d,ds) → d ∈ lib ∧ d.key = name := by
      intro lib seen
      induction lib with
      | nil => cases seen
      | cons q qs ih =>
        rw [locate] at seen
        split at seen
        · rename_i h
          cases seen
          exact ⟨List.mem_cons_self ..,eq_of_beq h⟩
        · exact ⟨List.mem_cons_of_mem _ (ih seen).1,(ih seen).2⟩
    obtain ⟨mem,tag⟩ := located _ found
    have body := List.all_eq_true.mp (List.all_eq_true.mp bodies _ allowed) _ mem
    change (heads k).contains name = true at shape
    simp only [tag,shape,Bool.not_true,Bool.false_or] at body
    exact eval_preserves disabled empty body run
  | .lit _ | .un .. | .bin .. | .field .. | .bind .. | .var _ | .cond .. | .fold .. =>
    exact eval_preserves disabled empty shape run


theorem install_off {n : Node} {s t env k} {patch : Flow.Patch} {vals}
    (allowed : k ∈ keys) (member : n ∈ program.nodes)
    (part : patch ⊆ n.effect.pre ++ n.effect.patch)
    (run : writesAt program n s env patch = .ok vals)
    (put : install program.schema n.point s vals = .ok t)
    (prev : inactive k s.now) : inactive k t.now := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp nodes _ allowed) _ member
  have eq := writes_names (p := program) (n := n) (s := s) (env := env) run
  intro disabled
  have keep : "m" ∉ vals.map Prod.fst := by
    rw [eq]
    intro h
    obtain ⟨x,m,e⟩ := List.mem_map.mp h
    have test := List.all_eq_true.mp cert _ (part m)
    simp [e] at test
  have was : off k s.now := by
    unfold off at disabled ⊢
    rwa [((install_frame put).2.2 "m" (.inl keep))] at disabled
  by_cases w : k ∈ patch.map Prod.fst
  · obtain ⟨⟨a,e⟩,m,same⟩ := List.mem_map.mp w
    change a = k at same
    subst a
    have ok := List.all_eq_true.mp cert _ (part m)
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Option.isSome_iff_exists] at ok
    obtain ⟨_,⟨⟨yes,⟨_,access⟩⟩,⟨_,grant⟩⟩⟩ := ok
    have start : off k (restrict program.schema n.point s).now := by
      simp only [off,restrict,visible_lookup access]
      exact was
    obtain ⟨value,code,mem⟩ := written_eval (p := program) (n := n) (s := s) (env := env) run m
    have result := eval_blank (s := restrict program.schema n.point s) allowed start
      ((visible_lookup grant s.now).trans (prev was)) yes code
    exact (install_present put mem).trans (congrArg some result)
  · exact ((install_frame put).2.2 k (.inl (by rw [eq]; exact w))).trans (prev was)

theorem after {s k} {n : Normal} {l u} (allowed : k ∈ keys) (member : n.node ∈ program.nodes)
    (run : execute program s n l = .ok u) (old : inactive k s.now) : inactive k u.now := by
  unfold execute at run
  obtain ⟨raw,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,patch,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  unfold executePatch at patch
  obtain ⟨_,pre,patch⟩ := ok_bind patch
  obtain ⟨mid,one,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,post,patch⟩ := ok_bind patch
  obtain ⟨_,two,patch⟩ := ok_bind patch
  cases patch
  have start := install_off (s := snapshot s) (env := raw ++ n.env) allowed member
    (fun _ m => List.mem_append_left _ m) pre one old
  exact install_off (s := mid) (env := raw ++ n.env) allowed member
    (fun _ m => List.mem_append_right _ m) post two start

theorem original {c first} (init : Flow.beginGame program Round.extra c = .ok first) :
    inactive "meter" first.now := by
  unfold Flow.beginGame at init
  obtain ⟨r,_,init⟩ := ok_bind init
  obtain ⟨vals,writes,init⟩ := ok_bind init
  obtain ⟨out,put,init⟩ := ok_bind init
  cases init
  rw [initialWrites,List.mapM_cons] at writes
  obtain ⟨_,ready,writes⟩ := ok_bind writes
  obtain ⟨_,_,writes⟩ := ok_bind writes
  cases writes
  obtain ⟨_,_,ready⟩ := ok_bind ready
  obtain ⟨v,e,d⟩ := ok_bind ready
  cases d
  obtain ⟨_,_,formed⟩ := extracted Meter.init_site e
  intro no
  have keep : allow program.schema 0 "m" = none := by decide +kernel
  have see : grant program.schema 0 .now "m" = some scopeT := by decide +kernel
  let start := r ++ Flow.seed ++ Round.extra
  have base : off "meter" (restrict program.schema 0 ⟨start,start,[],[]⟩).now := by
    change off "meter" out.now at no
    simp only [off,restrict,visible_lookup see,start]
    unfold off at no
    rw [(install_frame put).2.2 "m" (.inr keep)] at no
    exact no
  have eq := absent_init base formed
  exact (install_present (k := "meter") (value := v) put (List.mem_cons_self ..)).trans
    (congrArg some eq)

theorem preserved {c first s k} (init : Flow.beginGame program Round.extra c = .ok first)
    (path : Reach program first s) (allowed : k ∈ keys) : inactive k s.now := by
  induction path with
  | initial =>
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl
    · exact original init
    · exact fun _ => Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    · exact fun _ => Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
  | extend _ e ih =>
    obtain ⟨n,norm,_,run⟩ := edge_iff.mp e
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    exact after allowed mem run ih

theorem reachable_inactive {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (path : Reach program first s) : Invariant.Inactive s.now := by
  refine ⟨fun h => ⟨?_,?_,?_⟩,preserved init path (by decide : "meter" ∈ keys)⟩
  · rcases Progress.letters_H init path with e|⟨yes,_⟩
    · exact e
    · exact False.elim (h yes)
  · rw [Invariant.items,preserved init path (by decide : "死亡" ∈ keys) h]; rfl
  · rw [Invariant.items,preserved init path (by decide : "沟通" ∈ keys) h]; rfl

end Rule.Absence
