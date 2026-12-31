import Protagonist.ModuleEventSubstitute
import Protagonist.ModuleEventTrial

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! G3.不死使用同模组同名身份目录。保留同名多行的存在语义。 -/
open Rule.Death

structure IdentityRow where
  mode : String
  id : String
  title : String
  limit : V
  flags : List String

def IdentityRow.value (r : IdentityRow) :=
  V.pair (.key "模组" r.mode) (.pair (.key "身份号" r.id) (.pair (.key "身份" r.title)
    (.pair r.limit (.many .seq (.key "特性") (r.flags.map (V.key "特性"))))))

def identityRows := (Make.table Constants.identities).filterMap fun
  | .pair (.key _ m) (.pair (.key _ i) (.pair (.key _ k) (.pair l (.many _ _ fs)))) =>
    some (IdentityRow.mk m i k l (fs.filterMap fun | .key _ x => some x | _ => none))
  | _ => none

theorem identity_rows : Constants.identities =
    .many .seq Constants.identityT (identityRows.map IdentityRow.value) := by rfl
theorem identity_types : identityRows.all (fun x => x.value.ty == Constants.identityT) = true :=
  by decide +kernel

def sameMode (m : String) := identityRows.filter fun x => x.mode == m
def identityLib := after afterRequest Plot.fsIds.key
theorem identity_link : locate Plot.fsIds.key afterRequest = some (Plot.fsIds,identityLib) := rfl

theorem same_scope {m : String} (seen : snap.now.lookup "m" = some (.key "模组" m)) :
    eval afterRequest snap env identities =
      .ok (.many .seq Constants.identityT ((sameMode m).map IdentityRow.value)) := by
  have arg : eval afterRequest snap env (E.b true) = .ok (.b true) := by rw [E.b,eval.eq_1];rfl
  rw [identities,Casting.expr,← show Plot.fsIds.key = "F1.身份" from rfl,eval_at_call arg identity_link]
  refine keep_eval (by decide) (by rw [eval.eq_1,identity_rows];rfl) ?_ ?_
  · intro x _ vs
    exact cmp (a:=x.mode) (by rw [E.first,eval.eq_4,v,eval.eq_2];rfl) (field_now seen)
  · intro x hit
    exact beq_iff_eq.mp (List.all_eq_true.mp identity_types _ hit)

theorem any_encoded {α : Type} {name : String} {e src : E} {ty : Ty} {xs : List α} {encode : α → V}
    (ne : "累计." ++ name ≠ name)
    (read : eval lib snap env src = .ok (.many .seq ty (xs.map encode))) (f : α → Bool)
    (test : ∀ x ∈ xs, iter lib snap env name e (.b false) (encode x) = .ok (.b (f x))) :
    eval lib snap env (anyOf name src e) = .ok (.b (xs.any f)) := by
  rw [anyOf,eval.eq_8,read,E.b,eval.eq_1]
  suffices more : ∀ b, (xs.map encode).foldlM (iter lib snap env name (either (acc name) e))
      (.b b) = .ok (.b (b || xs.any f)) from more false
  clear read
  induction xs with
  | nil => intro b;cases b <;> rfl
  | cons x xs ih =>
    intro b
    rw [List.map_cons,List.foldlM_cons,iter_either ne]
    have tail := ih (fun y m => test y (List.mem_cons_of_mem _ m))
    cases b
    · rw [if_neg (by decide : false ≠ true),test _ List.mem_cons_self]
      exact tail _
    · rw [if_pos rfl]
      exact tail true

def deathTrait (role : String) (row : IdentityRow) :=
  row.title == role && row.flags.contains "不死"

theorem actual_trait (m role : String) :
    (sameMode m).any (deathTrait role) = (traits m role).contains "不死" := by
  rw [traits,identity_rows]
  change _ = ((identityRows.map IdentityRow.value).flatMap _).contains _
  apply Bool.eq_iff_iff.mpr
  simp only [sameMode,deathTrait,List.any_eq_true,List.mem_filter,List.contains_iff_mem,
    List.mem_flatMap,List.mem_map,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨x,⟨mem,scope⟩,tag,here⟩
    refine ⟨x.value,⟨_,mem,rfl⟩,?_⟩
    simpa [IdentityRow.value,scope,tag,Make.table,List.filterMap_map,Function.comp_def] using here
  · rintro ⟨_,⟨x,mem,rfl⟩,pos⟩
    simp [IdentityRow.value,Make.table,List.filterMap_map,Function.comp_def] at pos
    exact ⟨x,⟨mem,pos.1.1⟩,pos.1.2,pos.2⟩

def testTrait := anyOf "查不死" identities
    (both ((idName (v "查不死")).eq (v "当前身份"))
       ((idTraits (v "查不死")).has (.key "特性" "不死")))

theorem inspect_trait {m title : String} (seen : snap.now.lookup "m" = some (.key "模组" m)) :
    eval afterRequest snap (("当前身份",V.key "身份" title)::env) testTrait =
      .ok (.b ((traits m title).contains "不死")) := by
  rw [← actual_trait]
  refine any_encoded (by decide) (same_scope seen) (deathTrait title) ?_
  intro x _
  unfold iter deathTrait
  apply and_eval
  · exact cmp (kind:="身份")
      (by simp only [idName,E.first,E.second,v,eval.eq_4,eval.eq_2];rfl)
      (by rw [v,eval.eq_2];rfl)
  · have flags : (x.flags.map (V.key "特性")).contains (.key "特性" "不死") =
        x.flags.contains "不死" := Bool.eq_iff_iff.mpr (by simp)
    rw [← flags]
    simp only [idTraits,E.has,E.second,v,E.key,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1]
    rfl

variable {p : Panel} {row : Row}
def immuneAt (r : Seed) (g : Input) (d : Digits) (p : Panel) (a : String) :=
  let sc := exactScope r g d
  sc.immune p a (sc.current p a (Real.slot g d a))

theorem immune_test (b : Board r g d row p snap) (mem : host a ∈ g.names)
    (valid : a ∈ characterNames) (mode : snap.now.lookup "m" = some (.key "模组" r.m)) :
    eval afterRequest snap (("查不死卡",cardV a)::env) (immortal (v "查不死卡")) =
      .ok (.b (immuneAt r g d p a)) := by
  let title := (exactScope r g d).current p a (Real.slot g d a)
  let ctx : Row := ("当前身份",V.key "身份" title)::("查不死卡",cardV a)::env
  have card : eval afterRequest snap (("查不死卡",cardV a)::env) (v "查不死卡") =
      .ok (cardV a) := by rw [v,eval.eq_2];rfl
  have isHsa : eval afterRequest snap ctx (moduleIs "HSA") = .ok (.b (r.m == "HSA")) :=
    cmp (field_now mode) (by rw [E.key,eval.eq_1];rfl)
  have isTiger : eval afterRequest snap ctx ((v "当前身份").eq (role "纸老虎")) =
      .ok (.b (title == "纸老虎")) := cmp (kind:="身份")
        (by rw [v,eval.eq_2];rfl) (by rw [role,E.key,eval.eq_1];rfl)
  have worry : eval afterRequest snap ctx (v "查不死卡") = .ok (cardV a) := by
    rw [v,eval.eq_2];rfl
  have tiger := and_eval isHsa (and_eval isTiger (and_eval
    (enough (b.uneasy valid (by decide) worry) 2) true_eval))
  have notTiger := Death.eval_at_un .not tiger
  simp only [Unary.apply,Bool.and_true] at notTiger
  rw [immortal,eval_at_bind (b.current mem valid card)]
  have body := and_eval notTiger
    (inspect_trait (title:=title) (env:=("查不死卡",cardV a)::env) mode)
  unfold immuneAt Scope.immune
  simp only [Bool.and_comm (List.contains _ "不死"),Bool.and_assoc]
  exact body

end Joint.ModuleSupport.Origin.Track
