import Rules.ProgressFlat
import Rules.ProgressOpen
import Rules.ProgressFollowExpr

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem opening_positive {lib s} : Positive lib s Round.startingMenu := by
  intro t run
  unfold Round.startingMenu at run
  apply positive_flat run _ _ rfl
  · exact positive_if positive_lit positive_cat_one
  · rintro x ⟨prev,k,row,h⟩
    refine positive_collection ?_ h
    intro _
    exact positive_if_empty
where
  positive_cat_one {lib s} : Positive lib s (fields [txt ""]) := by
    exact positive_cat positive_one

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem opening_progress {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "轮初强制") :
    Safety.Progress Round.program s := by
  let a := row "轮初强制" 0
  let b := row "轮初强制" 1
  have only : rows "轮初强制" = [a,b] := rfl
  apply by_node verified full pc (decided_pair verified full only rfl (.inr rfl))
  · intro n eq on
    have member := listed eq on
    rw [only] at member
    rcases List.mem_cons.mp member with rfl|tail
    · exact usable_auto rfl
    rw [List.mem_singleton] at tail
    subst n
    exact usable_select (who := History.author) (x := Round.startingMenu) rfl
      positive_lit opening_positive
  · intro n eq on
    have member := listed eq on
    rw [only] at member
    rcases List.mem_cons.mp member with rfl|tail
    · exact connect_next (b := .unit ⟨"轮初提交",[]⟩) rfl
    rw [List.mem_singleton] at tail
    subst n
    exact connect_next (b := .unit ⟨"轮初提交",[]⟩) rfl

def HasOption (x : V) := ∃ a t vs, x = .pair a (.many .seq t vs) ∧ vs ≠ []

theorem cult_options {lib s env t xs}
    (run : eval lib s env cultMenu = .ok (.many .seq t xs)) : ∀ x ∈ xs, HasOption x := by
  rw [cultMenu,eval.eq_7] at run
  obtain ⟨_,_,inside⟩ := ok_bind run
  obtain ⟨_,_,_,_,eq,_,rows⟩ := flat_trace inside
  cases eq
  intro x mem
  obtain ⟨_,_,_,⟨_,_,_,generated⟩,inList⟩ := rows x mem
  rw [eval.eq_6] at generated
  obtain ⟨_,_,branch⟩ := ok_bind generated
  split at branch <;> try contradiction
  split at branch
  · rw [E.one,eval.eq_4] at branch
    obtain ⟨_,element,one⟩ := ok_bind branch
    cases one
    rw [List.mem_singleton] at inList
    subst x
    rw [E.pair,eval.eq_5] at element
    obtain ⟨_,_,rest⟩ := ok_bind element
    obtain ⟨_,opts,pair⟩ := ok_bind rest
    cases pair
    rw [E.cat,eval.eq_5] at opts
    obtain ⟨_,pass,rest⟩ := ok_bind opts
    rw [E.one,eval.eq_4] at pass
    obtain ⟨_,_,one⟩ := ok_bind pass
    cases one
    obtain ⟨vs,_,app⟩ := ok_bind rest
    cases vs <;> try contradiction
    cases app
    exact ⟨_,_,_,rfl,List.cons_ne_nil _ _⟩
  · rw [E.empty,eval.eq_1] at branch
    cases branch
    contradiction

def outer (x : E) := flat "已赋" (v "已有赋值") cultLabelT
  (collect "所选" (v "本能力").second cultLabelT x)

theorem product_nonempty {lib s env body t} {xs : List V} {initial : V}
    (first : ∀ ty, initial ≠ .many .seq ty [])
    (options : ∀ x ∈ xs, HasOption x)
    (run : xs.foldlM (fun z x => eval lib s (("本能力",x)::("已有赋值",z)::env)
      (outer body)) initial = .ok (.many .seq t [])) : False := by
  induction xs generalizing initial with
  | nil => cases run; exact first _ rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    apply ih _ (fun a ha => options a (List.mem_cons_of_mem _ ha)) rest
    intro ty eq
    rw [eq,outer] at step
    apply positive_flat step _ _ rfl
    · intro a h
      simp [v,eval.eq_2,List.lookup_cons,need] at h
      exact first _ h
    · obtain ⟨a,b,vs,rfl,nonempty⟩ := options _ (List.mem_cons_self ..)
      rintro _ ⟨_,_,_,h⟩
      refine positive_collection ?_ h
      intro ty'
      simp [E.second,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,
        Bind.bind,Except.bind,nonempty]


def after (lib : Library) (key : String) : Library :=
  ((locate key lib).map Prod.snd).getD []

theorem unit_call {lib key body} (wire : Linked lib key "_单位" body)
    (s : Snapshot) (env : Row) :
    eval lib s env (expr key) = eval (after lib key) s [("_单位",.b true)] body := by
  obtain ⟨d,rest,hit,arg,defn⟩ := wire
  rw [expr,eval.eq_9,E.b,eval.eq_1,after,hit,← arg,← defn]
  rfl

def labelsLib := after Round.program.library "G6.邪教标签"
def tableLib := after labelsLib "G6.邪教对照"
def choiceLib := after tableLib "G6.邪教"

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem cult_links :
    Linked Round.program.library "G6.邪教标签" "_单位"
      (fieldsOf "禁密标签" (expr "G6.邪教对照") (seqT Casting.textT)) ∧
    Linked labelsLib "G6.邪教对照" "_单位" cultLabels ∧
    Linked tableLib "G6.邪教" "_单位" cultMenu := by
  exact ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem table_positive (s : Snapshot) (env : Row) (t : Ty) :
    eval tableLib s env cultLabels ≠ .ok (.many .seq t []) := by
  intro run
  rw [cultLabels,eval.eq_8] at run
  obtain ⟨_,items,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  obtain ⟨_,seed,loop⟩ := ok_bind rest
  rw [E.one,eval.eq_4] at seed
  obtain ⟨_,_,one⟩ := ok_bind seed
  cases one
  rw [unit_call cult_links.2.2] at items
  exact product_nonempty (fun _ h => by cases h) (cult_options items) loop

theorem cult_positive (s : Snapshot) :
    Positive Round.program.library s (Round.asLabels "禁密" (expr "G6.邪教标签")) := by
  apply positive_collect
  intro t run
  rw [unit_call cult_links.1,fieldsOf] at run
  refine positive_collection ?_ run
  intro a
  change eval labelsLib s [("_单位",.b true)] (expr "G6.邪教对照") ≠ _
  rw [unit_call cult_links.2.1]
  exact table_positive _ _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem cult_progress {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "邪教") :
    Safety.Progress Round.program s := by
  let a := row "邪教" 0
  let b := row "邪教" 1
  have only : rows "邪教" = [a,b] := rfl
  apply by_node verified full pc (decided_pair verified full only rfl (.inl rfl))
  · intro n eq on
    have member := listed eq on
    rw [only] at member
    rcases List.mem_cons.mp member with rfl|tail
    · exact usable_auto rfl
    rw [List.mem_singleton] at tail
    subst n
    exact usable_select (who := History.author) rfl positive_lit (cult_positive _)
  · intro n eq on
    have member := listed eq on
    rw [only] at member
    rcases List.mem_cons.mp member with rfl|tail
    · exact connect_next (b := .unit ⟨"增加",[]⟩) rfl
    rw [List.mem_singleton] at tail
    subst n
    exact connect_next (b := .unit ⟨"增加",[]⟩) rfl

end Rule.Progress
