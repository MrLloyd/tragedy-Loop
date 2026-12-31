import Protagonist.ModulePlacedAnnounce
import Protagonist.ModulePlacedEnd
import Protagonist.ModuleEndDemandPath

/-! MZ.R3 按真实揭示记录求值。同一快照相同环境中的调用，
    只要它们各自在库中定位到完全相同的定义和后缀，结果就相等。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace MzReport
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round Notice


def calls : E → List String
  | .lit _ | .var _ | .field .. => []
  | .un _ x => calls x
  | .call k x => k :: calls x
  | .bin _ x y | .bind _ x y => calls x ++ calls y
  | .cond x y z | .fold _ _ x y z => calls x ++ calls y ++ calls z

theorem linked {lib' : Library}
    (ok : ∀ k ∈ calls expr, locate k lib = locate k lib') :
    eval lib snap env expr = eval lib' snap env expr := by
  induction expr generalizing env with
  | lit x => rw [eval.eq_1,eval.eq_1]
  | var k => rw [eval.eq_2,eval.eq_2]
  | field w k => rw [eval.eq_3,eval.eq_3]
  | un op x ih => rw [eval.eq_4,eval.eq_4,ih ok]
  | bin op x y ix iy =>
    simp only [calls,List.mem_append,or_imp,forall_and] at ok
    rw [eval.eq_5,eval.eq_5,ix ok.1,iy ok.2]
  | cond g x y ig ix iy =>
    simp only [calls,List.mem_append,or_imp,forall_and] at ok
    rw [eval.eq_6,eval.eq_6,ig ok.1.1,ix ok.1.2,iy ok.2]
  | bind k x y ix iy =>
    simp only [calls,List.mem_append,or_imp,forall_and] at ok
    simp only [eval.eq_7,ix ok.1,iy ok.2]
  | fold i j x y z ix iy iz =>
    simp only [calls,List.mem_append,or_imp,forall_and] at ok
    simp only [eval.eq_8,ix ok.1.1,iy ok.1.2,iz ok.2]
  | call k x ih =>
    simp only [calls,List.mem_cons,or_imp,forall_and] at ok
    rw [eval.eq_9,eval.eq_9,ih ok.2,ok.1 _ rfl]

def permitted := ["主谋","不安定因子","魔术师"]
def written (s : State) (k : String) := ∃ card,
  V.pair card (.key "身份" k) ∈ Invariant.items s.now "revealed"
def issued (a : String) (old : List Message) (k : String) :=
  ∃ m ∈ old, a ∈ m.audience ∧ m.kind = "揭示" ∧ m.args[1]? = some k
def changedAt (s t : State) (a : String) (old : List Message) (k : String) :=
  written t k ↔ written s k ∨ issued a old k

def trigger203 := both normalDisclosure (no (isVirtual disclosureName))
def update203 := revealedAfter trigger203 disclosed disclosedRole
def lib203 := Rule.Progress.after Round.program.library "G7.揭示记录"


theorem paired203 :
    eval program.library snap env (Casting.expr "G7.揭示记录") =
      eval active_lib snap active_env update203 := by
  have same : (calls update203).all (fun k => ["G5.生者","F1.C"].contains k) = true := by decide +kernel
  refine Eq.trans (b:=eval lib203 snap active_env update203) ?_ ?_
  · rw [Casting.expr,eval.eq_9,E.b,eval.eq_1]; rfl
  apply linked
  intro k mem
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp same k mem)
  rcases List.mem_cons.mp mem with eq|eq
  · subst k; rfl
  · rw [List.mem_singleton.mp eq];rfl

def entries (s : State) := V.many .seq (.pair cardT roleT) (Invariant.items s.now "revealed")

theorem entries_now (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (before : Rule.Source.prior n.node "revealed") :
    (Rule.Source.view mid).now.lookup "revealed" = some (entries s) := by
  obtain ⟨_,read,typed⟩ := full.1 "revealed" _ rfl
  obtain ⟨_,rfl,_⟩ := typed_many typed
  simp only [snapshot] at read
  have granted : grant program.schema 310 .now "revealed" = some (.many .seq (.pair cardT roleT)) := by decide +kernel
  rw [show (Rule.Source.view mid).now.lookup "revealed" = s.now.lookup "revealed" from
    (visible_lookup granted _).trans (h.frame before),entries,Invariant.items,read]

theorem written_iff {x y z : E} (before : snap.now.lookup "revealed" = some (entries s))
    (writtenAt : eval lib snap env (revealedAfter x y z) = .ok val)
    (next : t.now.lookup "revealed" = some val) :
    written t k ↔ written s k ∨
      (eval lib snap env x = .ok (.b true) ∧ eval lib snap env z = .ok (.key "身份" k)) := by
  rcases or_cond writtenAt with ⟨yes,out⟩|⟨no,out⟩
  · rw [E.cat,eval.eq_5,field_now before] at out
    obtain ⟨_,hit,rest⟩ := ok_bind out
    cases hit
    obtain ⟨_,one,tail⟩ := ok_bind rest
    rw [Flow.grantOne,E.one,eval.eq_4] at one
    obtain ⟨_,pair,more⟩ := ok_bind one
    obtain ⟨p,r,_,arg,rfl⟩ := Event.Routes.pair_run pair
    cases more;cases tail
    have items : Invariant.items t.now "revealed" = Invariant.items s.now "revealed" ++ [.pair p r] := by
      rw [Invariant.items,next];rfl
    simp only [written,items,List.mem_append,List.mem_singleton,V.pair.injEq,exists_or,yes,arg,
      Except.ok.injEq,true_and,exists_eq_left]
    simp [eq_comm]
  · rw [field_now before] at out
    cases out
    have items : Invariant.items t.now "revealed" = Invariant.items s.now "revealed" := by
      rw [Invariant.items,next];rfl
    simp [written,items,no]

end MzReport

end Joint.ModuleSupport.Delta
