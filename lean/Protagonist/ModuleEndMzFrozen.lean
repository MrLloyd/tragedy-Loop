import Protagonist.ModuleEndMzFriendly
import Protagonist.ModulePlacedImpactMessages
import Protagonist.ModulePlacedTrigger

/-! 311 与 G4 的公开和写入均由同一列身份对决定。
    逐对保留上游冻结值，在发送和入表之间不重读身份。 -/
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


theorem match_append {pairs : List KeyImpact.Actor}
    (before : snap.now.lookup "revealed" = some (entries s))
    (ev : eval lib snap env expr = .ok (.many .seq (.pair cardT roleT) (pairs.map KeyImpact.exposure)))
    (read : eval lib snap env ((f "revealed").cat expr) = .ok val)
    (next : t.now.lookup "revealed" = some val)
    (matchMsg : issued a old k ↔ ∃ p ∈ pairs, p.2 = k) :
    changedAt s t a old k := by
  rw [E.cat,eval.eq_5,field_now before,ev] at read
  cases read
  have same : Invariant.items t.now "revealed" =
      Invariant.items s.now "revealed" ++ pairs.map KeyImpact.exposure := by
    rw [Invariant.items,next];rfl
  rw [changedAt,matchMsg]
  simp only [written,same,List.mem_append,exists_or]
  apply or_congr_right
  constructor
  · rintro ⟨card,inside⟩
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp inside
    exact ⟨p,mem,(V.key.inj (V.pair.inj eq).2).2⟩
  · rintro ⟨p,mem,eq⟩
    exact ⟨.key "卡" p.1,List.mem_map.mpr ⟨p,mem,by rw [←eq];rfl⟩⟩

theorem frozen_nodes : program.nodes.all fun n =>
    n.point != 311 || (Rule.Source.prior n "revealed" &&
      containsWrite n.effect.patch "revealed" ((f "revealed").cat Event.revealList)) := by decide +kernel

theorem access311 (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s)
    (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 311)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) :
    changedAt s t a old k := by
  have shape := List.all_eq_true.mp frozen_nodes _ h.node
  simp only [point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at shape
  obtain ⟨xs,st⟩ := KeyImpact.stored init prev full
  obtain ⟨run,prior,_⟩ := KeyImpact.body_of h point
  have held := KeyImpact.moved h prior st
  obtain ⟨_,read,next⟩ := patch_at h ran (containsWrite_mem shape.2)
  refine match_append (entries_now h full shape.1) (KeyImpact.all_exposed held) read next ?_
  constructor
  · rintro ⟨m,mem,_,kind,hit⟩
    obtain ⟨p,here,rfl⟩ := KeyImpact.disclosed held run h.decoded mem kind
    exact ⟨p,here,Option.some.inj hit⟩
  · rintro ⟨p,member,key⟩
    exact ⟨_,KeyDeath.posted_present (p := (p.1,p.2,false,false)) h.decoded
      (KeyImpact.has_post held run member),auth,rfl,congrArg some key⟩

open Rule.Dusk KeyDeath
def victims (xs : List Person) := (xs.filter rises ++ xs.filter key)
def claim (p : Person) : KeyImpact.Actor := (p.1,p.2.1)

theorem victim_list {xs} (ps : People snap xs) :
    eval lib snap env triggerReveals = .ok (.many .seq (.pair cardT roleT)
      (((victims xs).map claim).map KeyImpact.exposure)) := by
  have src : eval lib snap env (diver.cat (deathRole "密钥")) =
      .ok (.many .seq Death.originT ((victims xs).map orig)) := by
    rw [E.cat,eval.eq_5,submerged ps,kept ps,victims,List.map_append];rfl
  have eq (ys : List Person) : (ys.map claim).map KeyImpact.exposure =
      ys.flatMap (fun p => [KeyImpact.exposure (claim p)]) := by
    induction ys <;> simp_all
  rw [eq]
  apply flat_rows src
  intro p _ prior
  refine ⟨.pair cardT roleT,?_⟩
  simp [E.one,E.pair,E.first,E.second,v,eval,need,List.lookup_cons,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Unary.apply,Binary.apply,orig,KeyImpact.exposure,claim] <;> rfl

theorem victim_msgs {xs} (ps : People snap xs) (auth : a ∈ who)
    (run : eval lib snap env triggerMessages = .ok raw) (dec : messages raw = .ok old) :
    MzReport.issued a old k ↔ ∃ p ∈ (victims xs).map claim, p.2 = k := by
  constructor
  · rintro ⟨m,mem,_,kind,hit⟩
    obtain ⟨p,here,rfl,which⟩ := message_source ps run dec mem kind
    exact ⟨claim p,List.mem_map_of_mem (by
      simp only [victims,List.mem_append,List.mem_filter,here,true_and];exact which.symm),Option.some.inj hit⟩
  · rintro ⟨_,m,hit⟩
    obtain ⟨p,here,rfl⟩ := List.mem_map.mp m
    have result : Has (posted p) raw := by
      rw [trigger_shape] at run
      rcases List.mem_append.mp here with yes|yes
      · apply cat_left run
        intro x more
        rw [rise_msg ps] at more;cases more
        exact ⟨_,_,_,rfl,List.mem_map_of_mem yes⟩
      · apply cat_right run
        intro x more
        apply cat_left more
        intro y r
        rw [key_msg ps] at r;cases r
        exact ⟨_,_,_,rfl,List.mem_map_of_mem yes⟩
    exact ⟨_,posted_present dec result,auth,rfl,congrArg some hit⟩

end MzReport

end Joint.ModuleSupport.Delta
