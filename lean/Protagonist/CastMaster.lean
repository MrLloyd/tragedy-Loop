import Protagonist.CastMimic
import Rules.RosterRoles

/-! 原写法、复制的目标、重装临时工和真正能通过主谋技能者使用同一个选择。 -/
namespace Joint.CastStage
open Rule Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress SlotRelation Plot
open Rule.Casting hiding card
set_option maxRecDepth 18000
set_option maxHeartbeats 1750000

def ordinaryMaster (k : String) := k != "怪杰" && k != "无面者" && k != "深潜者"

def fsFronts (p : Structure) := p.slots.all (fun r => r.back.isNone && ordinaryMaster r.front) &&
  p.outsiders.all ordinaryMaster

variable {g : Input} {d : Digits} {snap : Snapshot} {s : Seed} {cap i : Nat}
    {o : Option String}

structure OwnerAt (s : Seed) (g : Input) (d : Digits) (cap i : Nat) (o : Option String) : Prop where
  dec : Decoded s g cap i d
  ok : Casting.Valid (CastWire.expected s g d)
  fs : fsFronts g.p = true
  owner : masters (assignment g d) = Option.toList o

theorem OwnerAt.plain (h : OwnerAt s g d cap i o) {a r}
    (mem : (a,r) ∈ assignment g d) :
    r.back = none ∧ ordinaryMaster r.front = true := by
  obtain ⟨slot,outside⟩ := Bool.and_eq_true_iff.mp h.fs
  have orig := ModuleSupport.pooled h.dec mem
  unfold ModuleSupport.pool at orig
  split at orig
  · obtain ⟨k,there,rfl⟩ := List.mem_map.mp orig
    exact ⟨rfl,List.all_eq_true.mp outside _ there⟩
  rcases List.mem_append.mp orig with m|m
  · obtain ⟨back,role⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp slot _ m)
    exact ⟨Option.isNone_iff_eq_none.mp back,role⟩
  · rw [List.mem_singleton.mp m]
    exact ⟨rfl,rfl⟩

theorem OwnerAt.raw (h : OwnerAt s g d cap i o) {a r}
    (lookup : (d.given g).lookup a = some r) :
    r.back = none ∧ (MasterKind (.key "身份" r.front) → o = some a) := by
  obtain ⟨l,t,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
  have inGiven : (a,r) ∈ d.given g := by rw [eq];simp
  obtain ⟨⟨n,u⟩,m,same⟩ := List.mem_map.mp ((actual_roles h.dec).subset
    (List.mem_map_of_mem (f := faceOf) inGiven))
  simp only [faceOf,facesOnly,Prod.mk.injEq] at same
  obtain ⟨rfl,front,back⟩ := same
  obtain ⟨plain,legal⟩ := h.plain m
  refine ⟨back.symm.trans plain,fun hit => (agreement h.dec h.ok h.owner m).2.mpr ?_⟩
  rw [← front] at hit
  simp only [ordinaryMaster,Bool.and_eq_true,bne_iff_ne] at legal
  simp [MasterKind,legal.1.1,legal.1.2,legal.2] at hit
  exact hit

def spawnName (a : String) := if a == "临时工" then "临时工？" else a

theorem enabled {a b : String} (same : a = b ∨ a = "模仿犯" ∧ parameter d.ex "copy" = some b)
    (owner : o = some b) : spawnName a ∈ (assignedChoice g d o).holders := by
  subst o
  rcases same with rfl|⟨rfl,eq⟩
  · unfold Plot.Choice.holders
    split <;> simp [assignedChoice,spawnName]
  · simp [assignedChoice,spawnName,Plot.Choice.holders,Plot.Choice.assigned,eq]

theorem OwnerAt.cast {a b : String} {lib env out}
    (h : OwnerAt s g d cap i o)
    (same : a = b ∨ a = "模仿犯" ∧ parameter d.ex "copy" = some b)
    (run : eval lib snap (("复制后",asName a (card g (d.given g) b))::env)
      (Casting.get (castFace (v "复制后")) common) = .ok out) :
    ∃ k, out = bare k ∧ (MasterKind (.key "身份" k) → spawnName a ∈ (assignedChoice g d o).holders) := by
  cases eq : (d.given g).lookup b with
  | none =>
    refine ⟨"平民",?_,by simp [MasterKind]⟩
    simp [Casting.get,castFace,v,E.first,E.second,eval,common,role,single,E.key,E.pair,asName,
      card,eq,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure] at run
    exact run.symm
  | some r =>
    obtain ⟨back,owner⟩ := h.raw eq
    refine ⟨r.front,?_,fun pass => enabled same (owner pass)⟩
    simp [Casting.get,castFace,v,E.first,E.second,eval,common,role,single,E.key,E.pair,asName,
      card,eq,back,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure] at run
    exact run.symm

open Rule.Ledger.RoleMap

theorem OwnerAt.f0 {env xs x} (h : OwnerAt s g d cap i o) (fixed : Written snap g d)
    (run : eval (table true) snap env roles = .ok xs) (seen : Has x xs) :
    ∃ a k, x = .pair (.key "卡" a) (bare k) ∧
      (MasterKind (.key "身份" k) → spawnName a ∈ (assignedChoice g d o).holders) := by
  change eval _ _ _ (expr "F2.f₀") = _ at run
  rw [unit_call (links true).2.1] at run
  obtain ⟨_,_,prev,copied,mem,body⟩ := origin_collect run seen
  change eval (faces true) _ _ (expr "F2.复制") = _ at copied
  rw [unit_call (links true).2.2] at copied
  obtain ⟨a,b,rfl,same⟩ := fixed.base copied mem
  obtain ⟨name,_,first,second,rfl⟩ := Agree.pair_run body
  have eq : name = .key "卡" a := by
    simp [v,eval,card,asName,E.first,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply] at first
    cases first
    rfl
  rw [eq]
  rcases or_cond second with ⟨test,_⟩|⟨_,stay⟩
  · have m := (checked_both test).1
    obtain ⟨_,lhs,rhs⟩ := equal_values m
    rw [f,eval.eq_3,readAt,fixed.game] at lhs
    cases lhs
    rw [E.key,eval.eq_1] at rhs
    exact False.elim ((by decide : "BTX+" ≠ "FS") (V.key.inj (Except.ok.inj rhs)).2)
  obtain ⟨k,rfl,ok⟩ := h.cast same stay
  exact ⟨a,k,rfl,ok⟩

theorem OwnerAt.reset {env rows} (h : OwnerAt s g d cap i o) (fixed : Written snap g d)
    (run : eval Round.program.library snap env (expr (rotation true)) = .ok rows)
    {a x} (hit : Has (.pair (.key "卡" a) x) rows) :
    ∃ k, x = bare k ∧ (MasterKind (.key "身份" k) → a ∈ (assignedChoice g d o).holders) := by
  rw [unit_call (links true).1] at run
  obtain ⟨_,_,_,base,rfl,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,eq,m⟩ := hit
  cases eq
  obtain ⟨row,mem,ys,⟨prev,t,ty,created⟩,inYs⟩ := back _ m
  obtain ⟨n,k,rfl,allowed⟩ := h.f0 fixed base ⟨_,_,_,rfl,mem⟩
  rcases or_cond created with ⟨test,yes⟩|⟨test,no⟩
  · simp [E.eq,E.first,Casting.card,v,E.key,eval,List.lookup_cons,need,Bind.bind,
      Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure] at test
    subst n
    simp [common,single,role,Casting.card,v,E.key,E.cat,E.pair,E.first,E.second,E.one,
      eval,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,
      Except.pure,V.pack,arrange] at yes
    simp [← yes.2.2] at inYs
    rcases inYs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨"平民",rfl,by simp [MasterKind]⟩
    · exact ⟨k,rfl,allowed⟩
  · simp [E.eq,E.first,Casting.card,v,E.key,eval,List.lookup_cons,need,Bind.bind,
      Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure] at test
    simp [v,E.one,eval,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at no
    simp [← no.2.2] at inYs
    obtain ⟨rfl,rfl⟩ := inYs
    exact ⟨k,rfl,by simpa [spawnName,test] using allowed⟩

end Joint.CastStage
