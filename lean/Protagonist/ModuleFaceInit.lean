import Protagonist.ModuleFaceCopy

namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

open Rule.Ledger.RoleMap

def initialRow (s : Seed) (g : Input) (d : Digits) (a : String) :=
  V.pair (.key "卡" a) (pair ((exactScope s g d).initial a (slot g d a)))

theorem Fields.image {lib env} (h : Cast s g d) (fields : Fields snap s g d)
    (mem : a ∈ g.names) (prev : V) :
    let x := v "复制后"
    eval lib snap (("复制后",copiedCard g d a)::("累计.复制后",prev)::env)
      (.pair x.first (.cond (both (moduleIs "BTX+") ((ex "t").eq (.un .just x.first)))
        (single (role "因果残片")) (Casting.get (castFace x) common))) = .ok (initialRow s g d a) := by
  have ne : a ≠ "临时工？" := fun e => h.hidden (e ▸ mem)
  obtain ⟨r,loc,front,back⟩ := h.wire mem
  have tg : snap.now.lookup "extra.t" = some (CastWire.vKey "卡" (parameter d.ex "t")) :=
    fields.target
  have value : (exactScope s g d).target = parameter d.ex "t" := rfl
  have mode : (exactScope s g d).m = s.m := rfl
  have eq : host a = a := by simp [host,ne]
  by_cases game : s.m = "BTX+" <;> cases opt : parameter d.ex "t" <;>
    simp [initialRow,Scope.initial,value,mode,game,slot,eq,ne,pair,copiedCard,asName,card,loc,
      front,back,common,castFace,single,role,E.eq,E.first,E.second,E.pair,E.b,E.key,v,
      Casting.get,ex,f,eval,moduleIs,both,readAt,fields.mode,need,List.lookup_cons,tg,opt,
      CastWire.vKey,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure]
  rename_i target
  by_cases matchName : target = a <;> simp [matchName]

theorem Fields.f0 (h : Cast s g d) (fields : Fields snap s g d) (reset : Bool) (env : Row) :
    eval (table reset) snap env roles = .ok (.many .seq ordT (d.ns.map (initialRow s g d))) := by
  obtain ⟨_,_,dec⟩ := h.pos
  change eval _ _ _ (expr "F2.f₀") = _
  rw [unit_call (links reset).2.1]
  unfold roleExpr
  dsimp only
  have baseEval : eval (faces reset) snap [("_单位",V.b true)] baseCards =
      .ok (.many .seq castT (d.ns.map (copiedCard g d))) := by
    rw [baseCards,unit_call (links reset).2.2]
    exact Fields.copied h fields
  apply collect_eval baseEval
  intro a mem prev
  exact Fields.image h fields ((CastWire.reordered dec).subset mem) prev

def entry (s : Seed) (g : Input) (d : Digits) (a : String) :=
  V.pair (.key "卡" a) (pair ((exactScope s g d).face a (slot g d a)))

def expand (s : Seed) (g : Input) (d : Digits) (a : String) :=
  if a == "临时工" then [entry s g d a,entry s g d "临时工？"] else [entry s g d a]

theorem Fields.reloaded (h : Cast s g d) (fields : Fields snap s g d) (env : Row) :
    eval Round.program.library snap env (expr (rotation true)) =
      .ok (.many .seq ordT (d.ns.flatMap (expand s g d))) := by
  rw [unit_call (links true).1]
  apply flat_rows (Fields.f0 h fields true _)
  intro a mem prev
  by_cases temp : a = "临时工"
  · subst a
    refine ⟨ordT,?_⟩
    simp [expand,entry,initialRow,Scope.face,Scope.initial,slot,host,ModuleSupport.civilian,
      pair,common,single,role,Casting.card,E.eq,E.key,E.cat,E.pair,E.first,E.second,E.one,
      v,eval,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,
      Except.pure,V.pack,arrange]
    <;> rfl
  · refine ⟨(initialRow s g d a).ty,?_⟩
    simp [expand,entry,initialRow,Scope.face,temp,E.eq,Casting.card,E.key,E.first,E.one,
      v,eval,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure]

theorem Cast.reload_mem (h : Cast s g d) :
    entry s g d a ∈ d.ns.flatMap (expand s g d) ↔ host a ∈ g.names := by
  obtain ⟨_,_,dec⟩ := h.pos
  rw [← (CastWire.reordered dec).mem_iff]
  constructor
  · intro m
    obtain ⟨b,hb,present⟩ := List.mem_flatMap.mp m
    unfold expand at present
    split at present
    · rename_i yes
      rw [beq_iff_eq.mp yes] at hb present
      simp [entry] at present
      rcases present with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact hb
    · have eq := List.mem_singleton.mp present
      have first : a = b := (V.key.inj (V.pair.inj eq).1).2
      have ne : b ≠ "临时工？" := fun e => h.hidden (e ▸ (CastWire.reordered dec).subset hb)
      simpa [host,first,ne]
  · intro m
    apply List.mem_flatMap.mpr
    refine ⟨_,m,?_⟩
    by_cases temp : a = "临时工？"
    · simp [temp,host,expand]
    · simp [host,temp,expand];split <;> simp

end Joint.ModuleSupport.Real
