import Protagonist.ModuleFaceCopy
import Protagonist.ModuleOriginsLocal

/-! F2.附参的 t 必须在 F2.平民中。该名单由复制之后、十周年覆面之前的
    完整表里求取。不能直接从覆面后的“因果残片”倒推出原槽。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

def checkLib := after Rule.Progress.checks "F2.附参"
def civilians := collect "平民项"
  (Casting.keep "原分配" baseCards castT ((castFace (v "原分配")).eq (.un .just common))) cardT
  (v "平民项").first

theorem fixed_fields (s : Seed) (g : Input) (d : Digits) :
    Fields (validView (CastWire.expected s g d)) s g d := by
  constructor
  · exact (visible_lookup (show grant Casting.schema 0 .now "roster" = some (seqT castT)
      by decide +kernel) _).trans rfl
  · exact (visible_lookup (show grant Casting.schema 0 .now "m" = some scopeT
      by decide +kernel) _).trans rfl
  · exact (visible_lookup (show grant Casting.schema 0 .now "extra.copy" = some (.opt cardT)
      by decide +kernel) _).trans rfl
  · exact (visible_lookup (show grant Casting.schema 0 .now "extra.t" = some (.opt cardT)
      by decide +kernel) _).trans rfl

theorem from_common (h : Cast s g d) (fields : Fields snap s g d) {out}
    (read : eval checkLib snap [("_单位",.b true)] commonCards = .ok out)
    (mem : Has (.key "卡" a) out) :
    a ∈ g.names ∧ (base g d a).front = "平民" ∧ (base g d a).back = none := by
  have link : Linked checkLib "F2.平民" "_单位" civilians := ⟨_,_,rfl,rfl,rfl⟩
  have baseLink : Linked (after checkLib "F2.平民") "F2.复制" "_单位" baseExpr :=
    ⟨_,_,rfl,rfl,rfl⟩
  rw [commonCards,unit_call link,civilians] at read
  obtain ⟨_,x,_,fromKeep,found,head⟩ := origin_collect read mem
  obtain ⟨_,_,fromBase,atBase,test⟩ := Agree.kept fromKeep found
  rw [baseCards,unit_call baseLink,Fields.copied h fields] at fromBase
  cases fromBase
  obtain ⟨_,_,_,eq,m⟩ := atBase
  cases eq
  obtain ⟨name,inRoster,rfl⟩ := List.mem_map.mp m
  simp [v,E.first,eval,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply,
    copiedCard,asName,card] at head
  subst name
  obtain ⟨_,_,dec⟩ := h.pos
  have present := (CastWire.reordered dec).subset inRoster
  obtain ⟨r,actual,front,back⟩ := h.wire present
  refine ⟨present,?_⟩
  cases opt : (base g d a).back <;>
    simp [castFace,E.eq,E.second,E.first,v,common,single,role,E.pair,E.key,eval,need,
      List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,
      copiedCard,asName,card,actual,front,back,opt] at test ⊢
  exact test

theorem Cast.cover (h : Cast s g d) : Origins.CoverOK (exactScope s g d) := by
  rw [Origins.CoverOK,show (exactScope s g d).target = parameter d.ex "t" from rfl]
  cases chosen : parameter d.ex "t" with
  | none => trivial
  | some a =>
    have checked := checked_test (k := "F2.附参") (f := "附参") (x := paramsOK) h.legal
      (List.mem_iff_getElem?.mpr ⟨8,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩
    unfold paramsOK at checked
    have ok := checked_each checked _ (List.mem_iff_getElem?.mpr ⟨7,rfl⟩)
    let snap := validView (CastWire.expected s g d)
    have fields := fixed_fields s g d
    have look : snap.now.lookup "extra.t" = some (.just (.key "卡" a)) := by
      rw [fields.target,CastWire.keyField,chosen]
      rfl
    have read : eval checkLib snap [("_单位",.b true)] (ex "t") = .ok (.just (.key "卡" a)) :=
      field_now look
    have has : eval checkLib snap [("_单位",.b true)] (present (ex "t")) = .ok (.b true) := by
      rw [present,eval.eq_4,read];rfl
    have query : eval checkLib snap [("_单位",.b true)] (Casting.get (ex "t") (Casting.card "")) =
        .ok (.key "卡" a) := by
      rw [Casting.get,eval.eq_5,read,Casting.card,E.key,eval.eq_1];rfl
    change eval checkLib snap _ (hasValue "t" _) = _ at ok
    rw [hasValue,imp,Death.eval_cond has,if_pos rfl] at ok
    obtain ⟨_,readTable,inTable⟩ := member_trace query ok
    obtain ⟨mem,front,back⟩ := from_common h fields readTable (inTable.mpr rfl)
    have name : host a = a := if_neg (by
      intro e
      exact h.hidden (beq_iff_eq.mp e ▸ mem))
    refine ⟨slot g d a,by rw [Origins.slot_one h (a := a) (name.symm ▸ mem)];rfl,?_⟩
    simp [slot,name,front,back]

end Joint.ModuleSupport.Real
