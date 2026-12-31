import Protagonist.ModuleHeader

/-! 由首条授权列的实际收件取回制作总轮数。 -/
namespace Joint.ModuleSupport.Calendar
open Lean Rule Machine CastStage SlotRelation FirstSupport

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {v : Joint.View} {vs : Target} {root : State}

theorem json_count (sec m talk loops days opt cal rules roles inc : Json) :
    let j := Json.mkObj [("secret",sec),("m",m),("talk",talk),("loops",loops),("days",days),
      ("d",opt),("calendar",cal),("rules",rules),("roles",roles),("incidents",inc)]
    j.getObjVal? "loops" = .ok loops := by
  simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte]
  rfl

theorem first_count {seat : String} {j : Json} (init : Start q (d.json s g) root)
    (dec : Decoded s g cap i d)
    (hdr : Protocol.first Round.program root (d.json s g) seat = .ok j) :
    j.getObjValAs? Nat "loops" = .ok s.loops := by
  have n : eval Round.program.library (FirstSupport.shot (CastWire.expected s g d)) [] (.field .now "loops") =
      .ok (.n s.loops) := by
    rw [eval]
    change need "缺字段 loops" ((visibleRow Round.program.schema 0 .now (CastWire.expected s g d)).lookup "loops") = _
    rw [Rule.Space.Safety.visible_lookup (t := .nat) (by rfl)]
    rfl
  have loopsVal := PartialRead.success (at_root dec init) n
  simp only [Protocol.first,SlotBridge.bindOK] at hdr
  obtain ⟨_,_,b,_,xs,x,ys,y,e⟩ := hdr
  have vals : part (restrict Round.program.schema 0 (snapshot root)) (.field .now ·) base = .ok xs := x
  have dataOk : part (restrict Round.program.schema 0 (snapshot root)) Casting.expr data = .ok ys := y
  obtain ⟨a,_,_,a',rfl⟩ := part_cons vals
  obtain ⟨talk,_,_,a2,rfl⟩ := part_cons a'
  obtain ⟨loops,_,value,a3,rfl⟩ := part_cons a2
  obtain ⟨days,_,_,a4,rfl⟩ := part_cons a3
  obtain ⟨opt,z,_,z',rfl⟩ := part_cons a4
  obtain ⟨c,_,_,c',rfl⟩ := part_cons dataOk
  obtain ⟨rules,_,_,c2,rfl⟩ := part_cons c'
  obtain ⟨roles,_,_,c3,rfl⟩ := part_cons c2
  obtain ⟨inc,w,_,w',rfl⟩ := part_cons c3
  have az : z = [] := Except.ok.inj z'.symm
  have cw : w = [] := Except.ok.inj w'.symm
  have eq := Except.ok.inj (value.symm.trans loopsVal)
  subst z w loops
  cases e
  have field := json_count (if b then Protocol.projectConfig (d.json s g) else .null)
    (Protocol.render a) (Protocol.render talk) (Protocol.render (.n s.loops)) (Protocol.render days)
    (Protocol.render opt) (Protocol.render c) (Protocol.render rules) (Protocol.render roles) (Protocol.render inc)
  simp only [Json.getObjValAs?,Json.getObjValD,List.cons_append,List.nil_append,field,Except.toOption,Option.getD_some]
  rw [Protocol.render]
  rfl

theorem read_count {j : Json} {h : Header} {n : Nat}
    (ok : readHeader j = .ok h) (hn : j.getObjValAs? Nat "loops" = .ok n) :
    n = h.loops := by
  simp only [readHeader,SlotBridge.bindOK] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [SlotBridge.bindOK,hn,Pure.pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  rfl

theorem count (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (dec : Decoded s g cap i d) :
    s.loops = q.header.loops := by
  have w := List.all_eq_true.mp init.2 v.seat (by simp [cols])
  have ok := beq_iff_eq.mp w
  change (Protocol.first Round.program root (d.json s g) v.seat >>= readHeader).toOption = some q.header at ok
  have r : Protocol.first Round.program root (d.json s g) v.seat >>= readHeader = .ok q.header := by
    cases hit : Protocol.first Round.program root (d.json s g) v.seat >>= readHeader with
    | error => rw [hit] at ok; contradiction
    | ok h =>
      rw [hit] at ok
      exact congrArg Except.ok (Option.some.inj ok)
  obtain ⟨j,sent,read⟩ := SlotBridge.bindOK.mp r
  exact read_count read (first_count init dec sent)

end Joint.ModuleSupport.Calendar
