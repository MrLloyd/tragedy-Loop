import Protagonist.ModuleCalendar

/-! 在实际通过 Start 的任一授权列，由 Protocol.first 和 readHeader
    直接确定模组与公开日历，不假设 Seed 的日历和查询描述预先一致。 -/
namespace Joint.ModuleSupport.Calendar
open Lean Rule Machine CastStage SlotRelation FirstSupport

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {v : Joint.View} {vs : Target} {root : State}

theorem part_cons {op : String → E} {xs ys k f} {snap : Snapshot}
    (h : part snap op ((k,f)::xs) = .ok ys) :
    ∃ x zs, eval Round.program.library snap [] (op f) = .ok x ∧
      part snap op xs = .ok zs ∧ ys = (k,Protocol.render x)::zs := by
  simp only [FirstSupport.part,List.mapM_cons,SlotBridge.bindOK,Pure.pure,Except.pure,Except.ok.injEq] at h
  obtain ⟨_,⟨x,read,rfl⟩,zs,more,rfl⟩ := h
  exact ⟨x,zs,read,more,rfl⟩

theorem json_fields (sec m talk loops days opt cal rules roles inc : Json) :
    let j := Json.mkObj [("secret",sec),("m",m),("talk",talk),("loops",loops),("days",days),
      ("d",opt),("calendar",cal),("rules",rules),("roles",roles),("incidents",inc)]
    j.getObjVal? "m" = .ok m ∧ j.getObjVal? "calendar" = .ok cal := by
  simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte]
  exact ⟨rfl,rfl⟩

theorem first_fields {seat : String} {j : Json} (init : Start q (d.json s g) root)
    (dec : Decoded s g cap i d)
    (hdr : Protocol.first Round.program root (d.json s g) seat = .ok j) :
    j.getObjValAs? String "m" = .ok s.m ∧
    j.getObjValAs? (List Date) "calendar" = .ok (d.ordered.map display) := by
  have cur := at_root dec init
  have m := PartialRead.success cur (extract_module s g d)
  have ds := PartialRead.success cur (extract_days s g d)
  simp only [Protocol.first,SlotBridge.bindOK] at hdr
  obtain ⟨_,_,b,_,xs,x,ys,y,e⟩ := hdr
  have vals : part (restrict Round.program.schema 0 (snapshot root)) (.field .now ·) base = .ok xs := x
  have dataOk : part (restrict Round.program.schema 0 (snapshot root)) Casting.expr data = .ok ys := y
  obtain ⟨a,_,am,a',rfl⟩ := part_cons vals
  obtain ⟨talk,_,_,a2,rfl⟩ := part_cons a'
  obtain ⟨loops,_,_,a3,rfl⟩ := part_cons a2
  obtain ⟨days,_,_,a4,rfl⟩ := part_cons a3
  obtain ⟨opt,z,_,z',rfl⟩ := part_cons a4
  obtain ⟨c,_,cn,c',rfl⟩ := part_cons dataOk
  obtain ⟨rules,_,_,c2,rfl⟩ := part_cons c'
  obtain ⟨roles,_,_,c3,rfl⟩ := part_cons c2
  obtain ⟨inc,w,_,w',rfl⟩ := part_cons c3
  have az : z = [] := Except.ok.inj z'.symm
  have cw : w = [] := Except.ok.inj w'.symm
  have am' := Except.ok.inj (am.symm.trans m)
  have cn' := Except.ok.inj (cn.symm.trans ds)
  subst z w a c
  cases e
  obtain ⟨h1,h2⟩ := json_fields (if b then Protocol.projectConfig (d.json s g) else .null)
    (Protocol.render (.key "模组" s.m)) (Protocol.render talk) (Protocol.render loops)
    (Protocol.render days) (Protocol.render opt) (Protocol.render (.many .seq dateT (d.ordered.map value)))
    (Protocol.render rules) (Protocol.render roles) (Protocol.render inc)
  simp only [Json.getObjValAs?,Json.getObjValD,List.cons_append,List.nil_append,h1,h2,Except.toOption,Option.getD_some]
  constructor
  · rw [Protocol.render]
    rfl
  · exact calendar_json _

theorem read_fields {j : Json} {h : Header} {m : String} {ds : List Date}
    (ok : readHeader j = .ok h) (hm : j.getObjValAs? String "m" = .ok m)
    (hd : j.getObjValAs? (List Date) "calendar" = .ok ds) :
    m = h.m ∧ h.calendar = ds.mergeSort (fun u v => u.1 ≤ v.1) := by
  simp only [readHeader,SlotBridge.bindOK] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [SlotBridge.bindOK,hm,hd,Pure.pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨_,_,_,rfl,_,rfl,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨rfl,rfl⟩

theorem agreement (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (dec : Decoded s g cap i d) :
    s.m = q.header.m ∧ q.header.calendar = (d.ordered.map display).mergeSort (fun u v => u.1 ≤ v.1) := by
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
  obtain ⟨hm,hd⟩ := first_fields init dec sent
  exact read_fields read hm hd

theorem read_back {ds : Make.Calendar} {ns : List Nat} {n : Nat} {x}
    (h : (n,x) ∈ byDate ds ns) :
    (byDate ds ns).lookup n = some x := by
  have src : ds.lookup n = some x := by
    obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp h
    obtain ⟨y,loc,eq⟩ := Option.map_eq_some'.mp hit
    cases eq
    exact loc
  unfold byDate at *
  induction ns with
  | nil => contradiction
  | cons a ns ih =>
    by_cases eq : n = a
    · subst a
      simp [List.filterMap_cons,src]
    cases loc : ds.lookup a with
    | none =>
      simp only [List.filterMap_cons,loc,Option.map_none] at h ⊢
      exact ih h
    | some y =>
      simp only [List.filterMap_cons,loc,Option.map_some] at h ⊢
      have tail := (List.mem_cons.mp h).resolve_left fun same => eq (Prod.mk.inj same).1
      simpa [List.lookup_cons,show (n == a) = false by simp [eq]] using ih tail

theorem scheduled (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (dec : Decoded s g cap i d) {n : Nat} {title note : String}
    (h : q.header.calendar.lookup n = some (title,note)) : Scheduled d n title := by
  have mem : (n,title,note) ∈ q.header.calendar := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]
  rw [(agreement cols init dec).2,List.mem_mergeSort] at mem
  obtain ⟨⟨a,b,c,k,p⟩,loc,eq⟩ := List.mem_map.mp mem
  simp only [display,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨c,k,p,read_back loc⟩

end Joint.ModuleSupport.Calendar

namespace Joint.ModuleSupport
open Rule Machine CastStage SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {v : Joint.View} {vs : Target} {t root : State}

theorem keep_from_header (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS")
    (dec : Decoded s g cap i d)
    (events : ∀ e ∈ (observed t q v).events, Scheduled d e.date e.code)
    (living : ∀ e ∈ (observed t q v).events, ∀ r, InBatch e r →
      ∀ a ∈ r.prior.living, a ∈ g.names ∨ a = "临时工？")
    (row : FullRow (observed t q v) s g d) :
    ObservationSupport g d (Session.observations q) :=
  keep_from_full cols init hit m (Calendar.agreement cols init dec).1 dec
    ⟨fun _ _ _ h => Calendar.scheduled cols init dec h,events,living⟩ row

end Joint.ModuleSupport
