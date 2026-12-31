import Protagonist.ModuleWiden

/-! 原槽、预定项、来源三类坐标的共同赋值。完整制作中，面与日期
    都取出现下标零。部分制作取同一个值在扩张表中的首次出现。
    来源坐标始终复用选定的函数，不因遗忘重选。 -/
namespace Joint.ModuleSupport
open Rule CastStage SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {u : Assigned}
   {ds : Option Make.Calendar} {ex : Option Lean.Json}

def numbering (face : String → Nat) (date : Nat → Nat) (source : Value) : Value
  | ⟨'面'::'/'::name⟩ => toString (face ⟨name⟩)
  | ⟨'预'::'定'::'/'::n⟩ => toString (date ((String.mk n).toNat?.getD 0))
  | ⟨'守'::'卫'::[]⟩ => "1"
  | k => source k

def exactValue : Value → Value := numbering (fun _ => 0) (fun _ => 0)

def ordinal (p q : Scope) (host : String) :=
  match (choicesAt p host).head? with
  | none => 0
  | some r => (choicesAt q host).idxOf r

def stamp (ds : Make.Calendar) (q : Scope) (n : Nat) :=
  match ds.lookup n with
  | none => 0
  | some (title,_,k,a) => (items q n title).idxOf (Item.mk k a)

def newValue (s : Seed) (g : Input) (d : Digits) (q : Scope) :=
  numbering (ordinal (exactScope s g d) q) (stamp d.ordered q)

theorem exact_face (source : Value) (p : Scope) (a : String) : exactValue source (p.axis a).1 = toString (0:Nat) :=
  rfl

theorem exact_day (source : Value) (n : Nat) :
    exactValue source ("预定/" ++ toString n) = toString (0:Nat) := rfl

theorem numbered_day (source : Value) (p q : Scope) (ds : Make.Calendar) (n : Nat) :
    numbering (ordinal p q) (stamp ds q) source ("预定/" ++ toString n) =
      toString (stamp ds q n) := by
  change toString (stamp ds q ((toString n).toNat?.getD 0)) = _
  rw [decimal_index]; rfl

theorem to_partial (dec : Decoded s g cap i d) (ok : Casting.Valid (CastWire.expected s g d))
    (ask : Asked g d u ds ex) (source : Value) :
    let q := fromAddress s g d u ds ex
    Transfer (exactScope s g d) q (exactValue source) (newValue s g d q source) := by
  let p := exactScope s g d
  let q := fromAddress s g d u ds ex
  have wide := wider_at dec ok ask
  refine ⟨wide,rfl,fun _ => rfl,?_⟩
  intro a filled
  have actual : ∃ x, (p.options a).head? = some x := by
    cases old : p.options a with
    | nil => exact False.elim (filled old)
    | cons x _ => exact ⟨x,rfl⟩
  obtain ⟨x,hit⟩ := actual
  have atHead := List.head?_eq_getElem?.symm.trans hit
  have mem := List.mem_of_getElem? atHead
  have more := wide.choices a mem
  have read : newValue s g d q source (q.axis a).1 = toString ((q.options a).idxOf x) := by
    change toString (match (p.options a).head? with
      | none => 0
      | some r => (q.options a).idxOf r) = _
    rw [hit]
  refine ⟨x,number_index (i := 0) (List.length_pos_of_mem mem),?_,?_,?_⟩
  · rw [read]; exact number_index (List.idxOf_lt_length more)
  · rw [SlotAt,Scope.read,exact_face,decimal_index]
    exact atHead
  · rw [SlotAt,read,Scope.read,decimal_index]
    exact index_read more

private theorem calendar_member {xs : List (Nat × String × String)} {ys : Make.Calendar}
    {row : Nat × String × String × String × String}
    (choice : (Family.seq (xs.map (Make.dayChoices s g.names))).get i = some ys) (mem : row ∈ ys) :
    ∃ entry j, (Make.dayChoices s g.names entry).get j = some row := by
  induction xs generalizing ys i with
  | nil =>
    have eq := List.mem_singleton.mp (List.mem_of_getElem? choice)
    simp [eq] at mem
  | cons x xs ih =>
    simp only [List.map_cons,Family.seq,Family.map] at choice
    obtain ⟨⟨y,ys⟩,get,e⟩ := Option.map_eq_some'.mp choice
    cases e
    obtain ⟨first,tail,_⟩ := product_at get
    rcases List.mem_cons.mp mem with eq|more
    · subst row
      exact ⟨x,_,first⟩
    · exact ih tail more

def Scheduled (d : Digits) (n : Nat) (title : String) :=
  ∃ note key actor, d.ordered.lookup n = some (title,note,key,actor)

private theorem in_day {n : Nat} {title note k a : String}
    (dec : Decoded s g cap i d)
    (chosen : d.ordered.lookup n = some (title,note,k,a)) :
    k ∈ Make.events s.m title ∧
      a ∈ (if (Item.mk k "").crowd then Make.boards else g.names) := by
  have ordered : (n,title,note,k,a) ∈ d.ordered := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp chosen
    simp [eq]
  obtain ⟨t,_,hit⟩ := List.mem_filterMap.mp ordered
  obtain ⟨v,loc,eq⟩ := Option.map_eq_some'.mp hit
  cases eq
  have mem : (n,title,note,k,a) ∈ d.ds := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp loc
    simp [eq]
  obtain ⟨⟨date,label,desc⟩,j,atIndex⟩ :=
    calendar_member (s := s) (g := g) dec.2.2.2.2.1 mem
  obtain ⟨code,valid,actors⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atIndex)
  obtain ⟨actor,allowed,h⟩ := List.mem_map.mp actors
  simp only [Prod.mk.injEq] at h
  obtain ⟨_,rfl,_,rfl,rfl⟩ := h
  exact ⟨valid,allowed⟩

theorem on_date (dec : Decoded s g cap i d) (ask : Asked g d u ds ex)
    (source : Value) {n title} (existsDay : Scheduled d n title) :
    let q := fromAddress s g d u ds ex
    Nonempty (DayRead (exactScope s g d) q (exactValue source) (newValue s g d q source) n title) := by
  let p := exactScope s g d
  let q := fromAddress s g d u ds ex
  obtain ⟨note,k,a,chosen⟩ := existsDay
  let x : Item := ⟨k,a⟩
  have old : items p n title = [x] := by simp [items,p,exactScope,fromAddress,chosen,x]
  have allowed : x ∈ items q n title := by
    obtain ⟨valid,actor⟩ := in_day dec chosen
    have shapes : ds = none ∨ ds = some d.ordered := by cases ask <;> simp
    rcases shapes with rfl|rfl
    · exact List.mem_flatMap.mpr ⟨k,valid,List.mem_map.mpr ⟨a,actor,rfl⟩⟩
    · simp [items,q,fromAddress,chosen,x]
  have index : newValue s g d q source ("预定/" ++ toString n) = toString ((items q n title).idxOf x) := by
    rw [newValue,numbered_day,stamp,chosen]
  refine ⟨⟨x,?_,?_,?_,?_⟩⟩
  · rw [old];exact number_index (i := 0) (by simp)
  · rw [index];exact number_index (List.idxOf_lt_length allowed)
  · rw [old,readItem,exact_day,decimal_index];rfl
  · rw [index,readItem,decimal_index]
    exact index_read allowed

end Joint.ModuleSupport
