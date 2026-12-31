import Protagonist.ModuleDeltaLines

/-! F4 实际两侧公开表的前三格。日、轮直接取该侧自然数十进制，
    阶段沿该侧文字原值。返回同一 lib、snap 和 env 上的余表求值。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Casting Rule.Deal.Evidence Origin
set_option maxRecDepth 19000
set_option maxHeartbeats 1400000

def dropOne : E → E
  | .bin .append _ tail => tail
  | x => x
def rest (w : Rule.View) := dropOne (dropOne (dropOne (History.panel w)))
def front (w : Rule.View) (label key : String) :=
  History.cell [txt label] [Deal.text (.field w key)]
def mode (w : Rule.View) := History.cell [txt "阶段"] [.field w "phase"]

def Time (r : Row) (cycle day : Nat) (phase : String) :=
  r.lookup "loop" = some (.n cycle) ∧ r.lookup "day" = some (.n day) ∧
  r.lookup "phase" = some (.key "文本" phase)

theorem covers_time {r : Row} (full : Rule.Space.Safety.Covers Round.program.schema r) :
    ∃ cycle day phase, Time r cycle day phase := by
  obtain ⟨_,l,t⟩ := full "loop" _ rfl
  obtain ⟨_,d,u⟩ := full "day" _ rfl
  obtain ⟨_,p,v⟩ := full "phase" _ rfl
  obtain ⟨a,rfl⟩ := typed_nat t
  obtain ⟨b,rfl⟩ := typed_nat u
  obtain ⟨c,rfl⟩ := typed_key v
  exact ⟨_,_,_,l,d,p⟩

theorem Time.unique {r c d p a b f}
    (x : Time r c d p) (y : Time r a b f) : c = a ∧ d = b ∧ p = f := by
  have eq := fun {k : String} {u v : V} (a : r.lookup k = some u) (b : r.lookup k = some v) =>
    Option.some.inj (a.symm.trans b)
  exact ⟨V.n.inj (eq x.1 y.1),V.n.inj (eq x.2.1 y.2.1),(V.key.inj (eq x.2.2 y.2.2)).2⟩

theorem text_cell {lib s env e value} (label : String)
    (read : eval lib s env e = .ok (.key "文本" value)) :
    eval lib s env (History.cell [txt label] [e]) = .ok (table [([label],[value])]) := by
  have fields : eval lib s env (Deal.fields [e]) = .ok (words [value]) := by
    rw [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,eval.eq_5,
      eval.eq_4,read,eval.eq_1]
    rfl
  rw [History.cell,E.one,E.pair,eval.eq_4,eval.eq_5,word_one,fields]
  rfl

theorem peel {lib s env expr tail v kind t xs}
    (first : eval lib s env expr = .ok (table [v]))
    (run : eval lib s env (expr.cat tail) = .ok (.many kind t (xs.map cell))) :
    ∃ more k ty, xs = v :: more ∧ eval lib s env tail = .ok (.many k ty (more.map cell)) := by
  rw [E.cat,eval.eq_5,first] at run
  obtain ⟨_,a,b⟩ := ok_bind run
  cases a
  obtain ⟨out,c,row⟩ := ok_bind b
  cases out <;> try contradiction
  rename_i k ty more
  have eq : cell v :: more = xs.map cell := (V.many.inj (Except.ok.inj row)).2.2
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨head,h⟩ := List.cons.inj eq
    have z := V.pair.inj head
    have same : x = v := Prod.ext (words_inj z.1.symm) (words_inj z.2.symm)
    exact ⟨xs,k,ty,congrArg (· :: xs) same,h ▸ c⟩

def side (s : Snapshot) (w : Rule.View) :=
  match w with
  | .frozen => s.frozen
  | _ => s.now

theorem panel_field {s w k u t} (avail : w ≠ Rule.View.past)
    (grant : Rule.grant Round.program.schema 310 w k = some t)
    (hit : (side s w).lookup k = some u) (lib : Library) :
    eval lib (Source.view s) unitEnv (.field w k) = .ok u := by
  rw [eval.eq_3,Source.view,restrict]
  cases w <;> try contradiction
  all_goals simp only [side] at hit;rw [readAt,visible_lookup grant,hit];rfl

theorem top {snap w xs c d p} (avail : w ≠ Rule.View.past)
    (h : Display snap w xs) (ready : Time (side snap w) c d p) :
    ∃ lib more k ty,
      xs = (["轮"],[toString c])::(["日"],[toString d])::(["阶段"],[p])::more ∧
      eval lib (Source.view snap) unitEnv (rest w) = .ok (.many k ty (more.map cell)) := by
  obtain ⟨lib,e⟩ := h
  have cycleG : grant Round.program.schema 310 w "loop" = some .nat := by
    cases w <;> first | rfl | contradiction
  have dayG : grant Round.program.schema 310 w "day" = some .nat := by
    cases w <;> first | rfl | contradiction
  have phaseG : grant Round.program.schema 310 w "phase" = some Casting.textT := by
    cases w <;> first | rfl | contradiction
  have a : eval lib (Source.view snap) unitEnv (front w "轮" "loop") =
      .ok (table [(["轮"],[toString c])]) :=
    text_cell "轮" (Death.eval_at_un .text (panel_field avail cycleG ready.1 lib))
  have b : eval lib (Source.view snap) unitEnv (front w "日" "day") =
      .ok (table [(["日"],[toString d])]) :=
    text_cell "日" (Death.eval_at_un .text (panel_field avail dayG ready.2.1 lib))
  have f : eval lib (Source.view snap) unitEnv (mode w) = .ok (table [(["阶段"],[p])]) :=
    text_cell "阶段" (panel_field avail phaseG ready.2.2 lib)
  change eval _ _ _ ((front w "轮" "loop").cat ((front w "日" "day").cat ((mode w).cat (rest w)))) = _ at e
  obtain ⟨_,_,_,rfl,i⟩ := peel a e
  obtain ⟨_,_,_,rfl,j⟩ := peel b i
  obtain ⟨_,_,_,rfl,m⟩ := peel f j
  exact ⟨lib,_,_,_,rfl,m⟩

end Joint.ModuleSupport.Delta
