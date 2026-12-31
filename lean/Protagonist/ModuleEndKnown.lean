import Protagonist.ModuleEndPlaced

/-! 初区一旦可读，读到的一定是同一制作、同一轮的真实坐标。
    未知初区仍由“已报告且未知”这一单向守卫处理。 -/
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


namespace InitialZone
variable {z : String} {snap : Snapshot} {lib : Library} {α : Type}

def found (g : Input) (s : State) (a : String) :=
  if a = "手下" then
    match s.now.lookup "henchman" with
    | some (.just (.key "区域" z)) => z
    | _ => "候场"
  else (g.roster.board.lookup a).getD "候场"

theorem assigned (same : Chosen g s a z) : found g s a = z := by
  unfold Chosen at same
  unfold found
  split at same <;> simp_all only [↓reduceIte,same,Option.getD_some]

theorem locate_initial (h : During root vis.seat t s u pre b tail xs)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : vis.seat ∈ who)
    (rest : Reach Round.program t x) (other : q.header.m ≠ "FS")
    (mem : a ∈ d.ns) (read : (observed x q vis).initialArea (loopN t) a = some z) :
    found g t a = z := by
  have same : found g t a = found g s a := by rw [found,found,hand_unchanged h init]
  rw [same]
  obtain ⟨p,_,zone⟩ := chosen dec init h.prev h.beginAt mem
  have known := assigned zone
  obtain ⟨o,_,first,post⟩ := h.first dec init rest other
  have temp : a ≠ "临时工？" := fun eq => (cast dec init).hidden
    (eq ▸ (CastWire.reordered dec).subset mem)
  unfold Context.initialArea at read
  split at read
  · cases read
    exact known.trans ((marked dec init mem (by decide) zone).1 rfl)
  · cases read
    exact known.trans ((marked dec init mem (by decide) zone).2 rfl)
  · contradiction
  · rw [first,Option.some_bind,post] at read
    exact assigned (reset_position h dec init seat read)

theorem far_empty (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    e.start.post.count "远方" "密" = 0 := by
  have b := h.board dec init
  obtain ⟨ws,actual,good⟩ := b.stock
  rw [b.sync.count _ _ _ actual]
  have none : V.key "位置" "远方" ∉ Invariant.entityPlaces u.now := by
    intro mem
    obtain ⟨x,m,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨c,inside,rfl⟩ := (Ledger.reachable_roster init.1 h.reach).listed _ m
    have same : some (V.key "位置" c) = some (.key "位置" "远方") := eq
    cases same
    exact (by decide +kernel : "远方" ∉ characterNames) inside
  have skip : ∀ x ∈ ws, x.1 ≠ ("远方","密") := by
    intro x m eq
    have only := (good.domain x m).2.2
    rw [eq] at only
    exact (by decide : "远方" ∉ boardNames) (only.resolve_left none).1
  clear actual good
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have no := skip x List.mem_cons_self
    simp only [Ledger.measure,List.map_cons,List.sum_cons,if_neg no,Nat.zero_add]
    exact ih (fun y m => skip y (List.mem_cons_of_mem _ m))

def witchKeys := ["BTX.R2","BTX+.R2","WM.R2","LL.R3"]

theorem witch_main (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (key : k ∈ witchKeys) {c : Context} {p : Panel}
    (active : actualY c (exactScope r g d) p = some k) : g.p.y ≠ "LL.R2" := by
  intro bad
  unfold actualY at active
  split at active
  · rename_i yes
    have wm := alternate_wm (g := g) (sides_actual dec init) (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp yes).1)
    obtain ⟨_,entry⟩ := (sides_actual dec init).main
    rw [wm,bad] at entry
    let test : V → Bool := fun
      | .pair (.key _ m) (.pair (.key _ k) _) => m != "WM" || k != "LL.R2"
      | _ => true
    have all : (Rule.Progress.items Constants.rules).all test := by decide +kernel
    exact Bool.false_ne_true (List.all_eq_true.mp all _ entry)
  · have eq : g.p.y = k := Option.some.inj active
    rw [← eq,bad] at key
    exact (by decide : "LL.R2" ∉ witchKeys) key

end InitialZone

end Joint.ModuleSupport.Delta
