import Protagonist.ModuleUseMimic
import Protagonist.ModuleEndActual

/-! 不改身份依赖的步内读点。声明可改阶段，轮末可更新失败记录，均不改变实际当前身份。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Delta
variable {v : Joint.View} {after : State}

def intactSites := [53,80,200,205,207,218]

def unchanged (n : Node) := ["loc","settledLoc","dead","meter","attached","tokens"].all
  (Rule.Progress.stableField n)

theorem unchanged_at : Round.program.nodes.all (fun n =>
    !intactSites.contains n.point || unchanged n) = true := by decide +kernel

theorem intact_fields (h : FromStep s n l ms env mid raw old post wire)
    (run : execute Round.program s n l = .ok t) (point : n.node.point ∈ intactSites) :
    Fixed s.now t.now ∧ t.now.lookup "tokens" = s.now.lookup "tokens" := by
  have ok := List.all_eq_true.mp unchanged_at _ h.node
  rw [List.contains_iff_mem.mpr point,Bool.not_true,Bool.false_or] at ok
  have kept (k) (mem : k ∈ ["loc","settledLoc","dead","meter","attached","tokens"]) :=
    Rule.Progress.kept_field run (k:=k) (List.all_eq_true.mp ok _ mem)
  exact ⟨⟨kept _ (by decide),kept _ (by decide),kept _ (by decide),kept _ (by decide),
    kept _ (by decide)⟩,kept _ (by decide)⟩

structure IntactRead (old after p : Panel) (c : Scope) : Prop where
  paid : ∀ a k, after.count a k = old.count a k
  left : ∀ a k, p.count a k = old.count a k
  live : ∀ a, p.live a = old.live a
  current : ∀ a x, c.current p a x = c.current old a x

theorem intact_step (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (point : n.node.point ∈ intactSites) :
    IntactRead (Received s v.seat) (Received after v.seat) u.prior (exactScope seed g d) := by
  obtain ⟨fixed,cells⟩ := intact_fields read.origin read.execute point
  have pre := read.prev
  have path := Reach.extend read.prev (edge_iff.mpr ⟨n,read.norm,read.lab,read.execute⟩)
  have left := reachable_stock init.1 pre
  have right := reachable_stock init.1 path
  have safe := intact_origin dec init
  have x := Supplies.reachable init.1 pre seat safe
  have y := Supplies.reachable init.1 path seat safe
  have f := Sites.reachable init.1 pre seat safe
  have k := Sites.reachable init.1 path seat safe
  have paid (a k) : (Received after v.seat).count a k = (Received s v.seat).count a k := by
    obtain ⟨_,seen,_⟩ := left
    rw [x.count _ _ _ seen,y.count _ _ _ (cells.trans seen)]
  rcases prior_side dec init seat read with eq|eq <;> rw [eq]
  · exact ⟨paid,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  · exact ⟨paid,paid,fun _ => (fixed.source f k).2.1,fun a _ => fixed.current x y f k left right
      _ _ (by simp only [Panel.uneasy,paid]) (fun _ => paid a)⟩

theorem plain_step (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (point : n.node.point ∈ intactSites)
    (kind : u.kind = "揭示") (nonFS : q.header.m ≠ "FS") (a : String) :
    screen seed g (observed t q v) u a = u.prior := by
  have paid := (intact_step dec init seat read point).paid "临时工？" "友"
  exact Disclosure.stays read.origin init.1 read.prev read.execute read.next seat read.mem
    kind (by omega) nonFS

end Joint.ModuleSupport.Notice.Use
