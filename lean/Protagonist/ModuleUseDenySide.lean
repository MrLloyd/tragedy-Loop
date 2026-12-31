import Protagonist.ModuleUseDenyFlags
import Protagonist.ModuleUseNinjaRead

/-! 201 拒绝消息的有效身份。只有 WM 可能改变仪表，WM 又没有双面或 AHR.R10。 -/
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

theorem unaffected (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (loaded : ∃ plan, Make.loadSlots seed.m plan = .ok g.p) (a : String)
    (level : seed.m = "AHR" → p'.meter = p.meter) :
    (exactScope seed g d).current p' a (Real.slot g d a) =
      (exactScope seed g d).current {p' with meter := p.meter} a (Real.slot g d a) := by
  by_cases yes : seed.m = "AHR"
  · rw [← level yes]
  have no : (exactScope seed g d).plan.x.contains "AHR.R10" = false := by
    exact Bool.eq_false_iff.mpr fun hit =>
      yes (opposite_only (Real.cast dec init) (List.contains_iff_mem.mp hit))
  have back : ((exactScope seed g d).face a (Real.slot g d a)).back = none := by
    have nat := (Real.cast dec init).native loaded a
    have base : (Real.slot g d a).back = none := by
      cases val : (Real.slot g d a).back with
      | none => rfl
      | some k => exact False.elim (yes (nat.2 k val).2)
    rw [Scope.face]
    split
    · rfl
    rw [Scope.initial]
    split <;> split <;> first | rfl | exact base
  simp only [Scope.current,Scope.dealt,no,Bool.false_and,back,Option.getD_none,ite_self]
  rfl

theorem stays_meter (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (read : ReadAt root t v.seat u s after n l ms env (snapshot s) raw old post wire m)
    (b : Board seed g d s.now p (Source.view (snapshot s)))
    (kind : u.kind = "拒绝") (point : n.node.point = 201)
    (mode : seed.m = "AHR") :
    after.now.lookup "meter" = s.now.lookup "meter" := by
  have written : ∃ x, ("meter",E.cond x refusalMeter (f "meter")) ∈ n.node.effect.patch ∧
        eval Round.program.library (Source.view (snapshot s)) env x = .ok (.b true) := by
    rcases deny_raw read.origin point read.inside (read.name.trans kind) with
      ⟨node,den,_⟩|⟨node,den,_⟩ <;> exact ⟨_,by rw [node];exact .head _,den⟩
  obtain ⟨x,write,den⟩ := written
  have mode' := mode_at dec init read.prev
  rw [mode] at mode'
  have test : eval Round.program.library (Source.view (snapshot s)) env (moduleIs "WM") =
      .ok (.b false) := by rw [moduleIs,E.eq,eval.eq_5,field_now mode',E.key,eval.eq_1]; simp [Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]
  obtain ⟨_,seen,_⟩ := b.full "meter" _ rfl
  obtain ⟨_,result,last⟩ := patch_at read.origin read.execute write
  rw [Death.eval_cond den,if_pos rfl,refusalMeter,Death.eval_cond test,if_neg (by decide),
    field_now (b.toTable.meter.trans seen)] at result
  cases result
  exact last.trans seen.symm


theorem deny_read (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env (snapshot s) raw old post wire m)
    (loaded : ∃ plan, Make.loadSlots seed.m plan = .ok g.p)
    (b : Board seed g d s.now (Received s v.seat) (Source.view (snapshot s)))
    (kind : u.kind = "拒绝") (point : n.node.point = 201) (a : String) :
    canDeny (exactScope seed g d) u.prior a (Real.slot g d a) =
      canDeny (exactScope seed g d) (Received s v.seat) a (Real.slot g d a) := by
  rcases prior_side dec init seat read with h|h <;> rw [h]
  have path := Reach.extend read.prev (edge_iff.mpr ⟨n,read.norm,read.lab,read.execute⟩)
  have y := Supplies.reachable init.1 path seat (intact_origin dec init)
  have z := Sites.reachable init.1 path seat (intact_origin dec init)
  have stable (k) (mem : k ∈ ["tokens","loc","settledLoc","dead","attached"]) :
      after.now.lookup k = s.now.lookup k := by
    apply Rule.Progress.kept_field read.execute
    have ok : ["tokens","loc","settledLoc","dead","attached"].all (Rule.Progress.stableField n.node) = true := by
      rcases reply_nodes read.origin.node point with eq|eq <;> rw [eq] <;> decide +kernel
    exact List.all_eq_true.mp ok _ mem
  have level (yes : seed.m = "AHR") : (Received after v.seat).meter = (Received s v.seat).meter := by
    rw [y.meter,b.sync.meter,gauge,gauge,stays_meter dec init read b kind point yes]
  let p' := {Received after v.seat with meter := (Received s v.seat).meter}
  have left : Supplies s.now p' := by
    refine ⟨fun a k xs eq => y.count a k xs ((stable _ (by decide)).trans eq),b.sync.meter,?_,y.positive⟩
    intro x
    exact (y.attached x).trans (by rw [hosts,hosts,Invariant.items,Invariant.items,stable "attached" (by decide)])
  have sites : Sites s.now p' := by
    refine ⟨?_,z.placeKeys,?_,z.dead_unique⟩
    · intro x y
      exact (z.places x y).trans (by simp only [Plot.ShownAt,Plot.shown,Invariant.items,
        stable "loc" (by decide), stable "settledLoc" (by decide)])
    · intro x
      exact (z.dead x).trans (by rw [Invariant.items,Invariant.items,stable "dead" (by decide)])
  have paid (k) : (Received after v.seat).count a k = (Received s v.seat).count a k := by
    obtain ⟨_,seen,_⟩ := b.stock
    exact (left.count a k _ seen).trans (b.sync.count a k _ seen).symm
  have ref : Fixed s.now s.now := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have eq := ref.current (a:=a) b.sync left b.sites sites b.stock b.stock (exactScope seed g d)
      (Real.slot g d a) (by change (Received after v.seat).uneasy a = _;simp only [Panel.uneasy,paid]) (fun _ => paid)
  have current := (unaffected dec init loaded a level).trans eq
  simp only [canDeny,Scope.ignores,current,Panel.uneasy,paid]


theorem denial (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (loaded : ∃ plan, Make.loadSlots seed.m plan = .ok g.p)
    (kind : u.kind = "拒绝") (point : n.node.point = 201) :
    Origins.IdentityOK (observed t q v) (exactScope seed g d) d u := by
  obtain ⟨rfl,b⟩ := direct_at dec init seat read (by rw [point];decide)
  obtain ⟨_,_,_,tr⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  have pc : s.pc = pcAt "拒绝判定" := by
    rw [tr.pc]
    rcases reply_nodes read.origin.node point with e|e <;> rw [e] <;> rfl
  obtain ⟨key,rest,first,lookup⟩ := active_ready init.1 read.prev pc
  have mem := Grant.actor dec init (sources init.1 read.prev pc _ lookup) first
  have args : m.args = [key.1] := by
    obtain ⟨vals,actual,seen⟩ : ∃ vals,
        eval Round.program.library (Source.view (snapshot s)) env
          (Deal.fields [Deal.text Friendly.actor]) = .ok vals ∧ Machine.keys "文本" vals = .ok m.args := by
      rcases deny_raw read.origin point read.inside (read.name.trans kind) with
        ⟨_,_,h⟩|⟨_,_,h⟩ <;> exact h
    simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,Deal.text,eval.eq_5,
      eval.eq_4,eval.eq_1,held_by lookup] at actual
    cases actual
    exact (Except.ok.inj seen).symm
  have msg : u.msg = ("拒绝",[key.1]) := by rw [← read.args,read.name,kind,args];rfl
  rw [Origins.IdentityOK,msg]
  refine ⟨_,by rw [Origins.slot_one b.cast mem];rfl,?_⟩
  exact (deny_read dec init seat read loaded b kind point key.1).trans
    (reply_flags dec init read.prev b mem lookup (denied_only init read point kind))


end Joint.ModuleSupport.Notice.Use
