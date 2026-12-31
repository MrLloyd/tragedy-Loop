import Protagonist.PlotForce

/-! 死时反应与布道者。无论经自动收支还是先联选再提交，增量都投向角色。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round Rule.Event.Evidence
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

theorem nonBoard_request {z lib s env plus a k n test} (ok : z ∈ boardNames)
    (issue : eval lib s env (Stock.request a k n test) = .ok plus) : ¬ Adds z plus := by
  intro pos
  rcases Event.Bound.cond_result issue with add|zero
  · exact not_card ok (adds_at pos add)
  · exact void zero pos.choose_spec

theorem nonBoard_reactive {z lib s env plus} (ok : z ∈ boardNames)
    (issue : eval lib s env Dusk.reactive = .ok plus) : ¬ Adds z plus := by
  rintro ⟨n,m⟩
  obtain ⟨_,_,_,_,_,_,e,hit⟩ := flat_member issue m
  obtain ⟨_,_,_,_,_,_,pair,seen⟩ := flat_member e hit
  rcases Agree.from_cat pair seen with ⟨_,add,m⟩|⟨_,add,m⟩ <;>
    exact nonBoard_request ok add ⟨n,m⟩

def NoSermon (z : String) (x : V) :=
  ∃ head plus, x = .pair head plus ∧ ¬ Adds z plus

theorem nonBoard_sermons {z lib s env rows} (ok : z ∈ boardNames)
    (issue : eval lib s env Dusk.preacherOptions = .ok rows) :
    Rule.Source.InPath (NoSermon z) [.each,.each] rows := by
  apply Rule.Source.product_tagged (path:=[]) _ issue
  intro groups e
  obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected e
  rintro y ⟨_,_,_,eq,mem⟩
  cases eq
  obtain ⟨_,_,_,body⟩ := back y mem
  intro x choice
  rw [Rule.Joint.optionalEmpty,eval.eq_7] at body
  obtain ⟨_,src,cond⟩ := ok_bind body
  rcases Event.Bound.cond_result cond with fallback|used
  · obtain ⟨_,_,_,empty,rfl⟩ := Agree.pair_run (Agree.one_run fallback choice)
    exact ⟨_,_,rfl,fun add => void empty add.choose_spec⟩
  · rw [v,eval.eq_2] at used
    cases used
    rw [collect] at src
    obtain ⟨_,_,_,_,_,_,item,hit⟩ := flat_member src choice
    obtain ⟨_,_,_,add,rfl⟩ := Agree.pair_run (Agree.one_run item hit)
    exact ⟨_,_,rfl,fun inc => not_card ok (adds_at inc add)⟩

def priest := pureDef "AHR.I6/选择" (Rule.Joint.tableT (seqT countT)) Dusk.preacherOptions
def reaction := pureDef "G4.死时增" (seqT countT) Dusk.reactive

theorem nonBoard_preacher {z s env plus} (ok : z ∈ boardNames)
    (issue : eval program.library s env Dusk.sermonAdds = .ok plus) : ¬ Adds z plus := by
  rintro ⟨n,m⟩
  have site : locate priest.key program.library = some (priest,suffix program.library priest.key) := rfl
  obtain ⟨_,item,_,_,e,seen,col,hit⟩ := flat_member issue m
  unfold Dusk.sermon Rule.Joint.selected at e
  rcases Agree.picked (t:=seqT countT) e with rfl | ⟨_,p,q⟩
  · obtain ⟨_,_,_,eq,no⟩ := seen
    cases eq
    exact List.not_mem_nil no
  obtain ⟨_,_,call,found,_⟩ := Agree.kept p q
  obtain ⟨_,_,r⟩ := Event.Bound.call_result site call
  obtain ⟨_,_,rfl,no⟩ := nonBoard_sermons ok r _ found item seen
  rw [E.second,eval.eq_4,v,eval.eq_2] at col
  cases col
  exact no ⟨n,hit⟩

theorem nonBoard_death {z s env plus extra} (ok : z ∈ boardNames)
    (kind : extra = Stock.noCounts ∨ extra = Dusk.sermonAdds)
    (issue : eval program.library s env ((expr "G4.死时增").cat extra) = .ok plus) :
    ¬ Adds z plus := by
  rintro ⟨n,m⟩
  rcases Agree.from_cat issue m with ⟨_,call,seen⟩ | ⟨_,col,hit⟩
  · have site : locate reaction.key program.library =
      some (reaction,suffix program.library reaction.key) := rfl
    obtain ⟨_,_,r⟩ := Event.Bound.call_result site call
    exact nonBoard_reactive ok r ⟨n,seen⟩
  · rcases kind with rfl|rfl
    · exact void col hit
    · exact nonBoard_preacher ok col ⟨n,hit⟩

def deathPoints : List Nat := [109,216,222,503,510,312]
def priestPosts := triggers.map (fun r => r.1 ++ "提交")
def automaticAdds := (expr "G4.死时增").cat Stock.noCounts
def otherAdds := (expr "G4.死时增").cat Dusk.sermonAdds

def postShape (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => !priestPosts.contains k || Rule.Source.has n "adds" otherAdds
  | _ => true

def triggerShape (n : Node) :=
  (!(Rule.Ledger.settlement n && deathPoints.contains n.point) ||
    Agree.containsWrite n.effect.pre "adds" automaticAdds ||
    (priestPosts.contains n.key && Rule.Source.prior n "adds")) &&
  n.effect.exits.all (fun p => postShape n (target p.2))

theorem triggerGraph : program.nodes.all triggerShape = true := by decide +kernel

theorem priest_excluded {c first t z plus k} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first t) (ok : z ∈ boardNames)
    (dest : t.pc = pcAt k) (key : k ∈ priestPosts)
    (write : t.now.lookup "adds" = some plus) : ¬ Adds z plus := by
  cases reach with
  | initial =>
    have eq := same_pc (dest.symm.trans (Finale.initial_control init).2)
    exact False.elim ((by decide : "首队长" ∉ priestPosts) (eq ▸ key))
  | @extend s t l prev edge =>
    obtain ⟨n,env,g,out,e⟩ := transit verified init prev edge
    have path := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp triggerGraph _ e.mem)).2 (g,out) e.entry
    rw [e.jump dest] at path
    simp only [postShape,List.contains_iff_mem.mpr key,Bool.not_true,Bool.false_or] at path
    obtain ⟨_,_,_,_,add,look⟩ := Rule.Source.committed (Invariant.reachable_layout init prev).1
      e.mem e.run e.bound path
    rw [write] at look
    cases look
    exact nonBoard_death ok (.inr rfl) add

theorem Rises.not_death {c first s t l n env g out z}
    (h : Rises s t z) (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s)
    (e : Transit s t l n env g out) (ok : z ∈ boardNames) : n.node.point ∉ deathPoints := by
  intro pt
  obtain ⟨sale,_,_,_,_,d,read,add⟩ := h.at_write e (Invariant.reachable_layout init reach).1
  have path := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triggerGraph _ e.mem)).1
  simp only [sale,List.contains_iff_mem.mpr pt,Bool.true_and,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at path
  rcases path with auto | ⟨key,prior⟩
  · obtain ⟨_,value,inside⟩ := written_eval d.first (Agree.containsWrite_mem auto)
    have col := install_present d.installed inside
    rw [read] at col
    cases col
    exact nonBoard_death ok (.inl rfl) value add
  · exact priest_excluded verified init reach ok e.pc key ((d.priorField _ prior).symm.trans read) add

end Joint.Plot
