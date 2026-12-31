import Protagonist.ModulePlacedImpact

/-! 311 读取 310 的整批值。逐项保留显露和公告的相等关系，再按原序拼接。 -/
namespace Joint.ModuleSupport.Delta.KeyImpact
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence Rule.Source Rule.Agree Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

structure Tail (x y : V) (n : Nat) : Prop where
  read : ∀ ⦃lib snap env e⦄, eval lib snap env e = .ok x →
    eval lib snap env (Event.afterCols n e) = .ok y
  path : ∀ {P ds}, InPath P (List.replicate n .right ++ ds) x → InPath P ds y

theorem tail_at (ts : List Ty) {x ty} (h : Typed x (ts.foldr Ty.pair ty)) :
    ∃ y, Typed y ty ∧ Tail x y ts.length := by
  induction ts generalizing x with
  | nil => exact ⟨x,h,fun _ _ _ _ p => p,fun p => p⟩
  | cons t ts ih =>
    obtain ⟨a,b,rfl,_,bt⟩ := typed_pair h
    obtain ⟨y,ok,tail⟩ := ih bt
    refine ⟨y,ok,⟨?_,?_⟩⟩
    · intro lib snap env e read
      have next : eval lib snap env e.second = .ok b := by rw [E.second,eval.eq_4,read];rfl
      rw [List.length_cons,Event.afterCols,List.range_succ_eq_map,List.foldl_cons,List.foldl_map]
      exact tail.read next
    · intro P ds path
      rw [List.length_cons,List.replicate_succ,List.cons_append] at path
      exact tail.path (path a b rfl)

abbrev later := [seqT placeT,seqT areaT,seqT cardT,Ty.nat,.bit,.bit,.bit,.bit,.bit,.bit,
   .opt eventT,.opt cardT,.opt Deal.seatT]
abbrev earlier := [seqT countT,seqT countT,seqT locT,Death.bagTy]
abbrev Actor := String × String
def exposure (p : Actor) : V := .pair (.key "卡" p.1) (.key "身份" p.2)
def posted (p : Actor) := KeyDeath.posted (p.1,p.2,false,false)
def notice (p : Actor) := KeyDeath.notice (p.1,p.2,false,false)

structure Item where
  value : V
  disclosures : List Actor
  announcements : List V
  actors : ∀ ⦃lib snap env e⦄, eval lib snap env e = .ok value →
    eval lib snap env (Event.col 4 e) =
      .ok (.many .seq (.pair cardT roleT) (disclosures.map exposure))
  reports : Tail value (.many .seq Deal.msgT announcements) 18
  record : ∀ p ∈ disclosures, InPath (fun u => Has (exposure p) u) revealSlot value
  public : ∀ p ∈ disclosures, posted p ∈ announcements
  decode : ∀ y z, V.pair y (.pair (.key "文本" "揭示") z) ∈ announcements →
    ∃ p ∈ disclosures, posted p = V.pair y (.pair (.key "文本" "揭示") z)

theorem single {x} (typed : Typed x Event.impactT) (ok : Related x) :
    ∃ i : Item, x = i.value := by
  obtain ⟨v,check,first⟩ := tail_at earlier
    (ty := .pair (seqT (.pair cardT roleT)) (later.foldr Ty.pair (seqT Deal.msgT))) typed
  obtain ⟨u,w,rfl,cu,_⟩ := typed_pair check
  obtain ⟨ys,rfl,all⟩ := typed_many cu
  obtain ⟨z,cz,second⟩ := tail_at (earlier ++ [seqT (.pair cardT roleT)] ++ later)
    (ty := seqT Deal.msgT) typed
  obtain ⟨zs,rfl,_⟩ := typed_many cz
  have out {lib snap env e} (run : eval lib snap env e = .ok x) :
      eval lib snap env (Event.col 4 e) = .ok (.many .seq (.pair cardT roleT) ys) := by
    change eval lib snap env (Event.col earlier.length e) = _;rw [Event.col,E.first,eval.eq_4,first.read run];rfl
  rcases ok with ⟨empty,quiet⟩|⟨a,b,hit,msg⟩
  · have eq : V.many .seq (.pair cardT roleT) ys = .many .seq (.pair cardT roleT) [] :=
      first.path (ds := [.left]) empty _ _ rfl
    cases eq
    refine ⟨⟨x,[],zs,fun _ _ _ _ h => out h,second,?_,?_,?_⟩,rfl⟩
    · simp
    · simp
    intro y z mem
    exact (second.path (ds := kindPath) quiet _ ⟨_,_,_,rfl,mem⟩ _ _ rfl _ _ rfl "文本" rfl).elim
  · have eq : V.many .seq (.pair cardT roleT) ys = Exposed a b :=
      first.path (ds := [.left]) hit _ _ rfl
    have items := (V.many.inj eq).2.2
    subst ys
    obtain ⟨u,v,eq',tu,tv⟩ := typed_pair (all _ (List.mem_cons_self ..))
    cases eq'
    obtain ⟨name,rfl⟩ := typed_key tu
    obtain ⟨role,rfl⟩ := typed_key tv
    have shown : V.many .seq Deal.msgT zs = Posted name role :=
      second.path (ds := []) (msg name role rfl rfl)
    have exactMsg := (V.many.inj shown).2.2
    subst zs
    refine ⟨⟨x,[(name,role)],_,fun _ _ _ _ h => out h,second,?_,?_,?_⟩,rfl⟩
    · intro p mem
      cases List.mem_singleton.mp mem
      unfold revealSlot at *
      simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,InPath] at hit ⊢
      intro _ _ e _ _ f _ _ g _ _ h _ _ k
      rw [hit _ _ e _ _ f _ _ g _ _ h _ _ k]
      exact ⟨_,_,_,rfl,List.mem_cons_self ..⟩
    · intro p mem;cases List.mem_singleton.mp mem; exact List.mem_cons_self ..
    · intro y z mem;exact ⟨_,List.mem_cons_self ..,(List.mem_singleton.mp mem).symm⟩


variable {xs : List Item}

def Stored (r : Row) (xs : List Item) : Prop :=
  r.lookup "eventBatch" = some (.many .seq Event.impactT (xs.map Item.value))

theorem stored (init : Flow.beginGame program extra j = .ok root) (prev : Reach program root s)
    (full : Complete program.schema (snapshot s)) :
    ∃ xs, Stored s.now xs := by
  obtain ⟨_,held,path⟩ := reachableBatch init prev
  obtain ⟨_,look,typed⟩ := full.1 "eventBatch" _ rfl
  change s.now.lookup "eventBatch" = _ at look
  rw [held] at look; cases look
  obtain ⟨ys,eq,types⟩ := typed_many typed
  subst_vars
  have ok : ∀ x ∈ ys, Related x := fun x m => path x ⟨_,_,_,rfl,m⟩
  have shape : ∃ xs : List Item, ys = xs.map Item.value := by
    clear held path typed
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons y ys ih =>
      obtain ⟨i,rfl⟩ := single (types y (List.mem_cons_self ..)) (ok y (List.mem_cons_self ..))
      obtain ⟨xs,rfl⟩ := ih (fun _ h => types _ (List.mem_cons_of_mem _ h))
        (fun _ h => ok _ (List.mem_cons_of_mem _ h))
      exact ⟨i::xs,rfl⟩
  obtain ⟨xs,rfl⟩ := shape
  exact ⟨xs,held⟩

theorem moved (h : FromStep s n l ms env mid raw old post wire)
    (stable : Rule.Source.prior n.node "eventBatch" = true)
    (before : Stored s.now xs) : Stored (Rule.Source.view mid).now xs :=
  (visible_lookup (show grant program.schema 310 .now "eventBatch" =
    some (.many .seq Event.impactT) by decide +kernel) mid.now).trans ((h.frame stable).trans before)

def exposed (xs : List Item) := xs.flatMap Item.disclosures
def sent (xs : List Item) := xs.flatMap Item.announcements

theorem all_exposed (h : Stored snap.now xs) :
    eval lib snap env Event.revealList = .ok (.many .seq (.pair cardT roleT)
      ((exposed xs).map exposure)) := by
  rw [exposed,List.map_flatMap]
  apply flat_rows (field_now h)
  intro x m prev
  exact ⟨_,x.actors (by rw [v,eval.eq_2];rfl)⟩

theorem all_announcements (h : Stored snap.now xs) :
    eval lib snap env notices = .ok (.many .seq Deal.msgT (sent xs)) := by
  apply flat_rows (field_now h)
  intro x m prev
  exact ⟨_,x.reports.read (by rw [v,eval.eq_2];rfl)⟩

theorem posted_mem {p} (h : p ∈ exposed xs) : posted p ∈ sent xs := by
  obtain ⟨i,mem,hit⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨i,mem,i.public p hit⟩

theorem exposed_of {y z} (h : V.pair y (.pair (.key "文本" "揭示") z) ∈ sent xs) :
    ∃ p ∈ exposed xs, posted p = V.pair y (.pair (.key "文本" "揭示") z) := by
  obtain ⟨i,mem,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨p,here,eq⟩ := i.decode _ _ hit
  exact ⟨p,List.mem_flatMap.mpr ⟨i,mem,here⟩,eq⟩

def Frozen (s : State) (p : Actor) :=
  ∃ x ∈ Invariant.items s.now "eventBatch", InPath (fun u => Has (exposure p) u) revealSlot x

theorem frozen_at {p} (batch : Stored s.now xs) (m : p ∈ exposed xs) : Frozen s p := by
  obtain ⟨i,mem,hit⟩ := List.mem_flatMap.mp m
  exact ⟨i.value,by rw [Invariant.items,batch];exact List.mem_map_of_mem mem,i.record p hit⟩

end Joint.ModuleSupport.Delta.KeyImpact
