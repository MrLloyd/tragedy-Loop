import Rules.ProgressRoute
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def finalKeys := ["整组推理","决战准备","答题","判定"]
def Deducer (s : State) := ∃ xs p i u,
  s.now.lookup "letters" = some (Texts xs) ∧ (p,i) ∈ index ∧ xs[i]?.getD "" = "C" ∧
  s.now.lookup "eligible" = some u ∧ ¬Has (.key "席" p) u

def Claim (s : State) := ∃ u p, s.now.lookup "eligible" = some u ∧ Has (.key "席" p) u

def Locked (s : State) := ∀ k, s.pc = pcAt k → k ∈ finalKeys →
  Claim s ∧ (k = "整组推理" → Deducer s)

theorem claim_held {s} (claimed : Claim s) : ∀ t, s.now.lookup "eligible" ≠ some (.many .seq t []) := by
  obtain ⟨_,_,whereAt,_,_,_,eq,m⟩ := claimed
  intro t ne
  rw [eq,ne] at whereAt
  cases whereAt
  contradiction

theorem reasoning_slot {s env xs output}
    (letters : s.now.lookup "letters" = some (Texts xs))
    (guard : eval Round.program.library s env Round.cReasoning = .ok (.b true))
    (value : eval Round.program.library s env Round.eligibility = .ok output) :
    ∃ p i, (p,i) ∈ index ∧ xs[i]?.getD "" = "C" ∧ ¬Has (.key "席" p) output := by
  obtain ⟨_,test⟩ := checked_both guard
  obtain ⟨_,_,_,pre,start,item,h⟩ := any_witness test
  rw [Finale.indexed,eval.eq_1] at start
  cases start
  obtain ⟨p,i,key,rfl⟩ := index_mem item
  obtain ⟨letter,excluded⟩ := checked_both h
  let localEnv : Row := ("席与号", atSeat p i) :: ("累计." ++ "席与号", pre) :: env
  have card : eval Round.program.library s localEnv (v "席与号") = .ok (atSeat p i) :=
    by rw [v,eval.eq_2]; rfl
  obtain ⟨_,observed,c⟩ := equal_values letter
  unfold localEnv at card
  rw [letter_of card letters] at observed
  rw [txt,E.key,eval.eq_1] at c
  cases c
  refine ⟨p,i,key,(V.key.inj (Except.ok.inj observed)).2,?_⟩
  have projected : eval Round.program.library s localEnv (v "席与号").first = .ok (.key "席" p) :=
    by unfold localEnv; rw [E.first,eval.eq_4,card]; rfl
  have absent := Event.Evidence.flip_exact
    (b := Round.eligibility.has (v "席与号").first) (.inl rfl) excluded
  obtain ⟨u,found,noSeat⟩ := member_trace projected absent
  rw [Round.eligibility,unit_call qualify_links.1] at found value
  rw [value] at found
  cases found
  intro contradiction
  cases noSeat.mp contradiction

def voteRecord := E.cond Flow.x History.people Flow.locked
def endRecord := E.cond Round.isDuel Round.eligibility (f "eligible")
def preparing := every [empty Round.winNow,Round.isDuel,no Round.cReasoning]
def reasoning := both (empty Round.winNow) Round.cReasoning

def election (n : Node) (g : E) (k : String) :=
  k == "决战准备" && sameE g Flow.x && n.effect.pre.isEmpty &&
    Agree.containsWrite n.effect.patch "eligible" voteRecord

def admission (n : Node) (g : E) (k : String) :=
  n.point == 83 && n.effect.pre.isEmpty && Agree.containsWrite n.effect.patch "eligible" endRecord &&
  !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "letters" &&
  ((k == "决战准备" && sameE g preparing) || (k == "整组推理" && sameE g reasoning))

def carried (n : Node) (k : String) :=
  k != "整组推理" && finalKeys.contains n.key &&
    !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "eligible"

def finalTarget (n : Node) (g : E) : Target → Bool
  | .done => true
  | .nested => false
  | .jump k => !finalKeys.contains k || election n g k || admission n g k || carried n k

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem final_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => finalTarget n e.1 (target e.2))) = true := by decide +kernel

theorem kept_field {p s n l u k} (run : execute p s n l = .ok u)
    (safe : (!((n.node.effect.pre ++ n.node.effect.patch).map Prod.fst).contains k) = true) :
    u.now.lookup k = s.now.lookup k :=
  untouched run (fun h => by rw [List.contains_iff_mem.mpr h] at safe; cases safe)

theorem vote_lock {s n l u k g row} (run : execute Round.program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok row)
    (guard : eval Round.program.library (view n.node.point s) (row ++ n.env) g = .ok (.b true))
    (shape : election n.node g k = true) :
    Claim u ∧ (k = "整组推理" → Deducer u) := by
  simp only [election,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at shape
  obtain ⟨⟨⟨rfl,x⟩,single⟩,written⟩ := shape
  obtain ⟨value,e,h⟩ := simple_lookup run bound single (Agree.containsWrite_mem written)
  rw [sameE_eq x] at guard
  unfold view at guard
  rw [voteRecord,Death.eval_cond guard,if_pos rfl,History.people,klist,eval.eq_1] at e
  cases e
  exact ⟨⟨_,"0",h,_,_,_,rfl,List.mem_cons_self ..⟩,fun eq => False.elim
    ((by decide : "决战准备" ≠ "整组推理") eq)⟩

theorem end_lock {c first s n l u k g row}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s)
    (run : execute Round.program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok row)
    (guard : eval Round.program.library (view n.node.point s) (row ++ n.env) g = .ok (.b true))
    (shape : admission n.node g k = true) :
    Claim u ∧ (k = "整组推理" → Deducer u) := by
  simp only [admission,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff,
    Bool.not_eq_true] at shape
  obtain ⟨⟨⟨⟨pt,single⟩,written⟩,keep⟩,direction⟩ := shape
  obtain ⟨value,e,h⟩ := simple_lookup run bound single (Agree.containsWrite_mem written)
  rw [pt] at guard e
  have entered : eval Round.program.library (view 83 s) (row ++ n.env) Round.isDuel = .ok (.b true) := by
    rcases direction with ⟨_,a⟩|⟨_,b⟩
    · rw [sameE_eq a] at guard
      exact checked_each guard _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    · rw [sameE_eq b] at guard
      exact (checked_both (checked_both guard).2).1
  change eval Round.program.library (view 83 s) _ endRecord = _ at e
  rw [endRecord,Death.eval_cond entered,if_pos rfl] at e
  obtain ⟨p,member⟩ := reaches_qualified init reachable e
  refine ⟨⟨_,_,h,member⟩,?_⟩
  intro atC
  subst k
  rcases direction with ⟨bad,_⟩|⟨_,b⟩
  · exact False.elim ((by decide : "整组推理" ≠ "决战准备") bad)
  rw [sameE_eq b] at guard
  obtain ⟨xs,lh,_⟩ := (reachable_letters init reachable).2
  have visible : grant Round.program.schema 83 .now "letters" = some Finale.lettersT := by decide +kernel
  obtain ⟨owner,i,key,code,lacks⟩ := reasoning_slot ((window visible).trans lh) (checked_both guard).2 e
  exact ⟨xs,owner,i,value,(kept_field run keep).trans lh,key,code,h,lacks⟩

theorem locked_step {c first s l u prior}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt prior)
    (old : Locked s) (edge : step Round.program s l = .ok u) : Locked u := by
  intro k atKey final
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨frame,here,m,key,_,_⟩ := normalized_offer norm
  rw [pc] at here
  unfold pcAt at here
  rw [← Control.Work.run.inj (Control.Cursor.live.inj here).1] at key
  change n.node.key = prior at key
  obtain ⟨env,g,out,bind,mem,guardHit,land⟩ := Agree.taken_exit run
  rw [atKey,← (Control.Cursor.live.inj here).2] at land
  have arc : (⟨n.node.key,prompt n.node.offer,target out⟩ : Arc) ∈ Finale.roundGraph :=
    List.mem_flatMap.mpr ⟨n.node,m,List.mem_map.mpr ⟨(g,out),mem,rfl⟩⟩
  have dest := landed_at (Finale.round_flat _ arc) land
  have rule : finalTarget n.node g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp final_graph n.node m) (g,out) mem
  rw [dest] at rule
  simp only [finalTarget,List.contains_iff_mem.mpr final,Bool.not_true,Bool.false_or,Bool.or_eq_true] at rule
  rcases rule with (vote|endGate)|unchanged
  · exact vote_lock run bind guardHit vote
  · exact end_lock init reachable run bind guardHit endGate
  simp only [carried,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,key,Bool.not_eq_true] at unchanged
  obtain ⟨⟨ne,start⟩,fixed⟩ := unchanged
  obtain ⟨x,p,held,member⟩ := (old _ pc start).1
  exact ⟨⟨x,p,(kept_field run fixed).trans held,member⟩,fun e => False.elim (ne e)⟩

theorem locked_reach {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Locked s := by
  induction reachable with
  | initial =>
    intro k atKey key
    rw [(Finale.initial_control init).2] at atKey
    have e : "首队长" = k := congrArg Control.Frame.address (Control.Work.run.inj
      (Control.Cursor.live.inj atKey).1)
    subst k
    exact False.elim ((by decide : "首队长" ∉ finalKeys) key)
  | extend prior edge ih =>
    rcases (Finale.round_prefix init prior).2 with ⟨k,pc⟩|⟨w,ws,done⟩
    · exact locked_step init prior pc ih edge
    · obtain ⟨_,norm,_,_⟩ := edge_iff.mp edge
      obtain ⟨_,p,_⟩ := normalized_offer norm
      rw [done] at p
      contradiction

theorem eligible_reach {c first s k}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s)
    (pc : s.pc = pcAt k) (final : k ∈ finalKeys) :
    ∀ t, s.now.lookup "eligible" ≠ some (.many .seq t []) :=
  claim_held (locked_reach init reachable k pc final).1

end Rule.Progress
