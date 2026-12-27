import Rules.ZoneDeck
import Rules.ZoneRecord
import Rules.ZoneMatch
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

def recordBody := Event.Evidence.suffix program.library "G6.留证"
def recordRoot : Formula := ⟨"G6.留证","放置",playT,seqT witnessT,witness⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem record_actual : locate "G6.留证" program.library = some (recordRoot,recordBody) ∧
    CommonCall program.library recordBody "G6.落点" := ⟨rfl,rfl⟩

def Log (s : State) (entries : List V) :=
  s.now.lookup "placedAt" = some (.many .seq witnessT entries)

theorem log_of {s} (full : Complete program.schema (snapshot s)) : ∃ entries, Log s entries := by
  have g : grant program.schema 20 .now "placedAt" = some (.many .seq witnessT) := by decide +kernel
  obtain ⟨field,lookup,ty⟩ := permission g
  change Ty.many .seq witnessT = field.ty at ty
  obtain ⟨_,mode,t⟩ := full.1 _ _ lookup
  rw [←ty] at t
  obtain ⟨xs,rfl,_⟩ := typed_many t
  exact ⟨xs,mode⟩

theorem kept_at {s u n l xs prev who owner env left right places k dest ph}
    (exec : execute program s n l = .ok u) (which : n.node = placeAt k dest ph who)
    (log : Log s prev)
    (chosen : PointOwner s who owner)
    (bound : bindValues n.binding l.values = .ok (inputRows left right))
    (targets : eval program.library (restrict program.schema 20 (snapshot s)) env
      (.call "G6.落点" who) = .ok (.many .seq placeT places))
    (choice : Choice xs owner left right places) :
    Log u (prev ++ evidence left places) := by
  obtain ⟨val,run,now⟩ := simple_lookup (k := "placedAt") (x := .call "G6.留证" played)
    exec bound (by rw [which]; rfl)
    (by rw [which]; exact List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  rw [which] at run
  let snap := restrict program.schema 20 (snapshot s)
  have arg : eval program.library snap (inputRows left right ++ n.env) played =
      .ok (.pair (.many .seq instanceT left) (.many .seq placeT right)) := by
    simp [inputRows,played,Casting.v,E.pair,eval.eq_2,eval.eq_5,List.lookup_cons,need,
      Bind.bind,Except.bind,Binary.apply]
  have g : grant program.schema 20 .now "placedAt" = some (.many .seq witnessT) := by decide +kernel
  have old : snap.now.lookup "placedAt" = some (.many .seq witnessT prev) := by
    unfold snap
    rw [restrict,visible_lookup g]
    exact log
  rw [same_call record_actual.2 ((chosen env).trans (primary choice recordBody snap).symm)] at targets
  have got := recorded old targets
  change eval program.library snap _ _ = _ at run
  rw [eval.eq_9,record_actual.1,arg] at run
  have e : eval recordBody snap (playEnv left right) witness = .ok val := run
  rw [got] at e
  cases e
  exact now

theorem play_trace {s u n l xs ys prev} (full : Complete program.schema (snapshot s))
    (norm : normalize program s = .ok (some n)) (member : l ∈ n.labels)
    (exec : execute program s n l = .ok u) (play : Playing n.node.key)
    (old : Holds (snapshot s) xs) (new : Holds (snapshot u) ys) (log : Log s prev) :
    ∃ owner left right places, Choice xs owner left right places ∧
      Along (SentRow left right) (xs.map Token.value) (ys.map Token.value) ∧
      Log u (prev ++ evidence left places) ∧ (owner = "J" → n.node.key = "后手放置") := by
  obtain ⟨frame,_,mem,_,_,offer⟩ := normalized_offer norm
  obtain ⟨k,dest,ph,who,owner,which,chosen⟩ := fixture_at mem play s full
  rw [which] at offer
  have inDom := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr member)).2
  have links := actual_links installed_verify
  have view := visible_zones old zones_visible
  obtain ⟨left,right,places,bound,allowed,valid⟩ :=
    chosen_full links.1 view (chosen frame.env) offer inDom
  obtain ⟨lib,value,run,now⟩ := placed_value exec bound links.2
    (by rw [which]; rfl) (by rw [which]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [which] at run
  have eq := Option.some.inj (now.symm.trans new)
  subst value
  refine ⟨owner,left,right,places,valid,exact_row view valid.same run,
    kept_at exec which log chosen bound allowed valid,?_⟩
  intro host
  subst owner
  obtain ⟨a,b,c,nd,_,_,p,q,r⟩ := actual_order installed_verify full
  have m : n.node ∈ Progress.rows n.node.key := List.mem_filter.mpr ⟨mem,by simp⟩
  simp only [Playing,List.mem_cons,List.not_mem_nil,or_false] at play
  have nj := (List.nodup_cons.mp nd).1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nj
  have fail {x e} (diff : "J" ≠ x) (whoEq : who = e) (val : PointOwner s e x) : False := by
    subst who
    exact diff (V.key.inj (Except.ok.inj ((chosen []).symm.trans (val [])))).2
  rcases play with h|h|h|h
  · exact h
  · rw [h] at m
    change n.node ∈ [Progress.row "放置0" 0] at m
    rw [List.mem_singleton,which] at m
    have eq := congrArg Node.offer m
    exact False.elim (fail nj.1 (E.un.inj (Offer.matchRows.inj eq).1).2 p)
  · rw [h] at m
    change n.node ∈ [Progress.row "放置1" 0] at m
    rw [List.mem_singleton,which] at m
    have eq := congrArg Node.offer m
    exact False.elim (fail nj.2.1 (E.un.inj (Offer.matchRows.inj eq).1).2 q)
  · rw [h] at m
    change n.node ∈ [Progress.row "放置2" 0] at m
    rw [List.mem_singleton,which] at m
    have eq := congrArg Node.offer m
    exact False.elim (fail nj.2.2 (E.un.inj (Offer.matchRows.inj eq).1).2 r)

end Rule.Zone
