import Rules.ZoneBack
import Rules.Pending
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem fixture_at {n} (mem : n ∈ program.nodes) (play : Playing n.key)
    (s : State) (full : Complete program.schema (snapshot s)) :
    ∃ k dest phase who owner, n = placeAt k dest phase who ∧ PointOwner s who owner := by
  obtain ⟨_,_,_,_,_,host,a,b,c⟩ := actual_order installed_verify full
  have m : n ∈ Progress.rows n.key := List.mem_filter.mpr ⟨mem,by simp⟩
  simp only [Playing,List.mem_cons,List.not_mem_nil,or_false] at play
  rcases play with h|h|h|h <;> rw [h] at m
  · change n ∈ [placeAt "后手放置" "放置0" "3" (seat "J")] at m
    exact ⟨_,_,_,_,_,List.mem_singleton.mp m,host⟩
  · change n ∈ [placeAt "放置0" "放置1" "3" Round.leader] at m
    exact ⟨_,_,_,_,_,List.mem_singleton.mp m,a⟩
  · change n ∈ [placeAt "放置1" "放置2" "3" (.call "G5.轮值" (.n 1))] at m
    exact ⟨_,_,_,_,_,List.mem_singleton.mp m,b⟩
  · change n ∈ [placeAt "放置2" "翻开" "4" (.call "G5.轮值" (.n 2))] at m
    exact ⟨_,_,_,_,_,List.mem_singleton.mp m,c⟩

theorem placing {s u n l xs ys} (full : Complete program.schema (snapshot s))
    (norm : normalize program s = .ok (some n)) (member : l ∈ n.labels)
    (exec : execute program s n l = .ok u) (play : Playing n.node.key)
    (old : Holds (snapshot s) xs) (new : Holds (snapshot u) ys) :
    Along saved (xs.map Token.value) (ys.map Token.value) := by
  obtain ⟨frame,_,mem,_,_,offer⟩ := normalized_offer norm
  obtain ⟨k,dest,ph,who,owner,which,chosen⟩ := fixture_at mem play s full
  rw [which] at offer
  have inDom := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr member)).2
  have links := actual_links installed_verify
  have view := visible_zones old zones_visible
  obtain ⟨left,right,bound,_,same,_⟩ :=
    chosen_inputs links.1 view (chosen frame.env) offer inDom
  obtain ⟨lib,value,run,now⟩ := placed_value exec bound links.2
    (by rw [which]; rfl) (by rw [which]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [which] at run
  have eq := Option.some.inj (now.symm.trans new)
  subst value
  exact along_weaken (place_along view same run) (fun _ _ => moved_saved)

set_option maxRecDepth 16000 in
theorem before_deal : program.nodes.all (fun n => Source.prior n "m" && Source.prior n "zones") = true :=
  by decide +kernel

theorem new_deal {s u n l xs ys m}
    (full : Complete program.schema (snapshot s)) (member : n.node ∈ program.nodes)
    (exec : execute program s n l = .ok u)
    (w : callsZone n.node 6 "G6.发牌" = true) (mode : s.now.lookup "m" = some m)
    (old : Holds (snapshot s) xs) (new : Holds (snapshot u) ys)
    (h : suit m (xs.map Token.value)) : Pack m players.reverse (ys.map Token.value) := by
  obtain ⟨_,patch⟩ := calls_zone w
  obtain ⟨env,_,bound,_⟩ := executed_event exec
  have req : Source.has n.node "zones" (expr "G6.发牌") = true := by
    apply List.any_eq_true.mpr
    exact ⟨_,patch,by decide +kernel⟩
  obtain ⟨mid,_,_,read,e,look⟩ := Source.committed full member exec bound req
  have seen := Option.some.inj (look.symm.trans new)
  rw [seen] at e
  obtain ⟨_,call⟩ := applied (s := Source.view mid) (env := env ++ n.env)
    (x := E.b true) (a := .b true) (wired_calls installed_verify).1 (by rw [E.b,eval.eq_1]; rfl)
  rw [expr,call] at e
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp before_deal _ member)
  have modeNow := Source.fields (k := "m") (t := scopeT) read (by decide +kernel) a mode
  have layout : Holds (Source.view mid) xs :=
    Source.fields (k := "zones") (t := seqT entryT) read (by decide +kernel) b old
  exact issue modeNow layout h.1 h.excluded e

end Rule.Zone
