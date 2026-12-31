import Protagonist.ModulePlacedPhase
import Protagonist.ModuleDealt

/-! 后手放置的真实宽度、同时使用的两个序列及同一批转移。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

def jWidth (r : Row) :=
  if V.n (Invariant.nat r "day") ∈ Invariant.items r "keyDays" then 1 else 3

theorem width_actual {s lib m} (full : Complete program.schema (snapshot s))
    (size : eval lib (view 20 s) (ownEnv "J") (sizeFor (v "原主")) = .ok (.n m)) :
    m = jWidth s.now := by
  obtain ⟨_,day,u⟩ := full.1 "day" _ rfl
  obtain ⟨_,keys,t⟩ := full.1 "keyDays" _ rfl
  obtain ⟨d,rfl⟩ := typed_nat u
  obtain ⟨xs,rfl,_⟩ := typed_many t
  have curr := (window (key := "day") (pt := 20) (t := .nat) (by decide +kernel)).trans day
  have days := (window (key := "keyDays") (pt := 20) (t := .many .seq .nat)
    (by decide +kernel)).trans keys
  simp [sizeFor,ownEnv,Casting.v,both,isJ,seat,E.eq,E.key,E.b,E.n,E.has,no,f,eval,readAt,
    curr,days,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,
    Unary.apply] at size
  simp only [snapshot] at day keys; simp only [jWidth,Invariant.nat,Invariant.items,day,keys]
  split at size <;> rename_i h <;> cases size <;> simp [h]

theorem row_width {s env mode dom binding row left right}
    (full : Complete program.schema (snapshot s))
    (offer : bindOffer program.library (view 20 s) env (.matchRows (.one .seq (seat "J"))
      (.call "G6.张数" (seat "J")) (.call "G6.手牌" (seat "J")) (.call "G6.落点" (seat "J"))) =
      .ok (mode,dom,binding))
    (valid : row ∈ dom.enumerate) (bound : bindValues binding row = .ok (inputRows left right)) :
    right.length = jWidth s.now := by
  have links := actual_links Invariant.installed_verify
  have chosen : eval program.library (view 20 s) env (seat "J") = .ok (.key "席" "J") := by
    rw [seat,E.key,eval.eq_1];rfl
  obtain ⟨lm,sizeEq⟩ := applied links.1.2.2 chosen
  rw [bindOffer] at offer
  obtain ⟨_,_,k⟩ := ok_bind offer
  obtain ⟨_,_,k⟩ := ok_bind k
  obtain ⟨_,size,h⟩ := ok_bind k
  split at h <;> try contradiction
  rename_i m
  obtain ⟨_,a,h⟩ := ok_bind h
  split at h <;> try contradiction
  obtain ⟨_,b,h⟩ := ok_bind h
  split at h <;> try contradiction
  cases h
  have eq := width_actual full (sizeEq.symm.trans size)
  rw [Domain.enumerate] at valid
  obtain ⟨xs,cards,prod⟩ := List.mem_flatMap.mp valid
  obtain ⟨ys,items,rfl⟩ := List.mem_map.mp prod
  obtain ⟨ll,_⟩ := (mem_selections m _ _).mp cards
  obtain ⟨rl,_⟩ := (mem_injections m _ _ (nodup_uniq _)).mp items
  rw [←ll] at bound
  simp [bindValues,inputRows] at bound
  exact bound.2.2 ▸ (rl.trans eq)

theorem transit_norm {j root s t n l}
    (init : Flow.beginGame program extra j = .ok root) (prev : Reach program root s)
    (norm : normalize program s = .ok (some n)) (lab : l ∈ n.labels)
    (ran : execute program s n l = .ok t) :
    ∃ env g out, Transit s t l n env g out := by
  have edge := edge_iff.mpr ⟨n,norm,lab,ran⟩
  rcases (Finale.round_prefix init prev).2 with ⟨k,pc⟩|⟨_,_,done⟩
  · obtain ⟨gs,_,tail,_⟩ := resolve_necessary Invariant.installed_verify
      (Invariant.reachable_layout init prev).1 (normalized_at pc norm)
    obtain ⟨name,member,active⟩ := active_node gs
    obtain ⟨rows,guard,out,bound,mem,hit,land⟩ := Agree.taken_exit ran
    rw [tail] at land
    exact ⟨rows,guard,out,by rw [name]; exact pc,member,yes_eval active,edge,ran,bound,mem,hit,land⟩
  · simp [normalize,done] at norm

theorem placed_move {j root s t n l}
    (init : Flow.beginGame program extra j = .ok root) (prev : Reach program root s)
    (norm : normalize program s = .ok (some n)) (lab : l ∈ n.labels)
    (ran : execute program s n l = .ok t)
    (phase : s.now.lookup "phase" = some (.key "文本" "2")) :
    s.pc = pcAt "后手放置" ∧ t.pc = pcAt "放置0" ∧
    ∃ xs ys left right places lib,
      Rule.Deal.Evidence.Holds (snapshot s) xs ∧ Rule.Deal.Evidence.Holds (snapshot t) ys ∧
      Zone.Choice xs "J" left right places ∧
      Along (Zone.SentRow left right) (xs.map Token.value) (ys.map Token.value) ∧
      right.length = jWidth s.now ∧ Ledger.LiveLink lib ∧
      eval lib (view 20 s) (ownEnv "J") (targets (v "原主")) = .ok (.many .seq placeT places) := by
  obtain ⟨env,g,out,e⟩ := transit_norm init prev norm lab ran
  have key := phase_two init prev phase e.pc
  have m : n.node ∈ Progress.rows n.node.key := List.mem_filter.mpr ⟨e.mem,by simp⟩
  rw [key] at m
  change n.node ∈ [placeAt "后手放置" "放置0" "3" (seat "J")] at m
  have which := List.mem_singleton.mp m
  refine ⟨key ▸ e.pc,e.link ?_,?_⟩
  · have leaving := e.entry
    rw [which] at leaving
    change (g,out) ∈ [_] at leaving
    have eq := List.mem_singleton.mp leaving
    rw [(Prod.mk.inj eq).2];rfl
  have full := (Invariant.reachable_layout init prev).1
  obtain ⟨xs,hx⟩ := actual_zones zones_layout full
  obtain ⟨ys,hy⟩ := actual_zones zones_layout (step_complete full e.raw)
  obtain ⟨frame,_,_,_,_,offer⟩ := normalized_offer norm
  rw [which] at offer
  have inDom := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr lab)).2
  have links := actual_links Invariant.installed_verify
  have held := visible_zones hx zones_visible
  have chosen : eval program.library (view 20 s) frame.env (seat "J") = .ok (.key "席" "J") := by
    rw [seat,E.key,eval.eq_1];rfl
  obtain ⟨left,right,places,bound,allowed,valid⟩ := Zone.chosen_full links.1 held chosen offer inDom
  obtain ⟨lib,value,run,now⟩ := placed_value ran bound links.2
    (by rw [which];rfl) (by rw [which];exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [which] at run
  have eq := Option.some.inj (now.symm.trans hy)
  subst value
  obtain ⟨d,lib',found,arg,body⟩ := links.1.2.1
  have link : Ledger.LiveLink lib' := by
    have h : lib' = Rule.Event.Evidence.suffix program.library "G6.落点" := by
      rw [Rule.Event.Evidence.suffix,found]
      rfl
    rw [h]; exact ⟨_,_,rfl,rfl,rfl⟩
  have targetEq : eval program.library (view 20 s) frame.env (.call "G6.落点" (seat "J")) =
      eval lib' (view 20 s) (ownEnv "J") (targets (v "原主")) := by
    rw [eval.eq_9,chosen,found,ownEnv,←body,←arg];rfl
  exact ⟨xs,ys,left,right,places,lib',hx,hy,valid,Zone.exact_row held valid.same run,
    row_width full offer inDom bound,link,targetEq.symm.trans allowed⟩

end Joint.ModuleSupport.Delta
