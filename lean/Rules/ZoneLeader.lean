import Rules.DealSafetyReach
import Rules.ProgressCult
import Rules.EventSourceWrite
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

def heroes := ["0","1","2"]
def leads (s : State) := ∃ p ∈ heroes, s.now.lookup "leader" = some (.just (.key "席" p))
def appointed (s : State) := s.pc = pcAt "首队长" ∨ leads s
def initial := E.call "G5.首队长" Flow.x
def switched := expr "G5.交替"

theorem picked_leader {lib s env m d b l}
    (offer : bindOffer lib s env (.select History.people History.people) = .ok (m,d,b))
    (input : l ∈ d.enumerate) :
    ∃ p ∈ heroes, bindValues b l = .ok [("输入",.key "席" p)] := by
  rw [bindOffer,History.people,klist,eval.eq_1] at offer
  cases offer
  change l ∈ (heroes.map (V.key "席")).map (fun v => [v]) at input
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp input
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,h,rfl⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem initial_eval (s p env) :
    eval program.library s (("输入",.key "席" p)::env) initial = .ok (.just (.key "席" p)) := by
  have linked : Linked program.library "G5.首队长" "队长" (.un .just (v "队长")) := ⟨_,_,rfl,rfl,rfl⟩
  have h : eval program.library s (("输入",.key "席" p)::env) Flow.x = .ok (.key "席" p) := by
    rw [Flow.x,v,eval.eq_2]; rfl
  obtain ⟨_,eq⟩ := applied linked h
  rw [initial,eq,eval.eq_4,v,eval.eq_2]
  rfl

theorem viewed {s p} (e : s.now.lookup "leader" = some (.just (.key "席" p)))
    (lib : Library) (env : Row) :
    eval lib s env (Casting.get (f "leader") (seat "0")) = .ok (.key "席" p) := by
  rw [Casting.get,eval.eq_5,field_now e,seat,E.key,eval.eq_1]
  rfl

def offset (p : String) (i : Nat) := V.key "席" (toString ((p.toNat?.getD 0 + i) % 3))

theorem parse0 : "0".toNat? = some 0 := by
  unfold String.toNat? String.isNat String.all String.any String.foldl
  rw [String.anyAux, String.foldlAux]
  simp only [show (0 : String.Pos) < "0".endPos from by decide, ↓reduceDIte]
  rw [String.anyAux, String.foldlAux]
  rfl

theorem parse1 : "1".toNat? = some 1 := by
  unfold String.toNat? String.isNat String.all String.any String.foldl
  rw [String.anyAux, String.foldlAux]
  simp only [show (0 : String.Pos) < "1".endPos from by decide, ↓reduceDIte]
  rw [String.anyAux, String.foldlAux]
  rfl

theorem parse2 : "2".toNat? = some 2 := by
  unfold String.toNat? String.isNat String.all String.any String.foldl
  rw [String.anyAux, String.foldlAux]
  simp only [show (0 : String.Pos) < "2".endPos from by decide, ↓reduceDIte]
  rw [String.anyAux, String.foldlAux]
  rfl

theorem rotated {s p i} (e : s.now.lookup "leader" = some (.just (.key "席" p)))
    (hp : p ∈ heroes) (hi : i ∈ [0,1,2]) (lib : Library) :
    eval lib s [("偏移",.n i)] rotate = .ok (offset p i) := by
  have read : ∀ env, eval lib s env (Casting.get (f "leader") (seat "0")) = .ok (.key "席" p) := viewed e lib
  unfold Casting.get seat E.key at read
  simp only [heroes,List.mem_cons,List.not_mem_nil,or_false] at hp hi
  rcases hp with rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;>
    simp [rotate,Casting.get,E.eq,E.n,E.key,klist,seat,v,eval.eq_1,eval.eq_2,eval.eq_5,
      eval.eq_6,read,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Binary.apply,offset,parse0,parse1,parse2] <;> rfl

theorem turn {s p i} (e : s.now.lookup "leader" = some (.just (.key "席" p)))
    (hp : p ∈ heroes) (hi : i ∈ [0,1,2]) {lib env}
    (link : Linked lib "G5.轮值" "偏移" rotate) :
    eval lib s env (.call "G5.轮值" (.n i)) = .ok (offset p i) := by
  obtain ⟨_,eq⟩ := applied (s := s) (env := env) (x := .n i) (a := .n i) link
    (by rw [E.n,eval.eq_1]; rfl)
  exact eq.trans (rotated e hp hi _)

theorem player {s i q} (start : leads s) (hi : i ∈ [0,1,2])
    (owner : PointOwner s (.call "G5.轮值" (.n i)) q) :
    Invariant.leader s.now i = .key "席" q := by
  obtain ⟨p,hp,e⟩ := start
  have grant : grant program.schema 20 .now "leader" = some (.opt Deal.seatT) := by decide +kernel
  have seen : (restrict program.schema 20 (snapshot s)).now.lookup "leader" = some (.just (.key "席" p)) := by
    rw [restrict,visible_lookup grant]; exact e
  have actual := owner []
  rw [turn seen hp hi ⟨_,_,rfl,rfl,rfl⟩] at actual
  rw [Invariant.leader,e]
  exact Except.ok.inj actual

theorem switch_eval {s p env} (e : s.now.lookup "leader" = some (.just (.key "席" p)))
    (hp : p ∈ heroes) :
    ∃ q ∈ heroes, eval program.library s env switched = .ok (.just (.key "席" q)) := by
  have link : Linked program.library "G5.交替" "_单位" (.un .just (.call "G5.轮值" (.n 1))) :=
    ⟨_,_,rfl,rfl,rfl⟩
  refine ⟨toString ((p.toNat?.getD 0 + 1) % 3),?_,?_⟩
  · simp only [heroes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> simp only [parse0,parse1,parse2] <;> decide +kernel
  rw [switched,Progress.unit_call link,eval.eq_4,turn e hp (by decide : 1 ∈ [0,1,2]) ⟨_,_,rfl,rfl,rfl⟩]
  rfl

def other (n : Node) := n.key == "首队长" ||
  (Source.prior n "leader" && (Source.has n "leader" switched ||
    !(n.effect.patch.map Prod.fst).contains "leader"))

theorem others : program.nodes.all other = true := by decide +kernel

theorem appointed_step {s u l} (full : Complete program.schema (snapshot s))
    (start : appointed s) (edge : step program s l = .ok u) : leads u := by
  obtain ⟨n,norm,valid,exec⟩ := edge_iff.mp edge
  obtain ⟨f,pc,mem,k,_,offer⟩ := normalized_offer norm
  by_cases here : n.node.key = "首队长"
  · have found : n.node ∈ Progress.rows "首队长" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr here⟩
    change n.node ∈ [Progress.row "首队长" 0] at found
    have eq := List.mem_singleton.mp found
    have want : n.node.offer = .select History.people History.people := by rw [eq]; rfl
    rw [want] at offer
    have inDom := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
      ((accepts_iff _ _).mpr valid)).2
    obtain ⟨p,hp,bound⟩ := picked_leader offer inDom
    obtain ⟨val,e,now⟩ := simple_lookup (x := initial) (k := "leader") exec bound
      (by rw [eq]; rfl) (by rw [eq]; exact List.mem_cons_self ..)
    rw [List.singleton_append,initial_eval] at e
    cases e
    exact ⟨p,hp,now⟩
  have prior : leads s := start.resolve_left (by
    intro first
    rw [first] at pc
    have name := congrArg Control.Frame.address
      (Control.Work.run.inj (Control.Cursor.live.inj pc).1)
    exact here (k.trans name.symm))
  obtain ⟨p,hp,look⟩ := prior
  have check := List.all_eq_true.mp others _ mem
  simp only [other,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,here,false_or] at check
  rcases check with ⟨pre,written|unchanged⟩
  · obtain ⟨env,_,bound,_⟩ := executed_event exec
    obtain ⟨mid,_,_,read,e,now⟩ := Source.committed full mem exec bound written
    have see := Source.fields (t := .opt Deal.seatT) read (by decide +kernel) pre look
    obtain ⟨q,hq,eq⟩ := switch_eval (env := env ++ n.env) see hp
    rw [eq] at e
    cases e
    exact ⟨q,hq,now⟩
  · refine ⟨p,hp,(untouched exec ?_).trans look⟩
    simp [Source.prior] at pre
    simp at unchanged
    simp [pre,unchanged]

theorem reachable_leader {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) : appointed s := by
  induction reach with
  | initial => exact .inl (Finale.initial_control init).2
  | extend prior edge ih => exact .inr (appointed_step (reachable_layout init prior).1 ih edge)

end Rule.Zone
