import Witness

namespace Quota
open Joint Joint.Support Joint.SlotRelation Rule Machine

def digit (a : Nat) (c : Char) := 10*a + (c.toNat - 48)

theorem decimal (k n : Nat) (ds : List Char) (h : n < k) :
    (Nat.toDigitsCore 10 k n ds).foldl digit 0 = ds.foldl digit n := by
  induction k generalizing n ds with
  | zero => omega
  | succ k ih =>
    have d : ∀ i : Fin 10, i.val.digitChar.toNat - 48 = i.val := by decide
    have e : digit (n/10) (n%10).digitChar = n := by
      unfold digit
      rw [show (n%10).digitChar.toNat - 48 = n%10 from d ⟨_,by omega⟩]
      omega
    rw [Nat.toDigitsCore]
    split
    · rename_i z
      rw [z] at e
      simp only [List.foldl_cons,e]
    · rw [ih _ _ (by omega),List.foldl_cons,e]

theorem unique {i j : Nat} (h : originVar i = originVar j) : i = j := by
  have a := congrArg String.data h
  simp only [originVar,String.data_append] at a
  have b : Nat.toDigits 10 i = Nat.toDigits 10 j := List.append_cancel_left a
  have c := congrArg (fun l => List.foldl digit 0 l) b
  simpa only [Nat.toDigits,decimal _ _ _ (Nat.lt_succ_self _),List.foldl_nil] using c

theorem apart (i : Nat) : originVar i ≠ master := by
  intro h
  have a := congrArg (fun s : String => s.data.head?) h
  change some '⑤' = some '主' at a
  contradiction

def people (q : Query) := (q.seed.board.map Prod.fst ++ ["神灵","转校生"]).eraseDups

def assign (x : String) (gs : List Gain) (v : String) :=
  if v = master then x else
  if gs.zipIdx.any (fun p => originVar p.2 == v && p.1.here.contains x)
  then "同区" else "流言"

theorem atKey {gs : List Gain} {p : Gain × Nat} (hp : p ∈ gs.zipIdx) (x : String) :
    assign x gs (originVar p.2) = if x ∈ p.1.here then "同区" else "流言" := by
  have eq : (gs.zipIdx.any (fun t => originVar t.2 == originVar p.2 &&
      t.1.here.contains x)) = true ↔ x ∈ p.1.here := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff]
    constructor
    · rintro ⟨t,ht,e,m⟩
      have a := List.mem_zipIdx_iff_getElem?.mp ht
      rw [unique e,List.mem_zipIdx_iff_getElem?.mp hp] at a
      rwa [Option.some.inj a]
    · exact fun m => ⟨p,hp,rfl,m⟩
  simp only [assign,if_neg (apart _),eq]

def Limit (x : String) (gs : List Gain) :=
  gs.Pairwise fun a b => x ∉ a.here → x ∉ b.here → b.cycle ≠ a.cycle

theorem retain (q : Query) (x : String) (m : x ∈ people q) (h : Limit x (gainsOf q)) :
    (master,x) ∈ (inference q).domain := by
  have a : assign x (gainsOf q) master = x := by simp [assign]
  rw [← a]  -- 用规范赋值调用原证明
  exact SlotWitness.inferred q (assign x (gainsOf q)) (by rw [a]; exact m)
    (by
      intro p hp
      rw [atKey hp,a]
      split <;> simp_all)
    (by
      intro p hp t ht lt eq
      obtain ⟨i,ei⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      obtain ⟨j,ej⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ht)
      have f := List.pairwise_iff_getElem.mp h _ _ i j lt
      rw [ei,ej] at f
      rw [atKey hp,atKey ht]
      split <;> split <;> simp_all)

def stampR6 : V → Bool
  | .pair _ (.pair _ (.pair (.key "文本" "FS.R6") (.key "文本" "密"))) => true
  | _ => false

def charge (s : State) : Bool :=
  match s.pc, s.now.lookup "pendingAct" with
  | .live (.run f) _, some v => f.address == "任意提交" && stampR6 v
  | _, _ => false

def booked (s : State) : Bool :=
  match s.now.lookup "actDone" with
  | some (.many .seq _ vs) => vs.any stampR6
  | _ => false

def waiting (s : State) : Bool :=
  match s.pc, s.now.lookup "pendingAct" with
  | .live (.run f) _, some v => f.address == "任意完成" && stampR6 v
  | _, _ => false

theorem separate (s : State) (h : charge s = true) : waiting s = false := by
  unfold charge at h
  unfold waiting
  split at h <;> try contradiction
  rename_i f tail v pc pending
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  simp [pc,pending,h.1]

def clues (seat : String) (s : State) := ((visible s seat).foldl consume {}).gains

def misses (x : String) (gs : List Gain) :=
  (gs.filter (fun g => decide (x ∉ g.here))).map Gain.cycle

theorem nodup_iff (x : String) (gs : List Gain) :
    (misses x gs).Nodup ↔ Limit x gs := by
  unfold misses List.Nodup Limit
  rw [List.pairwise_map,List.pairwise_filter]
  simp only [ne_eq,eq_comm]

theorem initial {cfg s} (seat : String)
    (init : Flow.beginGame Round.program Round.extra cfg = .ok s) : clues seat s = [] := by
  unfold Flow.beginGame at init
  repeat' (rw [Joint.SlotBridge.bindOK] at init; obtain ⟨_,_,init⟩ := init)
  cases init
  rfl

theorem appendFold (a : Seen) (ms : List Msg) :
    a.gains <+: (ms.foldl consume a).gains := by
  induction ms generalizing a with
  | nil => exact List.prefix_refl _
  | cons m ms ih =>
    apply List.IsPrefix.trans _ (ih (consume a m))
    unfold consume
    split <;> simp

def delta (seat : String) (s t : State) :=
  (clues seat t).drop (clues seat s).length

theorem protocolEdge {s t l}
    (edge : Rule.Protocol.takeStep Round.program s l = .ok t) :
    ∃ label, Machine.step Round.program s label = .ok t := by
  unfold Rule.Protocol.takeStep at edge
  obtain ⟨n,_,e⟩ := Joint.SlotBridge.bindOK.mp edge
  cases n with
  | none => contradiction
  | some n =>
    obtain ⟨label,_,h⟩ := Joint.SlotBridge.bindOK.mp e
    exact ⟨label,h⟩

theorem growth {s t label} (seat : String)
    (h : Machine.step Round.program s label = .ok t) :
    clues seat t = clues seat s ++ delta seat s t := by
  obtain ⟨ms,vis⟩ := visible_step seat (l := label) (s := s) (t := t) h
  have pref : clues seat s <+: clues seat t := by
    unfold clues
    rw [← vis,List.foldl_append]
    exact appendFold _ _
  obtain ⟨rest,hr⟩ := pref
  unfold delta
  rw [← hr]
  simp

/-- 当前轮是否已占用，包括已提交而尚未登记的空档。 -/
inductive Trace (cfg : Lean.Json) (seat x : String) : State → Nat → Bool → Prop
  | start {s n} (init : Flow.beginGame Round.program Round.extra cfg = .ok s)
      (clock : s.now.lookup "loop" = some (.n n))
      : Trace cfg seat x s n false
  | step {s t n k used next label}
      (prior : Trace cfg seat x s n used)
      (edge : Machine.step Round.program s label = .ok t)
      (clock : t.now.lookup "loop" = some (.n k))
      (mono : n ≤ k)
      (fresh : charge s = true → booked s = false)
      (lock : used = true → booked s = true ∨ waiting s = true)
      (carry : next = (if n = k then used || charge s else false))
      (source : misses x (delta seat s t) = [] ∨
        (charge s = true ∧ misses x (delta seat s t) = [toString n])) :
      Trace cfg seat x t k next

theorem account {cfg seat x s n used} (tr : Trace cfg seat x s n used) :
    (misses x (clues seat s)).Nodup ∧
    ∀ c ∈ misses x (clues seat s), ∃ i : Nat, c = toString i ∧
      (i < n ∨ (i = n ∧ used = true)) := by
  induction tr with
  | start init _ => simp [initial seat init,misses]
  | @step s t n k used next label _ edge _ mono fresh lock carry source ih =>
    have seq := growth seat edge
    have append : misses x (clues seat t) = misses x (clues seat s) ++ misses x (delta seat s t) := by
      rw [seq]
      simp [misses,List.filter_append]
    rw [append]
    have old : ∀ c ∈ misses x (clues seat s), ∃ i : Nat, c = toString i ∧
        (i < k ∨ (i = k ∧ next = true)) := by
      intro c hc
      obtain ⟨i,e,h⟩ := ih.2 c hc
      refine ⟨i,e,?_⟩
      rcases h with lt | ⟨rfl,u⟩
      · exact .inl (by omega)
      by_cases eq : i = k
      · exact .inr ⟨eq,by simp [carry,eq,u]⟩
      exact .inl (by omega)
    rcases source with none | ⟨debit,one⟩
    · rw [none,List.append_nil]
      exact ⟨ih.1,old⟩
    rw [one]
    constructor
    · rw [List.Nodup,List.pairwise_append]
      refine ⟨ih.1,by simp,?_⟩
      intro c hc b hb eq
      obtain ⟨i,e,h⟩ := ih.2 c hc
      have same : i = n := unique (congrArg ("⑤#" ++ ·)
        (e.symm.trans (eq.trans (List.mem_singleton.mp hb))))
      have free : used = false := by
        cases e : used with
        | false => rfl
        | true =>
          have held := lock e
          simp [fresh debit,separate s debit] at held
      simp [same,free] at h
    · intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact old c h
      refine ⟨n,List.mem_singleton.mp h,?_⟩
      by_cases eq : n = k
      · exact .inr ⟨eq,by simp [carry,eq,debit]⟩
      exact .inl (by omega)

theorem fromTrace {q : Query} {v : Joint.View} {vs cfg x s n used}
    (first : q.target = v :: vs) (view : exactView q.target s = true)
    (tr : Trace cfg v.seat x s n used) : Limit x (gainsOf q) := by
  rw [first] at view
  have col := List.all_eq_true.mp view (v,0) (by simp [List.mem_zipIdx_iff_getElem?])
  have e : visible s v.seat = v.msgs := (of_decide_eq_true col).1
  unfold gainsOf
  simp only [first,show (v :: vs).head! = v from rfl]
  split
  · rw [← e]
    exact (nodup_iff _ _).mp (account tr).1
  · exact List.Pairwise.nil

theorem exactQuota {q : Query} {v : Joint.View} {vs cfg s} {r : Row} {g : Input} {xs ps}
    (valid : Casting.Valid r) (load : Formal.load r (restrictSlots q) = .ok (g,xs))
    (values : Formal.values r = .ok ps)
    (first : q.target = v :: vs) (view : exactView q.target s = true)
    (history : (gainsOf q).isEmpty = false → g.p.y = "FS.R3" → g.p.x = ["FS.R6"] →
      ∀ z ∈ ps, z.2.front = master → z.1 ∈ people q ∧ ∃ n u, Trace cfg v.seat z.1 s n u) :
    g.exactTest xs = true := by
  apply (Joint.SlotSupport.master_iff q valid load values).mpr
  intro a b c z hz f
  obtain ⟨m,_,_,tr⟩ := history a b c z hz f
  exact retain q z.1 m (fromTrace first view tr)

end Quota



namespace Quota
open Joint Joint.Support

def Fits (x : String) (gs : List Gain) (u : String → String) :=
  u master = x ∧
  (∀ p ∈ gs.zipIdx, u (originVar p.2) = "流言" ∨
    (u (originVar p.2) = "同区" ∧ x ∈ p.1.here)) ∧
  ∀ p ∈ gs.zipIdx, ∀ t ∈ gs.zipIdx, p.2 < t.2 → t.1.cycle = p.1.cycle →
    u (originVar p.2) = "流言" → u (originVar t.2) ≠ "流言"

theorem fits_iff (x : String) (gs : List Gain) : (∃ u, Fits x gs u) ↔ Limit x gs := by
  constructor
  · rintro ⟨u,_,loc,no⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt a b eq
    have m : (gs[i],i) ∈ gs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
    have n : (gs[j],j) ∈ gs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
    exact no _ m _ n lt eq ((loc _ m).resolve_right fun e => a e.2)
      ((loc _ n).resolve_right fun e => b e.2)
  · intro h
    refine ⟨assign x gs,by simp [assign],?_,?_⟩
    · intro p hp
      rw [atKey hp]
      split <;> simp_all
    · intro p hp t ht lt eq
      obtain ⟨i,ei⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      obtain ⟨j,ej⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ht)
      have f := List.pairwise_iff_getElem.mp h _ _ i j lt
      rw [ei,ej] at f
      rw [atKey hp,atKey ht]
      split <;> split <;> simp_all

def twin : Query :=
  let panel : Msg := ("盘面",["实物","学校","密","=","1",";"])
  ⟨"0",⟨"FS",2,2,0,none,[],[],[],[]⟩,[⟨"0",[
    ("盘面",["阶段","=","轮初",";","角色","医生","=","都市","活",";",
      "角色","护士","=","学校","活",";"]),("手牌",[]),
    ("盘面",["阶段","=","5",";"]),panel,panel],[]⟩],[]⟩


def repeated : List Gain := List.replicate 2 ⟨"1","学校",["护士"]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem counter :
    let net := network ["医生","护士"] repeated
    (master,"医生") ∈ (propagate net.2 net.1).domain ∧
    ¬ ∃ u, Fits "医生" repeated u := by
  dsimp only
  rw [fits_iff,← nodup_iff,network_eq]
  constructor
  · decide +kernel
  · change ¬ ["1","1"].Nodup
    simp

end Quota

namespace Quota
open Joint Joint.Support Joint.SlotRelation Rule

theorem sameRaw {w : String} {cfg : Lean.Json} {r : Row} {q : Query} {v : Joint.View} {vs s}
    (parse : Lean.Json.parse w = .ok cfg) (dec : Casting.decode cfg = .ok r)
    (valid : Casting.Valid r) (first : q.target = v :: vs) (view : exactView q.target s = true)
    (history : ∀ g xs ps, Formal.load r (restrictSlots q) = .ok (g,xs) →
      Formal.values r = .ok ps → (gainsOf q).isEmpty = false →
      g.p.y = "FS.R3" → g.p.x = ["FS.R6"] → ∀ z ∈ ps, z.2.front = master →
      z.1 ∈ people q ∧ ∃ n u, Trace cfg v.seat z.1 s n u) :
    Joint.SlotSupport.Supported w (restrictSlots q) := by
  obtain ⟨g,xs,load,read⟩ := Joint.SlotSupport.raw parse dec valid (restrictSlots q)
  obtain ⟨_,ps,values,_⟩ := Joint.SlotSupport.dataOf load
  have ok := exactQuota valid load values first view (history g xs ps load values)
  obtain ⟨_,_,bag,_⟩ := Joint.SlotSupport.criterion valid load values
  have clean : filled g.p.slots = g.p.slots :=
    List.filter_eq_self.mpr fun _ h => (List.mem_filter.mp (bag.symm.subset h)).2
  have bridge : Bridge g xs := ⟨clean,(bag_iff g xs clean).mp ok⟩
  have fixed : checked w (restrictSlots q) = .fixed g (some xs) := by
    unfold checked
    rw [read]
    exact if_pos bridge
  refine ⟨g,xs,read,fixed,ok,g.necessary ok,fun k => (g.address xs k).mp ok,?_⟩
  intro b i p e hp hw hc he n x y
  subst w
  exact (formal_pause hp he (hc.trans fixed) read bridge n x y).2

end Quota
