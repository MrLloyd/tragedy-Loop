import HistoryRules.Search

/-! 一次请求内按可证明的读取范围分组，保留调用方自身的制作和暂停状态。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse Inverse.Incremental
variable {a : Audience} {h : String} {α : Type}

structure Worker (α : Type) where
  initial : α
  run : {a : Audience} → String → Incremental.Node a → Nat → α → Reply a × α × Nat
  sound : ∀ {a : Audience} (h : String) (x : Incremental.Node a) b m,
    Correct h x b (run h x b m).1

structure Entry (a : Audience) (h : String) where
  state : State
  budget : Nat
  value : Judgment
  proof : Valid a h state budget value

def Entry.fits (x : Incremental.Node a) (b : Nat) (e : Entry a h) :=
  (e.budget == b && e.value.error.isNone && (base x.view h).error.isNone) && testRelated a e.value.reads e.state x.state

def reuse (x : Incremental.Node a) (b : Nat) (e : Entry a h) : Reply a :=
  keep x b {e.value with counts := if e.value.hit then {sharedHit := 1} else {sharedMiss := 1}}

theorem reuse_ok {x : Incremental.Node a} {b : Nat} {e : Entry a h} (fit : e.fits x b = true) :
    Correct h x b (reuse x b e) := by
  obtain ⟨hb,test⟩ := Bool.and_eq_true_iff.mp fit
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hb).1).1
  have r := testRelated_iff.mp test
  subst b
  apply keep_ok
  intro ks sub t rt d
  obtain ⟨pc,now,past,msgs⟩ := related_mono sub rt
  exact e.proof e.value.reads (fun _ m => m) t
    ⟨r.pc.trans pc,fun k hk => (r.now k hk).trans (now k hk),
     fun k hk => (r.past k hk).trans (past k hk),
     fun i hi => (r.msgs i hi).trans (msgs i hi)⟩ d

structure Engine (α : Type) (a : Audience) (h : String) where
  mem : α
  table : List (Entry a h) := []

structure Chosen (α : Type) (a : Audience) (h : String) where
  part : Reply a
  engine : Engine α a h
  expressions : Nat

def choose (w : Worker α) (eng : Engine α a h) (x : Incremental.Node a) (b : Nat) :
    Chosen α a h :=
  match eng.table.find? (Entry.fits x b) with
  | some e => ⟨reuse x b e,eng,0⟩
  | none =>
    let result := w.run h x b eng.mem
    let cert : Entry a h := ⟨x.state,b,result.1.value,(w.sound h x b eng.mem).valid⟩
    ⟨result.1,⟨result.2.1,cert :: eng.table.take 31⟩,result.2.2⟩

theorem choose_ok (w : Worker α) (eng : Engine α a h) (x : Incremental.Node a) (b : Nat) :
    Correct h x b (choose w eng x b).part := by
  unfold choose
  split
  next e he => exact reuse_ok (List.find?_some he)
  next => exact w.sound h x b eng.mem

def report (r : Judgment) (w : Witness) : Hits :=
  (r.error.toList.map Except.error) ++ if r.hit then [.ok w] else []

theorem report_iff (r : Judgment) (w : Witness) (k : String) :
    found (report r w) k ↔ r.hit = true ∧ w.key = k := by
  cases w
  cases e : r.error <;> cases y : r.hit <;> simp [report,found,e,y,eq_comm]

theorem chosen_iff {x : Incremental.Node a} {b : Nat} {z : Reply a}
    (ok : Correct h x b z) (k : String) :
    found (report z.value x.w) k ↔ covers 0 h k (.hold x b) := by
  rw [report_iff,ok.valid.here x.w.config]
  simp only [Possible,Incremental.covers,Nat.add_zero]
  constructor
  · rintro ⟨⟨i,hi,t,m,p⟩,eq⟩
    exact ⟨i,hi,t,m,p,eq⟩
  · rintro ⟨i,hi,t,m,p,eq⟩
    exact ⟨⟨i,hi,t,m,p⟩,eq⟩

structure Output (α : Type) (a : Audience) (h : String) where
  engine : Engine α a h
  jobs : Forest a := []
  hits : Hits := []
  counts : Counts := {}
  expressions : Nat := 0

def next (w : Worker α) (acc : Output α a h) : Job a → Output α a h
  | .seen v => {acc with jobs := .seen v :: acc.jobs, hits := readItem h v ++ acc.hits}
  | .hold x b =>
    let z := choose w acc.engine x b
    ⟨z.engine,z.part.jobs ++ acc.jobs,report z.part.value x.w ++ acc.hits,
     acc.counts.add z.part.value.counts,acc.expressions + z.expressions⟩

theorem found_append (xs ys : Hits) (k : String) :
    found (xs ++ ys) k ↔ found xs k ∨ found ys k := by simp [found,exists_or]

theorem next_reads (w : Worker α) (acc : Output α a h) (j : Job a) (k : String) :
    found (next w acc j).hits k ↔ covers 0 h k j ∨ found acc.hits k := by
  cases j with
  | seen v => exact found_append _ _ _
  | hold x b =>
    rw [next,found_append,chosen_iff (choose_ok w acc.engine x b)]

theorem next_future (w : Worker α) (acc : Output α a h) (j : Job a)
    (q : Nat) (v k : String) :
    covered q v k (next w acc j).jobs ↔ covers q v k j ∨ covered q v k acc.jobs := by
  cases j with
  | seen y => simp [next,covered,or_and_right,exists_or]
  | hold x b =>
    rw [next,covered_append,(choose_ok w acc.engine x b).future]

theorem batch_reads (w : Worker α) (acc : Output α a h) (js : Forest a) (k : String) :
    found (js.foldl (next w) acc).hits k ↔ covered 0 h k js ∨ found acc.hits k := by
  induction js generalizing acc with
  | nil => simp [covered]
  | cons j js ih =>
    rw [List.foldl_cons,ih,next_reads]
    simp [covered,or_and_right,exists_or,or_left_comm,or_assoc]

theorem batch_future (w : Worker α) (acc : Output α a h) (js : Forest a)
    (q : Nat) (v k : String) :
    covered q v k (js.foldl (next w) acc).jobs ↔ covered q v k js ∨ covered q v k acc.jobs := by
  induction js generalizing acc with
  | nil => simp [covered]
  | cons j js ih =>
    rw [List.foldl_cons,ih,next_future]
    simp [covered,or_and_right,exists_or,or_left_comm,or_assoc]

def run (w : Worker α) (h : String) (js : Forest a) : Output α a h :=
  js.foldl (next w) {engine := {mem := w.initial}}

theorem run_reads (w : Worker α) (h : String) (js : Forest a) (k : String) :
    found (run w h js).hits k ↔ covered 0 h k js := by
  rw [run,batch_reads]
  simp [found]

theorem run_future (w : Worker α) (h : String) (js : Forest a) (q : Nat) (v k : String) :
    covered q v k (run w h js).jobs ↔ covered q v k js := by
  rw [run,batch_future]
  simp [covered]

end HistoryRules
