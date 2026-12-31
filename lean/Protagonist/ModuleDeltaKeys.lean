import Protagonist.ModulePublish

/-! F4.差分内部的真实键列与逐格覆盖。重复的公开键采用正式
    Deal.lookup 的最后一次写入，不能改用 List.lookup 的首次匹配。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Casting Origin
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev Coord := List String
abbrev Grid := List (Coord × Coord)
def words (xs : Coord) := V.many .seq Casting.textT (xs.map (V.key "文本"))
def cell (x : Coord × Coord) := V.pair (words x.1) (words x.2)
def table (xs : Grid) := V.many .seq History.rowT (xs.map cell)
def bothRows (xs ys : Grid) : Row := [("新",table ys),("旧",table xs)] ++ unitEnv
def rowKeys := Casting.unique (Deal.fieldsOf "公开行" ((v "旧").cat (v "新")) (seqT Casting.textT))
def column (k : String) := Deal.lookup "查格" (v k) (v "格") (Deal.fields [txt "撤下"])
def one (xs ys : Grid) (key : Coord) (prev : V) : Row :=
  ("格",words key)::("累计.格",prev)::bothRows xs ys

theorem words_inj {xs ys : Coord} (h : words xs = words ys) : xs = ys :=
  (List.map_inj_right (fun _ _ e => (V.key.inj e).2)).mp (V.many.inj h).2.2

theorem fields_of {lib snap env src t} {xs : Grid} (h : eval lib snap env src = .ok (.many .seq t (xs.map cell))) :
    eval lib snap env (Deal.fieldsOf "公开行" src (seqT Casting.textT)) =
      .ok (.many .seq (seqT Casting.textT) ((xs.map Prod.fst).map words)) := by
  let add := fun r x => eval lib snap (("公开行",x)::("累计.公开行",r)::env)
    ((acc "公开行").cat (.one .seq (v "公开行").first))
  have carry (ys : Grid) (old : List V) :
      (ys.map cell).foldlM add (.many .seq (seqT Casting.textT) old) =
        .ok (.many .seq (seqT Casting.textT) (old ++ (ys.map Prod.fst).map words)) := by
    induction ys generalizing old with
    | nil => simp;rfl
    | cons x ys ih =>
      have step : add (.many .seq (seqT Casting.textT) old) (cell x) =
          .ok (.many .seq (seqT Casting.textT) (old ++ [words x.1])) := by
        simp [add,cell,acc,v,E.cat,E.one,E.first,eval,need,List.lookup_cons,Bind.bind,Except.bind,
          Pure.pure,Except.pure,Unary.apply,Binary.apply,V.pack,arrange]
      rw [List.map_cons,List.foldlM_cons,step]
      have tail := ih (old ++ [words x.1])
      rw [List.append_assoc] at tail
      exact tail
  rw [Deal.fieldsOf,collect,flat,eval.eq_8,h,E.empty,eval.eq_1]
  exact carry xs []

theorem represent {α : Type} {f : α → V} {xs : List V}
    (h : ∀ x ∈ xs, ∃ a, x = f a) : ∃ ys : List α, xs = ys.map f := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := h x List.mem_cons_self
    obtain ⟨ys,rfl⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact ⟨a::ys,rfl⟩

theorem keys_of (lib : Library) (snap : Snapshot) (xs ys : Grid) :
    ∃ ks : List Coord,
      eval lib snap (bothRows xs ys) rowKeys = .ok (.many .seq (seqT Casting.textT) (ks.map words)) ∧
      ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst := by
  have all : eval lib snap (bothRows xs ys) ((v "旧").cat (v "新")) =
      .ok (table (xs ++ ys)) := by
    simp [v,bothRows,table,E.cat,eval,need,List.lookup_cons,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply,V.pack,arrange]
  have known := fields_of all
  let names := (xs ++ ys).map Prod.fst
  let uniq := arrange .set (fun a b : V => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress))
    (names.map words)
  have seen (x : V) : x ∈ uniq ↔ x ∈ names.map words := by
    simp only [uniq,arrange,Space.mem_uniq,List.mem_mergeSort]
  obtain ⟨ks,eq⟩ := represent (f := words) (xs := uniq) (fun x hx => by
    obtain ⟨k,_,e⟩ := List.mem_map.mp ((seen _).mp hx)
    exact ⟨k,e.symm⟩)
  refine ⟨ks,?_,?_⟩
  · rw [rowKeys,Casting.unique,eval.eq_4,eval.eq_4,known,← eq]
    rfl
  · intro k
    have mem := seen (words k)
    rw [eq] at mem
    simpa only [(show ∀ us : List Coord, words k ∈ us.map words ↔ k ∈ us by
      intro us
      constructor
      · intro h
        obtain ⟨j,m,same⟩ := List.mem_map.mp h
        exact words_inj same ▸ m
      · exact fun m => List.mem_map_of_mem m)] using mem

def take (key : Coord) (last : Coord) (p : Coord × Coord) := if p.1 = key then p.2 else last
def value (xs : Grid) (key : Coord) := xs.foldl (take key) ["撤下"]
def lookupBody := E.cond ((v "查格").first.eq (v "格")) (v "查格").second (v "命中.查格")

theorem lookup (lib : Library) (snap : Snapshot) (xs ys : Grid) (key : Coord) (prev : V)
    {k : String} {zs : Grid}
    (read : eval lib snap (one xs ys key prev) (v k) = .ok (table zs)) :
    eval lib snap (one xs ys key prev) (column k) = .ok (words (value zs key)) := by
  let inner := one xs ys key prev
  let add := fun r x => eval lib snap (("查格",x)::("命中.查格",r)::inner) lookupBody
  have carry (us : Grid) (old : Coord) :
      (us.map cell).foldlM add (words old) = .ok (words (us.foldl (take key) old)) := by
    induction us generalizing old with
    | nil => rfl
    | cons x us ih =>
      have step : add (words old) (cell x) = .ok (words (take key old x)) := by
        have beq : (words x.1 == words key) = decide (x.1 = key) := by
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq,decide_eq_true_eq]
          exact ⟨words_inj,congrArg words⟩
        simp [add,lookupBody,cell,inner,one,v,E.eq,E.first,E.second,eval,need,List.lookup_cons,
          Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,beq,take]
        split <;> rfl
      rw [List.map_cons,List.foldlM_cons,step]
      exact ih _
  rw [column,Deal.lookup,eval.eq_8,read,Deal.fields,List.foldr_cons,List.foldr_nil,
    E.cat,E.one,txt,E.key,E.empty,eval.eq_5,eval.eq_4,eval.eq_1,eval.eq_1]
  exact carry zs ["撤下"]

end Joint.ModuleSupport.Delta
