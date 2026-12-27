import Rules.EventProgressApply
import Rules.AgreeEvent

/-! 孤守共同选择路线后，各人分量按同一张表回查。此处不假定标签
    已无重复，也不要求角色列互不相交。 -/
namespace Rule.Event.Routes
open Casting Deal Deal.Evidence Space.Cost Death
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

theorem pair_run {lib s env r} {x y : E} (e : eval lib s env (x.pair y) = .ok r) :
    ∃ a b, eval lib s env x = .ok a ∧ eval lib s env y = .ok b ∧ r = .pair a b := by
  obtain ⟨a,b,h,k,p⟩ := Bound.bin_result e
  cases p
  exact ⟨a,b,h,k,rfl⟩

theorem each_collected {lib s env r name source t term}
    (result : eval lib s env (collect name source t term) = .ok r) :
    ∃ u xs ys, eval lib s env source = .ok (.many .seq u xs) ∧ r = .many .seq t ys ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ z, eval lib s ((name,x)::("累计." ++ name,z)::env) term = .ok y := by
  obtain ⟨u,xs,ys,src,rfl,_,back⟩ := flat_trace result
  refine ⟨u,xs,ys,src,rfl,?_⟩
  intro y hy
  obtain ⟨x,mem,_,⟨z,_,_,eq⟩,here⟩ := back y hy
  obtain ⟨v,made,one⟩ := Bound.one_result eq
  cases one
  cases List.mem_singleton.mp here
  exact ⟨x,mem,z,made⟩

def Pairs (rows : List V) := ∀ x ∈ rows, ∃ a b, x = V.pair a b
def grid (rows : List V) := V.many .seq locT rows
def fallback := V.key "区域" "候场"
def choose (card prior entry : V) :=
  match entry with
  | .pair a b => if a == card then b else prior
  | _ => prior
def dest (rows : List V) (a : V) := rows.foldl (choose a) fallback

theorem route_pairs {lib s env xs ys r} (e : eval lib s env (routes xs ys) = .ok r) :
    ∃ rows, r = grid rows ∧ Pairs rows := by
  obtain ⟨_,_,rows,_,rfl,back⟩ := each_collected e
  refine ⟨rows,rfl,?_⟩
  intro y hy
  obtain ⟨_,_,_,build⟩ := back y hy
  obtain ⟨a,b,_,_,eq⟩ := pair_run build
  exact ⟨a,b,eq⟩

def assignment := lookup "合并命令" (v "已选路径") (v "他人") nowhere
def path := collect "他人" (v "各自") areaT assignment
private def tested := (v "合并命令").first.eq (v "他人")
private def step := E.cond tested (v "合并命令").second (v "命中.合并命令")

private theorem lookup_all (lib : Library) (s : Snapshot) (env : Row)
    (a acc : V) (rows : List V) (pairs : Pairs rows) :
    rows.foldlM (fun z x => eval lib s
      (("合并命令",x)::("命中.合并命令",z)::("他人",a)::env) step) acc =
      .ok (rows.foldl (choose a) acc) := by
  induction rows generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨card,zone,rfl⟩ := pairs x (by simp)
    have run : eval lib s
        (("合并命令",.pair card zone)::("命中.合并命令",acc)::("他人",a)::env) step =
        .ok (choose a acc (.pair card zone)) := by
      have test : eval lib s
          (("合并命令",.pair card zone)::("命中.合并命令",acc)::("他人",a)::env) tested =
          .ok (.b (card == a)) := by
        simp only [tested,E.eq,E.first,v,eval.eq_2,eval.eq_4,eval.eq_5]
        rfl
      rw [step,eval_cond test,choose]
      cases (card == a) <;> simp only [v,E.second,eval.eq_2,eval.eq_4] <;> rfl
    rw [List.foldlM_cons,run,List.foldl_cons]
    exact ih _ (fun p hp => pairs _ (List.mem_cons_of_mem _ hp))

theorem read_assignment {lib s env a rows} (pairs : Pairs rows)
    (has : env.lookup "已选路径" = some (grid rows)) :
    eval lib s (("他人",a)::env) assignment = .ok (dest rows a) := by
  have src : eval lib s (("他人",a)::env) (v "已选路径") = .ok (.many .seq locT rows) := by
    rw [v,eval.eq_2,List.lookup_cons]
    change need _ (env.lookup "已选路径") = _
    rw [has]; rfl
  have init : eval lib s (("他人",a)::env) nowhere = .ok fallback := by
    rw [nowhere,area,E.key,eval.eq_1];rfl
  rw [assignment,lookup,eval_at_fold src init]
  exact lookup_all lib s env a fallback rows pairs

theorem read_path {lib s env rows t xs}
    (pairs : Pairs rows) (has : env.lookup "已选路径" = some (grid rows))
    (people : env.lookup "各自" = some (.many .seq t xs)) :
    eval lib s env path = .ok (.many .seq areaT (xs.map (dest rows))) := by
  have src : eval lib s env (v "各自") = .ok (.many .seq t (xs.map id)) := by
    rw [v,eval.eq_2,people,List.map_id];rfl
  apply collect_exact _ _ _ id (dest rows) (by decide) _ src
  intro x _ pre
  apply read_assignment pairs
  exact has

def point (rows : List V) (x : V) := V.pair x (dest rows x)
def pickAt (xs : List V) (i : Nat) := xs[i]?.getD (.key "卡" "")

private theorem expand (rows xs : List V) :
    (List.range xs.length).map (point rows ∘ pickAt xs) = xs.map (point rows) := by
  apply List.ext_getElem
  · simp
  · intro i _ h
    have hi : i < xs.length := by simpa using h
    simp [pickAt,hi]

theorem read_routes {lib s env rows t xs}
    (pairs : Pairs rows) (has : env.lookup "已选路径" = some (grid rows))
    (people : env.lookup "各自" = some (.many .seq t xs)) :
    eval lib s env (routes (v "各自") path) = .ok (grid (xs.map (point rows))) := by
  have n : eval lib s env (v "各自").size = .ok (.n xs.length) := by
    rw [E.size,eval.eq_4,v,eval.eq_2,people];rfl
  have ix : eval lib s env (.un .range (v "各自").size) =
      .ok (.many .seq .nat ((List.range xs.length).map V.n)) := eval_at_un .range n
  rw [routes,grid,← expand]
  apply collect_exact _ _ _ V.n (point rows ∘ pickAt xs) (by decide) _ ix
  intro i hi pre
  let e := ("路序",V.n i)::("累计.路序",V.many .seq locT pre)::env
  have src : eval lib s e (v "各自") = .ok (.many .seq t xs) := by
    rw [v,eval.eq_2]
    change need _ (env.lookup "各自") = _
    rw [people];rfl
  have a : eval lib s e cardElse = .ok (.key "卡" "") := by rw [cardElse,card,E.key,eval];rfl
  have b : eval lib s e nowhere = .ok fallback := by rw [nowhere,area,E.key,eval];rfl
  have index : eval lib s e (v "路序") = .ok (.n i) := by rw [v,eval];rfl
  have h := read_path (lib := lib) (s := s) (env := e) pairs has people
  refine (eval_at_bin .pair (index_exact src index a) (index_exact h index b)).trans ?_
  have small := List.mem_range.mp hi
  simp [Binary.apply,point,pickAt,small]

end Rule.Event.Routes
