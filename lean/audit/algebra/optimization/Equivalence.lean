import Rules.Driver
import Space.CostTrace

/-! 正向引擎候选改写的等式。仅审阅端引用正式定义，不注册编译替换。 -/
namespace Audit.Forward
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Protocol

/- 证书仅依赖程序。失败仍按本次调用的位置包装，不能复用旧错误下标。 -/
theorem certificate_ok {p t} (h : certify p = .ok t) (s : State) (ls : List Label) :
    expand p s ls = expandCertified p t h s ls := by
  unfold expand
  split
  · rename_i e he
    rw [h] at he
    contradiction
  · rename_i u hu
    rw [h] at hu
    cases hu
    rfl

theorem certificate_error {p e} (h : certify p = .error e) (s : State) (ls : List Label) :
    expand p s ls = .error (s.log.length,e) := by
  unfold expand
  split
  · rename_i f hf
    rw [h] at hf
    cases hf
    rfl
  · rename_i t ht
    rw [h] at ht
    contradiction

theorem normalized_step {p s ins} (h : normalize p s = .ok ins) (l : Label) :
    step p s l = dispatch p s l ins := by rw [step,h]; rfl

/- 在给定程序、权限时点和原快照下，只重算当前行。 -/
theorem projection_after {σ pt old xs mid ys post}
    (a : install σ pt old xs = .ok mid) (b : install σ pt mid ys = .ok post) :
    restrict σ pt post =
      {restrict σ pt old with now := visibleRow σ pt .now post.now} := by
  obtain ⟨f,g,_⟩ := install_frame a
  obtain ⟨i,j,_⟩ := install_frame b
  simp only [restrict,i,j,f,g]

theorem projection_mid {σ pt old xs mid} (a : install σ pt old xs = .ok mid) :
    restrict σ pt mid =
      {restrict σ pt old with now := visibleRow σ pt .now mid.now} :=
  projection_after a (ys := []) rfl

/- 规范值的序列不变。仅索引操作可读取与本次操作数对应的数组。 -/
theorem index_read (t : Ty) (xs : List V) (i : Nat) :
    Binary.index.apply (.many .seq t xs) (.n i) =
      .ok ((xs.toArray[i]?.map V.just).getD (.null t)) := by
  simp [Binary.apply]

/- 日志保留全部原始边。对任意成功重放，存在实际的增量事件列。 -/
theorem prefix_read {p s ls t} (h : replay p s ls = .ok t) :
    ∃ es : List Event, t.log = s.log ++ es ∧ es.map Event.label = ls ∧
      StateView.read t.log = es.foldl StateView.append (StateView.read s.log) := by
  induction ls generalizing s with
  | nil =>
    cases h
    exact ⟨[],by simp,rfl,rfl⟩
  | cons l ls ih =>
    rw [replay] at h
    obtain ⟨u,edge,rest⟩ := ok_bind h
    obtain ⟨n,_,_,run⟩ := edge_iff.mp edge
    obtain ⟨_,ms,_,log⟩ := executed_event run
    obtain ⟨es,tail,labels,_⟩ := ih rest
    let e : Event := ⟨l,ms,u.now,u.pc⟩
    have eq : t.log = s.log ++ (e :: es) := by rw [tail,log,List.append_assoc]; rfl
    exact ⟨e::es,eq,by simp [e,labels],by rw [eq,StateView.read_append]⟩

section Pages
variable {α : Type} [DecidableEq α]

theorem rows_page (xs : List (List α)) (o b : Nat) :
    (Domain.rows xs).page o b = if b = 0 then [] else (xs.drop o).take b := by
  rw [Domain.page_eq,Domain.enumerate]
  split <;> simp_all

/- 只对左因子为定长组合的积使用固定切点。右因子可变长。 -/
theorem fixed_split (a : Nat) (xs : List α) (d : Domain α) (v : List α) :
    (Domain.cross (.choose a xs) d).accepts v =
      ((Domain.choose a xs).accepts (v.take a) && d.accepts (v.drop a)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Domain.accepts_iff,Domain.enumerate]
  constructor
  · intro h
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    have len := ((mem_selections _ _ _).mp hx).1
    rw [← len] at hx ⊢
    exact ⟨by simpa using hx,by simpa using hy⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,List.take_append_drop a v⟩⟩

/- X、Y、k 可以在同一页中共享。左块号相等时还可共享 selectionAt。 -/
theorem placement_index (a b : Nat) (xs ys : List α) (i : Nat) :
    (Domain.cross (.choose a xs) (.inject b ys)).enumerate[i]? =
      let X := uniq xs
      let Y := uniq ys
      let k := falling Y.length b
      if k = 0 then none else
        (selectionAt a X (i/k)).bind fun x => (injectionAt b Y (i%k)).map (x ++ ·) := by
  dsimp only
  split
  · rename_i zero
    rw [List.getElem?_eq_none]
    rw [← Domain.card_eq, Domain.card,Domain.card,Domain.card,zero,Nat.mul_zero]
    exact Nat.zero_le _
  · rw [← Domain.nth_eq,Domain.nth?,Domain.card,Domain.nth?]
    rfl
end Pages

/- 仅对同一正规形按页产生的内部标签省去第二次成员判定。 -/
theorem page_execute {p s n} (h : normalize p s = .ok (some n))
    {o b : Nat} {l : Label} (m : l ∈ n.page o b) :
    dispatch p s l (some n) = execute p s n l ∧ step p s l = execute p s n l := by
  rw [page_exact] at m
  have ok := (Machine.accepts_iff n l).mpr (List.mem_of_mem_drop (List.mem_of_mem_take m))
  rw [normalized_step h,dispatch,if_pos ok]
  exact ⟨rfl,rfl⟩

/- 单批写入的规格分解。先按原顺序检查，再一次构造最终行。
   这里的列表成员谓词定义查重语义，不指定索引实现。 -/
private def checkBatch (σ : Schema) (pt : Nat) : Row → Result Unit
  | [] => .ok ()
  | (k,v)::xs =>
    if k ∈ xs.map Prod.fst then .error ("重复写 " ++ k)
    else if allow σ pt k = some v.ty ∧ v.valid = true then checkBatch σ pt xs
    else .error ("越权写入或值错误 " ++ k)

private def rebuild (r xs : Row) :=
  xs.reverse ++ r.filter (fun a => !((xs.map Prod.fst).contains a.1))

private theorem rebuild_cons (r xs : Row) (k : String) (v : V)
    (h : k ∉ xs.map Prod.fst) :
    rebuild (overwrite r k v) xs = rebuild r ((k,v)::xs) := by
  simp only [rebuild,overwrite,List.filter_cons,List.reverse_cons,List.map_cons,
    List.filter_filter,List.append_assoc,List.singleton_append]
  simp [h,List.contains_cons,Bool.and_comm]
  rfl

theorem batch_install (σ : Schema) (pt : Nat) (s : Snapshot) (xs : Row) :
    install σ pt s xs =
      (checkBatch σ pt xs).map (fun _ => {s with now := rebuild s.now xs}) := by
  induction xs generalizing s with
  | nil =>
    simp [install,checkBatch,rebuild,Except.map]
    rw [List.filter_eq_self.mpr (by intros; rfl)]
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    rw [install,checkBatch]
    by_cases h : k ∈ xs.map Prod.fst
    · rw [if_pos h,if_pos h]; rfl
    rw [if_neg h,if_neg h,put]
    by_cases ok : allow σ pt k = some v.ty ∧ v.valid = true
    · simp only [if_pos ok,ih,rebuild_cons _ _ _ _ h]
    · rw [if_neg ok,if_neg ok]; rfl

#print axioms batch_install
#print axioms certificate_ok
#print axioms certificate_error
#print axioms normalized_step
#print axioms projection_after
#print axioms projection_mid
#print axioms index_read
#print axioms prefix_read
#print axioms rows_page
#print axioms fixed_split
#print axioms placement_index
#print axioms page_execute
end Audit.Forward
