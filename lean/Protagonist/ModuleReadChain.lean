import Protagonist.ModuleTrace

/-! 记录表相邻旧、新盘严格连续。首条、末条、空正文或阶段出口
    的衔接都由这个等式确定，不从“下一条必出现”推知。 -/
namespace Joint.ModuleSupport.Delta
open Rule Machine Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def lastPanel (p : Panel) (xs : List Read) := (xs.getLast?.map Read.post).getD p

inductive Contiguous : Panel → List Read → Panel → Prop where
  | nil (p) : Contiguous p [] p
  | cons {r t xs} : Contiguous r.post xs t → Contiguous r.prior (r :: xs) t

variable {a : String} {s t u : State} {p q z : Panel} {xs ys : List Read} {r : Read}

theorem Contiguous.last (chain : Contiguous p xs q) : lastPanel p xs = q := by
  induction chain with
  | nil => rfl
  | @cons r q xs _ ih =>
    rw [← ih]
    cases xs <;> simp only [lastPanel,List.getLast?_cons,Option.map,Option.getD] <;> rfl

theorem Contiguous.append (x : Contiguous p xs q) (y : Contiguous q ys z) : Contiguous p (xs ++ ys) z := by
  induction x with
  | nil => exact y
  | cons _ ih => exact .cons (ih y)

theorem Contiguous.split (h : Contiguous p (xs ++ ys) q) :
    ∃ m, Contiguous p xs m ∧ Contiguous m ys q := by
  induction xs generalizing p with
  | nil => exact ⟨_,.nil _,h⟩
  | cons r tail ih =>
    rw [List.cons_append] at h
    cases h with
    | cons more =>
      obtain ⟨_,head,rest⟩ := ih more
      exact ⟨_,.cons head,rest⟩

theorem Contiguous.cut (h : Contiguous p (xs ++ r :: ys) q) :
    Contiguous p xs r.prior ∧ Contiguous r.post ys q := by
  obtain ⟨_,l,f⟩ := h.split
  cases f with
  | cons tail => exact ⟨l,tail⟩

def Unchanged (xs : List Read) := ∀ x ∈ xs, x.changed ≠ true

theorem Contiguous.same (chain : Contiguous p xs q) (stable : Unchanged xs) : q.phase = p.phase := by
  induction chain with
  | nil => rfl
  | @cons r t xs _ ih =>
    have old := stable _ List.mem_cons_self
    rw [ih (fun x mem => stable x (List.mem_cons_of_mem _ mem))]
    simpa [Read.changed] using old

theorem Contiguous.phase (chain : Contiguous p xs q) (stable : Unchanged xs) (mem : r ∈ xs) :
    r.prior.phase = p.phase ∧ r.post.phase = p.phase := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  have before := chain.cut.1.same (fun x h => stable x (List.mem_append_left _ h))
  have after : r.post.phase = r.prior.phase := by
    simpa [Read.changed] using stable r (by simp)
  exact ⟨before,after.trans before⟩

theorem record_chain (p : Panel) (i : Nat) (ms : List Msg) :
    Contiguous p (records p i ms) (ms.foldl Panel.step p) := by
  induction ms generalizing p i with
  | nil => exact .nil p
  | cons m ms ih =>
    rw [records]
    exact .cons (r:=⟨i,p,m,p.step m⟩) (ih _ (i+1))

theorem Hop.chain (h : Hop a s t xs) :
    Contiguous (Received s a) xs (Received t a) := by
  obtain ⟨n,l,ms,norm,legal,ran,sent,rfl⟩ := h.ran
  obtain ⟨_,hit,_,_,rfl⟩ := EffectSupport.delta ran
  cases Except.ok.inj (hit.symm.trans sent)
  rw [Received,Received,visible_record,List.foldl_append]
  exact record_chain ..

theorem Trace.chain (h : Trace a s t xs) :
    Contiguous (Received s a) xs (Received t a) := by
  induction h with
  | nil => exact .nil _
  | next _ hop ih => exact ih.append hop.chain

end Joint.ModuleSupport.Delta
