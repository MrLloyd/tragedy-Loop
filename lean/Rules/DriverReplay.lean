import Rules.DriverProof

namespace Rule.Driver
open Lean Machine Protocol Space.Cost
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

abbrev autoWire := toJson Wire.auto

theorem parse_auto (n : Normal) : parseLabel n autoWire = .ok automatic := by rfl

theorem explicit_cons {p s t j js} :
    run p s (j::js) false = .ok t ↔
      ∃ u, pushWire p s j = .ok u ∧ run p u js false = .ok t := by
  rw [run_cons]
  cases h : pushWire p s j <;> simp [ready,submit,h,Except.bind,Except.mapError]

theorem explicit_append {p s u t js rest}
    (left : run p s js false = .ok u) (right : run p u rest false = .ok t) :
    run p s (js ++ rest) false = .ok t := by
  induction js generalizing s with
  | nil => rw [run_nil] at left; cases left; exact right
  | cons j js ih =>
    obtain ⟨_,h,r⟩ := explicit_cons.mp left
    exact explicit_cons.mpr ⟨_,h,ih r⟩

theorem explicit_exact {p s t js} (r : run p s js false = .ok t) :
    ∃ ls, replay p s.state ls = .ok t.state ∧ ls.length = js.length ∧
      t.labels.toList = s.labels.toList ++ js ∧ t.config = s.config := by
  induction js generalizing s with
  | nil =>
    rw [run_nil] at r
    cases r
    exact ⟨[],rfl,rfl,by simp,rfl⟩
  | cons j js ih =>
    obtain ⟨u,h,r⟩ := explicit_cons.mp r
    obtain ⟨_,l,_,_,step,raw,c⟩ := push_exact h
    obtain ⟨ls,more,size,labels,config⟩ := ih r
    refine ⟨l::ls,by rw [replay,step];exact more,by simp [size],?_,config.trans c⟩
    simp [labels,raw]

theorem auto_push {p} {s : Session} {t} (l : Label) (mode : l.mode = .auto)
    (h : step p s.state l = .ok t) :
    pushWire p s autoWire = .ok {s with state := t,labels := s.labels.push autoWire} := by
  obtain ⟨n,norm,mem,_⟩ := edge_iff.mp h
  obtain ⟨_,_,_,_,_,dom,_⟩ := normalized_auto norm ((single_mode n mem).symm.trans mode)
  have only : n.labels = [automatic] := by
    rw [Normal.labels,dom,show n.mode = .auto from (single_mode n mem).symm.trans mode];rfl
  rw [only,List.mem_singleton] at mem
  subst l
  have hn : requireNormal p s.state = .ok n := by rw [requireNormal,norm];rfl
  have go := (dispatched norm automatic).trans h
  simp [pushWire,hn,parse_auto,go,Bind.bind,Except.bind,pure,Except.pure]

theorem auto_chain {p} {s : Session} {t} {ls : List Label} (auto : ∀ l ∈ ls, l.mode = .auto)
    (h : replay p s.state ls = .ok t) :
    run p s (List.replicate ls.length autoWire) false =
      .ok {s with state := t, labels := s.labels ++ Array.replicate ls.length autoWire} := by
  induction ls generalizing s with
  | nil =>
    cases h
    simp [run_nil,ready]
  | cons l ls ih =>
    rw [replay] at h
    obtain ⟨u,e,r⟩ := ok_bind h
    rw [List.length_cons,List.replicate_succ]
    refine explicit_cons.mpr ⟨_,auto_push l (auto _ (by simp)) e,?_⟩
    have more := ih (s := {s with state := u, labels := s.labels.push autoWire})
      (fun x m => auto _ (List.mem_cons_of_mem _ m)) r
    have eq : s.labels.push autoWire ++ Array.replicate ls.length autoWire =
        s.labels ++ Array.replicate (ls.length+1) autoWire := by
      apply Array.ext'
      simp [List.replicate_succ]
    simpa only [eq] using more

theorem filled {p s t} (h : advance p s = .ok t) :
    ∃ a, run p s (List.replicate a autoWire) false = .ok t := by
  unfold advance at h
  split at h
  · contradiction
  rename_i x e
  cases h
  exact ⟨_,auto_chain (advance_only_auto e) x.exactReplay⟩
end Rule.Driver

namespace Rule.Driver
open Lean Machine Protocol Space.Cost

def inputsOnly (js : List Json) := js.filter fun j => !sameWire j autoWire

theorem expanded {p s t js} (h : run p s js true = .ok t) :
    ∃ all, run p s all false = .ok t ∧ inputsOnly all = js := by
  have zero (a : Nat) : inputsOnly (List.replicate a autoWire) = [] := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [List.replicate_succ,inputsOnly,List.filter_cons,if_neg (by decide +kernel)]
      exact ih
  induction js generalizing s with
  | nil =>
    rw [run_nil] at h
    obtain ⟨a,e⟩ := filled h
    exact ⟨_,e,zero a⟩
  | cons j js ih =>
    rw [run_cons] at h
    obtain ⟨t₀,add,rest⟩ := ok_bind h
    obtain ⟨a,e⟩ := filled add
    obtain ⟨t₁,read,tail⟩ := ok_bind rest
    simp only [submit,Bool.true_and] at read
    split at read
    · contradiction
    rename_i external
    have push : pushWire p t₀ j = .ok t₁ := by
      cases hit : pushWire p t₀ j <;> rw [hit] at read <;> cases read
      rfl
    obtain ⟨ys,more,same⟩ := ih tail
    refine ⟨_,explicit_append e (explicit_cons.mpr ⟨_,push,more⟩),?_⟩
    rw [inputsOnly,List.filter_append,List.filter_cons,if_pos (by simpa [autoWire] using external)]
    change inputsOnly _ ++ j :: inputsOnly ys = _
    rw [zero,same]; rfl

/-- 取用 expand 实际对外返回的后缀。任意起始句柄，重放得到同一状态、输入日志及制作。 -/
theorem expanded_replay {p s t js} (h : run p s js true = .ok t) :
    let sent := t.labels.toList.drop s.labels.size
    run p s sent false = .ok t ∧ inputsOnly sent = js ∧
    ∃ ls, replay p s.state ls = .ok t.state ∧ ls.length = sent.length := by
  obtain ⟨all,r,inputs⟩ := expanded h
  obtain ⟨ls,played,size,labels,_⟩ := explicit_exact r
  have exactList : t.labels.toList.drop s.labels.size = all := by
    rw [labels,← Array.length_toList (xs := s.labels),List.drop_left]
  dsimp only
  rw [exactList]
  exact ⟨r,inputs,ls,played,size⟩

end Rule.Driver
