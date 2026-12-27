import Proof.Transition
namespace Forward

theorem fs_single_x (c : Config) (h : c.Valid) (m : c.m = "FS") : c.x.length = 1 := by
  have v := h.2.2.2.2.1
  simp [Config.rulesOK,m] at v
  exact v.1.1.1

theorem next_day_bound (c : Config) (p : Core) (h : p.day ≤ c.days) :
    (nextDay c p).day ≤ c.days ∧ (nextDay c p).loop = p.loop := by
  unfold nextDay
  split <;> simp <;> omega

theorem btx_prev_none (c : Config) (p : Core) (h : p.prev = none) :
    grants c p false =
      (["BTX+.R13","AHR.R11","LL.R12"].any c.x.contains && p.loop == c.loops,
       (["BTX+.R13","AHR.R11","LL.R12"].any c.x.contains && p.loop % 2 == 0) ||
        (c.m == "AHR" && p.loop == 1)) := by
  simp [grants,h]

theorem plus_common_answer (c : Config) (k : Key)
    (m : c.m = "BTX+") (t : c.extra.t = some k.1) : correct c k "平民" = true := by
  simp [correct,m,t]

theorem mz_overlay (c : Config) (b : Board) (a : String) (r : Role)
    (h : roleAt c b a = some r) (m : c.y = "MZ.R1") (x : b.ex.any (·.2 == a)) :
    currentRole c b a = some "关键人物" := by
  simp [currentRole,h,m,x]

theorem mc_hunt_interrupt (f : Frozen) (rest : List Program) (j : Program)
    (h : f.remaining = j :: rest) :
    (Frame.resume true (.tail f)) = ([.resumeAt f],[]) ∧
    (Frame.resume true (.resumeAt f)).1 = [] := by
  simp [Frame.resume,h]

theorem hsa_detach_ids (b : Board) (old : List String) :
    (detach b old).ex.map Prod.fst = b.ex.map Prod.fst := by
  simp [detach,Function.comp_def]

theorem hsa_remote (b : Board) (old : List String) (i : Nat) (a : String)
    (h : (i,a) ∈ b.ex) (d : toString i ∈ old) (z : b.position a = "远方") :
    (i,"库存") ∈ (detach b old).ex := by
  apply List.mem_map.mpr
  exact ⟨(i,a),h,by simp [d,z,boards]⟩

theorem wm_skip (c : Config) (p : Core) (m : c.m = "WM") (d : c.d = some 0)
    (h : p.lock = none) (x : 4 ≤ p.board.meter.getD 0)
    (failure : "失败" ∈ p.demands) : outcome (branch c p).1 = some ["J"] := by
  have hf : p.demands.any (["主人公死亡","失败"].contains ·) = true :=
    List.any_eq_true.mpr ⟨"失败",failure,by decide⟩
  simp [branch,h,m,d,x,finish,outcome,Id.run]
  rw [if_neg (fun bad => (bad _ failure).2 rfl)]

theorem ahr_pair (c : Config) (a : Casting) (f g : String) (h : a ∈ c.roster)
    (r : c.originalRole a = some ⟨f,some g⟩) :
    (a.name,"表") ∈ questionKeys c ∧ (a.name,"里") ∈ questionKeys c := by
  constructor <;> exact List.mem_flatMap.mpr ⟨a,h,by simp [r]⟩

theorem ll_lock_stable (c : Config) (p : Core) (w : Seats) (h : p.lock = some w) :
    p.checkLock c = p ∧ outcome (branch c p).1 = some w := by
  simp [Core.checkLock,branch,h,finish,outcome,Id.run]

theorem optional_progress (s : State) (p : Core) :
    ∃ g, .pick g (.choice "结束" []) ∈ (optionalInstruction s p).instruction.labels := by
  simp [optionalInstruction,Live.pick,Instruction.labels]

theorem discussion_progress (s : State) (p : Core) (h : s.now = p) (pc : p.pc = .discuss) :
    ∃ l t, step s l = .ok t := by
  by_cases d : s.config.d = some 1
  · refine ⟨.pick heroes (.vote false),(allowed_iff _ _).mp ?_⟩
    simp [enabled,instruction,h,pc,d,Pure.pure,Except.pure,Except.map,Bind.bind,Except.bind,Instruction.labels]
  · refine ⟨.auto,(allowed_iff _ _).mp ?_⟩
    simp [enabled,instruction,h,pc,d,Pure.pure,Except.pure,Except.map,Bind.bind,Except.bind,Instruction.labels]

end Forward
