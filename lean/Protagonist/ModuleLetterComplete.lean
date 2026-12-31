import Protagonist.ModuleLetterAnnounce

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

open Rule.Friendly.Evidence Rule.Agree
variable {j : Lean.Json} {u : State} {n : Normal} {l : Label} {guard : E}
    {out : Machine.Exit} {k : String} {xs : List String} {wins : V}
variable {ms old : List Message} {mid post : Snapshot} {raw wire : V} {m : Message} {v : Joint.View}
variable {z : State} {row : Row}

theorem C_case {c : Context} (cast : Real.Cast s g d)
    (phase : r.prior.phase = "轮末") (dest : r.post.phase = "C推理" ∨ r.post.phase = "决战准备")
    (kind : r.kind ≠ "终局")
    (selected_ : (r.post.phase == "C推理") = (ruleOff g.p.x "C" && !off s g d r.prior)) :
    Origins.LettersOK c (exactScope s g d) r := by
  rw [Origins.LettersOK]
  split
  · trivial
  unfold Read.kind at kind
  rcases dest with final|final
  · rw [final,beq_self_eq_true,eq_comm,Bool.and_eq_true,Bool.not_eq_true'] at selected_
    simp +decide [phase,final,selected cast,selected_.2]
    exact List.contains_iff_mem.mp (show g.p.x.contains "LL.R8" = true from selected_.1)
  have test : (g.p.x.contains "LL.R8") = true → off s g d r.prior = true := by
    intro yes
    change ruleOff g.p.x "C" = true at yes
    rw [final,yes,Bool.true_and] at selected_
    cases h : off s g d r.prior
    · rw [h] at selected_;exact False.elim ((by decide : ("决战准备" == "C推理") ≠ !false) selected_)
    · rfl
  simp +decide [phase,final,kind,selected cast]
  exact fun m => test (List.contains_iff_mem.mpr m)

theorem fork_phase (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : s.m = "LL") (seat : v.seat ∈ who) (reach : Reach Round.program root t)
    (tr : Transit t u l n row guard out) (rest : Reach Round.program t z)
    (seen : SeenPanel t u v.seat r)
    (phase : r.prior.phase = "轮末") (dest : r.post.phase = "C推理" ∨ r.post.phase = "决战准备")
    (kind : r.kind ≠ "终局") :
    Origins.LettersOK (observed z q v) (exactScope s g d) r := by
  have safe := intact_origin dec init
  have clock := panel_phase init.1 reach seat safe
  rw [← seen.before,phase] at clock
  have later := panel_phase init.1 (.extend reach tr.raw) seat safe
  rw [← seen.after] at later
  have atEnd := phase_end init.1 reach clock tr.pc
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp final_nodes _ tr.mem)).2
  simp only [forkNode,List.contains_iff_mem.mpr atEnd,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at test
  rcases test with same|⟨⟨key,pt⟩,write⟩
  · have eq := (V.key.inj (Option.some.inj (later.symm.trans ((tr.unchanged same).trans clock)))).2
    rw [eq] at dest;rcases dest with e|e <;> contradiction
  obtain ⟨_,post,look⟩ := tr.write write
  cases Option.some.inj (later.symm.trans look)
  have pc := tr.pc.trans (congrArg pcAt key)
  have mode := rootMode dec init ll
  obtain ⟨_,auth,saved,_⟩ := during init.1 mode reach pc (by decide) rest q v
  have f := (view_bank tr).fields dec init reach mode (List.mem_filter.mp auth).1 saved
  have hold := saved_off dec init seat reach pc f
    (by rw [pt];exact window (t:=seqT Finale.recordT) (by decide +kernel))
  apply C_case (Real.cast dec init) phase dest kind
  rw [seen.before]
  exact f.afterPhase (Real.cast dec init) hold (by rw [pt];exact reaches_qualified init.1 reach) post dest

theorem step_then {x y z : State} (edge : step Round.program x l = .ok y)
    (rest : Reach Round.program y z) : Reach Round.program x z := by
  induction rest with
  | initial => exact .extend .initial edge
  | extend _ e ih => exact .extend ih e

theorem complete (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : s.m = "LL") (seat : v.seat ∈ who) (reach : Reach Round.program root z)
    (mem : r ∈ (observed z q v).notifications) :
    Origins.LettersOK (observed z q v) (exactScope s g d) r := by
  have active : r ∈ records {} 0 (visible z v.seat) := by
    simp only [observed,extract] at mem
    split at mem
    · contradiction
    exact (List.mem_filter.mp mem).1
  obtain ⟨t,u,n,l,ms,prev,norm,lab,ran,sent,m,more⟩ := (active_reads (start_log init) reach _ _).mp active
  have edge := edge_iff.mpr (show ∃ n, normalize Round.program t = .ok (some n) ∧
      l ∈ n.labels ∧ execute Round.program t n l = .ok u from ⟨_,norm,lab,ran⟩)
  obtain ⟨_,_,_,_,tr,eq,_⟩ := edge_data init.1 prev edge
  cases Option.some.inj (Except.ok.inj (norm.symm.trans eq))
  have rest := step_then edge more
  by_cases kind : r.kind = "终局"
  · obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev norm lab sent
    exact terminal dec init ll seat prev tr rest h m kind
  by_cases arrived : r.prior.phase = "轮末" ∧ (r.post.phase = "C推理" ∨ r.post.phase = "决战准备")
  · have changed : r.changed = true := by
      rcases arrived with ⟨h,h'|h'⟩ <;> rw [Read.changed,h,h'] <;> decide
    have hop : Hop v.seat t u (slice t v.seat ms) := ⟨_,_,_,norm,lab,ran,sent,rfl⟩
    have seen := seen_panel init.1 prev norm lab ran sent seat (intact_origin dec init) m (hop.changed m changed)
    exact fork_phase dec init ll seat prev tr rest seen arrived.1 arrived.2 kind
  unfold Read.kind at kind
  by_cases final : r.prior.phase = "轮末"
  · have neither := fun h => arrived ⟨final,h⟩
    simp [Origins.LettersOK,kind,final,not_or.mp neither]
  simp [Origins.LettersOK,kind,final]

end Joint.ModuleSupport.Letters
