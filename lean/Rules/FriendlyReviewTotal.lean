import Rules.FriendlyReviewSample
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000

theorem bound_at {s n}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (norm : normalize program s = .ok (some n)) :
    n.node ∈ program.nodes ∧ Closed program.schema n.node.point program.library ∧
      bindOffer program.library (here s n) n.env n.node.offer = .ok (n.mode,n.dom,n.binding) := by
  obtain ⟨_,active,mem,_,_,offer⟩ := normalized_offer norm
  obtain ⟨_,inspected⟩ := verify_checked verified mem
  have env := (resolve_necessary verified full (normalized_at active norm)).2.1
  exact ⟨mem,inspected.library,by rw [env]; exact offer⟩

theorem actual_six {s n} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (norm : normalize program s = .ok (some n))
    (pt : n.node.point = 200) :
    ∃ a, Real (here s n) a ∧ n.dom = singles a.raw ∧
      effective program s policy = .ok (some (replace n a.rowsKept)) := by
  obtain ⟨mem,closed,bound⟩ := bound_at verified full norm
  have only : program.nodes.filter (·.point == 200) = [slot 0] := rfl
  have node : n.node = slot 0 := List.mem_singleton.mp
    (only ▸ (List.mem_filter.mpr ⟨mem,show (n.node.point == 200) = true by simp [pt]⟩))
  have sel : n.node.offer = .select ownerGroup (expr "G7.第六阶段") := by rw [node]; rfl
  rw [sel] at bound
  have reads : Readable program.schema 200 (here s n) := by
    rw [← pt]; exact complete_reads full _
  rw [pt] at closed
  obtain ⟨a,real⟩ := sample_exists reads closed
  have arg : eval program.library (here s n) n.env (.b true) = .ok (.b true) := by
    rw [E.b,eval.eq_1]; rfl
  have raw := apply_call raw_site arg (output := .many .seq optionT a.raw) real.values.1
  have effectiveRows := apply_call six_site arg (output := .many .seq optionT a.rowsKept) real.values.2
  have selected : policy.lookup n.node.point = some (expr "G7.有效第六阶段") := by rw [pt]; rfl
  have orig := raw_rows bound raw
  have checked := kept selected sel orig effectiveRows (List.cons_ne_nil _ _) a.order.subset
  exact ⟨a,real,orig,by simp [effective,norm,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

structure Wizard (s : Snapshot) (c : Retry.Context) : Prop where
  wm : eval wizardLib s unitEnv (moduleIs "WM") = .ok (.b c.wm)
  slot : eval wizardLib s unitEnv Stock.meter = .ok (.n c.now.ex)
  facts : eval wizardLib s unitEnv (conditions false active) = .ok c.now.facts

theorem actual_wizard {s n} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (norm : normalize program s = .ok (some n))
    (pt : n.node.point = 219) :
    ∃ c, Wizard (here s n) c ∧ n.dom = singles [stopV "放弃",stopV "加槽"] ∧
      effective program s policy = .ok (some (replace n (wizardRows c))) := by
  obtain ⟨mem,closed,bound⟩ := bound_at verified full norm
  have only : program.nodes.filter (·.point == 219) = [slot 39,slot 50] := rfl
  have node : n.node ∈ [slot 39,slot 50] := by
    rw [← only]; exact List.mem_filter.mpr ⟨mem,by simp [pt]⟩
  have sel : n.node.offer = .select (Flow.grantOne leader) wizardMenu := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at node
    rcases node with e|e <;> rw [e] <;> rfl
  have reads : Readable program.schema 219 (here s n) := by
    rw [← pt]; exact complete_reads full _
  rw [pt] at closed
  have lib := suffixClosed closed wizard_site
  obtain ⟨wc,mc,fc⟩ := wizard_checks
  obtain ⟨_,w,wt⟩ := eval_total reads lib (vacuous unitEnv) wc
  obtain ⟨wm,rfl⟩ := typed_bit wt
  obtain ⟨_,m,mt⟩ := eval_total reads lib (vacuous unitEnv) mc
  obtain ⟨ex,rfl⟩ := typed_nat mt
  obtain ⟨facts,f,_⟩ := eval_total reads lib (vacuous unitEnv) fc
  have raw : eval program.library (here s n) n.env wizardMenu =
      .ok (.many .seq optionT [stopV "放弃",stopV "加槽"]) := by
    rw [wizardMenu,E.cat,eval.eq_5,finish_value,finish_value]; rfl
  refine ⟨⟨wm,⟨ex,facts⟩⟩,⟨w,m,f⟩,?_, enabled_wizard pt sel norm bound w m f⟩
  rw [sel] at bound
  exact raw_rows bound raw

theorem reduced {n : Normal} {xs ys} (dom : n.dom = singles xs) (nonempty : ys ≠ [])
    (sub : List.Sublist ys xs) :
    (replace n ys).labels ≠ [] ∧ (replace n ys).labels.Sublist n.labels := by
  rw [menu_labels]
  constructor
  · simpa using nonempty
  · have formula : n.labels = xs.map (fun x => ⟨n.mode,[x]⟩) := by
      simp [Normal.labels,dom,singles,Domain.enumerate,Function.comp_def]
    rw [formula]
    exact sub.map _

theorem review_total {s n} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (norm : normalize program s = .ok (some n))
    (nonempty : n.labels ≠ []) :
    ∃ m, effective program s policy = .ok (some m) ∧ m.labels ≠ [] ∧ m.labels.Sublist n.labels := by
  by_cases six : n.node.point = 200
  · obtain ⟨a,_,orig,on⟩ := actual_six verified full norm six
    exact ⟨_,on,reduced orig (List.cons_ne_nil _ _) a.order⟩
  by_cases wizard : n.node.point = 219
  · obtain ⟨c,_,orig,on⟩ := actual_wizard verified full norm wizard
    have sub : (wizardRows c).Sublist [stopV "放弃",stopV "加槽"] := by
      unfold wizardRows
      split <;> simp
    exact ⟨_,on,reduced orig (List.cons_ne_nil _ _) sub⟩
  exact ⟨n,unchanged six wizard norm,nonempty,List.Sublist.refl _⟩

def ReviewedProgress (s : State) :=
  ∃ n m, normalize program s = .ok (some n) ∧ effective program s policy = .ok (some m) ∧
    m.labels ≠ [] ∧ m.labels.Sublist n.labels ∧
    ∀ l, l ∈ m.labels ↔ ∃ u, reviewStep program s policy l = .ok u

theorem review_progress {s}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (raw : Progress program s) : ReviewedProgress s := by
  obtain ⟨labels,enabled,nonempty,steps⟩ := raw
  cases norm : normalize program s with
  | error _ => simp [Machine.enabled,norm,Except.map] at enabled
  | ok n =>
    cases n with
    | none =>
      simp [Machine.enabled,norm,Except.map] at enabled
      exact False.elim (nonempty enabled)
    | some n =>
      have eq : n.labels = labels := by simpa [Machine.enabled,norm,Except.map] using enabled
      subst labels
      obtain ⟨m,selected,nonempty',sub⟩ := review_total verified full norm nonempty
      refine ⟨n,m,norm,selected,nonempty',sub,?_⟩
      intro l
      constructor
      · intro mem
        obtain ⟨u,step⟩ := (steps _).mp (sub.subset mem)
        exact ⟨u,reviewStep_iff.mpr ⟨step,m,selected,mem⟩⟩
      · rintro ⟨_,e⟩
        obtain ⟨_,_,ok,mem⟩ := reviewStep_iff.mp e
        rw [selected] at ok
        cases ok
        exact mem

theorem reachable_review {c first s}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first) (reachable : Reach program first s)
    (raw : Progress program s) : ReviewedProgress s :=
  review_progress verified (Invariant.reachable_layout init reachable).1 raw

end Rule.Friendly.Evidence
