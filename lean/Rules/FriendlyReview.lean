import Rules.FriendlyExact
import Rules.Round

namespace Rule.Friendly.Evidence
open Machine Space Safety Casting Round
set_option maxRecDepth 4096

def singles (xs : List V) : Domain V := .rows (xs.map fun x => [x])
def replace (n : Normal) (xs : List V) := {n with dom := singles xs}

theorem kept {p : Program} {s} {n : Normal} {rule : Policy} {who orig root t} {raw xs : List V}
    (lookup : List.lookup n.node.point rule = some root)
    (select : n.node.offer = .select who orig)
    (before : n.dom = singles raw)
    (run : eval p.library (restrict p.schema n.node.point (snapshot s)) n.env root =
      .ok (.many .seq t xs))
    (nonempty : xs ≠ []) (subset : xs ⊆ raw) :
    reviewed p s rule n = .ok (replace n xs) := by
  have ok : (xs.map fun x => [x]).all (fun row => n.dom.accepts row) := by
    apply List.all_eq_true.mpr
    intro r h
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
    apply (Domain.accepts_iff ..).mpr
    rw [before,singles,Domain.enumerate]
    exact List.mem_map.mpr ⟨x,subset mem,rfl⟩
  simp [reviewed,lookup,select,run,ok,nonempty,Bind.bind,Except.bind,Pure.pure,Except.pure,
    replace,singles]

theorem unchanged {s} {n : Normal} (ordinary : n.node.point ≠ 200) (other : n.node.point ≠ 219)
    (normalized : normalize program s = .ok (some n)) :
    effective program s policy = .ok (some n) := by
  have skip : policy.lookup n.node.point = none := by
    have h : (n.node.point == 200) = false := by simp [ordinary]
    have g : (n.node.point == 219) = false := by simp [other]
    simp [policy,List.lookup_cons,h,g]
  simp [effective,normalized,reviewed,skip,Bind.bind,Except.bind,Pure.pure,Except.pure]

def rest (lib : Library) (k : String) := ((locate k lib).map Prod.snd).getD []
def sixLib := rest program.library "G7.有效第六阶段"
def menuLib := rest sixLib "G7.有效友好"
def wizardLib := rest program.library "G7.有效巫师"
def rawLib := rest program.library "G7.第六阶段"

set_option maxHeartbeats 1500000 in
theorem six_site :
    locate "G7.有效第六阶段" program.library =
      some (pureDef "G7.有效第六阶段" (seqT optionT) sixEffective, sixLib) := by rfl
theorem menu_site : locate "G7.有效友好" sixLib = some (reviewFormula,menuLib) := by rfl
theorem menu_tag : locate "项目裁定.有效声明" menuLib =
    some (tag,rest menuLib "项目裁定.有效声明") := by rfl
theorem wizard_site : locate "G7.有效巫师" program.library =
    some (pureDef "G7.有效巫师" (seqT optionT) effectiveWizard, wizardLib) := by rfl
theorem wizard_tag : locate "项目裁定.有效声明" wizardLib =
    some (tag,rest wizardLib "项目裁定.有效声明") := by rfl
theorem raw_site : locate "G7.第六阶段" program.library =
    some (pureDef "G7.第六阶段" (seqT optionT) sixMenu,rawLib) := by rfl

def here (s : State) (n : Normal) := restrict program.schema n.node.point (snapshot s)
def unitEnv : Row := [("_单位",.b true)]

theorem raw_rows {lib s env who original m b dom t rows}
    (bind : bindOffer lib s env (.select who original) = .ok (m,dom,b))
    (run : eval lib s env original = .ok (.many .seq t rows)) : dom = singles rows := by
  unfold bindOffer at bind
  obtain ⟨_,_,r⟩ := Cost.ok_bind bind
  obtain ⟨_,_,r⟩ := Cost.ok_bind r
  rw [run] at r
  cases r
  rfl

theorem enabled_six {s} {n : Normal} {who tree xs owner a param}
    (point : n.node.point = 200)
    (sel : n.node.offer = .select who (expr "G7.第六阶段"))
    (norm : normalize program s = .ok (some n))
    (bound : bindOffer program.library (here s n) n.env n.node.offer = .ok (n.mode,n.dom,n.binding))
    (left : eval rawLib (here s n) unitEnv treeMenu = .ok (.many .seq optionT tree))
    (baseRows : eval rawLib (here s n) unitEnv (offeredRows (regular leader)) =
      .ok (.many .seq choiceT (List.map encoded xs)))
    (input : eval sixLib (here s n) unitEnv (regular leader) = .ok param)
    (sameTree : eval sixLib (here s n) unitEnv treeMenu = .ok (.many .seq optionT tree))
    (trace : Inputs menuLib (here s n) [("查询",param)] (v "查询") owner xs a) :
    effective program s policy = .ok (some (replace n (sixRows tree xs owner a))) := by
  rw [sel] at bound
  have arg : eval program.library (here s n) n.env (.b true) = .ok (.b true) := by
    rw [E.b,eval.eq_1]; rfl
  have raw := apply_call raw_site arg (output := .many .seq optionT
    (stopV "结束" :: (tree ++ xs.map Prod.fst))) (six_raw left baseRows)
  have cooked := apply_call six_site arg (output := .many .seq optionT (sixRows tree xs owner a))
    (six_value menu_site menu_tag input sameTree trace)
  have selected : policy.lookup n.node.point = some (expr "G7.有效第六阶段") := by rw [point]; rfl
  have checked := kept selected sel (raw_rows bound raw) cooked
    (List.cons_ne_nil _ _) (six_order owner tree xs a).subset
  simp [effective,norm,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem enabled_wizard {s} {n : Normal} {who} {c : Retry.Context}
    (point : n.node.point = 219)
    (sel : n.node.offer = .select who wizardMenu)
    (norm : normalize program s = .ok (some n))
    (bound : bindOffer program.library (here s n) n.env n.node.offer = .ok (n.mode,n.dom,n.binding))
    (wm : eval wizardLib (here s n) unitEnv (moduleIs "WM") = .ok (.b c.wm))
    (slot : eval wizardLib (here s n) unitEnv Stock.meter = .ok (.n c.now.ex))
    (cond : eval wizardLib (here s n) unitEnv (conditions false active) = .ok c.now.facts) :
    effective program s policy = .ok (some (replace n (wizardRows c))) := by
  rw [sel] at bound
  have raw : eval program.library (here s n) n.env wizardMenu =
      .ok (.many .seq optionT [stopV "放弃",stopV "加槽"]) := by
    rw [wizardMenu,E.cat,eval.eq_5,finish_value,finish_value]; rfl
  have arg : eval program.library (here s n) n.env (.b true) = .ok (.b true) := by
    rw [E.b,eval.eq_1]; rfl
  have cooked := apply_call wizard_site arg (output := .many .seq optionT (wizardRows c))
    (wizard_exact wizard_tag wm slot cond)
  have selected : policy.lookup n.node.point = some (expr "G7.有效巫师") := by rw [point]; rfl
  have sub : wizardRows c ⊆ [stopV "放弃",stopV "加槽"] := by
    intro x m
    rcases (wizard_both _ _).mp m with rfl|⟨rfl,_⟩ <;> simp
  have checked := kept selected sel (raw_rows bound raw) cooked (List.cons_ne_nil _ _) sub
  simp [effective,norm,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem contained {p s rule n m}
    (norm : normalize p s = .ok (some n))
    (selected : effective p s rule = .ok (some m)) :
    m.labels ⊆ n.labels := by
  rw [effective,norm] at selected
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at selected
  cases h : reviewed p s rule n with
  | error e => rw [h] at selected; contradiction
  | ok x =>
    rw [h] at selected
    cases selected
    rw [reviewed] at h
    split at h
    · split at h
      · obtain ⟨v,r,h⟩ := Cost.ok_bind h
        split at h <;> try contradiction
        simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i ok
        cases h
        intro l m
        obtain ⟨row,mem,rfl⟩ := List.mem_map.mp m
        apply List.mem_map.mpr
        refine ⟨row,?_,rfl⟩
        apply (Domain.accepts_iff ..).mp
        rw [Bool.not_eq_true,Bool.not_eq_false'] at ok
        exact List.all_eq_true.mp ok _ mem
      · contradiction
    · cases h; exact fun _ h => h

theorem menu_labels (n : Normal) (xs : List V) :
    (replace n xs).labels = xs.map (fun x => ⟨n.mode,[x]⟩) := by
  simp [replace,Normal.labels,singles,Domain.enumerate,Function.comp_def]

theorem returned {p s n rule} {l : Label} (ready : Progress p s)
    (norm : normalize p s = .ok (some n))
    {ys : List V} (selected : effective p s rule = .ok (some (replace n ys)))
    :
    (∃ u, reviewStep p s rule l = .ok u) ↔ ∃ x ∈ ys, l = ⟨n.mode,[x]⟩ := by
  have subset := contained norm selected
  obtain ⟨ls,enabledList,_,all⟩ := ready
  have eq : n.labels = ls := by simpa [Machine.enabled,norm,Except.map] using enabledList
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨_,m,k,mem⟩ := reviewStep_iff.mp e
    rw [selected] at k
    cases k
    rw [menu_labels] at mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨x,h,rfl⟩
  · rintro ⟨x,h,rfl⟩
    have mem : Label.mk n.mode [x] ∈ (replace n ys).labels := by
      rw [menu_labels]
      exact List.mem_map.mpr ⟨x,h,rfl⟩
    obtain ⟨u,edge⟩ := (all _).mp (eq ▸ subset mem)
    exact ⟨u, reviewStep_iff.mpr ⟨edge,_,selected,mem⟩⟩

theorem unchanged_edges {s} {n : Normal} (ordinary : n.node.point ≠ 200) (other : n.node.point ≠ 219)
    (norm : normalize program s = .ok (some n)) (l : Label) (t : State) :
    reviewStep program s policy l = .ok t ↔ step program s l = .ok t := by
  rw [reviewStep_iff]
  refine ⟨And.left,fun h => ⟨h,n,unchanged ordinary other norm,?_⟩⟩
  obtain ⟨m,h',mem,_⟩ := edge_iff.mp h
  rw [norm] at h'
  cases h'
  exact mem

end Rule.Friendly.Evidence
