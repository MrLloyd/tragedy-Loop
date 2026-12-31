import Protagonist.SlotPriorLedger
import Protagonist.CastDelivery
import Protagonist.ModuleIntact

/-! 在尚未经过许可过滤的生成输入上证明正式原史必过每个槽。
    旧页只用当时授权首列的真实前缀，排序和过滤后的地址另行定位。 -/
namespace Joint.SlotPrior
open Support Rule Rule.Machine Rule.Deal SlotRelation CastStage ModuleSupport.Delta
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

variable {q now : Query} {p : Plan} {base : Input} {d : Digits} {cap i : Nat}
  {v : Joint.View} {vs : Target} {root t : State} {ls : List Label} {a : String}

def pool := ["大小姐","医生","护士","职员","男学生","女学生","神灵"]

theorem eligible (active : (gainsOf q).isEmpty = false) :
    q.header.m = "FS" ∧ q.seed.board.all (pool.contains ·.1) = true ∧
    q.target.head!.msgs ≠ [] ∧ (gainsOf q) = (q.target.head!.msgs.foldl consume {}).gains := by
  unfold gainsOf at active ⊢
  dsimp only at active ⊢
  split at active
  · rename_i h
    rw [if_pos h]
    obtain ⟨⟨m,ok⟩,_⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨eq_of_beq m,ok,?_,rfl⟩
    intro blank
    rw [blank,List.foldl_nil] at active
    contradiction
  · contradiction

theorem delayed {s : Seed} {r : Make.Roster} (mem : r ∈ Make.delayed s) :
    r.board.map Prod.fst ⊆ s.board.map Prod.fst ++ ["神灵","转校生"] := by
  unfold Make.delayed at mem
  dsimp only at mem
  obtain ⟨g,mg,more⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp more
  split at mg <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mg mx
  all_goals rcases mx with rfl|rfl
  all_goals first | subst g | rcases mg with rfl|rfl
  all_goals simp [List.subset_def] <;> first | exact fun {_} _ m => .inl ⟨_,m⟩ | exact fun {_} m => m.imp_right Or.inl | exact fun {_} m => m.imp_right Or.inr

theorem covered_names (made : makePlan q = .ok p)
    (roster : base.roster ∈ Make.delayed p.seed) (active : (gainsOf q).isEmpty = false) :
    base.names ⊆ q.seed.board.map Prod.fst ++ ["神灵","转校生"] := by
  have sub := delayed roster
  unfold makePlan at made
  simp only [SlotBridge.bindOK] at made
  obtain ⟨_,_,h⟩ := made
  cases h
  apply List.Subset.trans sub
  have ok := (eligible active).2.2.1
  have full : q.target.head!.msgs.isEmpty = false := by simpa using ok
  intro b m
  simp only [Query.rankedSeed,full,Bool.false_eq_true,if_false,Query.rankedSeed.rankedBoard,
    List.map_append,List.mem_append] at m
  apply List.mem_append.mpr
  rcases m with (left|right)|other
  · exact .inl (List.map_subset _ List.filter_sublist.subset left)
  · exact .inl (List.map_subset _ List.filter_sublist.subset right)
  · exact .inr other

theorem simple (active : (gainsOf q).isEmpty = false)
    (m : a ∈ q.seed.board.map Prod.fst ++ ["神灵","转校生"]) :
    a ≠ "大人物" ∧ a ≠ "UP主" ∧ a ≠ "临时工" ∧ a ≠ "模仿犯" := by
  have yes : a ∈ pool ++ ["神灵","转校生"] := by
    rcases List.mem_append.mp m with fromBoard|more
    · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp fromBoard
      exact List.mem_append_left _ (List.contains_iff_mem.mp (List.all_eq_true.mp (eligible active).2.1 x mem))
    · exact List.mem_append_right _ more
  exact (by decide : ∀ b ∈ pool ++ ["神灵","转校生"],
    b ≠ "大人物" ∧ b ≠ "UP主" ∧ b ≠ "临时工" ∧ b ≠ "模仿犯") _ yes

theorem before_gains {xs ys : List Msg} (part : xs <+: ys) :
    (xs.foldl consume {}).gains <+: (ys.foldl consume {}).gains := by
  obtain ⟨zs,rfl⟩ := part
  rw [List.foldl_append]
  generalize xs.foldl consume {} = s
  induction zs generalizing s with
  | nil => exact List.prefix_rfl
  | cons z zs ih =>
    rw [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (ih (consume s z))
    unfold consume
    split
    · exact List.prefix_rfl
    · exact ⟨_,rfl⟩

theorem support (made : makePlan q = .ok p)
    (roster : base.roster ∈ Make.delayed p.seed) (plan : base.p ∈ p.plans)
    (dec : Decoded p.seed base cap i d) (cols : now.target = v :: vs) (seat : v.seat ∈ who)
    (init : Start now (d.json p.seed base) root) (run : replay Round.program root ls = .ok t)
    (hit : exactView now.target t = true) (part : q.target.head!.msgs <+: v.msgs)
    (moduleEq : now.header.m = q.header.m) (active : (gainsOf q).isEmpty = false)
    (main : base.p.y = "FS.R3") (m : a ∈ masters (CastStage.assignment base d)) :
    (master,a) ∈ (inference q).domain := by
  have mode := (ModuleSupport.Calendar.agreement cols init dec).1.trans
    (moduleEq.trans (eligible active).1)
  have data := FSTable.loaded (from_loaded made mode plan)
  obtain ⟨o,valid,eq⟩ := master_owner dec data.1
  have owner : o = some a := by rw [eq,Option.mem_toList] at m;exact m
  subst o
  rw [Plot.owners,main,if_neg (by decide : ¬ ("FS.R3" == "FS.R2") = true)] at valid
  obtain ⟨name,inside,e⟩ := List.mem_map.mp valid
  cases e
  have sub := covered_names made roster active
  have listed := sub (List.mem_filter.mp inside).1
  obtain ⟨big,up,temp,copy⟩ := simple active listed
  have absent : "模仿犯" ∉ base.names := fun h => (simple active (sub h)).2.2.2 rfl
  have none : parameter d.ex "copy" = none := by
    have opt := (extra_options dec).1
    simpa [Plot.alternatives,absent] using opt
  have owned : OwnerAt _ _ _ _ _ (some a) :=
    ⟨dec,ModuleSupport.parsed_ok dec init,data.2,eq⟩
  have sel := checked_selection data.1
  have setup : Setup root (assignedChoice base d (some a)) a := by
    refine ⟨?_,⟨big,up⟩,?_,fun _ reach => (fs_config dec init reach mode sel).1,
      fun _ reach pc => owned.in_game init Invariant.installed_verify mode sel reach pc⟩
    · simp [Plot.Choice.holders,Plot.Choice.assigned,assignedChoice,temp,none]
    · intro z _ land
      rw [Plot.landCopied init.1,configured dec init .initial (k := "extra.territory") (by decide)] at land
      change some (CastWire.keyField d.ex "territory" "区域") = _ at land
      change parameter d.ex "territory" = some z
      cases e : parameter d.ex "territory" <;>
        simp [CastWire.keyField,CastWire.vKey,e] at land
      exact congrArg some land
  have result := ledger Invariant.installed_verify init.1 (intact_origin dec init) seat setup
    (replay_reach run)
  have full := List.all_eq_true.mp hit (v,0) (by simp [cols,List.zipIdx])
  have ok := (of_decide_eq_true full).1
  apply inferred listed
  rw [(eligible active).2.2.2]
  have same : v.msgs = visible t v.seat := ok.symm
  rw [same] at part
  exact List.Pairwise.sublist (before_gains part).sublist result.2.1

theorem permitted_in (made : makePlan q = .ok p)
    (roster : base.roster ∈ Make.delayed p.seed) (plan : base.p ∈ p.plans)
    (dec : Decoded p.seed base cap i d) (cols : now.target = v :: vs) (seat : v.seat ∈ who)
    (init : Start now (d.json p.seed base) root) (run : replay Round.program root ls = .ok t)
    (hit : exactView now.target t = true) (part : q.target.head!.msgs <+: v.msgs)
    (moduleEq : now.header.m = q.header.m) :
    ∀ a y, (a,y) ∈ (base.sorted.map Prod.fst).zip d.sem →
      Support.restrictSlots q base.p.y base.p.x a y.front y.back = true := by
  intro a y m
  by_cases active : (gainsOf q).isEmpty = false
  · by_cases main : base.p.y = "FS.R3"
    · by_cases sub : base.p.x = ["FS.R6"]
      · by_cases assigned : y.front = master
        · have owns : a ∈ masters (CastStage.assignment base d) :=
            CastStage.owned.mpr ⟨y,List.mem_append_right _ m,assigned⟩
          rw [main,sub,assigned,SlotBridge.restricted q active]
          exact List.contains_iff_mem.mpr
            (support made roster plan dec cols seat init run hit part moduleEq active main owns)
        · simp [restrictSlots,active,assigned]
      · simp [restrictSlots,active,sub]
    · simp [restrictSlots,active,main]
  · rw [SlotBridge.unrestricted _ (by simpa using active)]
    rfl

theorem permitted (made : makePlan q = .ok p)
    (roster : base.roster ∈ Make.delayed p.seed) (plan : base.p ∈ p.plans)
    (dec : Decoded p.seed base cap i d) (cols : q.target = v :: vs) (seat : v.seat ∈ who)
    (init : Start q (d.json p.seed base) root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) :
    ∀ a y, (a,y) ∈ (base.sorted.map Prod.fst).zip d.sem →
      Support.restrictSlots q base.p.y base.p.x a y.front y.back = true :=
  permitted_in made roster plan dec cols seat init run hit (by rw [cols]; exact List.prefix_rfl) rfl

theorem permitted_earlier (made : makePlan q = .ok p)
    (roster : base.roster ∈ Make.delayed p.seed) (plan : base.p ∈ p.plans)
    (dec : Decoded p.seed base cap i d) (cols : now.target = v :: vs) (seat : v.seat ∈ who)
    (init : Start now (d.json p.seed base) root) (run : replay Round.program root ls = .ok t)
    (hit : exactView now.target t = true) (ext : now.extendsOld q = true) :
    ∀ a y, (a,y) ∈ (base.sorted.map Prod.fst).zip d.sem →
      Support.restrictSlots q base.p.y base.p.x a y.front y.back = true := by
  simp only [Query.extendsOld,Bool.and_eq_true,decide_eq_true_eq] at ext
  apply permitted_in made roster plan dec cols seat init run hit _ (congrArg Header.m ext.1.1.1.2)
  cases old : q.target with
  | nil =>
    have no := ext.1.2
    simp [cols,old] at no
  | cons x xs =>
    have pre := List.all_eq_true.mp ext.2 (x,v) (by simp [cols,old])
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pre).1).2

end Joint.SlotPrior
