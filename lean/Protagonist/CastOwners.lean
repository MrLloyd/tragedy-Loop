import Protagonist.CastPlot
import Protagonist.ModuleForget

namespace Joint.CastStage
open Rule SlotRelation

def fsStructure (p : Structure) :=
  ["FS.R1","FS.R2","FS.R3"].contains p.y &&
  p.x.all (["FS.R4","FS.R5","FS.R6"].contains ·) &&
  (p.slots.map Slot.front).count "主谋" == (if p.y == "FS.R2" then 0 else 1) &&
  (p.y == "FS.R2" || !(p.outsiders.contains "主谋"))

def loadedFS := (Make.structures "FS").mapM (Make.loadSlots "FS")

theorem panel_plan {p : Plan} {cap} {t : Panel} (mem : t ∈ p.panels cap) :
    t.input.p ∈ p.plans := by
  have same : p.panels cap = panels p.seed p.plans p.allowed cap := by
    unfold Plan.panels
    split
    · rename_i h
      rw [p.first.correct,beq_iff_eq.mp h]
    · rfl
  rw [same] at mem
  obtain ⟨r,_,m⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  exact h

theorem from_loaded {q : Query} {p : Plan} (made : makePlan q = .ok p)
    (fs : p.seed.m = "FS") {plan : Structure} (m : plan ∈ p.plans) :
    plan ∈ loadedFS.toOption.getD [] := by
  unfold makePlan at made
  simp only [SlotBridge.bindOK] at made
  obtain ⟨ps,prep,r⟩ := made
  cases r
  change q.rankedSeed.m = "FS" at fs
  unfold prepare at prep
  rw [fs] at prep
  change loadedFS = .ok ps at prep
  rw [prep]
  dsimp only at m
  split at m
  · exact m
  · rcases List.mem_append.mp m with a|b
    · exact (List.mem_filter.mp a).1
    · exact (List.mem_filter.mp b).1

theorem alternative {s g cap i d} (dec : Decoded s g cap i d) :
    d.alt = [] ∨ "局外人" ∈ g.names ∧
      ∃ k ∈ g.p.outsiders, d.alt = [("局外人",Slot.mk k none [])] := by
  have h := dec.2.2.2.1
  unfold outside at h
  split at h
  · rename_i yes
    obtain ⟨k,m,eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    exact .inr ⟨List.contains_iff_mem.mp yes,k,m,eq.symm⟩
  · exact .inl (List.mem_singleton.mp (List.mem_of_getElem? h))

theorem named_projections {s g cap i d} (dec : Decoded s g cap i d) :
    (named g.sorted d.sem).map Prod.fst = g.sorted.map Prod.fst ∧
      (named g.sorted d.sem).map Prod.snd = d.sem := by
  have size := (g.length_ok dec.1).1.trans g.order.length_eq.symm
  exact ⟨List.map_fst_zip (Nat.le_of_eq size.symm),List.map_snd_zip (Nat.le_of_eq size)⟩

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}

def masters (u : Given) := (u.filter fun v => v.2.front == "主谋").map Prod.fst

theorem owned {u : Given} {a : String} :
    a ∈ masters u ↔ ∃ r, (a,r) ∈ u ∧ r.front = "主谋" := by
  simp [masters,List.mem_map,List.mem_filter]

theorem master_count (u : Given) :
    (masters u).length = ((u.map Prod.snd).map Slot.front).count "主谋" := by
  induction u with
  | nil => rfl
  | cons a xs ih =>
    simp only [masters,List.filter_cons,List.map_cons,List.count_cons] at *
    cases e : a.2.front == "主谋" <;> simp [e,ih]

theorem core_count (dec : Decoded s g cap i d) (checked : fsStructure g.p = true) :
    (masters (named g.sorted d.sem)).length = (if g.p.y == "FS.R2" then 0 else 1) := by
  have perm := ((g.exact_iff _).mp dec.1).1.map Slot.front
  rw [master_count,(named_projections dec).2,perm.count_eq,Input.stock,
    List.map_append,List.count_append,List.map_replicate]
  have no : ∀ n, (List.replicate n civilian.front).count "主谋" = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,List.count_cons,civilian] at *
                   exact ih
  rw [no,Nat.add_zero]
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2

theorem master_owner (dec : Decoded s g cap i d) (checked : fsStructure g.p = true) :
    ∃ o ∈ Plot.owners g.p.y g.names, masters (assignment g d) = Option.toList o := by
  have one := core_count dec checked
  have unique := (Bool.and_eq_true_iff.mp checked).2
  have append : masters (assignment g d) =
      masters d.alt ++ masters (named g.sorted d.sem) := by
    simp [assignment,masters,List.filter_append]
  rw [append,Plot.owners]
  split
  · rename_i r2
    rw [if_pos r2] at one
    rw [List.length_eq_zero_iff.mp one,List.append_nil]
    rcases alternative dec with blank | ⟨outside,k,_,eq⟩
    · exact ⟨none,by split <;> simp,by rw [blank]; rfl⟩
    · rw [eq,if_pos (List.contains_iff_mem.mpr outside)]
      by_cases hit : k = "主谋"
      · exact ⟨some "局外人",by simp,by subst k; rfl⟩
      · exact ⟨none,by simp,by simp [masters,hit]⟩
  · rename_i other
    rw [if_neg other] at one
    obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp one
    have inNames : a ∈ g.cards := by
      obtain ⟨r,m,_⟩ := owned.mp (show a ∈ masters (named g.sorted d.sem) by simp [eq])
      have name : a ∈ (named g.sorted d.sem).map Prod.fst := List.mem_map_of_mem m
      rw [(named_projections dec).1] at name
      exact g.order.subset name
    have no : masters d.alt = [] := by
      rcases alternative dec with blank | ⟨_,k,mem,alt⟩
      · rw [blank]; rfl
      have ne : k ≠ "主谋" := by
        intro yes
        subst k
        simp [other,List.contains_iff_mem.mpr mem] at unique
        exact unique mem
      simp [masters,alt,ne]
    exact ⟨some a,List.mem_map_of_mem inNames,by rw [no,List.nil_append,eq]; rfl⟩

theorem constrained {flag : Bool} {xs : List String} {a : Option String}
    (mem : a ∈ Plot.alternatives flag none xs) : a ∈ Plot.alternatives flag a xs := by
  cases flag <;> cases a <;> simp_all [Plot.alternatives]

theorem agreement {o : Option String} (dec : Decoded s g cap i d)
    (ok : Casting.Valid (CastWire.expected s g d))
    (eq : masters (assignment g d) = o.toList)
    {a : String} {r : Slot} (m : (a,r) ∈ assignment g d) :
    a ≠ "模仿犯" ∧ (o = some a ↔ r.front = "主谋") := by
  constructor
  · rcases List.mem_append.mp m with left|right
    · exact (CastWire.given_names dec (List.mem_map_of_mem (List.mem_append_right _ left))).2
    · have name : a ∈ (named g.sorted d.sem).map Prod.fst := List.mem_map_of_mem right
      rw [(named_projections dec).1] at name
      exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp (g.order.subset name)).2).2
  change a ∈ o ↔ _
  rw [← Option.mem_toList,← eq,owned]
  constructor
  · rintro ⟨u,mem,yes⟩
    have nd := ModuleSupport.whole_nodup dec ok
    have h := Option.some.inj ((SlotBridge.lookup_mem nd m).symm.trans (SlotBridge.lookup_mem nd mem))
    exact h.symm ▸ yes
  · exact fun yes => ⟨r,m,yes⟩

def assignedChoice (g : Input) (d : Digits) (o : Option String) : Plot.Choice :=
  ⟨o,parameter d.ex "copy",parameter d.ex "territory",g.p.x.contains "FS.R6"⟩

theorem choose (dec : Decoded s g cap i d) (checked : fsStructure g.p = true)
    {q root} (init : Start q (d.json s g) root) :
    ∃ o, masters (assignment g d) = Option.toList o ∧
      assignedChoice g d o ∈ Plot.choices g.p.y g.p.x g.names (fronts (assignment g d))
        (parameter d.ex "copy") (parameter d.ex "territory") := by
  obtain ⟨o,valid,eq⟩ := master_owner dec checked
  obtain ⟨co,ar⟩ := extra_options dec
  refine ⟨o,eq,Plot.choices_iff.mpr ⟨valid,constrained co,constrained ar,rfl,?_⟩⟩
  intro ar h
  obtain ⟨⟨a,r⟩,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨ne,iff⟩ := agreement dec (ModuleSupport.parsed_ok dec init) eq m
  change (if a == "模仿犯" then _ else o == some a) = (r.front == "主谋")
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq,if_neg (show ¬a = "模仿犯" from ne)] using iff

end Joint.CastStage
