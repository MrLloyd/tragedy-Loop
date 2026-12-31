import Protagonist.ModuleIncidentHero

/-! 第十一列只可能由廷达罗斯之嗅置真。空轨、空选择和孤守路径都不设置追猎。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Agree Rule.Source Rule.Event
variable {expr : E} {val : V} {m : String}

theorem after_columns {lib snap env x ds n out P}
    (ok : ∀ y, eval lib snap env x = .ok y → InPath P (List.replicate n .right ++ ds) y)
    (read : eval lib snap env (Event.afterCols n x) = .ok out) : InPath P ds out := by
  induction n generalizing ds out with
  | zero => exact ok _ read
  | succ n ih =>
    rw [Event.afterCols,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] at read
    apply unright _ read
    intro z h
    apply ih _ h
    intro y got
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using ok y got

def cell (n : Nat) : List Way := List.replicate n .right ++ [.left]
def Off (n : Nat) := InPath (· = .b false) (Incident.cell n)
def leaf (x : E) (ds : List Way) := ds.isEmpty && sameE x (.b false)

theorem observed_false {ds}
    (shape : inspect leaf expr ds = true) (run : eval lib snap env expr = .ok val) :
    InPath (· = .b false) ds val := by
  apply inspect_ok (valid := fun _ => True) _ _ shape trivial run
  · intros;trivial
  intro env _ x path tag val read
  obtain ⟨empty,same⟩ := Bool.and_eq_true_iff.mp tag
  rw [List.isEmpty_iff.mp empty]
  rw [sameE_eq same,E.b,eval.eq_1] at read
  cases read;rfl

theorem only_chase (mode : m ≠ "WM") (valid : Track.Local m key) : key ≠ "WM.E5" := by
  have check : ∀ x ∈ incidentRows, x.2.1 = "WM.E5" → x.1 = "WM" := by decide +kernel
  intro eq
  rcases valid with rfl|seen
  · contradiction
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp seen
  obtain ⟨inside,here⟩ := List.mem_filter.mp mem
  exact mode ((beq_iff_eq.mp here).symm.trans (check entry inside eq))

theorem no_chase (mode : m ≠ "WM") (snap : Snapshot) :
    Track.Accepted (Track.Local m) snap (Off 11) := by
  have checked : recipes.all (fun b => b.keys.all fun k => k == "WM.E5" ||
      b.formulae.all (fun f => match f.body with
      | .bind _ e _ => Rule.Source.inspect leaf e (.each :: .right :: Incident.cell 11)
      | _ => false)) := by decide +kernel
  intro b inside k mem allowed f part tail body i _ _ eq result run
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked _ inside) _ mem
  rw [beq_eq_false_iff_ne.mpr (only_chase mode allowed),Bool.false_or] at ok
  have valid := List.all_eq_true.mp ok _ part
  rw [eq] at valid
  exact observed_false valid run

theorem chasing (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (pc : s.pc = pcAt n.node.key)
    (mem : n.node ∈ program.nodes) (pt : n.node.point = 311)
    (mode : z.m ≠ "WM") : Track.Batch (Off 11) s.now := by
  obtain ⟨_,_,_,_,_,_,before⟩ := Track.previous init.1 prev pc mem pt
  obtain ⟨j,hi,key⟩ := before.key
  refine Track.selected before.actual.run before.actual.mem key hi (Track.tracks_at init dec before.prev)
    ?_ ?_ (no_chase mode _) ?_
  · exact .inl rfl
  · intro lib s env out run
    exact observed_false (ds := .each :: .right :: Incident.cell 11) (by decide +kernel) run
  · intro env out run
    exact observed_false (ds := .right :: Incident.cell 11) (by decide +kernel) run

theorem folded_false {n : Nat} (h : Track.Batch (Off n) snap.now)
    (read : eval lib snap env (Event.any n) = .ok val) : val = .b false := by
  obtain ⟨xs,held,tags⟩ := h
  rw [Event.any,anyOf,eval.eq_8] at read
  obtain ⟨_,source,rest⟩ := ok_bind read
  cases Except.ok.inj ((field_now held).symm.trans source)
  split at rest <;> try contradiction
  rw [E.b,eval.eq_1] at rest
  refine accumulates (· = .b false) rfl rest ?_
  intro prev y next m same step
  subst prev
  rw [either,eval.eq_6,acc,Rule.Casting.v,eval.eq_2] at step
  have run : eval lib snap (("效果分量",y)::("累计." ++ "效果分量",V.b false)::env)
      (Event.col n (Rule.Casting.v "效果分量")) = .ok next := step
  apply unleft (P:=(· = .b false)) (ds:=[]) _ run
  intro v r
  apply after_columns _ r
  intro v rd
  rw [Rule.Casting.v,eval.eq_2] at rd;cases rd
  exact tags y ⟨_,_,_,rfl,m⟩

def hounds := E.cond (Event.any 11) ((f "hounds").cat (Event.one (f "day"))) (f "hounds")
def chaseChecked (n : Node) := stableField n "hounds" ||
  containsWrite n.effect.patch "hounds" (.empty .seq .nat) ||
  (containsWrite n.effect.pre "hounds" (.empty .seq .nat) &&
    !(n.effect.patch.map Prod.fst).contains "hounds") ||
  (n.point == 311 && Rule.Source.prior n "hounds" && Rule.Source.prior n "eventBatch" &&
    containsWrite n.effect.patch "hounds" hounds)

theorem all_checked : program.nodes.all chaseChecked = true := by decide +kernel

theorem unmarked (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (mode : z.m ≠ "WM") (reach : Reach program root s) :
    s.now.lookup "hounds" = some (.many .seq .nat []) := by
  induction reach with
  | initial => exact initial_field init.1 (by decide) (by rfl) rfl
  | @extend s u l prev edge ih =>
    obtain ⟨n,env,gate,out,tr⟩ := transit Invariant.installed_verify init.1 prev edge
    have valid := List.all_eq_true.mp all_checked _ tr.mem
    simp only [chaseChecked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
    rcases valid with ((keep|reset)|⟨reset,none⟩)|⟨⟨⟨pt,pre⟩,frozen⟩,change⟩
    · exact (tr.unchanged keep).trans ih
    · obtain ⟨_,_,_,_,_,read,saved⟩ := commit_lookup tr.run tr.bound (containsWrite_mem reset)
      rw [E.empty,eval.eq_1] at read;cases read
      exact saved
    · obtain ⟨_,_,read,saved⟩ := pre_lookup tr.run (containsWrite_mem reset) (by simpa using none)
      rw [E.empty,eval.eq_1] at read;cases read
      exact saved
    obtain ⟨_,mid,_,prep,w,read,saved⟩ := commit_lookup tr.run tr.bound (containsWrite_mem change)
    rw [Source.actual_view tr.mem] at read
    have old {k} (no : Rule.Source.prior n.node k = true) :
        mid.now.lookup k = s.now.lookup k := by
      apply (install_frame w).2.2 k
      left
      rw [writes_names prep]
      simpa [Rule.Source.prior] using no
    have batch := chasing dec init prev tr.pc tr.mem pt mode
    have atBatch : Track.Batch (Off 11) (Source.view mid).now := by
      obtain ⟨_,held,each⟩ := batch
      exact ⟨_,(visible_lookup (t:=seqT Event.impactT) (by rfl) _).trans ((old frozen).trans held),each⟩
    rcases or_cond read with ⟨yes,_⟩|⟨_,base⟩
    · exact False.elim ((by decide : true ≠ false) (V.b.inj (folded_false atBatch yes)))
    rw [field_now ((visible_lookup (σ:=program.schema) (pt:=310) (w:=.now) (t:=seqT .nat) (by rfl) _).trans ((old pre).trans ih))] at base
    cases base;exact saved

theorem spared (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (mode : z.m ≠ "WM") (reach : Reach program root s) (target : TargetHero s.now)
    (pc : s.pc = pcAt "事件尾提交") : False := by
  cases reach with
  | initial =>
    have bad := same_pc ((Finale.initial_control init.1).2.symm.trans pc)
    contradiction
  | extend prev edge =>
    obtain ⟨_,_,_,_,jump⟩ := transit Invariant.installed_verify init.1 prev edge
    have ok := List.all_eq_true.mp Track.reaches_hero _ jump.mem
    have valid := List.all_eq_true.mp ok _ jump.entry
    rw [jump.jump pc,Track.towardHero,bne_self_eq_false,Bool.false_or] at valid
    have nodes : program.nodes.all (fun n => n.effect.exits.all fun x =>
        match Cost.target x.2 with | .jump k => k != "事件尾提交" || n.effect.pre.isEmpty | _ => true) := by decide +kernel
    have clear := List.all_eq_true.mp (List.all_eq_true.mp nodes _ jump.mem) _ jump.entry
    simp only [jump.jump pc] at clear
    change (("事件尾提交" != "事件尾提交") || _) = true at clear
    rw [bne_self_eq_false,Bool.false_or,List.isEmpty_iff] at clear
    obtain ⟨_,_,_,prep,inst,run,saved⟩ := commit_lookup jump.run jump.bound (containsWrite_mem valid)
    rw [clear] at prep;cases prep;cases inst
    rw [Source.actual_view jump.mem] at run
    rcases Rule.Progress.or_cond run with ⟨hero,_⟩|⟨_,empty⟩
    · rcases Rule.Progress.or_cond hero with ⟨yes,_⟩|⟨_,bad⟩
      · rw [anyOf,eval.eq_8,field_now ((visible_lookup (σ:=program.schema) (pt:=310) (w:=.now) (t:=seqT .nat) (by rfl) _).trans
          (unmarked dec init mode prev)),E.b,eval.eq_1] at yes
        cases yes
      rw [E.b,eval.eq_1] at bad;cases bad
    rw [Death.empty,E.empty,eval.eq_1] at empty;cases empty
    obtain ⟨_,hit⟩ := target
    rw [Invariant.items,saved] at hit;contradiction

end Joint.ModuleSupport.Origin.Incident
