import Protagonist.ModuleEventOriginEval

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}


/-! 用同一组实际死者还原触发前读到的值和正式提交后落库的值。 -/
open Delta Delta.KeyDeath Rule.Death
variable {xs : List String} {p : Panel} {gs ds : List V} {hero : V}

def OriginRows (r : Seed) (g : Input) (d : Digits) (p : Panel) (xs : List String) :=
  V.many .seq originT (xs.map (fun k => orig (person r g d p k)))

structure OriginTable (r : Seed) (g : Input) (d : Digits) (t u : State)
    (a : String) (p : Panel) (xs : List String) : Prop where
  live : ∀ k ∈ xs, k ∈ p.living ∧ Real.host k ∈ g.names
  gone : ∀ k, k ∈ xs ↔ k ∈ (Received u a).dead ∧ k ∉ (Received t a).dead
  stored : u.now.lookup "deathOrigins" = some (OriginRows r g d p xs)
  same : ∃ out, eval Incident.afterTrigger (Source.view (snapshot t)) [("_单位",.b true)]
    (Casting.expr "G3.冻结死亡").first = .ok out ∧
    eval Incident.afterTrigger (Source.view (snapshot t)) [("将死",out),("_单位",.b true)]
      (Death.originsFor (.un (.cast .seq) (v "将死"))) = .ok (OriginRows r g d p xs)

def submitOrigin (n : Node) := n.point != 311 ||
  (prior n "serial" && prior n "virtual" && Source.has n "deathOrigins" (Casting.expr "G3.死亡来源"))
theorem submit_origin : Round.program.nodes.all submitOrigin = true := by decide +kernel

theorem origin_tables (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (before : Before root s t sel lbl en gate dest)
    (act : ActualStep t u n l ms) (pt : n.node.point = 311) :
    ∃ xs, OriginTable r g d t u a (Received s a) xs := by
  have reach := Reach.extend before.prev before.actual.raw
  have later := Reach.extend reach act.edge
  have intact := intact_origin dec init
  have here := Sites.reachable init.1 reach seat intact
  have there := Sites.reachable init.1 later seat intact
  obtain ⟨env,mid,_,_,_,_,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  obtain ⟨b,ps,amount,out,safe,_,_,⟨ds,gs,hero,rfl,each⟩,stored,run⟩ :=
    submitted dec init seat before h pt
  obtain ⟨_,_,put⟩ := h.before
  have full := install_complete (Invariant.reachable_layout init.1 reach).1 put
  obtain ⟨_,look,typed⟩ := full.1 "frozenDeath" _ rfl
  rw [stored] at look;cases look
  obtain ⟨_,_,eq,left,_⟩ := typed_pair typed
  cases eq
  obtain ⟨_,eq,all⟩ := typed_many left
  cases eq
  obtain ⟨xs,rfl⟩ := key_rows all
  have visible := (before.board dec init seat).sites.listed dec init before.prev
  have live (k : String) (mem : k ∈ xs) : k ∈ (Received s a).living :=
    safe.back (((each k).1.mp (List.mem_map_of_mem (f:=cardV) mem)).1)
  have names := fun k m => visible.active (live k m)
  refine ⟨xs,fun k m => ⟨live k m,names k m⟩,?_,?_,?_⟩
  · intro k
    have still (m : k ∈ xs) : k ∉ (Received t a).dead := by
      have inside := (List.mem_filter.mp (live k m)).2
      simp [Panel.live] at inside
      rw [here.dead,Invariant.items,before.unchanged "dead" (by decide)]
      exact fun x => inside.1 (((before.board dec init seat).sites.dead k).mpr x)
    have exactDead (no : k ∉ (Received t a).dead) :
        k ∈ (Received u a).dead ↔ k ∈ xs := by
      rw [newly_dead init before act pt h stored here there no]
      simp [cardV]
    exact ⟨fun m => ⟨(exactDead (still m)).mpr m,still m⟩,fun m => (exactDead m.2).mp m.1⟩
  · have checked := List.all_eq_true.mp submit_origin _ h.node
    simp only [submitOrigin,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at checked
    obtain ⟨_,read,write⟩ := Delta.patch_at h act.ran (containsWrite_mem checked.2)
    rw [unit_call (body:=Death.origins) ⟨_,_,rfl,rfl,rfl⟩] at read
    have access : AreaAccess t.now (Source.view mid) :=
      ⟨(visible_lookup (by rfl) _).trans (h.frame checked.1.1),
        (visible_lookup (by rfl) _).trans (h.frame checked.1.2)⟩
    have left := origin_board before dec init seat mid
      (fun _ m => h.frame (List.all_eq_true.mp (submit_cases h.node pt).1.1.1 _
        (List.mem_cons_of_mem _ m)))
    have seq : eval originsLib (Source.view mid) [("_单位",.b true)] Death.newDeaths =
        .ok (.many .seq cardT (xs.map cardV)) := by
      have save : (Source.view mid).now.lookup "frozenDeath" = _ := (visible_lookup (t:=Death.changesTy) (by rfl) _).trans stored
      rw [Death.newDeaths,Death.frozen,E.first,eval.eq_4,eval.eq_4,field_now save];rfl
    change eval originsLib _ _ (Death.originsFor _) = _ at read
    rw [death_table dec init before.prev reach left access both_plots.1 seq names] at read
    cases read;exact write
  · refine ⟨.many .set cardT (xs.map cardV),?_,?_⟩
    · rw [E.first,eval.eq_4]
      rw [Casting.expr,eval.eq_9,E.b,eval.eq_1] at run ⊢
      rw [Incident.same_freeze]
      rw [run];rfl
    · have access : AreaAccess t.now (Source.view (snapshot t)) :=
        ⟨visible_lookup (by rfl) _,visible_lookup (by rfl) _⟩
      exact death_table (xs:=xs) dec init before.prev reach
        (origin_board before dec init seat (snapshot t) (fun _ _ => rfl)) access both_plots.2
        (by rw [eval.eq_4,v,eval.eq_2];rfl) names

def Fatal (u : State) := ∃ p : Person,
  orig p ∈ Invariant.items u.now "deathOrigins" ∧ p.2.2.1 = true

theorem OriginTable.demand (h : OriginTable r g d t u a p xs) :
    Fatal u ↔ ∃ k ∈ xs, (person r g d p k).2.2.1 = true := by
  rw [Fatal,Invariant.items,h.stored,OriginRows]
  constructor
  · rintro ⟨x,mem,hit⟩
    obtain ⟨k,m,same⟩ := List.mem_map.mp mem
    simp only [orig,V.pair.injEq,V.b.injEq] at same
    exact ⟨k,m,same.2.2.1.trans hit⟩
  · rintro ⟨k,mem,hit⟩
    exact ⟨_,List.mem_map_of_mem mem,hit⟩

theorem all_off {name : String} {e : E} {xs : List V} {old : V}
    (ne : "累计." ++ name ≠ name)
    (run : xs.foldlM (iter lib snap env name (either (acc name) e)) old = .ok (.b false)) :
    old = .b false ∧ ∀ x ∈ xs, iter lib snap env name e (.b false) x = .ok (.b false) := by
  induction xs generalizing old with
  | nil => cases run; exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨y,step,tail⟩ := ok_bind run
    obtain ⟨rfl,ok⟩ := ih tail
    rw [iter,either,eval.eq_6,acc,v,eval.eq_2] at step
    simp only [List.lookup_cons,show ("累计." ++ name == name) = false by simp [ne],
      beq_self_eq_true,need,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] at step
    cases old <;> try contradiction
    rename_i val
    cases val
    · refine ⟨rfl,?_⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact step
      · exact ok _ m
    · change eval _ _ _ (.b true) = _ at step
      rw [E.b,eval.eq_1] at step;cases step

theorem off_at {name : String} {e arg : E} {xs : List V} {ty}
    (ne : "累计." ++ name ≠ name)
    (read : eval lib snap env arg = .ok (.many .seq ty xs))
    (run : eval lib snap env (anyOf name arg e) = .ok (.b false)) :
    ∀ x ∈ xs, iter lib snap env name e (.b false) x = .ok (.b false) := by
  rw [anyOf,eval.eq_8,read,E.b,eval.eq_1] at run
  exact (all_off (xs:=xs) (lib:=lib) (snap:=snap) (env:=env) (e:=e)
    (old:=.b false) ne run).2

theorem OriginTable.requires (h : OriginTable r g d t u a p xs) (fatal : Fatal u)
    (no : eval Round.program.library (Source.view (snapshot t)) env
      (Casting.expr "G4.死时触发") = .ok (.b false)) : False := by
  obtain ⟨out,read,source⟩ := h.same
  obtain ⟨k,m,hit⟩ := h.demand.mp fatal
  obtain ⟨arg,first,body⟩ := Friendly.Evidence.extracted Incident.trigger_link no
  rw [E.b,eval.eq_1] at first;cases first
  change eval Incident.afterTrigger (Source.view (snapshot t)) [("_单位",.b true)] Dusk.triggerNeeded = _ at body
  rw [Dusk.triggerNeeded,eval.eq_7,read] at body
  have bad := off_at (by decide) source body (orig (person r g d p k)) (List.mem_map_of_mem m)
  rw [iter,someOf,List.foldr_cons,either] at bad
  have flag : eval Incident.afterTrigger (Source.view (snapshot t))
      [("预死",orig (person r g d p k)),("累计." ++ "预死",.b false),("将死",out),("_单位",.b true)]
      (v "预死").second.second.first = .ok (.b true) := by
    rw [←hit];simp only [E.first,E.second,v,eval.eq_4,eval.eq_2];rfl
  rw [eval_cond flag,if_pos rfl,E.b,eval.eq_1] at bad;cases bad

def forcedEdge (gate : E) (dest : Rule.Space.Cost.Target) :=
  sameE gate (no (Casting.expr "G4.死时触发")) ||
  match dest with
  | .jump k => (List.range Event.stageCount).any fun i => k == Event.address "七死时" i
  | _ => false

theorem forced_check : Round.program.nodes.all (fun n => n.point != 311 ||
    n.effect.exits.all fun e => forcedEdge e.1 (target e.2)) = true := by decide +kernel

theorem failure_next (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root t) (act : ActualStep t u n l ms)
    (pt : n.node.point = 311) (fatal : Fatal u) :
    ∃ j, j < Event.stageCount ∧ u.pc = pcAt (Event.address "七死时" j) := by
  obtain ⟨env,gate,dest,tr⟩ := act.transit init.1 reach
  have ok := List.all_eq_true.mp forced_check _ tr.mem
  rw [pt,bne_self_eq_false,Bool.false_or] at ok
  have test := List.all_eq_true.mp ok (gate,dest) tr.entry
  rcases Bool.or_eq_true_iff.mp test with stop|next
  · obtain ⟨_,_,_,_,_,_,before⟩ := previous init.1 reach tr.pc tr.mem pt
    obtain ⟨_,table⟩ := origin_tables dec init (a:="0") (by decide) before act pt
    change sameE gate (no (Casting.expr "G4.死时触发")) = true at stop
    have guard := tr.guard
    rw [Progress.view,Source.actual_view tr.mem,sameE_eq stop] at guard
    exact False.elim (table.requires fatal (Source.absent_of_no guard))
  · cases move : target dest <;> rw [move] at next <;> try contradiction
    obtain ⟨j,mem,yes⟩ := List.any_eq_true.mp next
    exact ⟨j,List.mem_range.mp mem,(tr.link move).trans (congrArg pcAt (beq_iff_eq.mp yes))⟩

end Joint.ModuleSupport.Origin.Track
