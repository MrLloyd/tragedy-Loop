import Protagonist.ModulePlacedTrigger

/-! 在 310 各参数行中同步定位揭示表与公告。只有自白一对正式表达式产生这两列。 -/
namespace Joint.ModuleSupport.Delta.KeyImpact
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence Rule.Source Rule.Agree Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

def revealSlot := List.replicate 4 Way.right ++ [Way.left]
def messageSlot := List.replicate 18 Way.right
def rowPath := [Way.each,Way.right]

def slotTag (e : E) (p : List Way) := p.isEmpty && sameE e Event.noExposure
def messageTag : E → List Way → Bool | .lit (.key _ s), [] => s != "揭示" | _,_ => false

def correlated (e : E) (p : List Way) := p.isEmpty &&
  ((Rule.Source.inspect slotTag e revealSlot && Rule.Source.inspect messageTag e (messageSlot ++ kindPath)) ||
  sameE e (Event.reveal Event.t).data || sameE e (Event.reveal (Rule.Deal.current Event.actor)).data)

def linked (d : Formula) := match d.body with
  | .bind _ raw _ => Rule.Source.inspect correlated raw rowPath
  | _ => false


def Quiet (x : V) := ∀ k, x ≠ .key k "揭示"

def Exposed (a b : V) := V.many .seq (a.ty.pair b.ty) [.pair a b]
def Posted (a b : String) := V.many .seq Deal.msgT [KeyDeath.posted (a,b,false,false)]

def Related (x : V) : Prop :=
  (InPath (· = .many .seq (.pair cardT roleT) []) revealSlot x ∧
    InPath Quiet (messageSlot ++ kindPath) x) ∨
  ∃ u v, InPath (· = Exposed u v) revealSlot x ∧
    ∀ a b, u = .key "卡" a → v = .key "身份" b →
      InPath (· = Posted a b) messageSlot x

variable {env : Row} {lib : Library} {s : Snapshot} {e : E} {x : V}

theorem no_exposure (h : Rule.Source.inspect slotTag e revealSlot = true)
    (ran : eval lib s env e = .ok x) :
    InPath (· = V.many .seq (.pair cardT roleT) []) revealSlot x := by
  apply inspect_ok (valid := fun _ => True) _ _ h trivial ran
  · intros;trivial
  · intro r _ x path tag val read
    simp only [slotTag,Bool.and_eq_true,List.isEmpty_iff] at tag
    rw [sameE_eq tag.2,Event.noExposure,E.empty,eval.eq_1] at read
    cases read
    rw [tag.1]; rfl

theorem no_message (h : Rule.Source.inspect messageTag e (messageSlot ++ kindPath) = true)
    (ran : eval lib s env e = .ok x) :
    InPath Quiet (messageSlot ++ kindPath) x := by
  apply inspect_ok (valid := fun _ => True) _ _ h trivial ran
  · intros;trivial
  · intro r _ x path tag val read
    unfold messageTag at tag
    split at tag <;> try contradiction
    rw [eval.eq_1] at read; cases read
    intro k eq
    exact (bne_iff_ne.mp tag) (V.key.inj eq).2

theorem evaluate_field {es : List E} {last : E} {i : Nat}
    (ran : eval lib s env (es.foldr E.pair last) = .ok x) (index : es[i]? = some e) :
    ∃ y, eval lib s env e = .ok y ∧
      InPath (· = y) (List.replicate i .right ++ [.left]) x := by
  induction es generalizing i x with
  | nil => simp at index
  | cons a es ih =>
    obtain ⟨u,v,p,q,rfl⟩ := Event.Routes.pair_run ran
    cases i with
    | zero =>
      simp at index; subst a
      exact ⟨_,p,fun _ _ eq => (V.pair.inj eq).1.symm⟩
    | succ i =>
      obtain ⟨y,h,good⟩ := ih q index
      refine ⟨y,h,?_⟩
      rw [List.replicate_succ,List.cons_append]
      intro _ _ eq; cases eq; exact good

theorem evaluate_last {es : List E} {last : E}
    (ran : eval lib s env (es.foldr E.pair last) = .ok x) (P : V → Prop)
    (ok : ∀ y, eval lib s env last = .ok y → P y) :
    InPath P (List.replicate es.length .right) x := by
  induction es generalizing x with
  | nil => exact ok x ran
  | cons a es ih =>
    obtain ⟨u,v,p,q,rfl⟩ := Event.Routes.pair_run ran
    rw [List.length_cons,List.replicate_succ]
    intro _ _ eq; cases eq; exact ih q

theorem together {r : E} (ran : eval lib s env (Event.reveal r).data = .ok x) : Related x := by
  right
  unfold Event.Impact.data at ran
  obtain ⟨y,h,path⟩ := evaluate_field (i := 4) (e := Event.one (Event.actor.pair r)) ran rfl
  rw [Event.one,E.one,eval.eq_4] at h
  obtain ⟨_,pr,ok⟩ := ok_bind h
  obtain ⟨u,v,ha,hb,rfl⟩ := Event.Routes.pair_run pr
  change Except.ok (Exposed u v) = _ at ok
  cases ok
  refine ⟨u,v,path,?_⟩
  rintro a b rfl rfl
  apply evaluate_last ran (fun w => w = Posted a b)
  intro z read
  change eval lib s env (Death.announce "揭示" (Deal.fields [Deal.text Event.actor,Deal.text r])) = _ at read
  simp only [Death.announce,Death.everyone,Deal.fields,List.foldr_cons,List.foldr_nil,E.pair,E.one,E.empty,
    E.cat,E.key,Deal.text,eval.eq_1,eval.eq_4,eval.eq_5,ha,hb] at read
  exact (Except.ok.inj read).symm

theorem inspected {ds} (h : Rule.Source.inspect correlated e ds = true)
    (ran : eval lib s env e = .ok x) : InPath Related ds x := by
  apply inspect_ok (valid := fun _ => True) _ _ h trivial ran
  · intros;trivial
  · intro r _ y path tag val read
    simp only [correlated,Bool.and_eq_true,List.isEmpty_iff,Bool.or_eq_true] at tag
    rw [tag.1]
    rcases tag.2 with (⟨a,b⟩|p)|p
    · exact Or.inl ⟨no_exposure a read,no_message b read⟩
    · rw [sameE_eq p] at read; exact together read
    · rw [sameE_eq p] at read; exact together read

theorem all_entries : Rule.Source.scope.all linked = true := by decide +kernel

theorem actual_entry {k : String} (key : k ∈ Rule.Source.scope.map Formula.key) :
    ∃ d tail, locate k stageLib = some (d,tail) ∧ wrapped d = true ∧ linked d = true := by
  obtain ⟨d,tail,pos,form,_⟩ := recipe_link key
  refine ⟨d,tail,pos,form,List.all_eq_true.mp all_entries _ (lookup_entry (tail := tail) ?_ key)⟩
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp key
  have valid := List.all_eq_true.mp Rule.Source.all_entries _ mem
  simp only [validEntry,Bool.and_eq_true,bne_iff_ne] at valid
  unfold stageLib leaves at pos
  simp only [List.cons_append,List.nil_append,locate,beq_iff_eq,
    if_neg (Ne.symm valid.1.1.1.2),if_neg (Ne.symm valid.1.1.2),if_neg (Ne.symm valid.1.2)] at pos
  exact pos

theorem formula {d lib s env u} (form : wrapped d = true) (ok : linked d = true)
    (ran : eval lib s env d.body = .ok u) : InPath Related rowPath u := by
  have h := (Bool.and_eq_true_iff.mp form).2
  split at h <;> try contradiction
  rename_i name raw rest body
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [body,h.1.1,sameE_eq h.1.2,eval.eq_7] at ran
  obtain ⟨r,made,b⟩ := ok_bind ran
  rw [fallbackBody] at b
  rcases Event.Bound.cond_result b with stop|active
  · exact inspected (e := Event.skip) (by decide +kernel) stop
  · rw [v,eval.eq_2] at active
    cases active
    simp only [linked,body] at ok
    exact inspected ok made

theorem stage {s env x out} (ok : branches x = true)
    (run : eval stageLib s env x = .ok out) : InPath Related rowPath out := by
  induction x using branches.induct with
  | case1 _ a b ia ib =>
    rw [branches,Bool.and_eq_true] at ok
    rcases Event.Bound.cond_result run with yes|no
    · exact ia ok.1 yes
    · exact ib ok.2 no
  | case2 k name =>
    simp only [branches,Bool.and_eq_true,List.contains_iff_mem] at ok
    obtain ⟨_,_,link,form,checked⟩ := actual_entry ok.2
    rw [eval.eq_9,link] at run
    obtain ⟨_,_,exec⟩ := ok_bind run
    exact formula form checked exec
  | case3 e _ =>
    have fallback : sameE e Event.skip = true := by
      rw [branches] at ok
      exact ok
      all_goals assumption
    rw [sameE_eq fallback] at run
    exact inspected (by decide +kernel) run

theorem groups {s env out} (run : eval eventLib s env strata = .ok out) :
    InPath Related (.each :: rowPath) out := by
  obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected run
  rintro y ⟨_,_,_,e,m⟩
  cases e
  obtain ⟨_,_,_,call⟩ := back y m
  obtain ⟨_,_,step⟩ := Event.Bound.call_result stage_link call
  exact stage menu_valid step

theorem choice {s env q xs} (pick : Event.Evidence.Pick q)
    (selected : eval Round.program.library s env q = .ok xs) :
    InPath Related rowPath xs := by
  rcases pick with offered | rfl
  · rcases event_pick offered selected with rfl|⟨_,table,m⟩
    · rintro x ⟨_,_,_,eq,h⟩
      cases eq; contradiction
    change eval Round.program.library s env (expr "G8.组合") = _ at table
    rw [expr,eval.eq_9,actual_table] at table
    obtain ⟨a,_,run⟩ := ok_bind table
    change eval eventLib s [("_单位",a)] Event.table.body = _ at run
    unfold Event.table pureDef at run
    obtain ⟨_,_,source,seen,_⟩ := kept run m
    exact product_tagged (factors := strata) (fun _ r => groups r) source xs seen
  · rw [Event.isolationChoice,eval.eq_7] at selected
    obtain ⟨table,_,row⟩ := ok_bind selected
    change eval Round.program.library s (("已选路径",table)::env)
      (collect "各自" Event.othersByActor Event.partT Event.Routes.item) = _ at row
    obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected row
    rintro part ⟨_,_,_,eq,hit⟩
    cases eq
    obtain ⟨_,_,_,item⟩ := back part hit
    exact inspected (by decide +kernel) item

theorem payload {lib s env src xs out} (good : InPath Related rowPath xs)
    (held : eval lib s env src = .ok xs)
    (run : eval lib s env (Rule.Joint.payloads Event.impactT src) = .ok out) :
    InPath Related [.each] out := by
  obtain ⟨_,_,_,e,rfl,back⟩ := Event.Routes.each_collected run
  cases Except.ok.inj (held.symm.trans e)
  rintro x ⟨_,_,_,eq,m⟩
  cases eq
  obtain ⟨part,h,_,p⟩ := back x m
  have key := good part ⟨_,_,_,rfl,h⟩
  rw [E.second,eval.eq_4,v,eval.eq_2] at p
  change Unary.apply .snd part = _ at p
  cases part <;> try contradiction
  cases p
  exact key _ _ rfl


def FrozenBatch (r : Row) : Prop :=
  ∃ x, r.lookup "eventBatch" = some x ∧ InPath Related [.each] x

theorem emptyBatch {r : Row} (hit : r.lookup "eventBatch" = some clearBatch) :
    FrozenBatch r := by
  refine ⟨_,hit,?_⟩
  rintro _ ⟨_,_,_,eq,h⟩
  cases eq; contradiction

theorem chosenBatch {s u n l i} (ran : execute Round.program s n l = .ok u)
    (mem : n.node ∈ Round.program.nodes)
    (key : n.node.key = Event.address "七段" i) (hi : i < Event.stageCount) :
    FrozenBatch u.now := by
  obtain ⟨_,patch,q,pre,pick⟩ := choice_data mem key hi
  have write : ("eventBatch",Event.chosenItems) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_cons_self ..
  obtain ⟨env,_,_,bound,_⟩ := taken_exit ran
  obtain ⟨before,mid,val,w,inst,e,look⟩ := commit_lookup ran bound write
  have selected : ("eventSelected",q) ∈ n.node.effect.pre := by rw [pre]; exact List.mem_cons_self ..
  obtain ⟨parts,usedAt,hit⟩ := written_eval (p := Round.program) (n := n.node) (s := snapshot s)
    (env := env ++ n.env) w selected
  have held : (Source.view mid).now.lookup "eventSelected" = some parts := by
    rw [Source.view,restrict,visible_lookup Event.Evidence.selected_granted]
    exact install_present inst hit
  rw [Source.actual_view mem] at e
  exact ⟨_,look,payload (choice pick usedAt) (field_now held) e⟩

theorem reachableBatch {c root s} (init : Flow.beginGame Round.program Round.extra c = .ok root)
    (prev : Reach Round.program root s) : FrozenBatch s.now := by
  induction prev with
  | initial => exact emptyBatch (initial_field init (by decide) (by decide +kernel) rfl)
  | extend _ edge ih =>
    obtain ⟨n,norm,_,ran⟩ := edge_iff.mp edge
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    have shape := List.all_eq_true.mp batchShapes _ mem
    simp only [batchShape,Bool.or_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at shape
    rcases shape with ((same|pre)|after)|⟨i,hi,key⟩
    · obtain ⟨x,held,ok⟩ := ih
      exact ⟨x,(same_field ran same).trans held,ok⟩
    · exact emptyBatch (Rule.Event.Evidence.cleared ran pre)
    · obtain ⟨_,_,_,bound,_⟩ := taken_exit ran
      obtain ⟨_,_,_,_,_,e,look⟩ := commit_lookup ran bound (containsWrite_mem after)
      rw [eval.eq_1] at e
      cases e
      exact emptyBatch look
    · exact chosenBatch ran mem key hi

end Joint.ModuleSupport.Delta.KeyImpact
