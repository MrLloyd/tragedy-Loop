import Protagonist.ModuleEventOriginKeys
import Protagonist.ModuleIncidentPrefix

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


/-! 虚位只属于本批当事人。双胞胎在 MC 没有异面，仙人则保留原选择。 -/
open Delta Rule.Death Rule.Event.Evidence
variable {p : Panel} {e : Section} {key actor note : String} {x : Death.Coord} {z flag : V}

theorem twin_module {m} (mem : "双胞胎" ∈ nativeRoles m) : m = "MC" := by
  have actual : "双胞胎" ∈ Make.identities m := by simpa [nativeRoles] using mem
  have table : (Make.table Constants.identities).all fun
      | .pair (.key _ k) (.pair _ (.pair (.key _ y) _)) => y != "双胞胎" || k == "MC"
      | _ => true := by decide +kernel
  obtain ⟨row,seen,hit⟩ := List.mem_filterMap.mp actual
  have entry := List.all_eq_true.mp table _ seen
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  rename_i eq
  rw [← beq_iff_eq.mp eq];simpa using entry

theorem twins_stay (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (h : deathFace r g d p k = "双胞胎") : ∀ q, deathFace r g d q k = "双胞胎" := by
  let c := exactScope r g d
  let x := slot g d k
  have ok : Native r.m (c.face k x) := by
    rw [Scope.face]
    split
    · exact ⟨by simp [civilian,nativeRoles],fun _ e => by contradiction⟩
    · exact initial_native c ((cast dec init).native loaded k) k
  have front : (c.face k x).front = "双胞胎" := by
    change c.current p k x = _ at h
    rw [Scope.current] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rw [Scope.dealt] at h
    split at h <;> try contradiction
    split at h
    · cases e : (c.face k x).back with
      | none => rw [e] at h;exact h
      | some y =>
        rw [e] at h
        change y = "双胞胎" at h
        subst y
        have mode := twin_module (ok.2 _ e).1
        exact False.elim ((by decide : "MC" ≠ "AHR") (mode.symm.trans (ok.2 _ e).2))
    · exact h
  have mc := twin_module (front ▸ ok.1)
  have no : (c.face k x).back = none := by
    cases e : (c.face k x).back with
    | none => rfl
    | some y => exact False.elim ((by decide : "MC" ≠ "AHR") (mc.symm.trans (ok.2 _ e).2))
  have main : c.plan.y ≠ "MZ.R1" := fun eq =>
    (by decide : "MC" ≠ "MZ") (mc.symm.trans (KeyDeath.mz_main (sides_actual dec init).main eq))
  intro u
  change c.current u k x = _
  simp [Scope.current,Scope.dealt,main,no,front]

theorem and_flags {x y : E} (h : eval lib snap env (.bin .and x y) = .ok (.b true)) :
    eval lib snap env x = .ok (.b true) ∧ eval lib snap env y = .ok (.b true) := by
  obtain ⟨u,w,l,r,yes⟩ := Event.Bound.bin_result h
  cases u <;> try contradiction
  cases w <;> try contradiction
  rename_i f g
  cases f <;> cases g <;> cases yes <;> first | exact ⟨l,r⟩

theorem or_flags {x y : E} (h : eval lib snap env (.bin .or x y) = .ok (.b true)) :
    eval lib snap env x = .ok (.b true) ∨ eval lib snap env y = .ok (.b true) := by
  obtain ⟨u,w,l,r,yes⟩ := Event.Bound.bin_result h
  cases u <;> try contradiction
  cases w <;> try contradiction
  rename_i f g
  cases f <;> cases g <;> cases yes <;> first | exact .inl l | exact .inr r

theorem virtual_member {twins : Bool}
    (run : eval lib snap [("当事人",.pair (.pair (cardV k) z) (.pair (.b twins) flag))]
      Death.virtualLocation.body = .ok out) (hit : Has (coord x) out) :
    x.1 = k ∧ (k = "仙人" ∨ twins = true) := by
  unfold Death.virtualLocation at run
  rw [eval.eq_8] at run
  obtain ⟨_,_,next⟩ := ok_bind run
  split at next <;> try contradiction
  obtain ⟨_,start,loop⟩ := ok_bind next
  refine accumulates (fun out => Has (coord x) out → _) ?_ loop ?_ hit
  · rw [E.empty,eval.eq_1] at start;cases start
    rintro ⟨_,_,_,eq,m⟩;cases eq;contradiction
  intro prev row result _ ih step member
  rcases or_cond step with ⟨guard,yes⟩|⟨_,no⟩
  · have one := Rule.Friendly.Evidence.Gift.one_value yes member
    obtain ⟨_,_,arg,_,same⟩ := Event.Routes.pair_run one
    simp only [coord,V.pair.injEq] at same
    rw [←same.1] at arg
    have eq : x.1 = k := by
      simp only [E.first,eval.eq_4,eval.eq_2,List.lookup_cons,need] at arg
      exact (V.key.inj (Except.ok.inj arg)).2.symm
    refine ⟨eq,?_⟩
    rcases or_flags (and_flags guard).2 with twin|hermit
    · right
      simp only [E.first,E.second,eval.eq_4,eval.eq_2] at twin
      exact V.b.inj (Except.ok.inj twin)
    · left
      have tag := (and_flags hermit).1
      simp only [E.eq,E.first,E.key,eval.eq_4,eval.eq_5,eval.eq_2,eval.eq_1,cardV,
        List.lookup_cons,need,Binary.apply,Unary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] at tag
      simpa using tag
  · rw [eval.eq_2] at no
    have eq : prev = result := Except.ok.inj no
    exact ih (eq.symm ▸ member)

def VAllowed (r : Seed) (g : Input) (d : Digits) (item : Item) (y : V) :=
  ∀ x : Death.Coord, Has (coord x) y → x.1 ∈ item.names ∧
    (x.1 = "仙人" ∨ ∀ p, deathFace r g d p x.1 = "双胞胎")

theorem virtual_allowed {arg : E} {item : Item} {ys : List V}
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (b : Board r g d s.now p snap) (names : ∀ k ∈ item.names, Real.host k ∈ g.names)
    (actors : snap.now.lookup "eventActors" = some (.many .seq cardT ys))
    (sub : ys ⊆ item.names.map cardV)
    (run : eval Round.program.library snap env (Event.virtual arg) = .ok out) :
    VAllowed r g d item out := by
  intro x h
  obtain ⟨_,_,_,read,rfl,_,back⟩ := flat_trace run
  rw [Event.actors,field_now actors] at read;cases read
  obtain ⟨_,_,_,eq,m⟩ := h;cases eq
  obtain ⟨u,mem,vs,⟨prev,ki,ty,row⟩,inside⟩ := back _ m
  obtain ⟨name,who,rfl⟩ := List.mem_map.mp (sub mem)
  obtain ⟨_,args,body⟩ := Event.Bound.call_result
    (show locate Death.virtualLocation.key Round.program.library =
      some (Death.virtualLocation,after Round.program.library Death.virtualLocation.key) from rfl) row
  obtain ⟨_,_,left,right,rfl⟩ := Event.Routes.pair_run args
  obtain ⟨_,_,read,_,rfl⟩ := Event.Routes.pair_run left
  obtain ⟨_,_,test,_,rfl⟩ := Event.Routes.pair_run right
  rw [v,eval.eq_2] at read;cases read
  have same := word_test (b.current (names name who) (listed dec init (names name who))
    (env:=("虚位卡",cardV name)::("累计." ++ "虚位卡",prev)::env) (lib:=Round.program.library)
    (x:=v "虚位卡") (by rw [v,eval.eq_2];rfl)) "双胞胎"
  rw [Event.roleIs,same] at test;cases test
  obtain ⟨id,valid⟩ := virtual_member (x:=x) body ⟨_,_,_,rfl,inside⟩
  rw [id]
  exact ⟨who,valid.imp_right (fun yes => twins_stay (p:=p) dec init loaded (beq_iff_eq.mp yes))⟩

def vControl (n : Node) :=
  (n.point != 301 || (boardKeys.all (prior n) &&
    Source.has n "virtual" (Event.virtual (.b false)))) &&
  (![302,310,311,312,313,314].contains n.point || stableField n "virtual" ||
    ((!beforeReset.contains n.key && !Plot.awaySites.contains n.key && n.effect.pre.isEmpty) &&
      (Source.has n "virtual" (Event.virtual Event.projected) || Source.has n "virtual"
        (.cond Event.resume (Event.virtual (f "eventVirtual")) Event.noLoc))))

theorem v_controls : Round.program.nodes.all vControl = true := by decide +kernel

def HasVirtual (r : Seed) (g : Input) (d : Digits) (item : Item) (s : State) :=
  ∃ y, s.now.lookup "virtual" = some y ∧ VAllowed r g d item y

theorem first_virtual (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (one : (Item.mk key actor).crowd = false)
    (head : Announcement d root u a e s u n l ms env mid raw old post wire) :
    HasVirtual r g d ⟨key,actor⟩ u := by
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp v_controls _ head.step.node)).1
  rw [head.point,bne_self_eq_false,Bool.false_or] at test
  obtain ⟨before,call⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨_,read,put⟩ := Delta.patch_at head.step head.edge (containsWrite_mem call)
  have entry : Incident.From301 d root a e u :=
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,.nil,by intro x m; contradiction⟩
  obtain ⟨_,actors,sub,_⟩ := entry.people init dec line one
  have pc := pc_key init.1 head.pre head.norm
  rw [head.inputs.1] at pc
  have board : Board r g d s.now (Received s a) (Source.view mid) :=
    board_at dec init head.pre pc (by decide) (by decide) head.seat
      (fun k m => (board_visible _ _ m).trans (head.step.frame (List.all_eq_true.mp before _ m)))
  have names : (Source.view mid).now.lookup "eventActors" = _ :=
    (Incident.shared head "eventActors" (by decide)).symm.trans actors
  exact ⟨_,put,virtual_allowed dec init loaded board (actor_names dec init line one).2 names sub.subset read⟩

theorem propagate_virtual (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (one : (Item.mk key actor).crowd = false) (frame : Incident.From301 d root a e s)
    (reach : Reach Round.program root s) (act : ActualStep s u n l ms)
    (pt : n.node.point ∈ [302,310,311,312,313,314]) (previous : HasVirtual r g d ⟨key,actor⟩ s) :
    HasVirtual r g d ⟨key,actor⟩ u := by
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 reach
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp v_controls _ tr.mem)).2
  rw [List.contains_iff_mem.mpr pt,Bool.not_true,Bool.false_or] at test
  rcases Bool.or_eq_true_iff.mp test with keep|write
  · obtain ⟨_,get,ok⟩ := previous
    exact ⟨_,(tr.unchanged keep).trans get,ok⟩
  obtain ⟨env,mid,raw,old,post,wire,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem,
    List.isEmpty_iff,Bool.or_eq_true] at write
  obtain ⟨_,pre,put⟩ := h.before
  rw [write.1.2] at pre; cases pre; cases put
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := frame.source init dec
  obtain ⟨_,actors,sub,_⟩ := frame.people init dec line one
  have board : Board r g d s.now (Received s a) (Source.view (snapshot s)) :=
    board_at dec init reach tr.pc (by simpa using write.1.1.1) (by simpa using write.1.1.2) head.seat (board_visible _)
  have held : (Source.view (snapshot s)).now.lookup "eventActors" = _ :=
    (visible_lookup (by rfl) _).trans actors
  rcases write.2 with pick|resume
  · obtain ⟨_,read,stored⟩ := Delta.patch_at h act.ran (containsWrite_mem pick)
    exact ⟨_,stored,virtual_allowed dec init loaded board (actor_names dec init line one).2 held sub.subset read⟩
  obtain ⟨_,read,stored⟩ := Delta.patch_at h act.ran (containsWrite_mem resume)
  refine ⟨_,stored,?_⟩
  rcases or_cond read with ⟨_,yes⟩|⟨_,none⟩
  · exact virtual_allowed dec init loaded board (actor_names dec init line one).2 held sub.subset yes
  rw [Event.noLoc,E.empty,eval.eq_1] at none;cases none
  rintro _ ⟨_,_,_,eq,m⟩;cases eq;contradiction

theorem virtual_at {ov : List Death.Coord}
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (before : Before root s t n l env gate dest) (frame : Incident.From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (one : (Item.mk key actor).crowd = false)
    (get : s.now.lookup "virtual" = some (coords ov)) :
    ∀ x ∈ ov, x.1 ∈ (Item.mk key actor).names ∧
      (x.1 = "仙人" ∨ ∀ p, deathFace r g d p x.1 = "双胞胎") := by
  obtain ⟨_,seen,valid⟩ := Incident.From301.before (P:=HasVirtual r g d ⟨key,actor⟩)
    frame init dec before.actual.pc before.chosen
    (first_virtual dec init loaded line one)
    (fun f reach act pt _ _ => propagate_virtual dec init loaded line one f reach act pt)
  rw [get] at seen;cases seen
  exact fun x m => valid x ⟨_,_,_,rfl,List.mem_map_of_mem m⟩

end Joint.ModuleSupport.Origin.Track
