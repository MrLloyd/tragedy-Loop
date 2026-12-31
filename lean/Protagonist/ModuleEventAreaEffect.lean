import Protagonist.ModuleEventAreaQuota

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

/-! 从每个真实事件分量读出 310 使用的 G10 实参与门槛。 -/
open Rule.Space Rule.Death Delta
variable {p : Panel} {item : Item} {z : String} {vs ws : List V} {u₁ u₂ : Nat}
    {xs ov : List Death.Coord}

variable {e : Section} {key actor note : String} {j : Nat} {x : V}

theorem fresh_nat (run : eval lib snap env Event.fresh = .ok out) : ∃ j, out = .n j := by
  obtain ⟨x,y,_,_,eq⟩ := Event.Bound.bin_result run
  cases x <;> cases y <;> try contradiction
  cases eq;exact ⟨_,rfl⟩

theorem area_result {ys : List String} (links : AreaLinks lib)
    (payload : eval lib snap env (expr "G10.实参") = .ok (.pair (.n j) (data p g.p.y xs ov ys).board))
    (inside : z ∈ boardNames)
    (actual : ActualLocations p xs) (perm : ys.Perm p.living) (nd : (xs.map Prod.fst).Nodup)
    (virtual : ∀ u ∈ ov, CanShift r g d item u.1)
    (run : eval lib snap env (rawArea z) = .ok out) :
    ∃ n vs, n ≤ 1 ∧ out = .many .bag requestTy vs ∧ Quota r g d p item z n vs := by
  obtain ⟨inner,ld,gd,pd,xd,entry,lvl,gather,plot,pos⟩ := links.area
  obtain ⟨_,read,body⟩ := Event.Bound.call_result entry run
  obtain ⟨_,_,zone,rest,rfl⟩ := Event.Routes.pair_run read
  obtain ⟨_,_,fresh,board,rfl⟩ := Event.Routes.pair_run rest
  obtain ⟨serial,rfl⟩ := fresh_nat fresh
  rw [Deal.area,E.key,eval.eq_1] at zone
  cases zone
  let plan := data p g.p.y xs ov ys
  have value : eval lib snap env (expr "G10.实参").second = .ok plan.board := eval_at_un .snd payload
  rw [value] at board;cases board
  change eval inner snap [("绑定",plan.params z serial)] areaEffect.body = _ at body
  rw [area_exact _ _ _ _ _ _ _ _ _ lvl gather plot pos] at body
  cases body
  have sorted := List.mergeSort_perm (plan.requests z serial)
    (fun a b => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress))
  have cert : ∃ n, n ≤ 1 ∧ Quota r g d p item z n (plan.requests z serial) := by
    rw [Plan.requests,show plan.effective z = p.areaPlot g.p.y z from plot_value g.p.y actual perm ov inside]
    by_cases live : 1 ≤ p.areaPlot g.p.y z
    · exact ⟨1,Nat.le_refl _,one_quota actual nd virtual live serial⟩
    · rw [stratified,if_neg live,if_neg (by omega)]
      exact ⟨0,Nat.zero_le _,no_quota⟩
  obtain ⟨m,bound,ok⟩ := cert
  exact ⟨m,_,bound,rfl,ok.perm sorted⟩

theorem area_column (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) (seat : a ∈ who)
    (before : Before root s t n l env gate dest) (frame : Incident.From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (area : (Item.mk key actor).area? = some z)
    (stage : AreaStage (Source.view (snapshot s)) z x) :
    Column x 2 (.many .seq locT []) ∧ ∃ m vs, m ≤ 1 ∧ Column x 3 (.many .bag requestTy vs) ∧
      Quota r g d (Received s a) ⟨key,actor⟩ z m vs := by
  rcases stage.effect with clear|⟨j,run⟩
  · exact ⟨clear.moves,0,[],Nat.zero_le _,clear.deaths,no_quota⟩
  unfold Event.Impact.data at run
  refine ⟨column_of (e:=Event.noLoc) run rfl (by rw [Event.noLoc,E.empty,eval.eq_1];rfl),?_⟩
  obtain ⟨x,value,_⟩ := KeyImpact.evaluate_field (e:=rawArea z) (i:=3) run rfl
  obtain ⟨one,inside,zone⟩ := area_facts area
  have b := before.board dec init seat
  have links := area_links zone
  have access : AreaAccess s.now (Source.view (snapshot s)) :=
    ⟨visible_lookup (by rfl) _,visible_lookup (by rfl) _⟩
  obtain ⟨serial,xs,ov,ys,payload,_,get,actual,perm,active⟩ :=
    b.payload dec init before.prev before.prev access links.plot (args j)
  have virtual := virtual_at dec init loaded before frame line one get
  have nd := unique_people b init before.prev active
  obtain ⟨m,vs,bound,rfl,ok⟩ := area_result (r:=r) (g:=g) (d:=d) (item:=⟨key,actor⟩)
    links payload inside actual perm nd virtual value
  exact ⟨m,vs,bound,column_of (e:=rawArea z) run rfl value,ok⟩

end Joint.ModuleSupport.Origin.Track
