import Protagonist.ModuleEventRead

/-! F4.差分在真实发布序列中的唯一位置。原列始终保持连续；
    其余位置由同批标志和身份变化占用，均不会另发盘面。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def Quiet (xs : List Message) := ∀ m ∈ xs, m.kind ≠ "盘面"

theorem Quiet.append {xs ys} (x : Quiet xs) (y : Quiet ys) : Quiet (xs ++ ys) := by
  intro m mem
  exact (List.mem_append.mp mem).elim (x m) (y m)

theorem quiet_decode {v ms} (ok : InPath Safe kindPath v) (read : messages v = .ok ms) :
    Quiet ms := by
  intro m mem
  obtain ⟨_,_,hit,_⟩ := message_value read mem
  exact (clean_name ok hit).2

def AsMessages (v : V) (ms : List Message) :=
  ∃ k t xs, v = .many k t xs ∧ messages (.many .seq t xs) = .ok ms

theorem sequence {v ms} (read : messages v = .ok ms) : AsMessages v ms := by
  cases v <;> try contradiction
  rename_i k _ _
  cases k <;> try contradiction
  exact ⟨_,_,_,rfl,read⟩

theorem quiet_read {v ms} (ok : InPath Safe kindPath v) (read : AsMessages v ms) :
    Quiet ms := by
  obtain ⟨_,_,_,rfl,h⟩ := read
  apply quiet_decode _ h
  rintro x ⟨_,_,_,eq,m⟩
  cases eq
  exact ok x ⟨_,_,_,rfl,m⟩

theorem cat_decode {lib s env a b u ms}
    (read : eval lib s env (a.cat b) = .ok u) (dec : messages u = .ok ms) :
    ∃ x y xs ys, eval lib s env a = .ok x ∧ eval lib s env b = .ok y ∧
      messages x = .ok xs ∧ AsMessages y ys ∧ ms = xs ++ ys := by
  rw [E.cat,eval.eq_5] at read
  obtain ⟨x,ex,h⟩ := ok_bind read
  obtain ⟨y,ey,cat⟩ := ok_bind h
  cases x <;> try contradiction
  cases y <;> try contradiction
  rename_i k t a' k' t' b'
  cases k <;> cases k' <;> cases cat <;> try contradiction
  all_goals
    change messages (.many .seq t (a' ++ b')) = .ok ms at dec
    rw [messages] at dec
    rw [List.mapM_append] at dec
    obtain ⟨xs,dx,h⟩ := ok_bind dec
    obtain ⟨ys,dy,h⟩ := ok_bind h
    cases h
    exact ⟨_,_,xs,ys,ex,ey,dx,⟨_,_,_,rfl,dy⟩,rfl⟩

theorem flag_silent {lib s env x}
    (ok : eval lib s env (History.simultaneous (v "发布列")) = .ok x) : InPath Safe kindPath x := by
  apply clean_ok (allow := fun _ => false) (batch := false) _ _ (none_acc _) _ ok
  · intros;contradiction
  · intros;contradiction
  · decide +kernel

theorem private_silent {s env x} (ok : eval Round.program.library s env (expr "F4.身份变化") = .ok x) :
    InPath Safe kindPath x := by
  have link : Linked Round.program.library "F4.身份变化" "_单位" History.secret := ⟨_,_,rfl,rfl,rfl⟩
  rw [Progress.unit_call link] at ok
  apply clean_ok (allow := fun _ => false) (batch := false) _ _ (none_acc _) _ ok
  · intros;contradiction
  · intros;contradiction
  · decide +kernel

def deltaLib := Progress.after Round.program.library "F4.差分"
def unitEnv : Row := [("_单位",.b true)]

theorem delta_eval {s env x} (ok : eval Round.program.library s env (expr "F4.差分") = .ok x) :
    eval deltaLib s unitEnv History.delta = .ok x := by
  have link : Linked Round.program.library "F4.差分" "_单位" History.delta := ⟨_,_,rfl,rfl,rfl⟩
  rw [Progress.unit_call link] at ok
  exact ok

theorem delta_seq {s x} (ok : eval deltaLib s unitEnv History.delta = .ok x) :
    ∃ t vs, x = .many .seq t vs := by
  rw [History.delta,eval.eq_7] at ok
  obtain ⟨_,_,h⟩ := ok_bind ok
  rw [eval.eq_7] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  rw [eval.eq_7] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  rcases Event.Bound.cond_result h with yes | no
  · rw [E.empty,eval.eq_1] at yes
    cases yes
    exact ⟨_,_,rfl⟩
  · rw [E.one,eval.eq_4] at no
    obtain ⟨_,_,pack⟩ := ok_bind no
    cases pack
    exact ⟨_,_,rfl⟩

theorem layout {s raw old wire ms}
    (rawOk : messages raw = .ok old)
    (pub : eval Round.program.library s [("原消息",raw)] Round.program.publish = .ok wire)
    (dec : messages wire = .ok ms) :
    ∃ d ds prefix' tail, eval deltaLib s unitEnv History.delta = .ok d ∧ messages d = .ok ds ∧
      Quiet prefix' ∧ Quiet tail ∧
      (ms = prefix' ++ (old ++ ds) ++ tail ∨ ms = prefix' ++ (ds ++ old) ++ tail) := by
  change eval _ _ _ History.publish = _ at pub
  rw [History.publish,eval.eq_7] at pub
  obtain ⟨delta,x,p⟩ := ok_bind pub
  have h := delta_eval x
  rw [eval.eq_7] at p
  obtain ⟨sent,y,read⟩ := ok_bind p
  obtain ⟨_,_,part,tail,left,secret,decLeft,decSec,rfl⟩ := cat_decode read dec
  obtain ⟨_,_,pre,body,flag,field,decFlag,decBody,rfl⟩ := cat_decode left decLeft
  have quiet1 := quiet_decode (flag_silent flag) decFlag
  have quiet2 := quiet_read (private_silent secret) decSec
  rw [v,eval.eq_2] at field
  cases field
  cases raw <;> try contradiction
  rename_i k t xs
  cases k <;> try contradiction
  obtain ⟨t',ys,rfl⟩ := delta_seq h
  rcases Event.Bound.cond_result y with branch|branch
  all_goals
    simp only [E.cat,eval.eq_5,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at branch
    cases branch
    obtain ⟨_,_,_,eq,z⟩ := decBody
    cases eq
    rw [messages,arrange,List.mapM_append] at z
    obtain ⟨a,first,z⟩ := ok_bind z
    obtain ⟨b,last,z⟩ := ok_bind z
    cases z
  · cases Except.ok.inj (rawOk.symm.trans first)
    exact ⟨_,b,pre,tail,h,last,quiet1,quiet2,Or.inl rfl⟩
  · cases Except.ok.inj (rawOk.symm.trans last)
    exact ⟨_,a,pre,tail,h,first,quiet1,quiet2,Or.inr rfl⟩

def QuietMsgs (xs : List Msg) := ∀ m ∈ xs, m.1 ≠ "盘面"

def col (a : String) (ms : List Message) := (project a ms).map canon

theorem Quiet.col {xs} (h : Quiet xs) (a : String) : QuietMsgs (Origin.col a xs) := by
  intro v m
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,hit,rfl⟩ := List.mem_map.mp mem
  exact h _ (List.mem_filter.mp hit).1

theorem col_append (a : String) (xs ys : List Message) :
    col a (xs ++ ys) = col a xs ++ col a ys := by simp [col,project]

theorem QuietMsgs.fold {xs} (h : QuietMsgs xs) (p : Panel) : xs.foldl Panel.step p = p := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun m mem => h m (List.mem_cons_of_mem _ mem))]
    simp [Panel.step,h _ List.mem_cons_self]

variable {j : Lean.Json} {root s u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}

theorem FromStep.placement (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (reach : Reach Round.program root s)
    (a : String) :
    ∃ d ds pre tail, eval deltaLib (restrict Round.program.schema n.node.point post)
      unitEnv History.delta = .ok d ∧ messages d = .ok ds ∧
      QuietMsgs pre ∧ QuietMsgs tail ∧ col a ms = pre ++ col a ds ++ tail := by
  obtain ⟨d,ds,pre,tail,read,dec,front,last,eq⟩ := layout h.decoded h.publish h.published
  have quiet : Quiet old := h.no_panels init reach
  rcases eq with eq|eq
  · exact ⟨d,ds,_,_,read,dec,(front.append quiet).col a,last.col a,
      by simp only [eq,col_append,List.append_assoc]⟩
  · exact ⟨d,ds,_,_,read,dec,front.col a,(quiet.append last).col a,
      by simp only [eq,col_append,List.append_assoc]⟩

theorem FromStep.recorded (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute Round.program s n l = .ok u) :
    u = record s l ms post.now u.pc := by
  obtain ⟨xs,b,rfl⟩ := h.values
  obtain ⟨_,p,pi⟩ := h.before
  obtain ⟨_,q,qi⟩ := h.after
  have e := h.read
  have done : executePatch Round.program s n (xs ++ n.env) = .ok (raw,post) := by
    simp only [executePatch,SlotBridge.bindOK]
    exact ⟨_,p,mid,pi,_,e,_,q,_,qi,rfl⟩
  simp only [execute,SlotBridge.bindOK] at ran
  obtain ⟨_,val,⟨_,_⟩,patch,_,_,⟨_,_⟩,_,_,_,_,pub,_,dec,r⟩ := ran
  cases Except.ok.inj (val.symm.trans b)
  cases Except.ok.inj (patch.symm.trans done)
  cases Except.ok.inj (pub.symm.trans h.publish)
  cases Except.ok.inj (dec.symm.trans h.published)
  cases r
  rfl

end Joint.ModuleSupport.Origin
