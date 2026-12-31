import Protagonist.ModuleIncidentMeter

/-! 301 玩家列只取公告。侦探选区和发生依据均为 J 的私信，不能夹在该席公告及紧接的盘差之间。 -/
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


theorem private_line {title : String} {xs : E}
    (run : eval lib snap env (Death.privateJ title xs) = .ok raw)
    (dec : AsMessages raw old) (player : a ≠ "J") : col a old = [] := by
  rw [Death.privateJ,E.one,eval.eq_4] at run
  obtain ⟨_,value,one⟩ := ok_bind run
  cases one
  obtain ⟨_,_,aud,row,rfl⟩ := Agree.pair_run value
  obtain ⟨_,_,kind,_,rfl⟩ := Agree.pair_run row
  rw [E.one,eval.eq_4,E.key,eval.eq_1] at aud;cases aud
  rw [E.key,eval.eq_1] at kind;cases kind
  obtain ⟨_,_,_,eq,parsed⟩ := dec
  cases eq
  rw [messages,List.mapM_cons] at parsed
  obtain ⟨_,msg,more⟩ := ok_bind parsed
  obtain ⟨_,seat,tail⟩ := ok_bind msg
  cases seat
  obtain ⟨_,_,val⟩ := ok_bind tail
  cases val
  rw [List.mapM_nil] at more;cases more
  change col a [⟨["J"],title,_⟩] = []
  simp [col,project,player]

theorem single (run : eval lib snap env Event.publicResult = .ok raw)
    (dec : AsMessages raw old) (seat : a ∈ who) (player : a ≠ "J") :
    ∃ args, col a old = [("事件",args)] := by
  have good : messages raw = .ok old := by
    obtain ⟨x,y,left,right,eq⟩ := Event.Bound.bin_result (op:=.append) (x:=brief) (y:=basis) run
    obtain ⟨_,_,rfl⟩ := Event.Bound.one_result left
    cases y <;> try contradiction
    cases eq
    obtain ⟨_,_,_,eq,p⟩ := dec
    cases eq
    exact p
  obtain ⟨_,_,xs,ys,left,right,p,q,rfl⟩ := cat_decode (a:=brief) (b:=basis) run good
  have absent : col a ys = [] := by
    rcases Event.Bound.cond_result right with seen|empty
    · exact private_line seen q player
    rw [Event.noMessages,E.empty,eval.eq_1] at empty
    cases empty
    obtain ⟨_,_,_,eq,decoded⟩ := q
    cases eq; cases decoded;rfl
  rw [col_append,absent,List.append_nil]
  obtain ⟨_,expr,rfl⟩ := Event.Bound.one_result left
  obtain ⟨_,_,aud,row,rfl⟩ := Agree.pair_run expr
  obtain ⟨_,_,tag,_,rfl⟩ := Agree.pair_run row
  rw [Death.everyone,eval.eq_1] at aud;cases aud
  rw [E.key,eval.eq_1] at tag;cases tag
  rw [messages,List.mapM_cons] at p
  obtain ⟨_,msg,more⟩ := ok_bind p
  obtain ⟨_,auth,tail⟩ := ok_bind msg
  cases auth
  obtain ⟨args,_,val⟩ := ok_bind tail
  cases val
  rw [List.mapM_nil] at more;cases more
  change ∃ vs, col a [⟨who,"事件",args⟩] = [("事件",vs)]
  exact ⟨args,by simp only [col,project,List.filter_cons,List.contains_iff_mem.mpr seat,
    if_true,List.filter_nil,List.map_cons,List.map_nil];rfl⟩

theorem alone (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (player : a ≠ "J") : ∃ args, col a old = [("事件",args)] := by
  have read := h.step.read
  rcases (at_301 h.step.node h.point).2.2 with plain|choice
  · rw [plain] at read
    exact single read (sequence h.step.decoded) h.seat player
  rw [choice] at read
  obtain ⟨_,_,_,_,left,right,one,two,eq⟩ := cat_decode read h.step.decoded
  rw [eq,col_append,private_line (title:="选择") left (sequence one) player,List.nil_append]
  exact single right two h.seat player

end Joint.ModuleSupport.Origin.Incident
