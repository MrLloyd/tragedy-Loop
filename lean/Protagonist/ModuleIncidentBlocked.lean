import Protagonist.ModuleIncidentIntro
import Protagonist.ModuleEventVirtual

/-! 封锁公告必须来自同一 311 的正式分量，主死、跟随和空段都不能伪造该消息。 -/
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

open Rule.Source Rule.Event Rule.Agree
variable {b y w : V} {gate : E} {dest : Exit} {items : List KeyImpact.Item}
  {msg : Message} {item : KeyImpact.Item}

def report (y w : V) := V.pair y (.pair (.key "文本" "封锁") w)

theorem block_at (held : KeyImpact.Stored snap.now items)
    (ran : eval program.library snap env Event.commitMessages = .ok raw)
    (hit : Has (report y w) raw) :
    ∃ x ∈ items, report y w ∈ x.announcements := by
  change eval program.library snap env (notices.cat (expr "G3.主死公告")) = _ at ran
  rcases Agree.from_cat ran hit with ⟨_,read,msg⟩|⟨_,read,msg⟩
  · rw [KeyImpact.all_announcements held] at read;cases read
    obtain ⟨_,_,_,eq,item⟩ := msg
    cases eq
    exact List.mem_flatMap.mp item
  have good := Tagged.library_clean (point := 108) (k := "G3.主死公告") (by decide +kernel) read
  exact False.elim ((by decide : Tagged.allowed 108 "封锁" ≠ true) (good _ msg _ _ rfl _ _ rfl))

theorem block_which (held : KeyImpact.Stored snap.now items)
    (run : KeyImpact.Body snap env raw) (hit : Has (report y w) raw) :
    ∃ x ∈ items, report y w ∈ x.announcements := by
  rcases run with ran|ran
  · exact block_at held ran hit
  rcases Agree.from_cat ran hit with ⟨_,read,msg⟩|⟨_,read,msg⟩
  · exact block_at held read msg
  have ok : Tagged.clean 0 (fun _ => false) false none KeyImpact.follow = true := by decide +kernel
  have good := Tagged.clean_ok (by intros;contradiction) (by intros;contradiction)
    (Tagged.none_acc env) ok read
  exact False.elim ((by decide : Tagged.allowed 0 "封锁" ≠ true) (good _ msg _ _ rfl _ _ rfl))

theorem last_col {ts : List E} {x : E} {v : V}
    (run : eval lib snap env (ts.foldr E.pair x) = .ok b)
    (tail : KeyImpact.Tail b v ts.length) : eval lib snap env x = .ok v := by
  have read := tail.read run
  clear tail
  induction ts generalizing b with
  | nil => exact read
  | cons a ts ih =>
    obtain ⟨_,b,first,rest,rfl⟩ := Event.Routes.pair_run run
    have next : eval lib snap env (a.pair (ts.foldr E.pair x)).second = .ok b :=
      by rw [List.foldr_cons] at run;rw [E.second,eval.eq_4,run];rfl
    rw [List.length_cons,Event.afterCols,List.range_succ_eq_map,List.foldl_cons,List.foldl_map] at read
    have tail : ∀ k e e', eval lib snap env e = eval lib snap env e' →
        eval lib snap env (Event.afterCols k e) = eval lib snap env (Event.afterCols k e') := by
      intro k
      induction k with
      | zero => exact fun _ _ h => h
      | succ k inner =>
        intro e e' eq
        unfold Event.afterCols at inner
        rw [Event.afterCols,Event.afterCols,List.range_succ,List.foldl_append,List.foldl_append,
          List.foldl_cons,List.foldl_cons,List.foldl_nil,List.foldl_nil,E.second,E.second,
          eval.eq_4,eval.eq_4,inner _ _ eq]
    apply ih rest
    exact (tail ts.length _ _ (rest.trans next.symm)).trans read

theorem message_col {q : Impact} (run : eval lib snap env q.data = .ok item.value) :
    eval lib snap env q.messages = .ok (.many .seq Deal.msgT item.announcements) := by
  unfold Impact.data at run
  exact last_col run item.reports

theorem block_source (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (inside : r ∈ e.body) (kind : r.kind = "封锁") (k : Keyed d e key) :
    ∃ s u n l env gate dest ix y w out,
      Track.Before root s u n l env gate dest ∧ From301 d root v.seat e s ∧
      v.seat ∈ who ∧ key ≠ "" ∧ ix < Track.Width (Source.view (snapshot s)).now ∧
      eval (simpleLib key) (Source.view (snapshot s)) (Track.args ix) (simpleEffect key).messages =
        .ok out ∧ Has (report y w) out ∧ Machine.keys "文本" w = .ok r.msg.2 := by
  obtain ⟨s,u,n,l,ms,pre,act,pos,_,seat,f⟩ := rewind init dec reach mem inside
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 pre act.norm act.lab act.sent
  obtain ⟨allowed,m,hit,_,label,actual⟩ := Tagged.receipt init.1 pre h pos (by
    rw [Action.relevant,show r.msg.1 = "封锁" from kind]; rfl)
  rw [kind] at allowed label
  have pt : n.node.point = 311 := beq_iff_eq.mp allowed
  obtain ⟨y,w,entry,_,args⟩ := Tagged.message h.decoded hit
  rw [label] at entry
  obtain ⟨xs,held⟩ := KeyImpact.stored init.1 pre (Invariant.reachable_layout init.1 pre).1
  obtain ⟨body,stable,_⟩ := KeyImpact.body_of h pt
  obtain ⟨x,member,reported⟩ := block_which (KeyImpact.moved h stable held) body entry
  obtain ⟨_,_,_,_,_,_,before,frame⟩ := f.before311 init dec act pt
  obtain ⟨_,_,chosen,rows⟩ := simple_batch before init dec frame k
  have same := (V.many.inj (Option.some.inj (chosen.saved.symm.trans held))).2.2
  rw [same] at rows
  rcases rows _ (List.mem_map_of_mem (f:=KeyImpact.Item.value) member) with
    ⟨_,_,_,read⟩|⟨nonempty,ix,index,read⟩
  · have silent := message_col (q:={}) (item:=x) read
    change eval _ _ _ Event.noMessages = _ at silent
    rw [Event.noMessages,E.empty,eval.eq_1] at silent
    have nil := (V.many.inj (Except.ok.inj silent)).2.2
    rw [← nil] at reported; contradiction
  exact ⟨_,_,_,_,_,_,_,ix,y,w,_,before,frame,seat,nonempty,index,message_col (item:=x) read,
    ⟨_,_,_,rfl,reported⟩,by rw [← actual,label]; exact args⟩

end Joint.ModuleSupport.Origin.Incident
