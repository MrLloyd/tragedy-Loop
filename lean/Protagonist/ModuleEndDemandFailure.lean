import Protagonist.ModuleEndDemandTail

/-! 实际失败公告由公开原消息解包，授权后与同一席的实收对应。
    同批主死只隐藏死时失败，不删除内部失败要求。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def failure := V.pair Constants.seats (.pair (.key "文本" "失败") (.many .seq Casting.textT []))
def sentFailure (xs : List Read) := ∃ b ∈ xs, b.kind = "失败"

theorem issued (h : FromStep s n l ms env mid raw old post wire)
    (seat : a ∈ who) (hit : Has failure raw) : sentFailure (slice s a ms) := by
  have posted (dec : messages raw = .ok old) : failureWire ∈ old := by
    obtain ⟨kind,ty,rows,rfl,inside⟩ := hit
    clear h
    cases kind <;> try contradiction
    induction rows generalizing old with
    | nil => contradiction
    | cons x xs ih =>
      rw [messages,List.mapM_cons] at dec
      obtain ⟨m,read,rest⟩ := ok_bind dec
      obtain ⟨ms,more,done⟩ := ok_bind rest
      cases done
      rcases List.mem_cons.mp inside with hx|m
      · subst x
        have one : m = failureWire := (Except.ok.inj read).symm
        exact List.mem_cons.mpr (.inl one.symm)
      · exact List.mem_cons_of_mem _ (ih m more)
  obtain ⟨b,mem,eq⟩ := receipt_in (m := ("失败",[])) h rfl
    ⟨failureWire,posted h.decoded,seat,rfl⟩
  exact ⟨b,mem,congrArg Prod.fst eq⟩

theorem requested (h : FromStep s n l ms env mid raw old post wire)
    (seat : a ∈ who) (node : n.node.key = "任意提交")
    (active : (Rule.Source.view mid).now.lookup "askFailure" = some (.b true))
    (sys : system s (Rule.Source.view mid)) (no : ¬demand s.now "失败") :
    sentFailure (slice s a ms) := by
  have parts : ∃ last, n.node.effect.messages =
      ((Casting.expr "G3.主死公告").cat (Round.failureMsg (f "askFailure"))).cat last := by
    have mem : n.node ∈ Progress.rows "任意提交" := List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr node⟩
    change n.node ∈ [Round.actCommit false,Round.actCommit true] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h <;> rw [h] <;> exact ⟨_,rfl⟩
  obtain ⟨last,eq⟩ := parts
  have read := h.read
  rw [eq,Rule.Source.actual_view h.node] at read
  refine issued h seat (cat_left read ?_)
  intro val run
  apply cat_right run
  intro xs posted
  have guard : eval Round.program.library (Rule.Source.view mid) env
      (both (f "askFailure") (Casting.no ((f "demands").has Round.failure))) = .ok (.b true) :=
    and_eval (field_now active) (Death.eval_at_un .not (sys.read _ (flag:=false) (by simp [no])))
  rw [Round.failureMsg,Death.eval_cond guard,if_pos rfl] at posted
  rw [Finale.publicMsg,E.one,eval.eq_4,Deal.msg,E.pair,E.pair,eval.eq_5,eval.eq_5,
    Deal.seats,txt,E.key,Round.args0,E.empty,eval.eq_1,eval.eq_1,eval.eq_1] at posted
  cases posted
  exact ⟨_,_,_,rfl,List.mem_cons_self⟩

def backstage := match KeyDeath.tail with
  | .bin _ x _ => x
  | _ => E.b false

theorem final_part : Dusk.triggerMessages =
    Dusk.diverReveal.cat (KeyDeath.keyMsg.cat (backstage.cat Dusk.failMessage)) := rfl

def failGuard := every [Dusk.keyDeath,no Death.frozen.second.second,
    no ((f "demands").has (txt "失败"))]

theorem emitted (yes : eval lib snap env failGuard = .ok (.b true))
    (read : eval lib snap env Dusk.triggerMessages = .ok raw) : Has failure raw := by
  rw [final_part] at read
  refine cat_right read (fun _ r => cat_right r (fun _ t => cat_right t ?_))
  intro val posted
  unfold failGuard at yes
  rw [Dusk.failMessage,Death.eval_cond yes,if_pos rfl,Death.announce,E.one,eval.eq_4,
    E.pair,E.pair,eval.eq_5,eval.eq_5,Death.everyone,E.key,eval.eq_1,eval.eq_1] at posted
  rw [Dusk.failMessage.noMessages,Death.words,eval.eq_1] at posted
  cases posted
  exact ⟨_,_,_,rfl,List.mem_cons_self⟩

end Prior

end Joint.ModuleSupport.Delta
