import Protagonist.ModuleEighty

/-! 轮末亲友揭示读当前身份。逐个死者按原求值产生且仅产生
    一份公开消息；名单顺序允许与盘面写入顺序不同。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Death SlotRelation CastStage Real Origin
open Rule.Casting hiding card
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

def isFriend (r : Seed) (g : Input) (d : Digits) (p : Panel) (a : String) :=
  (exactScope r g d).current p a (slot g d a) == "亲友"

theorem AtEnd.dead_names (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    ∃ ys : List String, Rule.eval Round.program.library (view 80 u) env Round.deadFriends =
        .ok (.many .seq cardT (ys.map (V.key "卡"))) ∧
      ∀ b, b ∈ ys ↔ b ∈ e.start.post.dead ∧ isFriend r g d e.start.post b = true := by
  have board := h.board dec init
  obtain ⟨_,read,typed⟩ := board.full "dead" _ rfl
  obtain ⟨xs,rfl,all⟩ := typed_many typed
  obtain ⟨ys,rfl⟩ := key_rows all
  have same (b : String) : b ∈ ys ↔ b ∈ e.start.post.dead := by
    rw [board.sites.dead,Invariant.items,read];simp
  refine ⟨ys.filter (isFriend r g d e.start.post),?_,fun b => by simp [same]⟩
  unfold Round.deadFriends
  refine keep_eval (by decide) (field_now (board.dead.trans read)) ?_ (by intros;rfl)
  intro b m vs
  have present := (board.sites.listed dec init h.reach).2 b ((same b).mp m)
  unfold iter
  let ctx := ("亡友",V.key "卡" b)::("累计." ++ "亡友",V.many .seq cardT vs)::env
  have arg : Rule.eval Round.program.library (view 80 u) ctx (v "亡友") = .ok (.key "卡" b) := by
    rw [v,eval.eq_2];rfl
  have roleOk : Rule.eval Round.program.library (view 80 u) ctx (role "亲友") =
      .ok (.key "身份" "亲友") := by rw [role,E.key,eval.eq_1];rfl
  change Rule.eval Round.program.library (view 80 u) ctx _ = _
  rw [E.eq,eval_at_bin _ (board.current present (listed dec init present) arg) roleOk]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp [isFriend]

def friendLine (b : String) : V :=
  .pair Constants.seats (.pair (.key "文本" "揭示") (.many .seq Casting.textT [.key "文本" b,.key "文本" "亲友"]))

def friendWire (b : String) : Message := ⟨who,"揭示",[b,"亲友"]⟩

def friends := flat "亡友" Round.deadFriends Deal.msgT
  (Finale.publicMsg "揭示" (fields [Deal.text (v "亡友"),txt "亲友"]))

theorem friends_sent {ys : List String} {lib snap env}
    (read : eval lib snap env Round.deadFriends = .ok (.many .seq cardT (ys.map (V.key "卡")))) :
    eval lib snap env friends = .ok (.many .seq Deal.msgT (ys.map friendLine)) := by
  have eq : ys.map friendLine = ys.flatMap (fun x => [friendLine x]) := by
    clear read
    induction ys with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,List.map_cons]; simp only [List.singleton_append]; rw [ih]
  rw [eq,friends]
  apply flat_eval (by decide) read
  intro b _ vs
  simp [iter,Finale.publicMsg,Deal.msg,Deal.seats,E.pair,E.one,fields,Deal.text,v,txt,E.empty,E.key,
    E.cat,eval,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Binary.apply,Unary.apply,arrange,V.pack,friendLine,Deal.msgT,seqT,Casting.textT,Deal.seatT,Constants.seats,V.ty]

theorem friends_wire (ys : List String) :
    Machine.messages (.many .seq Deal.msgT (ys.map friendLine)) = .ok (ys.map friendWire) := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    rw [Machine.messages,List.map_cons,List.mapM_cons]
    rw [Machine.messages] at ih
    rw [ih];rfl

end Joint.ModuleSupport.Delta
