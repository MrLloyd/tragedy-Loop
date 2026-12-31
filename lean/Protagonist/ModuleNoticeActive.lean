import Protagonist.ModuleNoticeOther

/-! 三类 203 号友好消息都由同一个正式调用产生。
    单选与跟随选择共享该次调用，后者的额外回执不混入身份消息。 -/
namespace Joint.ModuleSupport.Notice
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


def active_lib := Rule.Progress.after Round.program.library "G7.公开"
def active_env : Row := [("_单位",.b true)]
def Active (snap : Snapshot) (e : E) := eval active_lib snap active_env e = .ok (.b true)
def Says (snap : Snapshot) (msg : Message) (label : String) (e : E) :=
  msg.kind = label ∧ ∃ r, eval active_lib snap active_env e = .ok r ∧ Machine.keys "文本" r = .ok msg.args

def same_names := Finale.texts "同身份卡"
  (Casting.keep "被复制" (Friendly.allExcept Deal.live Friendly.actor) cardT
    ((Deal.current (v "被复制")).eq (Deal.current Friendly.actor)))
def day_args := Deal.fields [Friendly.param 0,Deal.text (dayActor Friendly.chosenDay)]

def ActiveMessage (snap : Snapshot) (m : Message) :=
  (Active snap Friendly.normalDisclosure ∧
    Says snap m "揭示" (Deal.fields [Friendly.disclosureName,Deal.text Friendly.disclosedRole])) ∨
  (Active snap (Friendly.explicit "模仿犯") ∧ Says snap m "同身份" same_names) ∨
  (Active snap (either (Friendly.explicit "神灵") (Friendly.explicit "刑警")) ∧
    Says snap m "当事人" day_args)

theorem actual_branch {test yes no : E} {out : V}
    (run : eval lib snap env (test.cond yes no) = .ok out) :
    (eval lib snap env test = .ok (.b true) ∧ eval lib snap env yes = .ok out) ∨
    eval lib snap env no = .ok out := by
  obtain ⟨b,bit⟩ := Rule.Progress.cond_bit run
  rw [Death.eval_cond bit] at run
  cases b
  · exact Or.inr run
  · exact Or.inl ⟨bit,run⟩

theorem reported {who label args x y z}
    (run : eval active_lib snap active_env (Flow.grantOne (Deal.msg who label args)) = .ok x)
    (has : Has (.pair y (.pair (.key "文本" m.kind) z)) x)
    (decode : Machine.keys "文本" z = .ok m.args) :
    Says snap m label args :=
  ⟨(one_message run has).1.symm,_,(one_message run has).2.2,decode⟩

theorem friendly_link : Linked Round.program.library "G7.公开" "_单位" Friendly.effectMessages :=
  ⟨_,_,rfl,rfl,rfl⟩

theorem on_active {x y z}
    (run : eval Round.program.library snap env (expr "G7.公开") = .ok x)
    (has : Has (.pair y (.pair (.key "文本" m.kind) z)) x)
    (decode : Machine.keys "文本" z = .ok m.args)
    (tag : m.kind ≠ "声明X") : ActiveMessage snap m := by
  rw [Rule.Progress.unit_call friendly_link,Friendly.effectMessages,Friendly.firstOf] at run
  simp only [List.foldr_cons,List.foldr_nil] at run
  rcases actual_branch run with ⟨active,send⟩ | run
  · exact Or.inl ⟨active,reported send has decode⟩
  rcases actual_branch run with ⟨active,send⟩ | run
  · exact Or.inr (Or.inl ⟨active,reported send has decode⟩)
  rcases actual_branch run with ⟨active,send⟩ | run
  · exact Or.inr (Or.inr ⟨active,reported send has decode⟩)
  rcases Event.Bound.cond_result run with send|none
  · exact False.elim (tag (one_message send has).1.symm)
  · exact False.elim (no_message none has)

theorem from_active (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 203)
    (inside : m ∈ old) (known : m.kind = "揭示" ∨ m.kind = "同身份" ∨ m.kind = "当事人") :
    ActiveMessage (Source.view mid) m := by
  have only : Round.program.nodes.filter (·.point == 203) =
      [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1] := rfl
  have pos : n.node ∈ Round.program.nodes.filter (·.point == 203) :=
    List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩
  rw [only,List.mem_cons,List.mem_singleton] at pos
  have other : m.kind ≠ "声明X" ∧ m.kind ≠ "跟随" := by rcases known with e|e|e <;> rw [e] <;> decide
  obtain ⟨y,z,mem,_,read⟩ := Tagged.message h.decoded inside
  have run := h.read
  rw [actual_view h.node] at run
  rcases pos with p|p <;> rw [p] at run
  · exact on_active run mem read other.1
  change eval _ _ _ ((Flow.grantOne (Deal.msg History.people "跟随" Flow.x.second)).cat
    (expr "G7.公开")) = _ at run
  rcases from_cat run mem with ⟨_,extra,hit⟩|⟨_,extra,hit⟩
  · exact False.elim (other.2 (one_message extra hit).1.symm)
  · exact on_active extra hit read other.1

end Joint.ModuleSupport.Notice
