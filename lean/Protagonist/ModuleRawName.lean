import Protagonist.ModuleRaw

/-! 反查发布消息的标签和原参数。标签“事件”只来自两种 301 公告。
    任何可达正规行上的原消息均不带“盘面”，包括 311 读出的嵌套段。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def receipt := Death.privateJ "选择" (Deal.fields [Deal.text Flow.x])

def shape (n : Node) := n.point != 301 ||
  (prior n "day" && (sameE n.guard (both (no Stock.blankDay) Event.detectiveChoice) ||
    sameE n.guard (both (no Stock.blankDay) (no Event.detectiveChoice))) &&
   (sameE n.effect.messages Event.publicResult ||
    sameE n.effect.messages (receipt.cat Event.publicResult)))

theorem opening_shape : Round.program.nodes.all shape = true := by decide +kernel

theorem at_301 {n : Node} (mem : n ∈ Round.program.nodes) (pos : n.point = 301) :
    prior n "day" = true ∧ (∃ e, n.guard = both (no Stock.blankDay) e) ∧
    (n.effect.messages = Event.publicResult ∨ n.effect.messages = receipt.cat Event.publicResult) := by
  have h := List.all_eq_true.mp opening_shape n mem
  simp only [shape,pos,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at h
  exact ⟨h.1.1,h.1.2.elim (fun e => ⟨_,sameE_eq e⟩) (fun e => ⟨_,sameE_eq e⟩),
    h.2.imp sameE_eq sameE_eq⟩

theorem message_value {raw ms m} (h : messages raw = .ok ms) (mem : m ∈ ms) :
    ∃ a b, Has (.pair a (.pair (.key "文本" m.kind) b)) raw ∧ keys "文本" b = .ok m.args := by
  cases raw <;> try contradiction
  rename_i kind t xs
  cases kind <;> try contradiction
  induction xs generalizing ms with
  | nil => cases h; contradiction
  | cons x xs ih =>
    rw [messages,List.mapM_cons] at h
    obtain ⟨_,one,rest⟩ := ok_bind h
    obtain ⟨tail,more,done⟩ := ok_bind rest
    cases done
    rcases List.mem_cons.mp mem with rfl|hit
    · split at one <;> try contradiction
      obtain ⟨_,_,r⟩ := ok_bind one
      obtain ⟨_,e,f⟩ := ok_bind r
      cases f
      exact ⟨_,_,⟨_,_,_,rfl,List.mem_cons_self ..⟩,e⟩
    · obtain ⟨a,b,⟨_,_,_,eq,m⟩,e⟩ := ih hit more
      cases eq
      exact ⟨a,b,⟨_,_,_,rfl,List.mem_cons_of_mem _ m⟩,e⟩

theorem clean_name {x a k b} (ok : InPath Safe kindPath x)
    (m : Has (.pair a (.pair (.key "文本" k) b)) x) : k ≠ "事件" ∧ k ≠ "盘面" :=
  ok _ m _ _ rfl _ _ rfl

def brief := Death.announce "事件" (Deal.fields [Event.publicName,
    .cond Event.passed (txt "发生") (txt "未发生")])
def basis := E.cond Event.passed (Death.privateJ "发生依据" Event.facts) Event.noMessages

theorem at_name {e lib s env x a k b}
    (shape : e = Event.publicResult ∨ e = receipt.cat Event.publicResult)
    (read : eval lib s env e = .ok x) (mem : Has (.pair a (.pair (.key "文本" k) b)) x) :
    (k ≠ "事件" ∧ k ≠ "盘面") ∨
    (k = "事件" ∧ eval lib s env (Deal.fields [Event.publicName,
      .cond Event.passed (txt "发生") (txt "未发生")]) = .ok b) := by
  have sent : (k ≠ "事件" ∧ k ≠ "盘面") ∨
      ∃ y, eval lib s env Event.publicResult = .ok y ∧ Has (.pair a (.pair (.key "文本" k) b)) y := by
    rcases shape with rfl|rfl
    · exact Or.inr ⟨_,read,mem⟩
    rcases from_cat read mem with ⟨_,h,m⟩|other
    · exact Or.inl (clean_name (inspected (e := receipt) (by decide +kernel) h) m)
    · exact Or.inr other
  rcases sent with left|⟨_,ev,has⟩
  · exact Or.inl left
  rcases from_cat (l := brief) (r := basis) ev has with ⟨_,h,m⟩|⟨_,h,m⟩
  · rw [brief,Death.announce,E.one,eval.eq_4] at h
    obtain ⟨_,one,out⟩ := ok_bind h
    cases out
    obtain ⟨_,_,_,eq,hit⟩ := m
    cases eq
    cases List.mem_singleton.mp hit
    obtain ⟨_,_,_,row,eq⟩ := Event.Routes.pair_run one
    cases eq
    obtain ⟨_,_,name,args,eq⟩ := Event.Routes.pair_run row
    cases eq
    rw [E.key,eval.eq_1] at name
    cases name
    exact Or.inr ⟨rfl,args⟩
  · exact Or.inl (clean_name (inspected (e := basis) (by decide +kernel) h) m)

theorem FromStep.names {j root s n l ms env mid raw old post wire m}
    (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (reach : Reach Round.program root s)
    (mem : m ∈ old) :
    (m.kind ≠ "事件" ∧ m.kind ≠ "盘面") ∨
    (n.node.point = 301 ∧ m.kind = "事件" ∧ ∃ b,
      eval Round.program.library (restrict Round.program.schema n.node.point mid) env
        (Deal.fields [Event.publicName,.cond Event.passed (txt "发生") (txt "未发生")]) = .ok b ∧
      keys "文本" b = .ok m.args) := by
  obtain ⟨_,_,has,keysOk⟩ := message_value h.decoded mem
  by_cases pos : n.node.point = 301
  · rcases at_name (at_301 h.node pos).2.2 h.read has with a|⟨k,read⟩
    · exact Or.inl a
    · exact Or.inr ⟨pos,k,_,read,keysOk⟩
  · exact Or.inl (clean_name (h.non_event init reach pos) has)

theorem FromStep.no_panels {j root s n l ms env mid raw old post wire}
    (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (reach : Reach Round.program root s) :
    ∀ m ∈ old, m.kind ≠ "盘面" := by
  intro m mem
  rcases h.names init reach mem with v|⟨_,k,_⟩
  · exact v.2
  · rw [k]; decide

end Joint.ModuleSupport.Origin
