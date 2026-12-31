import Protagonist.ModuleTagNodes

/-! 保留同一原消息的接收者和参数。终局与同身份按协议排序后才交付。
    各种原始字母只能从第 4 号节点到达，无需预设席名或正则分组。 -/
namespace Joint.ModuleSupport.Tagged
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence
open Joint.ModuleSupport.Origin (kindPath FromStep)

variable {j : Lean.Json} {root s : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a : String} {u : Read}

theorem message {x xs} (read : messages x = .ok xs) (mem : m ∈ xs) :
    ∃ a b, Has (.pair a (.pair (.key "文本" m.kind) b)) x ∧
      seats a = .ok m.audience ∧ keys "文本" b = .ok m.args := by
  cases x <;> try contradiction
  rename_i kind t vs
  cases kind <;> try contradiction
  induction vs generalizing xs with
  | nil => cases read; contradiction
  | cons v vs ih =>
    rw [messages,List.mapM_cons] at read
    obtain ⟨_,one,rest⟩ := ok_bind read
    obtain ⟨tail,more,done⟩ := ok_bind rest
    cases done
    rcases List.mem_cons.mp mem with rfl|hit
    · split at one <;> try contradiction
      obtain ⟨_,a,r⟩ := ok_bind one
      obtain ⟨_,b,f⟩ := ok_bind r
      cases f
      exact ⟨_,_,⟨_,_,_,rfl,List.mem_cons_self ..⟩,a,b⟩
    · obtain ⟨a,b,⟨_,_,_,eq,h⟩,good⟩ := ih hit more
      cases eq
      exact ⟨_,_,⟨_,_,_,rfl,List.mem_cons_of_mem _ h⟩,good⟩

theorem point (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (h : FromStep s n l ms env mid raw old post wire)
    (mem : m ∈ old) : allowed n.node.point m.kind = true := by
  have checked := List.all_eq_true.mp nodes _ h.node
  have rawOk : InPath (AtPoint n.node.point) kindPath raw := by
    refine clean_ok (fun _ ok _ _ _ e => library_clean ok e) ?_ (none_acc _) checked h.read
    intro keep
    obtain ⟨num,fixed⟩ := Bool.and_eq_true_iff.mp keep
    obtain ⟨x,seen,valid⟩ := reachableBatch init prev
    refine ⟨beq_iff_eq.mp num,x,?_,valid⟩
    rw [actual_view h.node,Source.view,restrict,visible_lookup
      (t := seqT Event.impactT) (by rfl),h.frame fixed,seen]
  obtain ⟨_,_,has,_⟩ := message h.decoded mem
  exact rawOk _ has _ _ rfl _ _ rfl

theorem receipt (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (h : FromStep s n l ms env mid raw old post wire)
    (mem : u ∈ slice s a ms) (kind : Action.relevant u.msg = true) :
    allowed n.node.point u.kind = true ∧
      ∃ m ∈ old, a ∈ m.audience ∧ m.kind = u.kind ∧ canon (m.kind,m.args) = u.msg := by
  have visibleMsg : u.msg ∈ (project a ms).map canon := by
    obtain ⟨pre,x,tail,e,rfl⟩ := (records_iff _ _ _ _).mp mem
    simp [e]
  have seen : u.msg ∈ Action.receipts a ms := List.mem_filter.mpr ⟨visibleMsg,kind⟩
  rw [(Action.published h.decoded h.publish h.published a).1] at seen
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_filter.mp seen).1
  obtain ⟨m,valid,rfl⟩ := List.mem_map.mp hx
  have name : m.kind = u.kind := congrArg Prod.fst eq
  obtain ⟨member,access⟩ := List.mem_filter.mp valid
  exact ⟨name ▸ point init prev h member,m,member,List.contains_iff_mem.mp access,name,eq⟩

theorem letter (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (h : FromStep s n l ms env mid raw old post wire)
    (mem : u ∈ slice s a ms) (kind : u.kind = "字母") :
    n.node.point = 4 ∧ ∃ m ∈ old, a ∈ m.audience ∧ m.kind = u.kind ∧ m.args = u.msg.2 := by
  have relevant : Action.relevant u.msg = true := by
    unfold Read.kind at kind
    rw [Action.relevant,kind];rfl
  obtain ⟨pos,m,inside,access,name,same⟩ := receipt init prev h mem relevant
  rw [kind] at pos
  rw [name,kind] at same
  exact ⟨beq_iff_eq.mp pos,m,inside,access,name,congrArg Prod.snd same⟩

end Joint.ModuleSupport.Tagged
