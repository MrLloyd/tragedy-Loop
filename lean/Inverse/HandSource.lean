import Inverse.HandControl

/-! docs/inverse/opening-rules.md 第 1 节。
    以原始可达性为域，先证明初次复原前没有手牌，每次进入轮初强制必发手牌。
    对每席恰有一条手牌的历史，计数排除其余任何事件发出手牌。 -/
namespace Inverse.Hand
open Rule Rule.Machine Rule.Space.Cost

/-- 对全路径成立，含后续各轮复原。 -/
theorem on_restore {c s t} (init : start c = .ok s) (path : Reach Round.program s t) :
    ∀ e ∈ t.log, e.next = pcAt "轮初强制" →
      ∀ i ∈ ["0","1","2","J"], Received i e.messages := by
  induction path with
  | initial => rw [Cutoff.start_empty init]; simp
  | extend prev edge ih =>
    obtain ⟨ms,_,log,_,_,sent,_⟩ := event_step init prev edge
    rw [log]
    intro e he
    rcases List.mem_append.mp he with earlier|last
    · exact ih e earlier
    · obtain rfl := List.mem_singleton.mp last
      exact sent

/-- 正常开局、提前放弃和终局均使用真实控制图。 -/
theorem before_restore {c s t} (init : start c = .ok s) (path : Reach Round.program s t)
    (never : Cutoff.NoRestore t.log) :
    ∀ i, ((Cutoff.visible t i).filter Cutoff.isHand).length = 0 := by
  induction path with
  | initial => simp [Cutoff.visible,Cutoff.start_empty init]
  | @extend v t l prev edge ih =>
    obtain ⟨ms,k,log,pc,kind,_,silent⟩ := event_step init prev edge
    rw [log] at never
    have before : Cutoff.NoRestore v.log :=
      fun e he => never e (List.mem_append_left _ he)
    have diff : k ≠ "复原" :=
      fun eq => never _ (List.mem_append_right _ List.mem_cons_self) (kind.mpr eq)
    have allowed := (Cutoff.launch_before (Finale.control_prefix init prev) before).2
      ⟨k,[]⟩ [] pc
    have initial : k ∈ Cutoff.initialKeys := allowed
    have key : k ∈ beforeKeys := by
      simpa [Cutoff.initialKeys,diff,beforeKeys] using initial
    intro i
    have count := ih before i
    have last := Nat.eq_zero_of_not_pos (silent key i)
    unfold Cutoff.visible at count ⊢
    rw [log,List.flatMap_append,List.flatMap_singleton,List.filter_append,List.length_append,count]
    exact Nat.zero_add _ |>.trans last

/-- 出现手牌当且仅当某个完整事件进入过轮初强制，无须限定消息数或历史长度。 -/
theorem occurred_iff {c s t i} (init : start c = .ok s) (path : Reach Round.program s t)
    (hero : i ∈ ["0","1","2","J"]) :
    0 < ((Cutoff.visible t i).filter Cutoff.isHand).length ↔
      ∃ e ∈ t.log, e.next = pcAt "轮初强制" := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro absent
    have none : Cutoff.NoRestore t.log := fun e he eq => absent ⟨e,he,eq⟩
    rw [before_restore init path none i] at positive
    contradiction
  · rintro ⟨e,he,done⟩
    obtain ⟨m,hm⟩ := List.length_pos_iff_exists_mem.mp (on_restore init path e he done i hero)
    obtain ⟨item,kind⟩ := List.mem_filter.mp hm
    exact List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨e,he,item⟩,kind⟩)

/-- 计数按事件逐项累加。即使两条消息内容相同，也不能把它们算成一次。 -/
private def total (i : String) (events : List Machine.Event) :=
  ((events.flatMap fun e => project i e.messages).filter Cutoff.isHand).length

private theorem positive_total {i} {events : List Machine.Event} {e} (mem : e ∈ events) (got : Received i e.messages) :
    0 < total i events := by
  obtain ⟨m,hm⟩ := List.length_pos_iff_exists_mem.mp got
  obtain ⟨item,kind⟩ := List.mem_filter.mp hm
  exact List.length_pos_of_mem (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨e,mem,item⟩,kind⟩)

private theorem unique_event {i events e f} (count : total i events ≤ 1)
    (he : e ∈ events) (hf : f ∈ events) (got : Received i e.messages)
    (got' : Received i f.messages) : e = f := by
  induction events with
  | nil => contradiction
  | cons a xs ih =>
    have added : total i (a :: xs) = ((project i a.messages).filter Cutoff.isHand).length +
        total i xs := by simp [total,List.filter_append]
    rw [added] at count
    rcases List.mem_cons.mp he with rfl|tailE <;> rcases List.mem_cons.mp hf with rfl|tailF
    · rfl
    · exact False.elim (Nat.not_le_of_lt (show 1 < _ from
        Nat.add_le_add got (positive_total tailF got')) count)
    · exact False.elim (Nat.not_le_of_lt (show 1 < _ from
        Nat.add_le_add got' (positive_total tailE got)) count)
    · exact ih (by omega) tailE tailF

theorem source {a c s t} (init : start c = .ok s) (path : Reach Round.program s t)
    (shape : Cutoff.EndsInHands a t) : Cutoff.HandSource a t := by
  intro e he i hi
  have hero : i ∈ ["0","1","2","J"] := by
    have all : a.seats ⊆ ["0","1","2","J"] := by cases a <;> decide
    exact all hi
  have count : total i t.log = 1 := (shape i hi).1
  obtain ⟨f,hf,restore⟩ := (occurred_iff init path hero).mp
    (Cutoff.received_of_ends shape i hi)
  constructor
  · intro got
    have eq := unique_event (Nat.le_of_eq count) he hf got
      (on_restore init path f hf restore i hero)
    exact eq.symm ▸ restore
  · intro tick
    exact on_restore init path e he tick i hero

/-- 直接消去 Cutoff.cut_restore 的 HandSource 前提。 -/
theorem cut_restore {a s t c h} (init : start c = .ok s) (path : Reach Round.program s t)
    (matched : observeHistory a c t = .ok h) (shape : Cutoff.EndsInHands a t) :
    ∃ xs u, replay Round.program s xs = .ok u ∧ 4 ≤ xs.length ∧ xs.length ≤ 6 ∧
      xs.getLast? = some automatic ∧ Cutoff.FirstRestore u ∧ Cutoff.FirstHands a s u ∧
      Reach Round.program u t ∧ Cutoff.Silent a u t ∧ observeHistory a c u = .ok h :=
  Cutoff.cut_restore init path matched shape (source init path shape)

end Inverse.Hand
