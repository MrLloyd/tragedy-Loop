import Protagonist.ModuleAddress

/-! 同一授权列的原始下标。下一步、下一次通知或同名的其他行都不能改变
    已经读取的窗口。即使普通盘差被 relevant 滤去，仍取到其完整左盘。 -/
namespace Joint.ModuleSupport.Disclosure
open Rule Machine
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {c : Context} {p : Panel} {i : Nat} {r : Read} {xs ys : List Msg} {x : List String}
    {a m : String} {q : Query} {t u : State} {v : Joint.View}

theorem length (p i xs) : (records p i xs).length = xs.length := by
  induction xs generalizing p i with
  | nil => rfl
  | cons a xs ih => simp only [records,List.length_cons,ih]

theorem at_prefix (pre tail : List Msg) :
    (records {} 0 (pre ++ tail)).take pre.length = records {} 0 pre := by
  rw [records_append]
  simpa only [length] using List.take_left (l₁:=records {} 0 pre)
    (l₂:=records (pre.foldl Panel.step {}) (0+pre.length) tail)

theorem stable {other : Context} {tail}
    (more : other.column = c.column ++ tail) (known : r.index ≤ c.column.length) :
    other.disclosure m x r a = c.disclosure m x r a := by
  rw [Context.disclosure,Context.disclosure,more,List.take_append_of_le_length known]

theorem source (nonFS : q.header.m ≠ "FS") (path : Reach Round.program u t)
    (seen : visible u v.seat = xs ++ ys) (pos : r.index = xs.length) :
    ((observed t q v).column.take r.index).reverse = (records {} 0 xs).reverse := by
  have prev : ∃ tail, visible t v.seat = visible u v.seat ++ tail := by
    induction path with
    | initial => exact ⟨[],by simp⟩
    | extend _ edge ih =>
      obtain ⟨ms,eq⟩ := ih
      obtain ⟨us,more⟩ := Joint.visible_step v.seat edge
      exact ⟨_,by rw [← more,eq,List.append_assoc]⟩
  obtain ⟨_,eq⟩ := prev
  simp only [observed,extract,beq_iff_eq,nonFS,if_false,eq,seen,List.append_assoc,pos,at_prefix]

def group : Msg := ("同时",["盘面","揭示"])
def diff (ns : List String) : Msg := ("盘面",ns)
def follow (ns : List String) : Msg := ("跟随",ns)

theorem before {ns : List String}
    (applicable : "AHR.R10" ∈ x)
    (win : (c.column.take r.index).reverse = (records {} 0 (xs ++ [group,diff ns])).reverse)
    (gain : ((xs.foldl Panel.step {}).step (diff ns)).count "临时工？" "友" =
      (xs.foldl Panel.step {}).count "临时工？" "友" + 2) :
    c.disclosure "AHR" x r "临时工？" = xs.foldl Panel.step {} := by
  rw [Context.disclosure,win,records_append,List.reverse_append]
  have same (p : Panel) : p.step group = p := rfl
  simp only [records,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.contains_iff_mem.mpr applicable,beq_self_eq_true,Bool.and_self,if_true,selfGift,
    Read.kind,same,gain]
  simp +decide [group,diff]

theorem with_follow {ns ts : List String}
    (applicable : "AHR.R10" ∈ x)
    (win : (c.column.take r.index).reverse = (records {} 0 (xs ++ [group,diff ns,follow ts])).reverse)
    (gain : ((xs.foldl Panel.step {}).step (diff ns)).count "临时工？" "友" =
      (xs.foldl Panel.step {}).count "临时工？" "友" + 2) :
    c.disclosure "AHR" x r "临时工？" = xs.foldl Panel.step {} := by
  rw [Context.disclosure,win,records_append,List.reverse_append]
  have same (p : Panel) : p.step group = p := rfl
  simp only [records,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.contains_iff_mem.mpr applicable,beq_self_eq_true,Bool.and_self,if_true,selfGift,
    Read.kind,same,gain]
  simp +decide [group,diff,follow]

theorem elsewhere (notApplicable : m ≠ "AHR" ∨ "AHR.R10" ∉ x ∨ a ≠ "临时工？") :
    c.disclosure m x r a = r.prior := by
  rw [Context.disclosure,if_neg]
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  rintro ⟨⟨rfl,e⟩,rfl⟩
  simp [e] at notApplicable

end Joint.ModuleSupport.Disclosure
