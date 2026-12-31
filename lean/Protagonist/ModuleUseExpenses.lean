import Protagonist.ModuleUseStock

/-! 203 号能产生揭示或同身份的物理卡和能力号，逐项代入同一声明的收支。
    鉴别员、教师、巫女和教主的另一能力不能在此处贡献请求。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


open Rule.Ledger
variable {key : Key} {z later ps : V}

def reporters : List Key := [("职员",1),("局外人",1),("临时工？",1),("大人物",1),
  ("巫女",2),("教师",2),("鉴别员",2),("教主",2),("模仿犯",1)]

theorem cost_free (yes : key ∈ reporters)
    (tag : eval lib snap env Friendly.active.first = .ok (holder key))
    (run : eval lib snap env deductions = .ok raw) : raw = Ledger.cells [] := by
  simp only [deductions,firstOf,List.foldr_cons,List.foldr_nil] at run
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · rcases Rule.Progress.or_cond h with ⟨a,_⟩|⟨_,a⟩
    · exact False.elim ((by decide : ∀ k ∈ reporters,
        k ∉ [("男学生",1),("女学生",1),("偶像",1),("护士",1),("UP主",1)]) key yes (names_in tag a))
    · exact False.elim ((by decide : ∀ k ∈ reporters, k ∉ [("医生",1),("教师",1)])
        key yes (names_in tag (and_yes a).1))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("巫女",1)) key yes (approval_key tag h))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("神灵",2)) key yes (approval_key tag h))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("转校生",1))
      key yes (approval_key tag (and_yes h).1))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("鉴别员",1))
      key yes (approval_key tag (and_yes h).1))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("学者",1)) key yes (approval_key tag h))
  rw [Stock.noCounts,E.empty,eval.eq_1] at run
  cases run
  rfl

theorem movement_free (yes : key ∈ reporters)
    (tag : eval lib snap env Friendly.active.first = .ok (holder key))
    (run : eval lib snap env Friendly.movement = .ok raw) : raw = .many .seq Deal.locT [] := by
  simp only [Friendly.movement,firstOf,List.foldr_cons,List.foldr_nil] at run
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("幻想",1)) key yes (approval_key tag h))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · rcases Rule.Progress.or_cond h with ⟨a,_⟩|⟨_,a⟩
    · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("仙人",1)) key yes (approval_key tag a))
    · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("小女孩",2)) key yes (approval_key tag a))
  rw [E.empty,eval.eq_1] at run
  cases run
  rfl

theorem gain_only (yes : key ∈ reporters)
    (tag : eval lib snap env Friendly.active.first = .ok (holder key))
    (run : eval lib snap env gains = .ok raw) :
    raw = Ledger.cells [] ∨ key = ("临时工？",1) ∧
      eval lib snap env (Stock.add victim "友" 2) = .ok raw := by
  simp only [gains,firstOf,List.foldr_cons,List.foldr_nil] at run
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · simp only [someOf,List.foldr_nil,List.foldr_cons] at h
    rcases Rule.Progress.or_cond h with ⟨a,_⟩|⟨_,a⟩
    · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("转校生",1))
        key yes (approval_key tag (and_yes a).1))
    rcases Rule.Progress.or_cond a with ⟨b,_⟩|⟨_,b⟩
    · exact False.elim ((by decide : ∀ k ∈ reporters, k ∉ [("教主",1),("大小姐",1),("偶像",2),("UP主",1)])
        key yes (names_in tag b))
    rw [E.b,eval.eq_1] at b
    cases b
  rcases Rule.Progress.or_cond run with ⟨h,r⟩|⟨_,run⟩
  · exact .inr ⟨approval_key tag h,r⟩
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · rcases Rule.Progress.or_cond h with ⟨a,_⟩|⟨_,a⟩
    · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("媒体人",1)) key yes (approval_key tag a))
    · exact False.elim ((by decide : ∀ k ∈ reporters, k ∉ [("医生",1),("教师",1)])
        key yes (names_in tag (and_yes a).1))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("军人",1)) key yes (approval_key tag h))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("媒体人",2)) key yes (approval_key tag h))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("上位存在",1)) key yes (approval_key tag h))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("刑警",2))
      key yes (approval_key tag (and_yes h).1))
  rcases Rule.Progress.or_cond run with ⟨h,_⟩|⟨_,run⟩
  · exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("鉴别员",1))
      key yes (approval_key tag (and_yes h).1))
  rw [Stock.noCounts,E.empty,eval.eq_1] at run
  cases run
  exact .inl rfl

end Joint.ModuleSupport.Notice.Use
