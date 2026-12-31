import Protagonist.ModulePlacedAnnounce

/-! 比较 203 的 G7.公开 与 204 的写入表达。对局部绑定变量逐项跟踪作用域，
    F1.C 的外部调用按真实库定位，不把两个不同环境直接视为相等。 -/
namespace Joint.ModuleSupport.Delta.Announcement
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin Rule.Friendly Notice
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

def transferable (fs : List String) (names : List String) : E → Bool
  | .lit _ => true
  | .var k => names.contains k
  | .field w k => w == .now && fs.contains k
  | .un _ a => transferable fs names a
  | .call k x => k == "F1.C" && transferable fs names x
  | .bin _ a b => transferable fs names a && transferable fs names b
  | .bind k a b => transferable fs names a && transferable fs (k::names) b
  | .cond a b c => transferable fs names a && transferable fs names b && transferable fs names c
  | .fold i j a b c =>
    transferable fs names a && transferable fs names b && transferable fs (i::j::names) c

theorem more {v k names} {l r : Row} (same : ∀ key ∈ names, l.lookup key = r.lookup key) :
    ∀ key ∈ k::names, ((k,v)::l).lookup key = ((k,v)::r).lookup key := by
  intro key mem
  by_cases eq : key = k
  · simp [eq]
  have h := same _ ((List.mem_cons.mp mem).resolve_left eq)
  simp [List.lookup_cons,eq,h]

theorem entity_call {s t x} (fixed : EqualOn s t ["roster"]) :
    eval active_lib s [] (.call "F1.C" (.lit x)) = eval program.library t [] (.call "F1.C" (.lit x)) := by
  have linked : locate "F1.C" active_lib = locate "F1.C" program.library := rfl
  have eq := frame_eval fixed program.library (keys := ["F1.C","F1.A"]) (by decide +kernel)
    (.call "F1.C" (.lit x)) [] rfl
  rw [←eq]
  rw [eval.eq_9,eval.eq_9,eval.eq_1,eval.eq_1,linked]

theorem paired {s t e names fs} {l r : Row} (fix : EqualOn s t fs)
    (list : EqualOn s t ["roster"])
    (same : ∀ key ∈ names, l.lookup key = r.lookup key)
    (ok : transferable fs names e = true) :
    eval active_lib s l e = eval program.library t r e := by
  induction e generalizing names l r with
  | lit x => rw [eval.eq_1,eval.eq_1]
  | var k => rw [eval.eq_2,eval.eq_2,same _ (List.contains_iff_mem.mp ok)]
  | field w k =>
    simp [transferable] at ok
    rw [ok.1,eval.eq_3,eval.eq_3,readAt,readAt,fix _ ok.2]
  | un op x ih => rw [eval.eq_4,eval.eq_4,ih same ok]
  | bin op x y ix iy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval.eq_5,eval.eq_5,ix same a,iy same b]
  | cond g x y ig ix iy =>
    simp only [transferable,Bool.and_eq_true] at ok
    rw [eval.eq_6,eval.eq_6,ig same ok.1.1,ix same ok.1.2,iy same ok.2]
  | bind k x y ix iy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [eval.eq_7,ix same a,fun v => iy (more (v:=v) same) b]
  | fold i j x y z ix iy iz =>
    simp only [transferable,Bool.and_eq_true] at ok
    simp only [eval.eq_8,ix same ok.1.1,iy same ok.1.2,fun v w => iz (more (v:=w) (more (v:=v) same)) ok.2]
  | call k x ih =>
    simp [transferable] at ok
    rw [ok.1,eval.eq_9,eval.eq_9,ih same ok.2]
    apply congrArg
    funext v
    have eq := entity_call (x:=v) list
    rw [eval.eq_9,eval.eq_9,eval.eq_1,eval.eq_1] at eq
    exact eq

def bare := E.bind "当前对象" disclosed (dealRole (v "当前对象"))
def baseKeys := ["activeUse","roleMap","attached","meter","y","roster"]

theorem tests : transferable baseKeys [] bare ∧
    transferable baseKeys [] (isVirtual disclosureName) ∧ transferable ["activeUse"] [] asks := by
  decide +kernel

end Joint.ModuleSupport.Delta.Announcement
