import Protagonist.ModulePlacedDirect
import Protagonist.ModuleUseReveal

/-! 203 实发密钥与 204 待写条件共享的逻辑。动态身份在两步间可以改变，
    这里只比较是否为密钥；不要求整个角色表达保持。 -/
namespace Joint.ModuleSupport.Delta.Announcement
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin Rule.Friendly Notice
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

def asks := either disclosesSelf disclosesTarget
def Trigger (lib : Library) (s : Snapshot) (r : Row) :=
  eval lib s r asks = .ok (.b true) ∧
  eval lib s r disclosedRole = .ok (.key "身份" "密钥")

theorem closed310 : Rule.Closed program.schema 310 program.library := by
  have mem : Rule.Progress.row "七段" 0 ∈ program.nodes := by
    exact List.mem_iff_getElem?.mpr ⟨120,rfl⟩
  exact (verify_for Invariant.installed_verify mem).1

theorem closedG7 : Rule.Closed program.schema 310 active_lib :=
  Friendly.Evidence.suffixClosed closed310 (d := pureDef "G7.公开" (seqT Deal.msgT) effectMessages)
    (name := "G7.公开") rfl

theorem read_total {e ty} (full : Complete program.schema mid)
    (closed : Rule.Closed program.schema 310 lib)
    (checked : infer program.schema 310 lib [] "" e = .ok ty) :
    Returns (eval lib (Rule.Source.view mid) env e) ty :=
  eval_total (complete_reads full _) closed (vacuous env) checked

theorem role_at (full : Complete program.schema mid) :
    ∃ k, eval active_lib (Rule.Source.view mid) active_env disclosedRole = .ok (.key "身份" k) := by
  obtain ⟨_,run,typed⟩ := read_total (env := active_env) (e := disclosedRole) (ty := roleT)
    full closedG7 rfl
  obtain ⟨k,rfl⟩ := typed_key typed
  exact ⟨k,run⟩

theorem name_at (full : Complete program.schema mid) :
    ∃ a, eval active_lib (Rule.Source.view mid) active_env disclosureName = .ok (.key "文本" a) := by
  obtain ⟨_,run,typed⟩ := read_total (env := active_env) (e := disclosureName) (ty := Casting.textT)
    full closedG7 rfl
  obtain ⟨a,rfl⟩ := typed_key typed
  exact ⟨a,run⟩

theorem active_normal (full : Complete program.schema mid)
    (hit : Trigger active_lib (Rule.Source.view mid) active_env) :
    Active (Rule.Source.view mid) normalDisclosure := by
  obtain ⟨_,run,typed⟩ := read_total (env := active_env) (e := Friendly.ninja) (ty := .bit)
    full closedG7 rfl
  obtain ⟨b,rfl⟩ := typed_bit typed
  cases b
  · have req := hit.1;unfold asks at req;rw [Notice.Active,normalDisclosure,both,Death.eval_cond req]
    simp only [if_true,no,eval.eq_4,run];rfl
  · have flag := (checked_both (checked_both (checked_both run).2).2).1
    obtain ⟨_,left,right⟩ := equal_values flag
    rw [hit.2] at left;cases left
    rw [role,E.key,eval.eq_1] at right
    have no : "忍者" = "密钥" := (V.key.inj (Except.ok.inj right)).2;contradiction

theorem actual_key {args} (full : Complete program.schema mid)
    (msg : Use.Revealed (Rule.Source.view mid) args) :
    args[1]? = some "密钥" ↔
      eval active_lib (Rule.Source.view mid) active_env disclosedRole = .ok (.key "身份" "密钥") := by
  obtain ⟨k,role⟩ := role_at full
  obtain ⟨a,name⟩ := name_at full
  obtain ⟨_,run,dec⟩ := msg
  simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,Deal.text,eval.eq_5,
    eval.eq_4,eval.eq_1,name,role] at run
  cases run
  have eq : args = [a,k] := (Except.ok.inj dec).symm
  rw [eq,role]
  simp


theorem disclosed_when (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 203) (test : Notice.Active (Rule.Source.view mid) normalDisclosure) :
    ∃ args, Disclosure.reveal args ∈ old ∧ Use.Revealed (Rule.Source.view mid) args := by
  have pos : n.node ∈ program.nodes.filter (·.point == 203) :=
    List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩
  change n.node ∈ [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1] at pos
  have run := h.read
  rw [Rule.Source.actual_view h.node] at run
  rcases List.mem_cons.mp pos with p|p
  · rw [p] at run
    obtain ⟨args,e,yes⟩ := Use.self_msg run (sequence h.decoded) test
    exact ⟨args,by rw [e];simp,yes⟩
  rw [List.mem_singleton.mp p] at run
  change eval _ _ _ ((Flow.grantOne (Deal.msg History.people "跟随" Flow.x.second)).cat
    (expr "G7.公开")) = _ at run
  obtain ⟨_,_,_,_,_,right,_,dec,e⟩ := cat_decode run h.decoded
  obtain ⟨args,last,yes⟩ := Use.self_msg right dec test
  exact ⟨args,by rw [e,last];simp,yes⟩

theorem active_iff (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 203) (full : Complete program.schema mid) (auth : a ∈ who) :
    rawKey a old ↔ Trigger active_lib (Rule.Source.view mid) active_env := by
  constructor
  · rintro ⟨m,mem,_,kind,hit⟩
    obtain ⟨active,msg,_⟩ := Use.actual_reveal h point mem kind
    exact ⟨(checked_both active).1,(actual_key full msg).mp hit⟩
  · intro on_
    obtain ⟨args,mem,yes⟩ := disclosed_when h point (active_normal full on_)
    exact ⟨_,mem,auth,rfl,(actual_key full yes).mpr on_.2⟩

end Joint.ModuleSupport.Delta.Announcement
