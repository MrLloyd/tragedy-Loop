import Rules.ProgressChoice
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem selectable_host {s lib env k who u x}
    (run : eval lib s env (Round.hostOptions k who) = .ok u) (seen : Has x u) :
    Labelled k x ∧ V.key "文本" k ∉ Invariant.items s.now "openDone" := by
  rcases or_cond run with ⟨allow,choices⟩|⟨_,none⟩
  · have other := Event.Evidence.flip_exact (b := (f "openDone").has (txt k)) (.inl rfl)
      (checked_both allow).2
    obtain ⟨_,src,valid⟩ := member_trace
      (x := txt k) (item := .key "文本" k) (by rw [txt,E.key,eval.eq_1]; rfl) other
    obtain ⟨_,_,_,_,out,_,back⟩ := flat_trace choices
    obtain ⟨_,_,_,eq,m⟩ := seen
    rw [out] at eq
    cases eq
    obtain ⟨_,_,_,⟨_,_,_,one⟩,mem⟩ := back _ m
    obtain ⟨_,_,val,_,rfl⟩ := unpair_eval (Agree.one_run one (show Has x _ from ⟨_,_,_,rfl,mem⟩))
    rw [txt,E.key,eval.eq_1] at val
    cases val
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [f,eval.eq_3,readAt] at src
    have look := need_hit src
    simp only [Invariant.items,look]
    split
    · rename_i _ _ _ e
      intro h
      cases valid.mp ⟨_,_,_,(Option.some.inj e),h⟩
    · simp
  · rw [E.empty,eval.eq_1] at none
    cases none
    obtain ⟨_,_,_,eq,m⟩ := seen
    cases eq
    contradiction

def hostCodes := [V.key "文本" "HSA.R3",V.key "文本" "HSA.R12"]
def hostLeft (s : State) := (hostCodes.filter fun k =>
  !((Invariant.items s.now "openDone").contains k)).length

theorem host_menu {s x u} (run : eval Round.program.library s [] Round.hostMenu = .ok u)
    (seen : Has x u)
    (active : eval Round.program.library s [("输入",x)] (no Round.hostEnd) = .ok (.b true)) :
    ∃ k, Labelled k x ∧ V.key "文本" k ∈ hostCodes ∧
      V.key "文本" k ∉ Invariant.items s.now "openDone" := by
  rcases Agree.from_cat run seen with ⟨_,e,has⟩|⟨_,e,has⟩
  · have yes := tag_value (lib := Round.program.library) (s := s) (end_label e has) "结束"
    have no := Event.Evidence.flip_exact (b := Round.hostEnd) (.inl rfl) active
    change eval _ _ _ Round.hostEnd = _ at yes
    rw [yes] at no
    simp at no
  rcases Agree.from_cat e has with ⟨_,a,m⟩|⟨_,b,m⟩
  · obtain ⟨tag,miss⟩ := selectable_host a m
    exact ⟨_,tag,List.mem_cons_self ..,miss⟩
  · obtain ⟨tag,miss⟩ := selectable_host b m
    exact ⟨_,tag,List.mem_cons_of_mem _ (List.mem_singleton_self _),miss⟩

def hostNode := row "轮初任意" 0

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1300000 in
theorem host_checks :
    rows "轮初任意" = [hostNode] ∧ hostNode.offer = .select History.author Round.hostMenu ∧
    hostNode.effect.exits = Flow.fork Round.hostEnd "登场" "轮初附身提交" ∧
    singleWrite hostNode "openingKey" Flow.x.first = true ∧
    stableField hostNode "openDone" = true ∧ hostNode.point = 14 :=
  ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,rfl⟩

theorem host_pick {s m l} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt "轮初任意") (edge : step Round.program s l = .ok m)
    (mid : m.pc = pcAt "轮初附身提交") :
    ∃ k ∈ hostCodes, k ∉ Invariant.items s.now "openDone" ∧
      m.now.lookup "openingKey" = some k ∧ m.now.lookup "openDone" = s.now.lookup "openDone" := by
  obtain ⟨only,offer,arcs,write,unchanged,pt⟩ := host_checks
  obtain ⟨n,x,u,atN,env,stack,exec,bind,source,has⟩ := selected_at verified full pc edge only offer
  obtain ⟨extra,g,out,hit,mem,cond,land⟩ := Agree.taken_exit exec
  rw [bind] at hit
  cases hit
  rw [atN,arcs] at mem
  rw [mid,stack] at land
  change n.env = [] at env
  rw [env,List.append_nil,atN] at cond
  simp only [Flow.fork,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have impossible : "登场" = "轮初附身提交" :=
      same_pc (show pcAt "登场" = pcAt "轮初附身提交" from Except.ok.inj land)
    exact False.elim ((by decide : "登场" ≠ "轮初附身提交") impossible)
  obtain ⟨key,⟨args,rfl⟩,known,fresh⟩ := host_menu source has cond
  have ready : grant Round.program.schema 14 .now "openDone" = some (seqT Casting.textT) := by decide +kernel
  simp only [Invariant.items,pt,window ready] at fresh
  rw [← atN] at write unchanged
  obtain ⟨pre,put⟩ := Bool.and_eq_true_iff.mp write
  obtain ⟨_,val,look⟩ := simple_lookup exec bind (List.isEmpty_iff.mp pre) (Agree.containsWrite_mem put)
  simp [Flow.x,v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at val
  exact ⟨_,known,fresh,by rw [look,← val],kept_field exec unchanged⟩

end Rule.Progress
