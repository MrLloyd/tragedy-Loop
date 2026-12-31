import Protagonist.CastDelivery

/-! 制作传输比较正式 decode 读值，不要求两个 JSON 对象树在内存中同形。
    只在主人公列搬运初见，J 的 projectConfig 不能作这个代换。 -/
namespace Joint.CastStage
open Lean Rule Machine EntrySources ModuleSupport.Delta
set_option maxRecDepth 23000
set_option maxHeartbeats 1400000

variable {s : Session} {o : Origin} {j u : Json} {root t : State}
    {ls : List Label} {cap i : Nat}

theorem no_author (h : Issued s) (a : String) (m : a ∈ s.plan.q.target.map Joint.View.seat) :
    a ≠ "J" := by
  obtain ⟨allow,eq⟩ := h.authorized
  unfold seatsFor at eq
  simp only at eq
  split at eq
  · rw [← Except.ok.inj eq] at m
    rintro rfl
    exact (by decide : "J" ∉ ["0","1","2"]) m
  split at eq
  · rename_i one
    rw [← Except.ok.inj eq] at m
    rw [List.mem_singleton.mp m]
    exact fun same => (by decide : "J" ∉ ["0","1","2"])
      (same ▸ List.contains_iff_mem.mp one)
  · cases eq

theorem permission (snap : Snapshot) {a : String} (seat : a ≠ "J") :
    eval Round.program.library snap [] (.call "F4.秘密许可" (.key "席" a)) = .ok (.b false) := by
  have actual : Rule.Deal.Evidence.Linked Round.program.library "F4.秘密许可" "席位"
      (History.author.has (Casting.v "席位")) := ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨d,l,link,arg,body⟩ := actual
  rw [eval.eq_9,E.key,eval.eq_1,link]
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,arg,body]
  simp [History.author,Casting.klist,E.has,Casting.v,eval,List.lookup_cons,need,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,seat]

theorem public_first (j u : Json) (root : State) {a : String} (seat : a ≠ "J") :
    Protocol.first Round.program root j a = Protocol.first Round.program root u a := by
  simp only [Protocol.first,permission _ seat,Bind.bind,Except.bind,truth,Bool.false_eq_true,↓reduceIte]

theorem start_transfer (h : Issued s) (eq : Casting.decode j = Casting.decode u) :
    Start s.plan.q j root ↔ Start s.plan.q u root := by
  have same : Casting.parse j = Casting.parse u := by rw [Casting.parse,Casting.parse,eq]
  unfold Start
  rw [Flow.beginGame,Flow.beginGame,same]
  apply and_congr_right
  intro _
  simp only [Query.agrees,List.all_eq_true]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro m
  rw [public_first j u root (no_author h _ m)]

theorem original_wire (h : Issued s) (parsed : Json.parse j.compress = .ok u)
    (eq : Casting.decode j = Casting.decode u) :
    OriginalHistory s.plan.q j.compress ls ↔
      ∃ root t, Start s.plan.q j root ∧ replay Round.program root ls = .ok t ∧
        exactView s.plan.q.target t = true := by
  simp only [OriginalHistory,parsed,Except.ok.injEq]
  constructor
  · rintro ⟨_,root,t,rfl,init,run,hit⟩
    exact ⟨root,t,(start_transfer h eq).mpr init,run,hit⟩
  · rintro ⟨root,t,init,run,hit⟩
    exact ⟨u,root,t,rfl,(start_transfer h eq).mp init,run,hit⟩

end Joint.CastStage
