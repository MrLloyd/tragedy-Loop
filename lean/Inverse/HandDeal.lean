import Inverse.HandValues

/-! 复原时正式发牌循环对每一席各发送本人手牌。只依赖成功求值，
    不要求授予条件的具体值，也不以非空牌组为前提。 -/
namespace Inverse.Hand
open Rule Rule.Machine Rule.Space.Cost

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private theorem deal_step {lib s env p old v guard grant payload}
    (run : eval lib s (("持有人",p)::("已通知",old)::env)
      (E.cat (.cond guard (E.cat grant (.var "已通知")) (.var "已通知"))
        (E.one .seq (Deal.msg (.one .seq (.var "持有人")) "手牌" payload))) = .ok v)
    (i : String) (present : Has i old ∨ p = .key "席" i) : Has i v := by
  obtain ⟨left,right,hg,hs,both⟩ := cat run
  apply (both i).mpr
  rcases present with prior|rfl
  · left
    rcases choice hg with extra|none
    · obtain ⟨_,sent,_,prev,kept⟩ := cat extra
      rw [eval.eq_2] at prev
      change Except.ok old = Except.ok sent at prev
      exact (kept i).mpr (.inr ((Except.ok.inj prev) ▸ prior))
    · rw [eval.eq_2] at none
      change Except.ok old = Except.ok left at none
      exact (Except.ok.inj none) ▸ prior
  · right
    obtain ⟨who,args,addr,items⟩ := msg hs
    rw [E.one,eval.eq_4,eval.eq_2] at addr
    change Except.ok (V.many .seq (.key "席") [.key "席" i]) = Except.ok who at addr
    cases addr
    unfold Has
    rw [items]
    exact ⟨_,List.mem_cons_self,_,_,[i],rfl,rfl,List.mem_cons_self⟩

private theorem keep_sent {f : V → V → Result V} {xs : List V} {init v}
    (ran : xs.foldlM f init = .ok v) (i : String)
    (each : ∀ a x b, f a x = .ok b → Has i a ∨ x = .key "席" i → Has i b)
    (seen : Has i init ∨ V.key "席" i ∈ xs) : Has i v := by
  induction xs generalizing init with
  | nil =>
    cases ran
    exact seen.resolve_right (by simp)
  | cons x xs ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨b,hb,rest⟩ := ok_bind ran
    apply ih rest
    rcases seen with past|m
    · exact .inl (each _ _ _ hb (.inl past))
    · rcases List.mem_cons.mp m with same|later
      · exact .inl (each _ _ _ hb (.inr same.symm))
      · exact .inr later

theorem sent {lib s env v} (run : eval lib s env Deal.dealingMessages = .ok v)
    {i : String} (member : i ∈ ["0","1","2","J"]) : Has i v := by
  rw [Deal.dealingMessages,eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  rw [eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  rw [eval.eq_8,Deal.deals,Casting.klist,eval.eq_1,E.empty,eval.eq_1] at run
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at run
  refine keep_sent (xs := ["0","1","2","J"].map (V.key "席"))
    (init := .many .seq Deal.msgT []) run i ?_ (.inr (List.mem_map.mpr ⟨i,member,rfl⟩))
  exact fun _ _ _ step => deal_step step i

private theorem restores : ((Round.program.nodes.filter (·.key == "复原")).map
    (·.effect.messages)) = [Casting.expr "G6.发牌消息"] := by rfl

theorem restore_has_hand {s env n v} (node : n ∈ Round.program.nodes) (key : n.key = "复原")
    (run : eval Round.program.library s env n.effect.messages = .ok v)
    {i : String} (member : i ∈ ["0","1","2","J"]) : Has i v := by
  have me : n.effect.messages ∈ ((Round.program.nodes.filter (·.key == "复原")).map
      (·.effect.messages)) := List.mem_map.mpr ⟨n,List.mem_filter.mpr ⟨node,by simp [key]⟩,rfl⟩
  rw [restores] at me
  have eq := List.mem_singleton.mp me
  let rest := ((locate "G6.发牌消息" Round.program.library).map Prod.snd).getD []
  have found : locate "G6.发牌消息" Round.program.library =
      some (Casting.pureDef "G6.发牌消息" (Casting.seqT Deal.msgT) Deal.dealingMessages,rest) := by
    rfl
  rw [eq,Casting.expr,eval.eq_9,found,E.b,eval.eq_1] at run
  exact sent (lib := rest) (s := s) (env := [("_单位",.b true)]) run member

end Inverse.Hand
