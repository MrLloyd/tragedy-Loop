import Rules.FriendlyRequestsReady

/-! 由实际声明、激活、复活和完成触发的六处 G7 收支逐一反推请求。
    护卫只可能在空场新置，或由同批扣去的原持有者转移。 -/
namespace Rule.Ledger
open Space Safety Cost Machine Round

def friendlyBills := ["御神木提交","友好提交","异界复活","友好复活提交","友好触发增加","妹妹外层触发增加"]

theorem friendly_ready {c first s b} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (stock : Ready s.now)
    (scope : ∀ t, Reach program first t → Scope t.now)
    (pc : ∃ k ∈ friendlyBills, s.pc = pcAt k)
    (r : Reads (Source.view (snapshot s)) b) : Requests (Invariant.entityPlaces s.now) b := by
  obtain ⟨k,keys,here⟩ := pc
  simp only [friendlyBills,List.mem_cons,List.not_mem_nil,or_false] at keys
  rcases keys with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Friend.tree_ready verified init reach scope here r
  · exact Friend.ordinary_ready verified init reach scope stock here r
  · exact Friend.revived_ready verified init reach scope here (.inr rfl) r
  · exact Friend.revived_ready verified init reach scope here (.inl rfl) r
  · exact Friend.gain_ready verified init reach scope here (.inl rfl) r
  · exact Friend.gain_ready verified init reach scope here (.inr rfl) r

end Rule.Ledger
