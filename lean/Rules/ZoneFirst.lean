import Rules.ZoneGrant
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant

def dealItem : E :=
  match dealt with
  | .bind _ _ (.fold _ _ _ _ body) => body
  | _ => .b false

theorem give_step {lib s env p out m active old}
    (mode : s.now.lookup "m" = some m) (ready : Pack m active old)
    (owner : p ∈ players) (fresh : p ∉ active)
    (run : eval lib s (("发给",.key "席" p)::("已发",.many .seq entryT old)::env) dealItem = .ok out) :
    ∃ xs, out = .many .seq entryT xs ∧ Pack m (p::active) xs := by
  let ctx := ("发给",V.key "席" p)::("已发",.many .seq entryT old)::env
  let now := old ++ starts p (m == .key "模组" "AHR")
  have both : eval lib s ctx ((v "已发").cat (dealBase (v "发给"))) =
      .ok (.many .seq entryT now) := by
    rw [E.cat,eval.eq_5]
    unfold ctx
    rw [base_eval mode,v,eval.eq_2]
    rfl
  change eval _ _ ctx (.cond _ _ ((v "已发").cat (dealBase (v "发给")))) = _ at run
  rw [eval.eq_6] at run
  obtain ⟨_,_,term⟩ := ok_bind run
  split at term <;> try contradiction
  split at term
  · rw [E.cat,eval.eq_5,both] at term
    unfold ctx at term
    rw [grant_eval ready] at term
    cases term
    exact ⟨_,rfl,(ready.more owner).extend owner fresh⟩
  · rw [both] at term
    cases term
    exact ⟨_,rfl,ready.extend owner fresh⟩

theorem give_all {lib s env out m active old} {ps : List String}
    (mode : s.now.lookup "m" = some m) (ready : Pack m active old)
    (owners : ps ⊆ players) (fresh : (ps.reverse ++ active).Nodup)
    (run : (ps.map (V.key "席")).foldlM (fun prev x => eval lib s
      (("发给",x)::("已发",prev)::env) dealItem) (.many .seq entryT old) = .ok out) :
    ∃ xs, out = .many .seq entryT xs ∧ Pack m (ps.reverse ++ active) xs := by
  induction ps generalizing active old with
  | nil => cases run; exact ⟨_,rfl,ready⟩
  | cons p ps ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at fresh ⊢
    rw [List.map_cons,List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    have notUsed : p ∉ active := (List.nodup_cons.mp (List.pairwise_append.mp fresh).2.1).1
    obtain ⟨_,rfl,done⟩ := give_step mode ready (owners (List.mem_cons_self ..)) notUsed step
    exact ih done (fun _ h => owners (List.mem_cons_of_mem _ h)) fresh rest

theorem issue {lib s env m active xs ys} (mode : s.now.lookup "m" = some m)
    (held : Holds s xs) (old : Kit m active ((xs.map Token.value).map key))
    (clear : outValid xs)
    (run : eval lib s env dealt = .ok (.many .seq entryT ys)) :
    Pack m players.reverse ys := by
  rw [dealt,eval.eq_7] at run
  obtain ⟨flags,_,loop⟩ := ok_bind run
  rw [eval.eq_8,deals,klist,eval.eq_1] at loop
  obtain ⟨_,input,loop⟩ := ok_bind loop
  cases input
  obtain ⟨_,before,loop⟩ := ok_bind loop
  rw [stock_rows held] at before
  cases before
  obtain ⟨_,eq,pack⟩ := give_all (ps := players) mode (stock_pack old clear)
    (fun _ h => h) (by decide) loop
  cases eq
  simpa using pack

end Rule.Zone
