import Rules.PowerRequestsTransfer

/-! 第五、第九阶段角色可选项的逐项加扣关系。 -/
namespace Rule.Ledger.Power
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem targets {lib s env x a z out t} (link : LiveLink lib) (ready : Scope s.now)
    (user : a ∈ Invariant.entities s.now) (who : eval lib s env x = .ok a)
    (run : eval lib s env (near x z) = .ok out) (m : Has t out) :
    t ∈ Invariant.entities s.now := by
  rcases Agree.from_cat run m with ⟨_,self,h⟩|⟨_,rest,h⟩
  · have seen := Agree.one_run self h
    rw [who] at seen
    cases seen
    exact user
  · exact source_ok link ready rest h

theorem points {lib s env x a z out v} (link : LiveLink lib) (ready : Scope s.now)
    (user : a ∈ Invariant.entities s.now) (who : eval lib s env x = .ok a)
    (run : eval lib s env (collect "同区卡" (near x z) placeT (fromCard (Casting.v "同区卡"))) = .ok out)
    (m : Has v out) : Place s.now v := by
  rw [collect] at run
  obtain ⟨_,t,_,_,src,inside,one,found⟩ := flat_member run m
  have actual := targets link ready user who src inside
  obtain ⟨name,ok,rfl⟩ := ready.crew.listed _ actual
  have e := Agree.one_run one found
  rw [card_value (a:=name) (by decide) (by rw [Casting.v,eval.eq_2];rfl) ok] at e
  cases e
  exact .inl (site_member actual)

theorem on_board {lib s env z} (h : eval lib s env (boards.has z) = .ok (.b true)) :
    ∃ a ∈ boardNames, eval lib s env z = .ok (.key "区域" a) := by
  rw [E.has,eval.eq_5,boards,eval.eq_1] at h
  change (eval lib s env z >>= Binary.apply .member Constants.boards) = _ at h
  obtain ⟨x,read,positive⟩ := ok_bind h
  change Except.ok (V.b ((boardNames.map (V.key "区域")).contains x)) = _ at positive
  have hit := List.contains_iff_mem.mp (V.b.inj (Except.ok.inj positive))
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hit
  exact ⟨a,m,read⟩

def plotMenu (x z : E) :=
  let cards := collect "同区卡" (near x z) placeT (fromCard (v "同区卡"))
  E.cond (boards.has z) (cards.cat (Flow.grantOne (fromArea z))) cards

theorem plot_points {lib s env x a z out q} (link : LiveLink lib) (ready : Scope s.now)
    (user : a ∈ Invariant.entities s.now) (who : eval lib s env x = .ok a)
    (free : independent "区注入" z)
    (run : eval lib s env (plotMenu x z) = .ok out) (m : Has q out) : Place s.now q := by
  rcases or_cond run with ⟨test,yes⟩|⟨_,no⟩
  · rcases Agree.from_cat yes m with ⟨_,cards,h⟩|⟨_,board,h⟩
    · exact points link ready user who cards h
    · obtain ⟨_,ok,read⟩ := on_board test
      have e := Agree.one_run board h
      rw [area_value free read ok] at e
      cases e
      exact .inr (List.mem_map_of_mem ok)
  · exact points link ready user who no m

theorem grant_card {lib s env hdr tags rest who a k x old}
    (ready : Scope s.now) (member : a ∈ Invariant.entities s.now)
    (ok : plain (.key "种类" k) = true)
    (free : independent "卡注入" who)
    (read : eval lib s env who = .ok a)
    (e : eval lib s env (.pair hdr (.pair tags (.pair (Stock.add who k 1) rest))) = .ok x) :
    Item s.now old x := by
  apply plain_item e
  exact fun _ issued => added ready member ok free read issued

theorem grant_choice {lib s env header tags rest arg a t x old}
    (ready : Scope s.now) (member : a ∈ Invariant.entities s.now)
    (ok : plain t = true) (free : independent "卡注入" arg)
    (read : eval lib s env arg = .ok a)
    (which : eval lib s env (v "种类选") = .ok t)
    (e : eval lib s env (.pair header (.pair tags (.pair
      (Stock.value (fromCard arg) (v "种类选") (.n 1)) rest))) = .ok x) : Item s.now old x := by
  obtain ⟨_,_,rfl,loc⟩ := card_site ready member free read
  apply plain_item e
  exact fun _ issued => single_line (.inl (site_member member)) ok loc which issued

def storyteller (a z : E) :=
  let t := v "同区卡"
  let k := v "种类选"
  let rest := excluding (Stock.listAt z) a
  powers "同区卡" rest (powers "受者" (excluding rest t) (powers "种类选" (carried t)
    (oneAct (text a) "移交" (text z) [text t,text (v "受者"),text k]
      (transfer (fromCard t) (fromCard (v "受者")) k))))

theorem narrate {lib s env a z old out} (link : LiveLink lib) (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells old))
    (run : eval lib s env (storyteller a z) = .ok out) :
    Entries s.now old out := by
  intro x m
  unfold storyteller at run
  obtain ⟨_,t,_,_,src,hit,body,found⟩ := flat_member run m
  have donor : t ∈ Invariant.entities s.now := source_ok link ready src hit
  obtain ⟨_,b,_,_,rec,moved,item,row⟩ := flat_member body found
  have recipient : b ∈ Invariant.entities s.now := source_ok link ready rec moved
  obtain ⟨z,hz,rfl⟩ := ready.crew.listed _ donor
  obtain ⟨p,hp,rfl⟩ := ready.crew.listed _ recipient
  obtain ⟨_,_,_,_,kinds,selected,piece,seen⟩ := flat_member item row
  obtain ⟨k,kind,rfl,count⟩ := carried_kind (a:=z) (by decide)
    (fun _ _ => card_value (by decide) (by rw [v,eval.eq_2];rfl) hz) look kinds selected
  apply entry (Agree.one_run piece seen)
  intro data e
  exact shift recipient kind count (card_value (by decide) (by rw [v,eval.eq_2];rfl) hz)
    (card_value (by decide) (by rw [v,eval.eq_2];rfl) hp) (by rw [v,eval.eq_2];rfl) e

def personEnv (a z u v : V) (env : Row) :=
  ("发动区",z)::("累计.发动区",u)::("操作者",a)::("累计.操作者",v)::env

theorem fifth {lib s env a z u w old out} (link : LiveLink lib) (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells old)) (user : a ∈ Invariant.entities s.now)
    (run : eval lib s (personEnv a z u w env) (everyTarget (v "操作者") (v "发动区")) = .ok out) :
    Entries s.now old out := by
  have who : eval lib s (personEnv a z u w env) (v "操作者") = .ok a := by rw [v,eval.eq_2];rfl
  simp only [everyTarget,together,List.foldr_cons,List.foldr_nil] at run
  intro x mem
  rcases Agree.from_cat run mem with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,q,_,_,menu,h,one,found⟩ := flat_member (clean e m).2 m
    have valid := plot_points link ready user who (z:=v "发动区") (by decide) menu h
    apply plain_item (Agree.one_run one found)
    intro credit posted
    exact single_line (dst:=v "密落") (kind:=token "密") valid
      (k:=.key "种类" "密") (by decide) (by rw [v,eval.eq_2];rfl)
      (by rw [token,E.key,eval.eq_1];rfl) posted
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,k,_,_,ks,h,one,found⟩ := flat_member (clean e m).2 m
    have listed : plain k = true := source_ok link ready ks h
    exact grant_choice (arg:=v "操作者") ready user listed (by decide)
      (by rw [v,eval.eq_2];rfl) (by rw [v,eval.eq_2];rfl) (Agree.one_run one found)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,t,_,_,src,hit,body,found⟩ := flat_member e m
    have person := targets link ready user who src hit
    rcases Agree.from_cat body found with ⟨_,e,m⟩|⟨_,e,m⟩
    · exact grant_card (who:=v "同区卡") (k:="不安") ready person (by decide) (by decide)
        (by rw [v,eval.eq_2];rfl) (Agree.one_run (clean e m).2 m)
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · exact grant_card (who:=v "同区卡") (k:="友") ready person (by decide) (by decide)
        (by rw [v,eval.eq_2];rfl) (Agree.one_run (clean e m).2 m)
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member (clean e m).2 m
      exact blank (Agree.one_run one seen)
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · obtain ⟨_,k,_,_,ks,h,one,seen⟩ := flat_member (clean e m).2 m
      have listed : plain k = true := source_ok link ready ks h
      exact grant_choice (arg:=v "同区卡") ready person listed (by decide)
        (by rw [v,eval.eq_2];rfl) (by rw [v,eval.eq_2];rfl) (Agree.one_run one seen)
    · exact False.elim (void e m)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · exact narrate (a:=v "操作者") (z:=v "发动区") link ready look (clean e m).2 x m
  · exact False.elim (void e m)

theorem ninth {lib s env a z old out} (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env (ninthTarget a z) = .ok out) : Entries s.now old out := by
  simp only [ninthTarget,together,List.foldr_cons,List.foldr_nil] at run
  intro x mem
  rcases Agree.from_cat run mem with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member (clean e m).2 m
    exact blank (Agree.one_run (clean one seen).2 seen)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · rcases Agree.from_cat (clean e m).2 m with ⟨_,e,m⟩|⟨_,e,m⟩
    · exact blank (Agree.one_run e m)
    obtain ⟨_,t,_,_,src,hit,one,seen⟩ := flat_member e m
    have person : t ∈ Invariant.entities s.now := source_ok link ready src hit
    exact grant_card (who:=v "九目标") (k:="密") ready person (by decide) (by decide)
      (by rw [v,eval.eq_2];rfl) (Agree.one_run one seen)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · exact blank (Agree.one_run (clean e m).2 m)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · exact blank (Agree.one_run (clean e m).2 m)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · exact blank (Agree.one_run (clean e m).2 m)
  · exact False.elim (void e m)

end Rule.Ledger.Power
