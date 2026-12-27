import Rules.EventStockCheck
import Rules.ProgressSplit

/-! G5 与 G6 的增加列。学者与附身可在同一轮初菜单选择。
    从实际选项反演，证明只有在场学者的参数能触发学者收筹。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace Opening

theorem each {lib s env name src t body out x}
    (run : eval lib s env (flat name src t body) = .ok out) (m : Has x out) :
    ∃ rows item prev vs, eval lib s env src = .ok rows ∧ Has item rows ∧
      eval lib s ((name,item)::("累计." ++ name,prev)::env) body = .ok vs ∧ Has x vs := by
  obtain ⟨a,xs,ys,source,rfl,_,right⟩ := flat_trace run
  obtain ⟨_,_,_,h,mem⟩ := m
  cases h
  obtain ⟨item,inside,vs,⟨prev,k,u,e⟩,seen⟩ := right x mem
  exact ⟨_,item,prev,_,source,⟨_,_,_,rfl,inside⟩,e,_,_,_,rfl,seen⟩

theorem no_text {lib s env k out} (run : eval lib s env args0 = .ok out) (m : Has k out) :
    False := by
  rw [args0,E.empty,eval.eq_1] at run
  cases run
  obtain ⟨_,_,_,h,m⟩ := m
  cases h
  contradiction

def options := ["友","不安","密"]

theorem option_exclusive {k} (choice : k ∈ options) :
    k ∉ characterNames ∧ k ∉ ["MZ.R1","MZ.R11"] := by
  simp only [options,List.mem_cons,List.not_mem_nil,or_false] at choice
  rcases choice with rfl|rfl|rfl <;> decide +kernel

theorem follow_exclusive {lib s env k out}
    (link : LiveLink lib) (ready : Scope s.now) (choice : k ∈ options)
    (run : eval lib s env followDeath = .ok out) :
    ∀ x, Has x out → Has (.key "文本" k) x → False := by
  intro x m h
  unfold followDeath at run
  obtain ⟨a,r,_,_,src,mem,e,p⟩ := each run m
  obtain ⟨_,_,ys,rs,eq,sub⟩ := keep_sublist src
  rw [klist,eval.eq_1] at rs
  cases rs
  subst a
  obtain ⟨_,_,_,q,member⟩ := mem
  cases q
  obtain ⟨tag,tagged,rfl⟩ := List.mem_map.mp (sub.subset member)
  rw [collect] at e
  obtain ⟨b,c,_,_,input,seen,seq,item⟩ := each e p
  obtain ⟨_,_,_,alive,rfl,selected⟩ := keep_sublist input
  obtain ⟨_,_,_,u,here⟩ := seen
  cases u
  have valid := in_play link ready alive (a := c) ⟨_,_,_,rfl,selected.subset here⟩
  obtain ⟨name,existsName,rfl⟩ := ready.crew.listed c valid
  have pair := Agree.one_run seq item
  simp only [fields,List.foldr_cons,List.foldr_nil] at pair
  rcases Agree.from_cat pair h with ⟨_,e,m⟩|⟨_,e,m⟩
  · have right := Agree.one_run e m
    simp [text,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at right
    exact (option_exclusive choice).2 (right ▸ tagged)
  · rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · have right := Agree.one_run e m
      simp [text,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at right
      exact (option_exclusive choice).1 (right ▸ existsName)
    · exact no_text e m

theorem issued_to_scholar {lib s env menu name data k}
    (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env startingMenu = .ok menu) (m : Has (.pair name data) menu)
    (choice : k ∈ options) (appears : Has (.key "文本" k) data) :
    V.key "卡" "学者" ∈ Invariant.entities s.now := by
  unfold startingMenu at run
  obtain ⟨_,_,_,_,_,_,e,h⟩ := each run m
  rw [collect] at e
  obtain ⟨_,a,_,_,src,mem,row,found⟩ := each e h
  obtain ⟨_,_,_,args,same⟩ := Agree.pair_run (Agree.one_run row found)
  cases same
  rcases Agree.from_cat args appears with ⟨_,head,seen⟩|⟨_,host,seen⟩
  · rcases or_cond head with ⟨yes,_⟩|⟨_,no⟩
    · rw [hasScholar,Stock.isLive,E.has,eval.eq_5] at yes
      obtain ⟨q,alive,test⟩ := ok_bind yes
      rw [card,E.key,eval.eq_1] at test
      cases q <;> try contradiction
      case many =>
        simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply] at test
        exact in_play link ready alive ⟨_,_,_,rfl,test⟩
    · exact False.elim (no_text no seen)
  · simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at host
    subst a
    rcases Event.Bound.cond_result src with pass|real
    · exact False.elim (no_text (Agree.one_run pass mem) seen)
    · exact False.elim (follow_exclusive link ready choice real _ mem seen)

theorem admission {lib s env name data k prev out}
    (link : LiveLink lib) (ready : Scope s.now) (choice : k ∈ options)
    (run : eval lib s env startingMenu = .ok out) (m : Has (.pair name data) out)
    (tail : Row)
    (hit : eval lib s (("种",.key "种类" k)::("累计.种",prev)::("输入",.pair name data)::tail)
      (Flow.x.second.has (text (v "种"))) = .ok (.b true)) :
    V.key "卡" "学者" ∈ Invariant.entities s.now := by
  apply issued_to_scholar link ready run m choice
  simp only [Flow.x,v,E.second,E.has,text,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,need,
    Bind.bind,Except.bind] at hit
  cases data <;> try contradiction
  case many =>
    simp [Unary.apply,Binary.apply] at hit
    exact ⟨_,_,_,rfl,hit⟩

theorem scholar {lib s env x menu tail out}
    (link : LiveLink lib) (ready : Scope s.now)
    (offer : eval lib s env startingMenu = .ok menu) (picked : Has x menu)
    (run : eval lib s (("输入",x)::tail) initialRequests.2 = .ok out) :
    Certified s.now out := by
  intro row inside
  obtain ⟨_,item,prev,_,ks,member,body,found⟩ := each run inside
  rw [klist,eval.eq_1] at ks
  cases ks
  obtain ⟨_,_,_,eq,valid⟩ := member
  cases eq
  obtain ⟨k,choice,rfl⟩ := List.mem_map.mp valid
  rcases or_cond body with ⟨hit,yes⟩|⟨_,no⟩
  · cases x <;> try
      simp [Flow.x,v,E.second,E.has,text,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,need,
        Bind.bind,Except.bind,Unary.apply] at hit
    case pair name data =>
      have actual : V.key "卡" "学者" ∈ Invariant.entities s.now := by
        apply admission (prev:=prev) link ready choice offer picked tail
        simpa [Flow.x,v,E.second,E.has,text,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,need,
          Bind.bind,Except.bind,Unary.apply] using hit
      obtain ⟨_,_,cell,_,rfl⟩ := Agree.pair_run (Agree.one_run yes found)
      obtain ⟨_,_,whereAt,kind,rfl⟩ := Agree.pair_run cell
      rw [card_value (a:="学者") (by decide) (by rw [card,E.key,eval.eq_1];rfl)
        (by decide)] at whereAt
      cases whereAt
      rw [v,eval.eq_2] at kind
      simp only [List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at kind
      rw [← kind]
      rintro _ _ eq _ _ e
      cases eq
      cases e
      refine ⟨.inl (site_member actual),?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
      rcases choice with rfl|rfl|rfl <;> decide +kernel
  · rw [Stock.noCounts,E.empty,eval.eq_1] at no
    cases no
    obtain ⟨_,_,_,eq,m⟩ := found
    cases eq
    contradiction

theorem pick {lib s env who m dom binding xs}
    (offer : bindOffer lib s env (.select who startingMenu) = .ok (m,dom,binding))
    (valid : xs ∈ dom.enumerate) :
    ∃ x menu, bindValues binding xs = .ok [("输入",x)] ∧
      eval lib s env startingMenu = .ok menu ∧ Has x menu := by
  rw [bindOffer] at offer
  obtain ⟨_,_,offer⟩ := ok_bind offer
  obtain ⟨_,_,offer⟩ := ok_bind offer
  obtain ⟨_,source,ok⟩ := ok_bind offer
  split at ok <;> try contradiction
  cases ok
  change xs ∈ List.map (fun v => [v]) _ at valid
  obtain ⟨x,seen,rfl⟩ := List.mem_map.mp valid
  exact ⟨x,_,rfl,source,_,_,_,rfl,seen⟩

theorem general_check : audit [] openingRequests line = true ∧
    audit [] senseAdd line = true ∧ audit [] (amounts false) line = true := by decide +kernel

theorem live_program : LiveLink program.library := ⟨_,_,rfl,rfl,rfl⟩

theorem general_rows {s env out} (ready : Scope s.now)
    (run : eval program.library s env openingRequests = .ok out) :
    Certified s.now out :=
  audit_ok live_program ready (any_env _ _) general_check.1 run

theorem menu_rows {s env x menu tail out} (ready : Scope s.now)
    (offer : eval program.library s env startingMenu = .ok menu) (picked : Has x menu)
    (run : eval program.library s (("输入",x)::tail) (openingRequests.cat initialRequests.2) = .ok out) :
    Certified s.now out := by
  intro a mem
  rcases Agree.from_cat run mem with ⟨_,first,h⟩|⟨_,second,h⟩
  · exact general_rows ready first a h
  · exact scholar live_program ready offer picked second a h

theorem charges {s env out} (ready : Scope s.now)
    (run : eval program.library s env (.call "G6.增加" (f "ignored")) = .ok out) :
    Certified s.now out := by
  let root := Formula.mk "G6.增加" "无视位" (seqT placeT) (seqT countT) (amounts false)
  have site : locate root.key program.library =
      some (root,Progress.after program.library "G6.增加") := rfl
  obtain ⟨_,_,body⟩ := Event.Bound.call_result site run
  have link : LiveLink (Progress.after program.library "G6.增加") := ⟨_,_,rfl,rfl,rfl⟩
  exact audit_ok link ready (any_env _ _) general_check.2.2 body

theorem transfer {r t : Row} {out} (same : r.lookup "roster" = t.lookup "roster")
    (h : Certified r out) : Certified t out := by
  intro item mem cell count eq a k p
  obtain ⟨loc,kind⟩ := h item mem cell count eq a k p
  refine ⟨?_,kind⟩
  simp only [Place,Invariant.entityPlaces,Invariant.entities,Invariant.names,Invariant.items,same] at loc
  exact loc

end Opening

theorem flow_issued {c first s t l n v}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (pos : Invariant.Position s.now)
    (norm : normalize program s = .ok (some n)) (valid : l ∈ n.labels)
    (run : execute program s n l = .ok t)
    (here : n.node.key ∈ ["轮初强制","日初","增加"])
    (written : "adds" ∈ n.node.effect.patch.map Prod.fst) (read : t.now.lookup "adds" = some v) :
    Certified t.now v := by
  obtain ⟨f,_,mem,_,_,offer⟩ := normalized_offer norm
  have edge := edge_iff.mpr ⟨n,norm,valid,run⟩
  have same := Invariant.write_locked (p := program)
    (Invariant.no_config_write _ _ "roster" (by decide)) edge
  have ready : Scope (Source.view (snapshot s)).now := (active_scope init reach pos).current
  apply Opening.transfer (r := (Source.view (snapshot s)).now)
    ((visible_lookup shared_fields.1 _).trans same.symm)
  have written_value {env e} (input : bindValues n.binding l.values = .ok env)
      (single : n.node.effect.pre = []) (w : ("adds",e) ∈ n.node.effect.patch) :
      eval program.library (Source.view (snapshot s)) (env ++ n.env) e = .ok v := by
    obtain ⟨u,evaled,look⟩ := simple_lookup run input single w
    rw [read] at look
    cases look
    rw [Source.actual_view mem] at evaled
    exact evaled
  obtain ⟨_,_,bound,_⟩ := executed_event run
  simp only [List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with k|k|k
  · have found : n.node ∈ rows "轮初强制" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr k⟩
    change n.node ∈ [Progress.row "轮初强制" 0,Progress.row "轮初强制" 1] at found
    rcases List.mem_cons.mp found with a|b
    · exact Opening.general_rows ready (written_value bound (by rw [a];rfl)
        (by rw [a];exact List.mem_iff_getElem?.mpr ⟨2,rfl⟩))
    have eq := List.mem_singleton.mp b
    have want : n.node.offer = .select History.author startingMenu := by rw [eq]; rfl
    rw [want,Source.actual_view mem] at offer
    have accept := (Space.Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
      ((accepts_iff _ _).mpr valid)).2
    obtain ⟨x,_,given,menu,m⟩ := Opening.pick offer accept
    exact Opening.menu_rows (tail:=n.env) ready menu m
      (written_value given (by rw [eq];rfl) (by rw [eq];exact List.mem_iff_getElem?.mpr ⟨2,rfl⟩))
  · have found : n.node ∈ rows "日初" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr k⟩
    change n.node ∈ [Progress.row "日初" 0,Progress.row "日初" 1] at found
    rcases List.mem_cons.mp found with a|b
    · rw [a] at written
      change "adds" ∈ ([] : List String) at written
      contradiction
    have eq := List.mem_singleton.mp b
    exact audit_ok Opening.live_program ready (any_env _ _) Opening.general_check.2.1
      (written_value bound (by rw [eq];rfl) (by rw [eq];exact List.mem_iff_getElem?.mpr ⟨2,rfl⟩))
  · have found : n.node ∈ rows "增加" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr k⟩
    change n.node ∈ [Progress.row "增加" 0] at found
    have eq := List.mem_singleton.mp found
    exact Opening.charges ready (written_value bound (by rw [eq];rfl)
      (by rw [eq];exact List.mem_iff_getElem?.mpr ⟨2,rfl⟩))

end Rule.Ledger
