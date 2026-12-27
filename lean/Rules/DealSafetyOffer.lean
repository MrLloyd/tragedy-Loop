import Rules.DealSafetyDomain
import Rules.Placement

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

def Linked (lib : Library) (name arg : String) (body : E) :=
  ∃ d rest, locate name lib = some (d,rest) ∧ d.arg = arg ∧ d.body = body

def PlacementLinks (lib : Library) :=
  Linked lib "G6.手牌" "原主" (hand (v "原主") (f "zones")) ∧
  Linked lib "G6.落点" "原主" (targets (v "原主")) ∧
  Linked lib "G6.张数" "原主" (sizeFor (v "原主"))

theorem applied {lib s env x a k arg body} (link : Linked lib k arg body)
    (input : eval lib s env x = .ok a) :
    ∃ rest, eval lib s env (.call k x) = eval rest s [(arg,a)] body := by
  obtain ⟨d,rest,found,h1,h2⟩ := link
  refine ⟨rest,?_⟩
  rw [eval.eq_9,input,found,← h1,← h2]
  rfl

def Stocked (xs : List Token) (p : String) :=
  reusable p (p == "J") ⊆ xs.flatMap (Token.available p)

def Earlier (xs : List Token) (p : String) :=
  (uniq (used p xs)).length ≤ if p == "J" then 0 else 2

theorem offer_lower {p n layout s xs who} (verified : Checked p n layout)
    (full : Complete p.schema s) (links : PlacementLinks p.library)
    (route : n.offer = .matchRows (.one .seq who) (.call "G6.张数" who)
      (.call "G6.手牌" who) (.call "G6.落点" who))
    (held : Holds (restrict p.schema n.point s) xs)
    (owner : String) (env : Row)
    (chosen : eval p.library (restrict p.schema n.point s) env who = .ok (.key "席" owner))
    (stock : Stocked xs owner) (prior : Earlier xs owner) :
    ∃ dom binding, bindOffer p.library (restrict p.schema n.point s) env n.offer =
      .ok (.pick [owner],dom,binding) ∧ 0 < dom.card ∧ Admitted dom binding layout := by
  have input := verified.input
  simp only [inputEnv,route] at input
  obtain ⟨_,_,h⟩ := ok_bind input
  obtain ⟨_,size,h1⟩ := ok_bind h
  obtain ⟨a,left,h2⟩ := ok_bind h1
  obtain ⟨b,right,h3⟩ := ok_bind h2
  cases h3
  obtain ⟨u,sz,t⟩ := checked_eval verified full (vacuous env) size
  obtain ⟨m,rfl⟩ := typed_nat t
  obtain ⟨cards,he,goodH⟩ := values_total verified full env left
  obtain ⟨places,pe,goodP⟩ := values_total verified full env right
  obtain ⟨lh,handEq⟩ := applied links.1 chosen
  obtain ⟨lp,targetEq⟩ := applied links.2.1 chosen
  obtain ⟨lm,sizeEq⟩ := applied links.2.2 chosen
  have handResult := hand_rows held lh owner
  rw [←handEq,he] at handResult
  cases handResult
  obtain ⟨key,eq⟩ := width (p := owner) (sizeEq.symm.trans sz)
  have boards := board_targets held (p := owner) (targetEq.symm.trans pe)
  have still : boardValues.filter (fun z => !(uniq (used owner xs)).contains z) ⊆ places := by
    intro x hx
    apply boards
    simpa using hx
  have positive := (domain_progress owner (owner == "J") key _ _ _ stock prior still).2.2
  rw [←eq] at positive
  refine ⟨_,_,?_,positive,pairs_admitted m goodH goodP⟩
  simp only [route,bindOffer,E.one,eval.eq_4,chosen,Unary.apply,V.ty,sz,he,pe,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [Machine.seats,Machine.keys,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem place_ready {p s frame tail xs key nextKey phase who owner layout}
    (verified : Checked p (Round.placeAt key nextKey phase who) layout)
    (full : Complete p.schema (snapshot s)) (links : PlacementLinks p.library)
    (pc : s.pc = .live (.run frame) tail)
    (active : guards p s frame = [Round.placeAt key nextKey phase who])
    (held : Holds (restrict p.schema 20 (snapshot s)) xs)
    (chosen : eval p.library (restrict p.schema 20 (snapshot s)) frame.env who =
      .ok (.key "席" owner))
    (stock : Stocked xs owner) (prior : Earlier xs owner) : Ready p s := by
  obtain ⟨dom,binding,h,pos,_⟩ :=
    offer_lower verified full links (who := who) rfl held owner _ chosen stock prior
  refine ⟨frame,tail,_,pc,active,?_⟩
  intro offer value
  rw [h] at value
  cases value
  refine ⟨by simp,pos,?_⟩
  intro row mem extra bound
  refine ⟨.b true,Flow.jump nextKey,?_,trivial⟩
  simp only [exits,Round.placeAt,Flow.std,Flow.next,List.filter_cons,E.b,eval.eq_1,
    Pure.pure,Except.pure,yes,if_true,List.filter_nil]

end Rule.Deal.Evidence
