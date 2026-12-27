import Rules.EventStockPlain
import Rules.AgreeItem

/-! 链上请求的结构化逐项检查。递归跟随增加列所处的投影，忽略与该列无关的消息等信息。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Source Agree
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def asBoard : E → Option (E × Nat)
  | .cond (.bin .member _ z) (.un (.one .seq) (.bin .pair _ (.lit (.n n)))) _ => some (z,n)
  | _ => none
def boardRequest (e : E) (path : List Way) :=
  match asBoard e with
  | none => false
  | some (z,n) => decide (path = line) && independent "区注入" z && sameE e (Event.atBoard z n)

theorem empty_lines {r t} : Certified r (.many .seq t []) := by
  rintro _ ⟨_,_,_,eq,m⟩
  cases eq;contradiction

theorem board_checked {lib s env e path out} (shape : boardRequest e path = true)
    (run : eval lib s env e = .ok out) : InPath (Plain s.now) path out := by
  unfold boardRequest at shape
  split at shape <;> try contradiction
  rename_i z n _
  simp only [Bool.and_eq_true,decide_eq_true_eq] at shape
  rw [shape.1.1]
  rw [sameE_eq shape.2,Event.atBoard] at run
  rcases came_from run with ⟨hit,yes⟩ | ⟨_,no⟩
  · obtain ⟨_,_,_,read,_⟩ := Event.Bound.bin_result hit
    obtain ⟨_,source,m⟩ := member_trace read hit
    rw [boards,eval.eq_1] at source
    cases source
    obtain ⟨_,_,_,eq,h⟩ := m.mpr rfl
    change V.many .seq (.key "区域") (boardNames.map (V.key "区域")) = _ at eq
    cases eq
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp h
    have actual := area_value shape.1.2 read member
    intro x hx
    obtain ⟨_,_,p,_,rfl⟩ := Event.Routes.pair_run (one_run yes hx)
    obtain ⟨_,_,loc,k,rfl⟩ := Event.Routes.pair_run p
    rw [actual] at loc
    cases loc
    rw [token,E.key,eval.eq_1] at k
    cases k
    rintro _ _ e _ _ u
    cases e;cases u
    exact ⟨.inr (List.mem_map_of_mem member),rfl⟩
  · rw [Stock.noCounts,E.empty,eval.eq_1] at no
    cases no
    exact empty_lines

def audit (ctx : Context) : E → List Way → Bool
  | .lit (.many _ _ []),.each::_ => true
  | .cond test a b,path => boardRequest (.cond test a b) path || (audit ctx a path && audit ctx b path)
  | .bind k _ e,path => audit ((k,.any)::ctx) e path
  | .un (.one _) x,.each::ds => audit ctx x ds
  | .un (.cast _) x,.each::ds => audit ctx x (.each::ds)
  | .bin .pair a _,.left::ds => audit ctx a ds
  | .bin .pair _ b,.right::ds => audit ctx b ds
  | .bin .pair a b,[] => checkPlace ctx a && checkKind ctx b
  | .bin .append a b,.each::ds => audit ctx a (.each::ds) && audit ctx b (.each::ds)
  | .fold i a src (.lit (.many .seq _ [])) (.bin .append (.var k) term),.each::ds =>
    i != a && k == a && audit ((i,sourceMark src)::(a,.any)::ctx) term (.each::ds)
  | _,_ => false
termination_by structural e _ => e

theorem audit_ok {ctx e path lib s env out} (link : LiveLink lib) (ready : Scope s.now)
    (valid : LegalEnv s.now ctx env)
    (shape : audit ctx e path = true) (run : eval lib s env e = .ok out) :
    InPath (Plain s.now) path out := by
  induction ctx,e,path using audit.induct generalizing env out with
  | case1 =>
    rw [eval.eq_1] at run
    cases run
    rintro _ ⟨_,_,_,eq,m⟩
    cases eq;contradiction
  | case2 _ _ _ _ _ ia ib =>
    rw [audit,Bool.or_eq_true,Bool.and_eq_true] at shape
    rcases shape with board|⟨yes,no⟩
    · exact board_checked board run
    rcases Event.Bound.cond_result run with y|n
    · exact ia valid yes y
    · exact ib valid no n
  | case3 _ _ _ _ _ ih =>
    rw [audit] at shape
    rw [eval.eq_7] at run
    obtain ⟨_,_,body⟩ := ok_bind run
    exact ih (valid.insert (a:=.any) True.intro) shape body
  | case4 _ _ _ _ ih =>
    rw [audit] at shape
    rw [eval.eq_4] at run
    obtain ⟨v,h,result⟩ := ok_bind run
    cases result
    rintro y ⟨_,_,_,eq,mem⟩
    cases eq
    cases List.mem_singleton.mp mem
    exact ih valid shape h
  | case5 _ _ _ _ ih =>
    rw [audit] at shape
    intro x m
    obtain ⟨_,src,h⟩ := cast_mem run m
    exact ih valid shape src x h
  | case6 _ _ _ _ ih =>
    rw [audit] at shape
    obtain ⟨_,_,eq,_,rfl⟩ := Event.Routes.pair_run run
    rintro _ _ eq'
    cases eq'
    exact ih valid shape eq
  | case7 _ _ _ _ ih =>
    rw [audit] at shape
    obtain ⟨_,_,_,eq,rfl⟩ := Event.Routes.pair_run run
    rintro _ _ eq'
    cases eq'
    exact ih valid shape eq
  | case8 =>
    rw [audit,Bool.and_eq_true] at shape
    obtain ⟨_,_,a,k,rfl⟩ := Event.Routes.pair_run run
    rintro _ _ eq
    cases eq
    exact ⟨checked_place ready valid shape.1 a,checked_kind valid shape.2 k⟩
  | case9 _ _ _ _ ia ib =>
    rw [audit,Bool.and_eq_true] at shape
    intro x m
    rcases from_cat run m with ⟨_,h,hit⟩ | ⟨_,h,hit⟩
    · exact ia valid shape.1 h x hit
    · exact ib valid shape.2 h x hit
  | case10 _ i a src t k term path ih =>
    simp only [audit,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at shape
    obtain ⟨⟨ne,rfl⟩,pass⟩ := shape
    intro x m
    obtain ⟨_,_,_,_,e,h,b,y⟩ := from_each (t:=t) ne run m
    have tag := source_ok link ready e h
    exact ih ((valid.insert (a:=.any) True.intro).insert tag) pass b x y
  | case11 =>
    rw [audit] at shape
    all_goals first | assumption | contradiction

end Rule.Ledger
