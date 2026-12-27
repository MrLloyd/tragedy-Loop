import Rules.FlowRequests
import Rules.EventStockGraph

/-! G4 死亡触发的增加列。每项只可给死亡提交后仍在场的角色，布道者逐人选取，
    同批积中每笔增加的种类及对象都从其实际因子继承。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Machine Round Source Agree Event.Evidence
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

namespace Reaction
def payload := seqT countT
def audience := Casting.unique (flat "地" (Dusk.origins (v "布道者").first) cardT (Stock.listAt (v "地")))
def offered := collect "信众" audience (Joint.part payload)
  (Dusk.byJ (Deal.fields [text (v "信众")]) (Stock.add (v "信众") "绝" 1))
def options := Joint.optionalEmpty offered (Joint.sure Stock.noCounts)
def path := Way.right :: line

theorem offered_ok : audit [] offered (.each::path) = true := by decide +kernel

theorem options_ok {lib s env out} (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env options = .ok out) : InPath (Plain s.now) (.each::path) out := by
  rw [options,Joint.optionalEmpty,eval.eq_7] at run
  obtain ⟨_,src,cond⟩ := ok_bind run
  rcases Event.Bound.cond_result cond with fallback|used
  · exact audit_ok link ready (any_env _ _) (by decide +kernel) fallback
  · rw [v,eval.eq_2] at used
    cases used
    exact audit_ok link ready (any_env _ _) offered_ok src

theorem choices_ok {lib s env out} (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env Dusk.preacherOptions = .ok out) :
    InPath (Plain s.now) (.each::.each::path) out := by
  apply product_tagged _ run
  intro groups e
  obtain ⟨_,_,_,_,rfl,back⟩ := Event.Routes.each_collected e
  rintro y ⟨_,_,_,eq,mem⟩
  cases eq
  obtain ⟨_,_,_,body⟩ := back y mem
  exact options_ok link ready body

def priest := pureDef "AHR.I6/选择" (Joint.tableT payload) Dusk.preacherOptions
def source := pureDef "G4.死时增" payload Dusk.reactive

theorem sermon_ok {s env out} (ready : Scope s.now)
    (run : eval program.library s env Dusk.sermonAdds = .ok out) : Certified s.now out := by
  have atKey : locate priest.key program.library = some (priest,suffix program.library priest.key) := rfl
  have link : LiveLink (suffix program.library priest.key) := ⟨_,_,rfl,rfl,rfl⟩
  intro x h
  obtain ⟨_,item,_,_,e,m,b,mem⟩ := Opening.each run h
  unfold Dusk.sermon Joint.selected at e
  rcases picked (t := payload) e with rfl | ⟨_,p,q⟩
  · obtain ⟨_,_,_,eq,none⟩ := m
    cases eq
    contradiction
  obtain ⟨_,_,call,hit,_⟩ := kept p q
  obtain ⟨_,_,v⟩ := Event.Bound.call_result atKey call
  have entry := choices_ok link ready v _ hit item m
  rw [E.second,eval.eq_4] at b
  obtain ⟨_,arg,proj⟩ := ok_bind b
  rw [Casting.v,eval.eq_2] at arg
  cases arg
  cases item <;> try contradiction
  cases proj
  exact entry _ _ rfl x mem

theorem issued {s env out extra} (ready : Scope s.now)
    (caseOf : extra = Stock.noCounts ∨ extra = Dusk.sermonAdds)
    (run : eval program.library s env ((expr "G4.死时增").cat extra) = .ok out) :
    Certified s.now out := by
  intro x h
  rcases from_cat run h with ⟨_,call,m⟩|⟨_,e,m⟩
  · have atKey : locate source.key program.library = some (source,suffix program.library source.key) := rfl
    have link : LiveLink (suffix program.library source.key) := ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨_,_,v⟩ := Event.Bound.call_result atKey call
    have ok : audit [] Dusk.reactive line = true := by decide +kernel
    exact audit_ok link ready (any_env _ _) ok v x m
  · rcases caseOf with rfl|rfl
    · rw [Stock.noCounts,E.empty,eval.eq_1] at e
      cases e
      exact empty_lines x m
    exact sermon_ok ready e x m
end Reaction
end Rule.Ledger
