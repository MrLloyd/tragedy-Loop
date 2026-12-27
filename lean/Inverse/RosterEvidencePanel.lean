import Rules.History
import Rules.DealSafetyRows

/-! 正常首轮复原前后的公开面板数据。实际求值对应见 RosterEvidencePanelEval。
    角色行包含远方区域，死者集为空。 -/
namespace Inverse.RosterEvidence
open Rule Casting Deal Deal.Evidence

abbrev Panel := List (List String × List String)
abbrev Places := List (String × String)

def texts (xs : List String) := V.many .seq textT (xs.map (V.key "文本"))
def cellV (q : List String × List String) := V.pair (texts q.1) (texts q.2)
def panelV (p : Panel) := V.many .seq History.rowT (p.map cellV)
def locationV (q : String × String) := V.pair (.key "卡" q.1) (.key "区域" q.2)
def locV (ps : Places) := V.many .seq locT (ps.map locationV)
def placeRow (p : String × String) := (["角色",p.1],[p.2,"活"])

structure Data where
  m : String
  loop : Nat
  day : Nat
  phase : String
  leader : Option String
  territory : Option String
  meter : Option Nat
  places : Places

def optional (k : String) (x : Option String) : Panel := x.toList.map fun v => ([k],[v])

def Data.rows (d : Data) : Panel :=
  [(["轮"],[toString d.loop]),(["日"],[toString d.day]),(["阶段"],[d.phase])] ++
    optional "队长" d.leader ++ optional "领地" d.territory ++
    optional "槽" (d.meter.map toString) ++
    (if d.m = "AHR" then [(["世界"],[toString (d.meter.getD 0 % 2)])] else []) ++
    d.places.map placeRow

def maybeV (t : Ty) (encode : α → V) (x : Option α) :=
  (x.map fun v => V.just (encode v)).getD (.null t)

structure PanelReads (s : Snapshot) (w : View) (d : Data) : Prop where
  modKey : readAt s .now "m" = .ok (.key "模组" d.m)
  loop : readAt s w "loop" = .ok (.n d.loop)
  day : readAt s w "day" = .ok (.n d.day)
  phase : readAt s w "phase" = .ok (.key "文本" d.phase)
  leader : readAt s w "leader" = .ok (maybeV seatT (V.key "席") d.leader)
  territory : readAt s w "territory" = .ok (maybeV areaT (V.key "区域") d.territory)
  meter : readAt s w "meter" = .ok (maybeV .nat V.n d.meter)
  loc : readAt s w "loc" = .ok (locV d.places)
  dead : readAt s w "dead" = .ok (.many .seq cardT [])
  tokens : readAt s w "tokens" = .ok (.many .seq countT [])
  zones : ∃ zs, readAt s w "zones" = .ok (.many .seq entryT zs) ∧
    ∀ z ∈ zs, ∃ id, z = .pair id handValue
  attached : readAt s w "attached" = .ok (.many .seq placeT [])
  blocked : readAt s w "blocked" = .ok (.many .seq areaT [])
  deaths : readAt s w "死亡" = .ok (.many .seq cardT [])
  contacts : readAt s w "沟通" = .ok (.many .seq cardT [])

end Inverse.RosterEvidence
