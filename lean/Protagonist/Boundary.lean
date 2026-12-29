import Protagonist.Input

/-! 只标注已交付的类型化观察。内部控制点、等待时长、未公开效果均不参与筛选。 -/
namespace Joint

structure Delivery where
  phase : String := ""
  event : Option Bool := none
  tag : String := "所交记录"
  logOnly : Bool := false
  deriving Inhabited, Repr

private def transition (s : Delivery) (k : String) : Delivery :=
  match k with
  | "1" => ⟨k,none,if s.phase == "9" then "⑨结束" else "进入①",false⟩
  | "2" => ⟨k,none,"①结束",false⟩
  | "3" => ⟨k,none,"②整批结束",false⟩
  | "4" => ⟨k,none,"③放置",true⟩
  | "5" => ⟨k,none,"④结束",false⟩
  | "6" => ⟨k,none,"⑤结束",false⟩
  | "7" => ⟨k,none,"⑥结束",false⟩
  | "8" => if s.event == some true then ⟨k,s.event,"⑦效果收束",false⟩
      else ⟨k,s.event,"⑧入口",true⟩
  | "9" => ⟨k,none,"⑧交替",true⟩
  | "轮末" => ⟨k,none,if s.phase == "9" then "⑨结束" else "中断或轮末",false⟩
  | "商议" | "复原" | "轮初" => ⟨k,none,"轮回结算",false⟩
  | "决战准备" | "C推理" | "终局" => ⟨k,none,k,false⟩
  | _ => ⟨k,none,"所交记录",false⟩

def Delivery.read (s : Delivery) (m : Msg) : Delivery :=
  match m with
  | ("手牌",_) => {s with tag := "复原发牌",logOnly := false}
  | ("终局",_) => {s with tag := "直接终局",logOnly := false}
  | ("商议",_) => s
  | ("拒绝",_) => {s with tag := "⑥拒绝反馈",logOnly := false}
  | ("事件",[_,v]) =>
    {s with event := some (v == "发生"),tag := "⑦判定" ++ v,logOnly := false}
  | ("暗置",_) => {s with tag := "③放置",logOnly := true}
  | ("跟随",_) => {s with tag := "跟随反馈",logOnly := false}
  | ("友好声明",_) => {s with tag := "友好声明",logOnly := false}
  | ("盘面",args) =>
    let rows := panelRows args
    match rows.findSome? (fun r => match r with
      | ["阶段","=",k] => some k
      | _ => none) with
    | some k => transition s k
    | none =>
      let has := fun k => rows.any (·.head? == some k)
      if s.phase == "3" && has "放置" then {s with tag := "③放置",logOnly := true}
      else if s.phase == "4" && has "角色" then {s with tag := "④实移反馈",logOnly := false}
      else if s.phase == "6" then
        {s with tag := if s.tag == "⑥拒绝反馈" then s.tag else "⑥结算反馈",logOnly := false}
      else if s.phase == "7" && s.tag.startsWith "⑦判定" &&
          rows.all (·.head? == some "槽") then s
      else if s.phase == "7" && s.event == some true then
        {s with tag := "⑦效果反馈",logOnly := false}
      else {s with tag := "所交记录",logOnly := false}
  | ("选择",["结束"]) => s
  | _ => {s with tag := "所交记录",logOnly := false}

/-- 只有全部授权席都能定位在记录段才自动延后。不同列有歧义时只查所交记录。 -/
def Query.delivery (q : Query) : Delivery :=
  let ds := q.target.map fun v => v.msgs.foldl Delivery.read {tag := "初见"}
  match ds with
  | [] => {}
  | d::tail => if tail.all (·.tag == d.tag) then d else {}

end Joint
