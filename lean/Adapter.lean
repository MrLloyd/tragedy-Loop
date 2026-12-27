import Lean.Data.Json
import Model.Engine

open Lean Forward

deriving instance FromJson, ToJson for Role, Day, Casting, Extras, Config

instance : ToJson (Fin 3) where toJson i := toJson i.val
instance : FromJson (Fin 3) where
  fromJson? j := do
    let n ← j.getNat?
    if h : n < 3 then return ⟨n,h⟩ else throw "席号越界"
deriving instance FromJson, ToJson for Value, LetterOrder, Label
deriving instance ToJson for InitialView, Message, Zone, Cursor, Seat
instance : ToJson Card where
  toJson c := toJson (c.owner,c.kind,c.serial)
deriving instance ToJson for Board, Limits, Move, Effect, Request, Timing, Job, Delayed

instance : ToJson Completion where toJson j := toJson j.record

private def segmentText (x : SegmentPair) :=
  match x.right with
  | none => x.left.text
  | some y => x.left.text ++ "/" ++ y.text

private def planArgs (p : EffectPlan) :=
  [p.code,p.mode,p.virtual,p.first,p.second,p.prev,p.prev2] ++ (p.part::p.rest).map segmentText

/-- 输出沿用原协议。执行从不读取这份文本。 -/
private def programView : Program → Job
  | .action .openingForced => ⟨"轮初强制",[]⟩
  | .action .openingMenu => ⟨"轮初任意",[]⟩
  | .action .appear => ⟨"登场",[]⟩
  | .action .morning => ⟨"日初",[]⟩
  | .action .startPlay => ⟨"开始放置",[]⟩
  | .action .flip => ⟨"翻开",[]⟩
  | .action .directions => ⟨"方向",[]⟩
  | .action .cult => ⟨"邪教徒",[]⟩
  | .action .collect => ⟨"回收",[]⟩
  | .action .exitStep => ⟨"步骤尾",[]⟩
  | .ending .loopEnd => ⟨"轮末",[]⟩
  | .ending .reward => ⟨"轮末取舍",[]⟩
  | .ending .snapshot => ⟨"快照",[]⟩
  | .ending .branch => ⟨"分流",[]⟩
  | .ending .deduction => ⟨"C推理",[]⟩
  | .phase .rotate => ⟨"交替",[]⟩
  | .phase .nextDay => ⟨"日末出口",[]⟩
  | .phase .dusk => ⟨"日末前置",[]⟩
  | .phase .forced => ⟨"强制",[]⟩
  | .incident .event => ⟨"事件",[]⟩
  | .incident .endEvent => ⟨"事件尾",[]⟩
  | .incident .toRotation => ⟨"进入交替",[]⟩
  | .friend .wizard => ⟨"巫师",[]⟩
  | .optional => ⟨"任意",[]⟩
  | .action (.place i) => ⟨"放置",i.toList.map (fun k => toString k.val)⟩
  | .action (.increase xs) => ⟨"增加",xs⟩
  | .action (.decrease xs) => ⟨"减少",xs⟩
  | .phase (.death xs) => ⟨"死亡触发",xs⟩
  | .phase (.world a) => ⟨"可移动世界",[a]⟩
  | .phase (.detach ids) => ⟨"取下",ids⟩
  | .incident (.area p) => ⟨"事件位置",planArgs p⟩
  | .incident (.effect p) => ⟨"效果",planArgs p⟩
  | .incident (.phenomenon n t) => ⟨"现象",[toString n,t]⟩
  | .friend (.refuse inner u) => ⟨"拒绝",toString inner :: u.args⟩
  | .friend (.use u) => ⟨"友好执行",u.args⟩
  | .friend (.finishUse n u) => ⟨"友好尾",toString n :: u.args⟩
  | .friend (.next (.delegate who a i)) => ⟨"代用",[who,a,i]⟩
  | .friend (.next (.invoke t)) => ⟨"调用事件",[t]⟩
  | .friend (.next (.revive who t)) => ⟨"复活选择",[who,t]⟩
  | .friend (.next (.meter t)) => ⟨"调槽",[t]⟩
  | .friend (.next (.publish t)) => ⟨"公开X",[t]⟩
  | .friend (.next (.ninja t)) => ⟨"忍者",[t]⟩
  | .friend (.next (.transfer who t)) => ⟨"转附",[who,t]⟩
  | .post j => ⟨"完成后",j.record.name :: j.record.args⟩
  | .corpse user a k => ⟨"尸密判定",[user,a,k]⟩

instance : ToJson Program where toJson j := toJson (programView j)
deriving instance ToJson for Frozen, Frame
deriving instance ToJson for Core, Entry, State

namespace Wire

def exactKeys (j : Json) (keys : List String) (optional : List String := []) : Except Diagnosis Unit := do
  let .ok obj := j.getObj? | throw (.conflict "类型")
  let names := obj.fold (fun acc k _ => k :: acc) ([] : List String)
  if names.any fun k => !keys.contains k && !optional.contains k then throw .outside
  for k in keys do
    if !names.contains k then throw (.absent k)

def decode (j : Json) : Except Diagnosis Config := do
  exactKeys j ["m","loops","days","talk","seats","special","calendar","title","y","x","roster","extra"] ["d"]
  let .ok x := j.getObjVal? "extra" | throw (.absent "extra")
  exactKeys x [] ["b","t","added","copy","territory","limit","loop","day","y2"]
  for (key,fields) in [("roster",["name","role","origin","sources"]),
                       ("calendar",["day","title","note","event","actor","secret"])] do
    let .ok items := j.getObjValAs? (Array Json) key | throw (.conflict key)
    for item in items do
      exactKeys item fields
      if key == "roster" then
        if let .ok r := item.getObjVal? "role" then
          if r != .null then exactKeys r ["front","back"]
  let .ok c := fromJson? (α := Config) j | throw (.conflict "字段类型")
  if c.m == "LL" && (j.getObjVal? "d").toOption.isSome then throw (.conflict "LL.d")
  return c

def diagnostic : Diagnosis → Json
  | .outside => .str "范围外"
  | .absent k => .str ("缺输入 " ++ k)
  | .conflict k => .str ("冲突 " ++ k)
  | .unknown k => .str ("规则未定 " ++ k)

end Wire
