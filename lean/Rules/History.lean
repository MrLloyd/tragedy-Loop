import Calculus.Verify
import Rules.DealLayout

namespace Rule.History
open Casting Deal

def people : E := klist "席" ["0", "1", "2"]

def author : E := klist "席" ["J"]

def noSeats : E :=
  E.empty .seq seatT

def discussion : E :=
  ((f "talk").eq (E.n 1)).cond people noSeats

def rowT : Ty :=
  (seqT textT).pair (seqT textT)

def cell : List E → List E → E :=
  fun ks vs => E.one .seq ((fields ks).pair (fields vs))

def whenSome : String → E → E → E :=
  fun label x deflt =>
    (present x).cond (cell [txt label] [text (get x deflt)]) (E.empty .seq rowT)

def panel : View → E :=
  fun w =>
    let atV := E.field w
    let t := v "实体"
    let a := v "实物"
    let z := v "牌"
    let zoneK := z.second.first
    let place := text (get z.second.second (pos "无位置"))
    let owner := text z.first.first
    let face := text z.first.second.first
    let hidden := zoneK.eq (zone "暗置")
    let used := zoneK.eq (zone "已用")
    let x := atV "meter"
    -- 两侧各读自己的公示位置。收束时冻结侧仍含先前已报的实移。
    let settled := atV "settledLoc"
    let locations := E.cond (empty settled) (atV "loc") settled
    let rows :=
      [cell [txt "轮"] [text (atV "loop")], cell [txt "日"] [text (atV "day")],
        cell [txt "阶段"] [atV "phase"], whenSome "队长" (atV "leader") (seat "0"),
        whenSome "领地" (atV "territory") (area "医院"), whenSome "槽" x (E.n 0),
        (moduleIs "AHR").cond
          (cell [txt "世界"] [text (get (E.bin .mod (get x (E.n 0)) (E.n 2)) (E.n 0))])
          (E.empty .seq rowT),
        flat "实体" locations rowT
          (cell [txt "角色", text t.first]
            [text t.second, ((atV "dead").has t.first).cond (txt "死") (txt "活")]),
        flat "实物" (atV "tokens") rowT
          ((lt (E.n 0) a.second).cond
            (cell [txt "实物", text a.first.first, text a.first.second] [text a.second])
            (E.empty .seq rowT)),
        flat "牌" (atV "zones") rowT
          ((either hidden (zoneK.eq (zone "明置"))).cond
            (cell [txt "放置", owner, place] [hidden.cond (txt "背") face])
            ((either used (zoneK.eq (zone "除外"))).cond
              (cell [used.cond (txt "已用") (txt "除外"), owner, face] [txt "1"])
              (E.empty .seq rowT))),
        flat "附"
          (keep "附位" (unique (atV "attached")) placeT (neg (v "附位") (pos "库存")))
          rowT
          (cell [txt "附着", text (v "附")]
            [text (E.bin .count (atV "attached") (v "附"))]),
        flat "封锁区" (atV "blocked") rowT (cell [txt "封锁", text (v "封锁区")] [txt "有效"]),
        (moduleIs "LL").cond
          (List.foldr E.cat (E.empty .seq rowT)
            (List.map
              (fun k =>
                (empty (atV k)).cond (E.empty .seq rowT)
                  (E.one .seq
                    ((fields [txt "标志", txt k]).pair
                      (collect "标" (atV k) textT (text (v "标"))))))
              ["死亡", "沟通"]))
          (E.empty .seq rowT)]
    List.foldr E.cat (E.empty .seq rowT) rows

def delta : E :=
  let keys := unique (fieldsOf "公开行" ((v "旧").cat (v "新")) (seqT textT))
  let val := fun k => lookup "查格" (v k) (v "格") (fields [txt "撤下"])
  let dif :=
    flat "格" keys textT
      (((val "旧").eq (val "新")).cond (E.empty .seq textT)
        ((v "格").cat ((fields [txt "="]).cat ((val "新").cat (fields [txt ";"])))))
  E.bind "旧" (expr "F4.冻结")
    (E.bind "新" (expr "F4.当前")
      (E.bind "改动" dif
        ((empty (v "改动")).cond (E.empty .seq msgT)
          (E.one .seq (msg seats "盘面" (v "改动"))))))

def freeze : E → E
  | .field .now k => .field .frozen k
  | .un u a => .un u (freeze a)
  | .bin op l r => .bin op (freeze l) (freeze r)
  | .cond g y n => .cond (freeze g) (freeze y) (freeze n)
  | .bind k e b => .bind k (freeze e) (freeze b)
  | .fold k a xs z b => .fold k a (freeze xs) (freeze z) (freeze b)
  | .call k a => .call k (freeze a)
  | x => x

def secret : E :=
  let a := v "核身份"
  let now := current a
  let changes :=
    flat "核身份" entities textT
      (E.bind "结果身份" now
        (((v "结果身份").eq (freeze now)).cond (E.empty .seq textT)
          (fields [text a, text (v "结果身份")])))
  E.bind "私报" changes
    ((empty (v "私报")).cond (E.empty .seq msgT)
      (E.one .seq (msg author "身份变化" (v "私报"))))

/-- F4 只连接跨消息的公开结果。盘面内部已有组界，封锁说明与盘格是同一事实。
    发生公告、参数回执和私报不参与分组，标记不携带步号或来源。 -/
def resultKinds := ["盘面", "揭示", "主人公死亡", "失败"]

def simultaneous (ms : E) : E :=
  let m := v "公开结果"
  let results := keep "公开结果" ms msgT
    (both (m.first.eq seats) ((klist "文本" resultKinds).has m.second.first))
  let kinds := collect "组员" (v "本批结果") textT (v "组员").second.first
  E.bind "本批结果" results
    ((lt (.n 1) (unique (v "本批结果")).size).cond
      (.one .seq (msg seats "同时" kinds)) (.empty .seq msgT))

def publish : E :=
  let ms := v "原消息"
  let last := anyOf "消息" ms ((klist "文本" ["C推理", "事件", "终局"]).has (v "消息").second.first)
  E.bind "差分" (expr "F4.差分")
    (E.bind "发布列" (last.cond (ms.cat (v "差分")) ((v "差分").cat ms))
      (((simultaneous (v "发布列")).cat (v "发布列")).cat (expr "F4.身份变化")))

def firstView : Library :=
  [pureDef "F4.公开规则" (seqT textT)
      (collect "条" rules textT (ruleTitle (v "条"))),
    pureDef "F4.公开身份" (seqT roleT)
      (collect "身份" identities roleT (idName (v "身份"))),
    pureDef "F4.公开事件" (seqT textT)
      (collect "事件" incidents textT (incidentTitle (v "事件"))),
    pureDef "F4.公开日历" (seqT (Ty.nat.pair (textT.pair textT)))
      (collect "日历" calendar (Ty.nat.pair (textT.pair textT))
        ((v "日历").first.pair ((dayTitle (v "日历")).pair (dayNote (v "日历"))))),
    { key := "F4.秘密许可", arg := "席位", input := seatT, output := Ty.bit, body := author.has (v "席位") }]

def library : Library :=
  [pureDef "F4.身份变化" (seqT msgT) secret, pureDef "F4.差分" (seqT msgT) delta,
      pureDef "F4.冻结" (seqT rowT) (panel View.frozen),
      pureDef "F4.当前" (seqT rowT) (panel View.now)] ++
    firstView

end Rule.History
