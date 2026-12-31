import Protagonist.ModuleDeltaLines

/-! F4 实际盘面的列项分解。公开行按首字段区分，按完整键还原。
    不依赖右侧拼接表达给出的类型标签。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space.Cost
open Joint.ModuleSupport.Delta (Coord Grid words table)
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Rule.History in
def panelParts : Rule.View → List E :=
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


theorem parts_eq (w : Rule.View) :
    History.panel w = (panelParts w).foldr E.cat (E.empty .seq History.rowT) := rfl

def headOnly (allowed : List String) (e : E) :=
  ∀ {lib s env out k v}, eval lib s env e = .ok out →
    Has (ModuleSupport.Delta.cell (k,v)) out → ∃ h ∈ allowed, k.head? = some h

theorem head_nil {allowed ty} : headOnly allowed (.empty .seq ty) := by
  intro _ _ _ _ _ _ read member
  rw [E.empty,eval.eq_1] at read
  cases read
  obtain ⟨_,_,_,eq,mem⟩ := member
  cases eq;contradiction

theorem head_cat {allowed a b} (l : headOnly allowed a) (r : headOnly allowed b) :
    headOnly allowed (a.cat b) := by
  intro _ _ _ _ _ _ read member
  rcases Agree.from_cat read member with ⟨_,p,m⟩ | ⟨_,p,m⟩
  · exact l p m
  · exact r p m

theorem head_cond {allowed g a b} (l : headOnly allowed a) (r : headOnly allowed b) :
    headOnly allowed (.cond g a b) := by
  intro _ _ _ _ _ _ read member
  rcases Event.Bound.cond_result read with p|p
  · exact l p member
  · exact r p member

theorem head_flat {allowed name src ty body} (valid : headOnly allowed body) :
    headOnly allowed (flat name src ty body) := by
  intro _ _ _ _ _ _ read member
  obtain ⟨_,_,_,_,rfl,_,back⟩ := flat_trace read
  obtain ⟨_,_,_,eq,m⟩ := member
  cases eq
  obtain ⟨_,_,_,⟨_,_,_,piece⟩,hit⟩ := back _ m
  exact valid piece ⟨_,_,_,rfl,hit⟩

theorem first_word {lib s env hd tail key word}
    (code : eval lib s env hd = .ok (.key "文本" word))
    (read : eval lib s env ((E.one .seq hd).cat tail) = .ok (words key)) :
    key.head? = some word := by
  rw [E.cat,eval.eq_5,E.one,eval.eq_4,code] at read
  obtain ⟨_,h,z⟩ := ok_bind read
  cases h
  obtain ⟨v,_,eq⟩ := ok_bind z
  cases v <;> try contradiction
  cases key with
  | nil => cases eq
  | cons h t =>
    have first := congrArg List.head? (V.many.inj (Except.ok.inj eq)).2.2
    exact congrArg some (V.key.inj (Option.some.inj first)).2.symm

theorem head_literal {allowed h tail extra} (ok : h ∈ allowed) :
    headOnly allowed (.one .seq (.pair ((E.one .seq (txt h)).cat tail) extra)) := by
  intro lib s env out k v read member
  obtain ⟨_,_,p,_,eq⟩ := Agree.pair_run (Agree.one_run read member)
  cases eq
  have code : eval lib s env (txt h) = .ok (.key "文本" h) := by rw [txt,E.key,eval.eq_1]; rfl
  exact ⟨h,ok,first_word code p⟩

theorem head_if {allowed test h j tail extra} (ok : h ∈ allowed) (yes : j ∈ allowed) :
    headOnly allowed (.one .seq (.pair ((E.one .seq (.cond test (txt h) (txt j))).cat tail) extra)) := by
  intro lib s env out k v read member
  obtain ⟨_,_,p,_,eq⟩ := Agree.pair_run (Agree.one_run read member)
  cases eq
  have part := p
  rw [E.cat,eval.eq_5,E.one,eval.eq_4] at part
  obtain ⟨_,r,_⟩ := ok_bind part
  obtain ⟨_,code,_⟩ := ok_bind r
  rcases Event.Bound.cond_result code with a|a
  · rw [txt,E.key,eval.eq_1] at a
    cases a
    exact ⟨h,ok,first_word code p⟩
  · rw [txt,E.key,eval.eq_1] at a
    cases a
    exact ⟨j,yes,first_word code p⟩

def otherHeads := ["队长","领地","槽","世界","角色","实物","放置","已用","除外","附着","封锁","标志"]

theorem rest_names (w : Rule.View) :
    headOnly otherHeads (((panelParts w).drop 3).foldr E.cat (E.empty .seq History.rowT)) := by
  simp only [panelParts,List.drop_succ_cons,List.drop_zero,List.foldr,List.map,
    History.whenSome,History.cell,Deal.fields]
  repeat' first | apply head_cat | apply head_nil | apply head_cond | apply head_flat |
    apply head_literal | apply head_if | decide

theorem panel_rest {lib snap env w kind ty} {xs : Grid}
    (rest : eval lib snap env (((panelParts w).drop 3).foldr E.cat (E.empty .seq History.rowT)) =
      .ok (.many kind ty (xs.map ModuleSupport.Delta.cell))) :
    ∀ k v, (k,v) ∈ xs → k.head? ∉ [some "日",some "轮",some "阶段"] := by
  intro k v item
  obtain ⟨h,valid,first⟩ := rest_names w rest (k:=k) (v:=v)
    ⟨_,_,_,rfl,List.mem_map_of_mem item⟩
  rw [first]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Option.some.injEq]
  rintro (rfl|rfl|rfl) <;> revert valid <;> decide

end Joint.Plot
