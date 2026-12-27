import Finite.Review
import Finite.Visits
import Finite.Preservation

open Rule Rule.Retry

namespace RetryTests

private def checkCase (ok : Bool) (caseName : String) : IO Unit := do
  unless ok do throw (IO.userError caseName)

def key (who a target : String) (mode := "通常") (arg := "1") : V :=
  .pair (.key "席" who) (.pair (.key "卡" a) (.pair (.n 1) (.pair (.key "模式" mode)
      (.pair (.many .seq (.key "目标") [.key "目标" target])
             (.many .seq (.key "参数") [.key "参数" arg])))))

def a := key "0" "从者" "甲"
def b := key "0" "从者" "乙"

def condition (loop day count : Nat) (permitted : Bool) : V :=
  .pair (.n loop) (.pair (.n day) (.pair (.key "阶段" "6") (.pair (.n count) (.b permitted))))

def ct := conditionTy (.pair .nat .bit)

def snapshot (m : String) (p : Point) (h : List Record) (reason : String) : Snapshot :=
  ⟨[("m",.key "模组" m), ("当前条件",point p)], [],
    h.map (fun r => [("历史条件及拒绝",row requestTy r), ("拒绝原因",.key "私密原因" reason)]), []⟩

def run (m : String) (p : Point) (h : List Record) (i : Intent) (expected : Bool)
    (caseName : String) : IO Unit := do
  let c : Context := ⟨m == "WM", p⟩
  let schema := policySchema 6 requestTy ct
  let lib := policy requestTy ct
  let s := snapshot m p h "必定"
  let s' := snapshot m p h "普通"
  checkCase (restrict schema 6 s == restrict schema 6 s') (caseName ++ " 泄露原因")
  for inputState in [s,s'] do
    match query schema 6 lib inputState (review requestTy ct).key (encodeIntent requestTy i) with
    | .error e => throw (IO.userError (caseName ++ " " ++ e))
    | .ok out =>
      checkCase (out == V.b expected && keep c h i == expected) caseName

def menus : IO Unit := do
  let p : Point := ⟨0,condition 1 1 6 true⟩
  let h : List Record := [⟨p,some a⟩,⟨p,none⟩,⟨p,some b⟩]
  for m in ["FS","BTX","BTX+","MZ","MC","HSA","AHR","LL"] do
    run m p [] (ask a) true (m ++ " 首次")
    run m p (h.take 1) (ask b) true (m ++ " 异目标")
    run m p h (ask a) false (m ++ " 甲乙甲")
    run m p (h.take 0) (ask a) true (m ++ " 截回改选")
    run m p h (ask (key "0" "从者" "甲" "另一模式")) true (m ++ " 模式不同")
    run m p h (ask (key "0" "从者" "甲" "通常" "2")) true (m ++ " 参数不同")
    run m p h (ask (key "J" "从者" "甲")) true (m ++ " 请求方不同")
    let permitted := {p with facts := condition 1 1 6 false}
    run m p (h ++ [⟨permitted,none⟩,⟨p,none⟩]) (ask a) true (m ++ " 许可变化后复原")
    let next := {p with facts := condition 1 2 6 true}
    run m next (h ++ [⟨next, none⟩]) (ask a) true (m ++ " 换日")
  for count in [6,7,12] do
    let fact := condition 1 1 count true
    let log := (List.range 32).map (fun n => Record.mk ⟨n+1,fact⟩ (some a))
    for x in [0,1,28,29,30,31,32] do
      let q : Point := ⟨x,fact⟩
      let hs := log.take x
      run "WM" q hs (ask a) (x < 30) "WM 同条件重试"
      run "WM" q hs (ask b) true "WM 独立有效请求"
      for owner in ["0","J"] do
        let rise : Intent := ⟨true,some (key owner "学者" "本人" "单纯加槽")⟩
        run "WM" q hs rise (x < 30) "WM 双方纯主动升槽"
      run "WM" q hs fixed true "WM 响应、抽取和自动"
    let at30 : Point := ⟨30,fact⟩
    let at31 : Point := ⟨31,fact⟩
    let at32 : Point := ⟨32,fact⟩
    let forced := log.take 30 ++ [⟨at31,none⟩, ⟨at32,none⟩]
    run "WM" at32 forced (ask a) false "附带越界不能清空拒绝"
    run "WM" at32 forced fixed true "强制槽值到 32"
    run "WM" at30 (log.take 31 ++ [⟨at30,none⟩]) raiseOnly false "31→30 仍在界上"
    run "WM" ⟨29,fact⟩ (log.take 30 ++ [⟨⟨29,fact⟩,none⟩]) raiseOnly true "30→29 恢复"
    let next : Point := ⟨30,condition 2 1 count true⟩
    run "WM" next (log.take 30 ++ [⟨next,none⟩]) (ask a) true "跨轮独立声明重新开放"
    run "WM" next (log.take 30 ++ [⟨next,none⟩]) raiseOnly false "跨轮保持真实槽"
    run "WM" at30 (log.take 29 ++ [⟨at30,none⟩]) raiseOnly false "成功发动 29→30 后不再单纯升槽"

def mutations : IO Unit := do
  let c : Context := ⟨true, ⟨30,condition 1 1 7 true⟩⟩
  let h : List Record := [⟨c.now,some a⟩]
  let raw : List (Offer String) :=
    [⟨fixed,"结束"⟩,⟨ask a,"重试"⟩,⟨ask b,"独立"⟩,⟨raiseOnly,"升槽"⟩]
  let responses : List (Offer String) := [⟨fixed,"接受"⟩,⟨fixed,"拒绝"⟩]
  let expected := [Offer.mk fixed "结束",Offer.mk (ask b) "独立"]
  let .ok result := filtered [] ⟨[],[],[],[]⟩ requestTy ct c h raw
    | throw (IO.userError "统一求值失败")
  checkCase (result == expected && auditDomain c h raw result) "有效域"
  for wrong in [raw,expected.take 1,expected.drop 1,[]] do
    checkCase (!auditDomain c h raw wrong) "未检出删改标签"
  checkCase (!auditDomain c h responses (responses.take 1)) "未检出删除响应"
  let board : Nat := 30
  let original := (board, ["私信甲"], ["拒绝"], 1, ["到期"])
  for wrong in [(board, ["私信乙"], ["拒绝"], 1, ["到期"]),
                (board, ["私信甲"], [], 1, ["到期"]),
                (board, ["私信甲"], ["拒绝"], 0, ["到期"]),
                (board, ["私信甲"], ["拒绝"], 1, [])] do
    checkCase (!Retention.certificate original wrong) "未检出按末盘合并"

end RetryTests

def main : IO Unit := do
  RetryTests.menus
  RetryTests.mutations
  IO.println "九配置菜单、临界登记、分席截回、越界及删改负测通过。"

#print axioms Rule.Retry.query_exact
#print axioms Rule.Retry.filtered_exact
#print axioms Rule.Retry.visits_finite
#print axioms Rule.Retention.certificate_matches
#print axioms Rule.Retention.shrinking_terminates
#print axioms Rule.Lifetime.maximal_ends
#print axioms Rule.Lifetime.Counterexample.reject_rank
