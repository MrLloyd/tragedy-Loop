import Rules.CastingWire
import Rules.CastingConditions
namespace Rule.Casting

def problemT := Ty.pair textT (.pair textT (.opt cardT))
def verdictT := Ty.opt problemT
def pass : E := .lit (.null problemT)
def problem (kind detail : E) (a : E := .lit (.null cardT)) : E :=
  .un .just (.pair kind (.pair detail a))

def missingCard : E :=
  let a := v "缺项卡"
  let absent := problem (txt "缺输入") (txt "") (.un .just a.first)
  let roleAbsent := both (neg a.first (card "模仿犯")) (no (present (castFace a)))
  let locationAbsent := both (neg a.first (card "手下")) (no (present (castOrigin a)))
  .fold "缺项卡" "缺项" roster pass
    (.cond (present (v "缺项")) (v "缺项") (.cond (either roleAbsent locationAbsent) absent pass))

def missingSource : E :=
  let a := v "待定卡"
  let absent := problem (txt "缺输入") (txt "槽来源") (.un .just a.first)
  let ambiguous := every [ordinary a, empty (castSources a), lt (.n 1) (sourceTypes a).size]
  .bind "槽表" slots (.fold "待定卡" "缺项" roster pass
    (.cond (present (v "缺项")) (v "缺项") (.cond ambiguous absent pass)))

/-- 按优先次序给出第一个问题，所有分支均不写盘、不发消息。 -/
def validators : List (String × E) :=
  [("F2.范围", .cond scopeOK pass (problem (txt "范围外") (txt ""))),
   ("F9.缺开关", .cond (both (no (moduleIs "LL")) (no (present (f "d"))))
     (problem (txt "缺输入") (txt "d")) pass),
   ("F2.缺附参", conditions.foldr (fun (k,needed) rest =>
     .cond (both needed (no (present (ex k)))) (problem (txt "缺输入") (txt k)) rest) pass),
   ("F2.缺角色", missingCard),
   ("F2.缺来源", .cond amountOK missingSource pass)] ++
  ([("F9.开关","F9",switchOK),
    ("F2.日轮","轮日", both (lt (.n 0) (f "loops")) (lt (.n 0) (f "days"))),
    ("F2.选择","Y/X",selectionOK),("F2.附参","附参",paramsOK),
    ("F2.日历","日历",calendarOK),("F2.获配","槽分配",allocationOK),
    ("F2.角色","角色约束",castOK)] : List (String × String × E)).map fun (k,field,test) =>
       (k,E.cond test pass (problem (txt "冲突") (txt field)))

def evidence : E :=
  .cond (present (v "未定"))
    (problem (txt "规则未定") (get (v "未定") (txt ""))) pass

def firstProblem (checks : List (String × E)) : E :=
  checks.foldr (fun (name,_) tail =>
    .bind "诊断" (expr name) (.cond (present (v "诊断")) (v "诊断") tail)) evidence

def library : Library :=
  [⟨"F2.Valid", "未定", .opt textT, verdictT, firstProblem validators⟩] ++
    validators.map (fun (k,e) => pureDef k verdictT e) ++ assignment ++ catalog

def book : Book := ⟨schema,0,library⟩

def compatibleRow (r : Row) : Bool :=
  r.map (fun (k,x) => (k,x.ty)) == layout && r.all (fun (_,x) => x.valid)

def diagnose (r : Row) (unresolved : Option String := none) : Result V :=
  if compatibleRow r then
    query schema 0 library ⟨r,[],[],[]⟩ "F2.Valid"
      ((unresolved.map fun s => V.just (.key "文本" s)).getD (.null textT))
  else .error "冲突 字段类型"

private def diagnostic : V → String
  | .just (.pair (.key _ code) (.pair (.key _ detail) card?)) =>
    let who := match card? with
      | .just (.key _ a) => a
      | _ => ""
    String.intercalate " " ([code,detail,who].filter (· != ""))
  | _ => "诊断码类型错误"

def renderProblem (x : V) : Result Unit :=
  if x = .null problemT then .ok () else .error (diagnostic x)

def validate (r : Row) : Result Unit := (diagnose r).bind renderProblem

/-- 制作谓词直接读取受审 F2 根表达的诊断值。 -/
def Valid (r : Row) : Prop :=
  compatibleRow r = true ∧
  query schema 0 library ⟨r,[],[],[]⟩ "F2.Valid" (.null textT) = .ok (.null problemT)

theorem render_iff (x : V) : renderProblem x = .ok () ↔ x = .null problemT := by
  simp [renderProblem]

theorem validate_iff (r : Row) : validate r = .ok () ↔ Valid r := by
  unfold validate diagnose Valid
  cases h : compatibleRow r with
  | false => simp [Bind.bind, Except.bind]
  | true =>
    change (query schema 0 library ⟨r,[],[],[]⟩ "F2.Valid" (.null textT)).bind renderProblem = .ok () ↔ _
    cases query schema 0 library ⟨r,[],[],[]⟩ "F2.Valid" (.null textT) <;>
      simp [Except.bind,render_iff]

def parse (j : Lean.Json) : Result Row := do
  let r ← decode j
  validate r
  return r

theorem parse_iff (j : Lean.Json) (r : Row) :
    parse j = .ok r ↔ decode j = .ok r ∧ validate r = .ok () := by
  cases h : decode j with
  | error => simp [parse,h,Bind.bind,Except.bind]
  | ok s =>
    cases hv : validate s with
    | error => simp [parse,h,hv,Bind.bind,Except.bind]; rintro rfl; simp [hv]
    | ok _ =>
      simp [parse,h,hv,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rintro rfl
      exact hv

theorem legal_iff (j : Lean.Json) (r : Row) :
    parse j = .ok r ↔ decode j = .ok r ∧ Valid r := by
  rw [parse_iff,validate_iff]

end Rule.Casting
