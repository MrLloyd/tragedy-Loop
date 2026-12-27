import Calculus.Collections
open Lean
namespace Rule

structure Book where
  schema : Schema
  point : Nat
  library : Library
  deriving ToJson, FromJson, Repr, DecidableEq

def Book.audit (b : Book) : Result Unit :=
  if (b.schema.map Field.name).Nodup then check b.schema b.point b.library
  else .error "字段名重复"

theorem audit_sound {b : Book} (h : b.audit = .ok ()) :
    (b.schema.map Field.name).Nodup ∧ Closed b.schema b.point b.library ∧
    (b.library.map Formula.key).Nodup := by
  unfold Book.audit at h
  split at h
  · exact ⟨by assumption, check_sound h, distinct (check_sound h)⟩
  · contradiction

def Book.obligations (b : Book) :=
  b.library.flatMap fun d =>
    ["值域及可达输入", "逐项来源", "运行见证或不可达", "受众及差分", "可达保持", "生成进展", "自动下降", "有效路径下降"].map
      fun tag => d.key ++ "/" ++ tag

/-- 导出只用于审阅。逐键重新编码校验，拒绝附带解释字段、别名与未知构造子。 -/
def decode (source : String) (j : Json) : Result Book :=
  match fromJson? j with
  | .error e => .error (source ++ " 解码 " ++ e)
  | .ok b =>
    if toJson (b : Book) != j then .error (source ++ " 非规范编码")
    else match b.audit with
      | .error e => .error e
      | .ok _ => .ok b

theorem decoded_checked {s j b} (h : decode s j = .ok b) : b.audit = .ok () := by
  unfold decode at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  · cases h; assumption

/-- 程序只可安装由入口数据列出的写入。被调用的表达只返回值。 -/
structure Write where
  field : String
  root : String
  deriving DecidableEq, ToJson, FromJson, Repr

def writeCheck (b : Book) (w : Write) : Result Unit :=
  match locate w.root b.library with
  | none => .error (w.root ++ " 无写入式")
  | some (d,_) =>
    if allow b.schema b.point w.field = some d.output then .ok ()
    else .error (w.root ++ " 越权写 " ++ w.field)

theorem writeCheck_sound {b w} (h : writeCheck b w = .ok ()) :
    ∃ d tail, locate w.root b.library = some (d,tail) ∧
    allow b.schema b.point w.field = some d.output := by
  unfold writeCheck at h
  split at h
  · contradiction
  split at h
  · exact ⟨_,_,by assumption,by assumption⟩
  · contradiction

def Book.commit (b : Book) (s : Snapshot) (ws : List Write) (arg : V) : Result Snapshot := do
  b.audit
  let patch ← ws.mapM fun w => do
    writeCheck b w
    let v ← query b.schema b.point b.library s w.root arg
    pure (w.field,v)
  install b.schema b.point s patch
end Rule
