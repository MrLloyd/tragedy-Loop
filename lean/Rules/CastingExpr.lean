import Rules.Constants
namespace Rule.Casting

/-! 所有缩写仅组装语法树。绑定名属于表达数据，展开后不保存函数。 -/
def v := E.var
def no := E.un .not
def neg (x y : E) := no (x.eq y)
def both (x y : E) := E.cond x y (.b false)
def either (x y : E) := E.cond x (.b true) y
def imp (x y : E) := E.cond x y (.b true)
def every (xs : List E) := xs.foldr both (.b true)
def someOf (xs : List E) := xs.foldr either (.b false)
def sub (x y : E) := E.bin .sub x y
def lt := E.bin .lt
def le := E.bin .le
def present := E.un .present
def get := E.bin .getD
def nth (xs : E) (i : Nat := 0) := E.bin .index xs (.n i)
def empty (xs : E) := xs.size.eq (.n 0)
def unique (xs : E) := E.un (.cast .seq) (.un (.cast .set) xs)
def distinctSeq (xs : E) := xs.size.eq (E.size (.un (.cast .set) xs))
def klist (sort : String) (items : List String) : E :=
  .lit (.many .seq (.key sort) (items.map (V.key sort)))
def expr (k : String) := E.call k (.b true)
def pureDef (k : String) (t : Ty) (body : E) : Formula := ⟨k,"_单位",.bit,t,body⟩
def acc (s : String) := v ("累计." ++ s)
def allOf (s : String) (xs test : E) :=
  E.fold s ("累计." ++ s) xs (.b true) (both (acc s) test)
def anyOf (s : String) (xs test : E) :=
  E.fold s ("累计." ++ s) xs (.b false) (either (acc s) test)
def flat (s : String) (xs : E) (t : Ty) (ys : E) :=
  E.fold s ("累计." ++ s) xs (.empty .seq t) ((acc s).cat ys)
def collect (s : String) (xs : E) (t : Ty) (y : E) :=
  flat s xs t (.one .seq y)
def keep (s : String) (xs : E) (t : Ty) (p : E) :=
  flat s xs t (.cond p (.one .seq (v s)) (.empty .seq t))
def inScope (xs : V) (t : Ty) :=
  keep "目录项" (.lit xs) t ((v "目录项").first.eq (f "m"))
def card := E.key "卡"
def role := E.key "身份"
def rule := E.key "规则"
def event := E.key "事件"
def txt := E.key "文本"
def moduleIs (s : String) := (f "m").eq (.key "模组" s)
def single (r : E) := r.pair (.lit (.null roleT))
def common := single (role "平民")
def ordinary (a : E) := no ((klist "卡" ["局外人","模仿犯"]).has a.first)
def owns (k : String) := (f "x").has (rule k)
def seen (a : String) := names.has (card a)
def rules := expr "F1.规则"
def identities := expr "F1.身份"
def incidents := expr "F1.事件"
def supplied := expr "F2.自带身份"
def baseCards := expr "F2.复制"
def commonCards := expr "F2.平民"
def contributionT := Ty.pair faceT sourceT
def contrib := expr "F2.贡献"
def chosen := expr "F2.所选"
def ruleId (r : E) := r.second.first
def isY (r : E) := r.second.second.first
def ruleTitle (r : E) := r.second.second.second.first
def ruleSlots (r : E) := r.second.second.second.second
def idName (r : E) := r.second.second.first
def idCap (r : E) := r.second.second.second.first
def idTraits (r : E) := r.second.second.second.second
def incidentId (r : E) := r.second.first
def incidentTitle (r : E) := r.second.second
def charStarts (a : E) := a.second.first
def charBans (a : E) := a.second.second.first
def charAttrs (a : E) := a.second.second.second.first
def charLimit (a : E) := a.second.second.second.second.first
def charGifts (a : E) := a.second.second.second.second.second

def catalog : Library :=
  [pureDef "F1.C" (seqT cardT)
    (.cond (seen "临时工") (.cat (.one .seq (card "临时工？")) names) names),
   pureDef "F1.A" (seqT cardT) (collect "制作卡" roster cardT (v "制作卡").first),
   pureDef "F1.规则" (seqT Constants.ruleRowT) (inScope Constants.rules Constants.ruleRowT),
   pureDef "F1.身份" (seqT Constants.identityT) (inScope Constants.identities Constants.identityT),
   pureDef "F1.事件" (seqT Constants.incidentT) (inScope Constants.incidents Constants.incidentT)]

/-- 复制读取分配时的原卡，不读十周年单点覆盖后的制作身份。 -/
def baseExpr : E :=
  let a := v "制作卡"
  let b := v "取原卡"
  let target := keep "取原卡" roster castT (E.eq (.un .just b.first) (ex "copy"))
  collect "制作卡" roster castT
    (.cond (a.first.eq (card "模仿犯"))
      (.pair a.first (get (nth target) a).second) a)

def roleExpr : E :=
  let a := v "复制后"
  let target := both (moduleIs "BTX+") ((ex "t").eq (.un .just a.first))
  collect "复制后" baseCards ordT
    (.pair a.first (.cond target (single (role "因果残片")) (get (castFace a) common)))

def contributionExpr : E :=
  let r := v "贡献规则"
  let x := v "贡献槽"
  let varying := both ((ruleId r).eq (rule "FS.R5")) (x.first.eq (single (role "暴徒")))
  flat "贡献规则" chosen contributionT
    (flat "贡献槽" (ruleSlots r) contributionT
      (.bind "贡献数" (.cond varying (get (ex "b") (.n 0)) x.second)
        (.cond (lt (.n 0) (v "贡献数"))
          (.one .seq (.pair x.first (.pair (ruleId r) (v "贡献数"))))
          (.empty .seq contributionT))))

def suppliedExpr : E :=
  let r := (v "原槽").first
  flat "原槽" contrib roleT
    (.cat (.one .seq r.first)
      (.cond (present r.second) (.one .seq (get r.second r.first)) (.empty .seq roleT)))

def slotExpr : E :=
  let face := v "面"
  let group := v "本面来源"
  let amount := v "合计"
  let i := v "限额项"
  let cap := E.fold "限额项" "现额" identities amount
    (.cond (both (no (present face.second)) ((idName i).eq face.first))
      (get (idCap i) amount) (v "现额"))
  let src := v "单来源"
  let split := flat "单来源" group slotT
    (.bin .replicate src.second (.pair face (.one .bag src)))
  let capped := E.bin .replicate (v "上限") (.pair face (.un (.cast .bag) group))
  let rows := flat "面" (unique (collect "条" contrib faceT (v "条").first)) slotT
    (.bind "本面来源" (collect "本面条" (keep "同面条" contrib contributionT
      ((v "同面条").first.eq face)) sourceT (v "本面条").second)
      (.bind "合计" (.fold "项" "计数" group (.n 0) (.bin .add (v "计数") (v "项").second))
        (.bind "上限" cap (.cond (lt (v "上限") amount) capped split))))
  let plus := E.one .seq (.pair (single (get (ex "added") (role "平民")))
    (.one .bag (.pair (rule "LL.R9") (.n 1))))
  .cat (.cond (present (ex "added")) plus (.empty .seq slotT)) rows

def assignment : Library :=
  [pureDef "F2.f₀" (seqT ordT) roleExpr,
   pureDef "F2.平民" (seqT cardT) (collect "平民项"
     (keep "原分配" baseCards castT ((castFace (v "原分配")).eq (.un .just common))) cardT
     (v "平民项").first),
   pureDef "F2.复制" (seqT castT) baseExpr,
   pureDef "F2.槽" (seqT slotT) slotExpr,
   pureDef "F2.自带身份" (seqT roleT) suppliedExpr,
   pureDef "F2.贡献" (seqT contributionT) contributionExpr,
   pureDef "F2.所选" (seqT Constants.ruleRowT)
     (keep "目录规则" rules Constants.ruleRowT (selected.has (ruleId (v "目录规则"))))]

end Rule.Casting
