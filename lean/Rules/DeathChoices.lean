import Rules.Dusk

/-! 同批选择的通用有序积。每项的席位、参数、结果同处一个积。
    标签只投影席位与参数，选后在原盘按整标签回查，结果无须解析命令。 -/
namespace Rule.Joint
open Casting Deal
def seatList := seqT seatT
def strings := seqT textT
def part (t : Ty) := Ty.pair (.pair seatList strings) t
def row (t : Ty) := seqT (part t)
def tableT (t : Ty) := seqT (row t)
def partOf (who args payload : E) := (who.pair args).pair payload
def choice (who args payload : E) := partOf (.one .seq who) args payload
def sure (payload : E) := partOf (.empty .seq seatT) (.empty .seq textT) payload
def options (xs : E) := E.one .seq xs
def single (payload : E) := options (.one .seq (sure payload))

def group (t : Ty) (flag xs : E) :=
  E.cond flag (options xs) (.empty .seq (row t))
def optionalEmpty (xs fallback : E) :=
  E.bind "参数列" xs (.cond (empty (v "参数列")) (.one .seq fallback) (v "参数列"))

def product (t : Ty) (factors : E) :=
  let append := (v "旧行").cat (.one .seq (v "本项"))
  let expanded := flat "旧行" (v "备选积") (row t)
    (collect "本项" (v "本因子") (row t) append)
  E.fold "本因子" "备选积" factors (.one .seq (.empty .seq (part t))) expanded

def audience (t : Ty) (table : E) :=
  let first := get (nth table) (.empty .seq (part t))
  keep "共同席" seats seatT (anyOf "权属" first ((v "权属").first.first.has (v "共同席")))
def tag (name : String) (selection : E) :=
  let a := v "标签列"
  let who := collect "标席" a.first.first textT (text (v "标席"))
  let labels := flat "标签列" selection textT
    (.cond (empty who) (.empty .seq textT) (who.cat (a.first.second.cat (Death.words [";"]))))
  (txt name).pair labels
def menu (name : String) (table : E) :=
  collect "整行" table Round.optionT (tag name (v "整行"))
def selected (t : Ty) (name : String) (table label : E) :=
  let pick := keep "原选项" table (row t) ((tag name (v "原选项")).eq label)
  get (nth pick) (.empty .seq (part t))
def first (t : Ty) (table : E) := get (nth table) (.empty .seq (part t))
def receipts (selection : E) :=
  let a := v "确认人"
  flat "确认人" selection msgT
    (.cond (empty a.first.first) (.empty .seq msgT)
      (.one .seq (msg a.first.first "选择" a.first.second)))
def payloads (t : Ty) (selection : E) :=
  collect "取参数" selection t (v "取参数").second

end Rule.Joint
