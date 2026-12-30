import Protagonist.Search

namespace Joint.Init
open Lean Rule Machine

/-- 相对调用树。每个构造子止于最后一个实际访问的槽。
    制作成功保留整行，初见不合也保留完整初态。 -/
inductive Trace where
  | syntaxError (why : String)
  | invalid (j : Json) (why : String)
  | failed (j : Json) (row : Row) (why : String)
  | tested (j : Json) (row : Row) (root : State) (agrees : Bool)

def compute (q : Query) (w : String) : Trace :=
  match Json.parse w with
  | .error e => .syntaxError e
  | .ok j =>
    match Casting.parse j with
    | .error e => .invalid j e
    | .ok row =>
      match Flow.beginGame Round.program Round.extra j with
      | .error e => .failed j row e
      | .ok s => .tested j row s (q.agrees j s)

/-- 外层是原串解析，内层是 begin? 的完整返回。 -/
def Trace.result : Trace → Except String (Json × Except String (Option State))
  | .syntaxError e => .error e
  | .invalid j _ => .ok (j,.ok none)
  | .failed j _ e => .ok (j,.error e)
  | .tested j _ s a => .ok (j,.ok (if a then some s else none))

theorem compute_eq (q : Query) (w : String) :
    (compute q w).result = (Json.parse w).map (fun j => (j,begin? q j)) := by
  unfold compute
  cases Json.parse w with
  | error => rfl
  | ok j =>
    cases c : Casting.parse j with
    | error => simp [Trace.result,Except.map,begin?,c]; rfl
    | ok row =>
      cases f : Flow.beginGame Round.program Round.extra j with
      | error => simp [Trace.result,Except.map,begin?,c,f,Except.isOk,Except.toBool,Bind.bind,Except.bind]
      | ok s =>
        cases a : q.agrees j s <;>
          simp [Trace.result,Except.map,begin?,c,f,a,Except.isOk,Except.toBool,Bind.bind,Except.bind,pure,Except.pure]

structure Entry (q : Query) where
  writing : String
  tree : Trace
  correct : tree = compute q writing

def lookup {q : Query} (w : String) : List (Entry q) → Option {t // t = compute q w}
  | [] => none
  | e :: es =>
    if h : e.writing = w then some ⟨e.tree,h ▸ e.correct⟩ else lookup w es

/-- 增量在表头。命中不另加条目，未中只构造一次完整树。 -/
def fetch {q : Query} (w : String) (es : List (Entry q)) :
    {t // t = compute q w} × List (Entry q) :=
  match lookup w es with
  | some t => (t,es)
  | none =>
    let t := compute q w
    (⟨t,rfl⟩,⟨w,t,rfl⟩ :: es)

theorem fetch_eq {q : Query} (w : String) (es : List (Entry q)) :
    (fetch w es).1.val.result = (Json.parse w).map (fun j => (j,begin? q j)) := by
  rw [(fetch w es).1.property,compute_eq]

theorem retained {q : Query} (w v : String) (es : List (Entry q)) :
    (v = w ∨ (lookup v es).isSome) → (lookup v (fetch w es).2).isSome := by
  unfold fetch
  cases h : lookup w es with
  | some t =>
    rintro (rfl | old)
    · simp [h]
    · exact old
  | none =>
    by_cases e : w = v
    · simp [lookup,e]
    · simp [lookup,e,Ne.symm e]

end Joint.Init

namespace Joint.Init

theorem stable {prev q : Query} (ext : q.extendsOld prev = true) (w : String) :
    compute prev w = compute q w := by
  simp only [Query.extendsOld,Bool.and_eq_true,decide_eq_true_eq] at ext
  obtain ⟨⟨⟨⟨_,hdr⟩,_⟩,seats⟩,_⟩ := ext
  have e : prev.agrees = q.agrees := by funext j s; simp only [Query.agrees,hdr,seats]
  unfold compute
  rw [e]

def carry {prev q : Query} (ext : q.extendsOld prev = true) (x : Entry prev) : Entry q :=
  ⟨x.writing,x.tree,x.correct.trans (stable ext _)⟩

theorem carried {prev q : Query} (ext : q.extendsOld prev = true) (es : List (Entry prev))
    (w : String) : (lookup w (es.map (carry ext))).isSome = (lookup w es).isSome := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    by_cases e : x.writing = w <;> simp [lookup,carry,e,ih]

end Joint.Init
