namespace Forward

/-- G2 同批直接指定，保留各来源的请求。 -/
structure Move where
  source : String
  card : String
  dest : String
  deriving Repr, DecidableEq

def compatible (moves : List Move) : Bool :=
  moves.all fun a => moves.all fun b => a.card != b.card || a.dest == b.dest

end Forward
