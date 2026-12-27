import Rules.Flow
namespace Rule.Round
open Casting Deal
def optionT := Ty.pair textT (seqT textT)
def deathT := Ty.pair .nat (.opt cardT)
def initial : Row := [
  ("winners",.many .seq seatT []),("demands",.many .seq textT []),("soldier",.b false),("revived",.many .seq cardT []),("eventActors",.many .seq cardT []),
  ("virtual",.many .seq locT []),("serial",.n 0),("tailSegments",.many .seq textT []),
  ("deathRequests",.many .bag deathT []),("actualDeaths",.many .seq cardT []),
  ("frozenDeath",.pair (.many .set cardT []) (.pair (.many .bag cardT []) (.b false))),
  ("deathOrigins",.many .seq (.pair cardT (.pair roleT (.pair .bit .bit))) []),
  ("moves",.many .seq locT []),("adds",.many .seq countT []),("removes",.many .seq countT []),
  ("ignored",.many .seq placeT []),("used",.many .seq .nat []),("sources",.many .seq .nat []),
  ("completed",.many .seq (seqT textT) []),("raises",.b false),("firstHit",.b false),
  ("occurred",.many .seq .nat []),("inLoop",.many .seq .nat []),("world",.b false)]
def layout : Layout := initial.map fun (k,x) => (k,x.ty)
end Rule.Round
