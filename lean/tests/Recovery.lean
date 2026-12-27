import Model.Recovery
open Forward

def repeatPlay (c : Card) (z : Zone) : Option Zone := do
  if z != .hand then none else recover 0 c (.revealed "医院")

def ban : Card := ⟨.hero 0,"禁止密谋",1,by decide⟩
#guard (repeatPlay ban .hand >>= repeatPlay ban) == some .hand
#guard recover 0 ⟨.hero 0,"禁止移动",1,by decide⟩ (.revealed "医院") == some .used
#guard recover 1 ⟨.hero 1,"希望+1",1,by decide⟩ .hand == some .excluded
#guard recover 2 ⟨.hero 2,"希望+1",1,by decide⟩ (.revealed "神社") == some .hand
