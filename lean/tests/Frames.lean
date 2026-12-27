import Model.Frames
open Forward
def first : Frozen := ⟨7,"MC.E8",{},[],[],[.incident .event],[.event "MC.E8" "愚者" ""],[],[]⟩
#guard Frame.after first [(.phase (.death ["关键人物"]))] [] == [.run (.phase (.death ["关键人物"])),.tail first]
#guard Frame.resume true (.tail first) == ([.resumeAt first],[])
#guard Frame.resume true (.resumeAt first) == ([],[⟨"中断",["MC.E8"]⟩])
#guard Frame.resume false (.resumeAt first) == ([.run (.incident .event)],[])
#guard (Frame.resume true (.tail {first with remaining := []})).2 == first.completion.map Completion.record
#guard (Frame.resume true (.completed first)).2 == []
#guard (Frame.execute default {} {} [7] (.submit first)).toOption.isNone
#guard (takeDue ⟨1,1,"日末"⟩ [⟨⟨1,1,"日末"⟩,1,⟨"主死",[]⟩⟩,⟨⟨2,1,"轮初"⟩,2,⟨"希望",[]⟩⟩]).2.length == 1
