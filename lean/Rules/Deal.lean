import Rules.DealMove
namespace Rule.Deal

def roots : Library := moveRoots ++ labelRoots ++ actionRoots ++ placeRoots ++ giveRoots ++ restoreRoots
def library : Library := roots ++ Casting.library

end Rule.Deal
