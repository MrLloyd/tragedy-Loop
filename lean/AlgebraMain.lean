import Rules.Round
import Rules.Driver
def main : IO Unit := Rule.Driver.serve Rule.Round.program Rule.Round.extra Rule.Round.policy
