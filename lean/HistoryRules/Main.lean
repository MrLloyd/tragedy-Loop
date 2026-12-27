import HistoryRules.Protocol

def main : IO Unit := HistoryRules.Wire.loop HistoryRules.Wire.request
