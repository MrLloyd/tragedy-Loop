import HistoryRules.WireCheck
import HistoryRules.Optional
open HistoryRules Inverse Inverse.Incremental

#print axioms HistoryRules.Frame.eval_eq
#print axioms HistoryRules.related_step
#print axioms HistoryRules.related_back
#print axioms HistoryRules.related_view
#print axioms HistoryRules.Delta.eval_views
#print axioms HistoryRules.Delta.input_eq
#print axioms HistoryRules.Delta.get_eq
#print axioms HistoryRules.Delta.publish_eq
#print axioms HistoryRules.MemoRead.get_eq
#print axioms HistoryRules.memoStep_eq
#print axioms HistoryRules.memoDispatch_eq
#print axioms HistoryRules.uniqueNext_eq
#print axioms HistoryRules.follow_ok
#print axioms HistoryRules.ordered_perm
#print axioms HistoryRules.scan_subset
#print axioms HistoryRules.scan_full
#print axioms HistoryRules.tryTwo_ok
#print axioms HistoryRules.chooseTwo_ok
#print axioms HistoryRules.lastCheck_iff
#print axioms HistoryRules.lastCheck_error_iff
#print axioms HistoryRules.suggest_legal
#print axioms HistoryRules.probe_valid
#print axioms HistoryRules.walk_ok
#print axioms HistoryRules.route_ok
#print axioms HistoryRules.reuse_ok
#print axioms HistoryRules.run_reads
#print axioms HistoryRules.run_future
#print axioms HistoryRules.window_iff
#print axioms HistoryRules.search_iff
#print axioms HistoryRules.start_iff
#print axioms HistoryRules.continue_iff
#print axioms HistoryRules.exact_future
#print axioms HistoryRules.exact_solution
#print axioms HistoryRules.Wire.ask_ok
#print axioms HistoryRules.Wire.pair_ok
#print axioms HistoryRules.Wire.reply_keys
#print axioms HistoryRules.Wire.request_ok

example {a : Audience} {ws} (c : Cache a ws) (h key : String) :
    (∃ d, c.depth ≤ d ∧ key ∈ keys (searchAt worker c h d).hits) ↔ Solution a h key :=
  HistoryRules.exact_solution c h key

example {a : Audience} {ws} (c : Cache a ws) (h v k : String) {d : Nat} (hd : c.depth ≤ d) (q : Nat) :
    covered q v k (searchAt worker c h d).cache.jobs ↔
    (∃ n, n ≤ d ∧ ∃ i, n+i ≤ d+q ∧ found (cell a v n i) k) ∨
    ∃ w ∈ ws, ∃ i, i ≤ d+q ∧ found (cell a v (encode w) i) k :=
  exact_future c h hd q v k
