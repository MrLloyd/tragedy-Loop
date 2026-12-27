import Inverse.Session
import Inverse.Normalize
open Inverse

example (a : Audience) (h key : String) (starts : List String) :
    (∃ d, key ∈ keys (stage a h starts d)) ↔ Solution a h key :=
  solve_exact starts

#print axioms decode_encode
#print axioms layers_iff
#print axioms solve_exact
#print axioms persists
#print axioms unique_keys
#print axioms history_congr
#print axioms silent_record

open Inverse.Incremental

example {a : Audience} {ws : List String} (c : Cache a ws) (h key : String) (d : Nat)
    (hd : c.depth ≤ d) :
    key ∈ keys (atStage c h d).2 ↔ key ∈ keys (stage a h ws d) :=
  atStage_iff c h key hd

example {a : Audience} {ws : List String} (c : Cache a ws) (h key : String) :
    (∃ d, c.depth ≤ d ∧ key ∈ keys (atStage c h d).2) ↔ Solution a h key :=
  atStage_exact c h key

#print axioms initial
#print axioms visit_preserves
#print axioms visit_reads
#print axioms resume_preserves
#print axioms resume_reads
#print axioms root_iff
#print axioms bump
#print axioms query_stage
#print axioms query_exact
#print axioms atStage_depth
#print axioms atStage_iff
#print axioms atStage_exact
#print axioms Session.create_iff
#print axioms Session.advance_iff

#print axioms Opening.day_iff
#print axioms Opening.title_ignored
#print axioms Opening.limit_forms
#print axioms OpeningProof.verify_sound
#print axioms OpeningProof.page_iff
#print axioms OpeningProof.combined_exact
#print axioms OpeningProof.projected_exact
#print axioms Opening.default_page
#print axioms Opening.query_exact

-- 默认首盘的结构覆盖及真实执行入口，不引入原始对角线。
#print axioms Opening.board_valid
#print axioms Opening.roster_nodup
#print axioms Opening.rosters_iff
#print axioms Opening.schedule_iff
#print axioms Opening.options_iff
#print axioms Opening.openingPaths_iff
#print axioms Cutoff.first_reach
#print axioms Cutoff.projected_trim_iff
#print axioms Cutoff.projected_hands_iff
#print axioms Cutoff.ends_normalized
#print axioms Cutoff.restore_length
#print axioms Cutoff.cut_restore
#print axioms HermitCasting.retune_valid_iff
#print axioms HermitCasting.retune_key
#print axioms HermitCasting.retune_eval
#print axioms OpeningReads.node_eval_eq
#print axioms PlanCoverage.plans_iff
#print axioms PlanCoverage.total
#print axioms PlanCoverage.eligible_iff
#print axioms CastingPlan.block_length
#print axioms CastingPlan.unrank_iff
#print axioms CastingPlan.unrank_success
#print axioms CastingPlan.variants_length
#print axioms CastingPlan.variant_count_eq
#print axioms CastingPlan.selects_iff
#print axioms CastingPlan.combination_index
#print axioms CastingPlan.get_iff
#print axioms CastingPlan.get_total
#print axioms Opening.calendar_iff
#print axioms Opening.configuration_iff
#print axioms Opening.constructed_iff
#print axioms Opening.page_spec
#print axioms Opening.all_pages
#print axioms Opening.width_iff
#print axioms Opening.run_structural_iff
#print axioms Opening.run_rules_iff
#print axioms Opening.run_exact_of_normalize
#print axioms Opening.emitted_sound
#print axioms Opening.direct_exact_iff
#print axioms Swap.validate_eq
#print axioms Swap.parse_eq
#print axioms Swap.slot_eval_eq
#print axioms CastingPlan.plans_eq
#print axioms ViewCache.check_eq
#print axioms SharedChecks.initRow_eq
#print axioms SharedChecks.scanPage_eq
#print axioms Opening.shared_eq
#print axioms Opening.runQuery_eq

-- 原制作与首次复原。文本协议条件出现在定理签名中，不作为全局公理。
#print axioms Opening.Wire.messages_roundtrip
#print axioms Opening.Wire.read_fields
#print axioms Opening.Wire.columns
#print axioms Opening.Wire.paths
#print axioms Opening.Wire.ends
#print axioms Hand.on_restore
#print axioms Hand.occurred_iff
#print axioms Hand.source
#print axioms Hand.cut_restore
#print axioms Opening.first_witness
#print axioms Opening.projected_first_iff
#print axioms Opening.normalize_separates
#print axioms Opening.normalize_first_iff
#print axioms RecoverPath.path_shape
#print axioms RecoverPath.path_member
#print axioms Opening.FirstWitness.length
#print axioms Opening.FirstWitness.launch
#print axioms Opening.launch_count
#print axioms Opening.projected_launch_iff
#print axioms HermitCasting.blank_valid_iff
#print axioms Retune.step_sim
#print axioms Retune.opening_restore
#print axioms Retune.retune_restore
#print axioms Opening.substitute_key
#print axioms Opening.substitute_valid
#print axioms Opening.substitute_replay
#print axioms Opening.FirstWitness.match_substitute
#print axioms RecoverPlan.recover
#print axioms RecoverPlan.in_plans
#print axioms RecoverPlan.ordinary_assignment
#print axioms RecoverPlan.copied
#print axioms RecoverPlan.select_regular
#print axioms RecoverPlan.final_key
#print axioms RecoverPlan.cover_plus
#print axioms RecoverDay.from_valid
#print axioms RecoverDay.public_calendar
#print axioms RecoverDay.picks
#print axioms Opening.FirstWitness.initial_fields
#print axioms Opening.FirstWitness.recover
#print axioms Opening.assignment
#print axioms Opening.rebuild
#print axioms Opening.FirstWitness.build
#print axioms Opening.FirstWitness.by_rules_of_ordered
#print axioms Opening.candidate_on_page
#print axioms scriptKey_perm
#print axioms Opening.family_permutation
#print axioms Opening.calendar_permutation
