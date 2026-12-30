import Audit
import Checks41

set_option pp.proofs false
set_option pp.universes true
set_option pp.explicit true
#check @P29.Three.Unmatched
#print axioms P29.Three.Unmatched
#check @P29.Three.TwoLeft
#print axioms P29.Three.TwoLeft
#check @P29.Three.Narrow
#print axioms P29.Three.Narrow
#check @P29.Three.narrow_of_two
#print axioms P29.Three.narrow_of_two
#check @P29.Three.narrow_map
#print axioms P29.Three.narrow_map
#check @P29.Three.count_pos
#print axioms P29.Three.count_pos
#check @P29.Three.detect_edge
#print axioms P29.Three.detect_edge
#check @P29.Three.records_adj
#print axioms P29.Three.records_adj
#check @P29.Three.pair_adj
#print axioms P29.Three.pair_adj
#check @P29.Three.stable_pair_adj
#print axioms P29.Three.stable_pair_adj
#check @P29.Three.initial_color
#print axioms P29.Three.initial_color
#check @P29.Three.PrivatePins
#print axioms P29.Three.PrivatePins
#check @P29.Three.either_pairing
#print axioms P29.Three.either_pairing
#check @P29.Three.match_sizes
#print axioms P29.Three.match_sizes
#check @P29.Three.two_left_iff
#print axioms P29.Three.two_left_iff
#check @P29.Three.swap_color
#print axioms P29.Three.swap_color
#check @P29.Three.both_pairings
#print axioms P29.Three.both_pairings
#check @P29.Three.Control.V
#print axioms P29.Three.Control.V
#check @P29.Three.Control.matching
#print axioms P29.Three.Control.matching
#check @P29.Three.Control.tag
#print axioms P29.Three.Control.tag
#check @P29.Three.Control.records
#print axioms P29.Three.Control.records
#check @P29.Three.Control.stable
#print axioms P29.Three.Control.stable
#check @P29.Three.Control.bad
#print axioms P29.Three.Control.bad
#check @P29.Three.Control.bad_color
#print axioms P29.Three.Control.bad_color
#check @P29.Three.Control.bad_edge
#print axioms P29.Three.Control.bad_edge
#check @P29.Three.Control.count_bool
#print axioms P29.Three.Control.count_bool
#check @P29.Three.Control.two_cells
#print axioms P29.Three.Control.two_cells
#check @P29.Three.pickPair
#print axioms P29.Three.pickPair
#check @P29.Three.pick_sound
#print axioms P29.Three.pick_sound
#check @P29.Three.pick_complete
#print axioms P29.Three.pick_complete
#check @P29.Three.MapRow
#print axioms P29.Three.MapRow
#check @P29.Three.maskList
#print axioms P29.Three.maskList
#check @P29.Three.passes
#print axioms P29.Three.passes
#check @P29.Three.mem_mask
#print axioms P29.Three.mem_mask
#check @P29.Three.recover_bit
#print axioms P29.Three.recover_bit
#check @P29.Three.fourRows
#print axioms P29.Three.fourRows
#check @P29.Three.glue
#print axioms P29.Three.glue
#check @P29.Three.Checked
#print axioms P29.Three.Checked
#check @P29.Three.glue_checked
#print axioms P29.Three.glue_checked
#check @P29.Three.glue_four
#print axioms P29.Three.glue_four
#check @P29.Three.firstPair
#print axioms P29.Three.firstPair
#check @P29.Three.recover
#print axioms P29.Three.recover
#check @P29.Three.picked_returns
#print axioms P29.Three.picked_returns
#check @P29.Three.hit_returns
#print axioms P29.Three.hit_returns
#check @P29.Three.recover_sound
#print axioms P29.Three.recover_sound
#check @P29.Three.recover_iff
#print axioms P29.Three.recover_iff
#check @P29.Three.actualMap
#print axioms P29.Three.actualMap
#check @P29.Three.actualMap_iff
#print axioms P29.Three.actualMap_iff
#check @P29.Three.actualMap_sound
#print axioms P29.Three.actualMap_sound
#check @P29.Orbits.exact_numerator
#print axioms P29.Orbits.exact_numerator
#check @P29.Orbits.impossible_type
#print axioms P29.Orbits.impossible_type
#check @P29.Profiles.ActiveRow
#print axioms P29.Profiles.ActiveRow
#check @P29.Profiles.ActiveClass
#print axioms P29.Profiles.ActiveClass
#check @P29.Profiles.activeNumber
#print axioms P29.Profiles.activeNumber
#check @P29.Profiles.Codes
#print axioms P29.Profiles.Codes
#check @P29.Profiles.fromCodes
#print axioms P29.Profiles.fromCodes
#check @P29.Profiles.ordinaryClasses
#print axioms P29.Profiles.ordinaryClasses
#check @P29.Profiles.included_index
#print axioms P29.Profiles.included_index
#check @P29.Profiles.same_index_orbit
#print axioms P29.Profiles.same_index_orbit
#check @P29.Profiles.different_profiles
#print axioms P29.Profiles.different_profiles
#check @P29.Profiles.zero_row
#print axioms P29.Profiles.zero_row
#check @P29.Profiles.empty_tuple
#print axioms P29.Profiles.empty_tuple
#check @P29.Profiles.count_ordinary
#print axioms P29.Profiles.count_ordinary
#check @P29.Profiles.recovery_and_count
#print axioms P29.Profiles.recovery_and_count
#check @P29.Profiles.extend_at
#print axioms P29.Profiles.extend_at
#check @P29.Profiles.capacity_ext
#print axioms P29.Profiles.capacity_ext
#check @P29.Profiles.excessOf
#print axioms P29.Profiles.excessOf
#check @P29.Profiles.high_shape
#print axioms P29.Profiles.high_shape
#check @P29.Profiles.numerical_span
#print axioms P29.Profiles.numerical_span
#check @P29.Profiles.numerical_width
#print axioms P29.Profiles.numerical_width
#check @P29.Profiles.numerical_mass
#print axioms P29.Profiles.numerical_mass
#check @P29.Profiles.low
#print axioms P29.Profiles.low
#check @P29.Profiles.tail_small
#print axioms P29.Profiles.tail_small
#check @P29.Profiles.Short
#print axioms P29.Profiles.Short
#check @P29.Profiles.shortCode
#print axioms P29.Profiles.shortCode
#check @P29.Profiles.read_short
#print axioms P29.Profiles.read_short
#check @P29.Profiles.recover_low
#print axioms P29.Profiles.recover_low
#check @P29.Profiles.short_injective
#print axioms P29.Profiles.short_injective
#check @P29.Profiles.quadratic_list
#print axioms P29.Profiles.quadratic_list
#check @P29.Three.distinct_lists
#print axioms P29.Three.distinct_lists
#check @P29.Three.refined_cell
#print axioms P29.Three.refined_cell
#check @P29.Three.table_bound
#print axioms P29.Three.table_bound
#check @P29.Profiles.increasing
#print axioms P29.Profiles.increasing
#check @P29.Profiles.increasing_class
#print axioms P29.Profiles.increasing_class
#check @P29.Profiles.increasing_strict
#print axioms P29.Profiles.increasing_strict
#check @P29.Profiles.align_order
#print axioms P29.Profiles.align_order
#check @P29.Profiles.alignRows
#print axioms P29.Profiles.alignRows
#check @P29.Profiles.sorted_lift
#print axioms P29.Profiles.sorted_lift
#check @P29.Profiles.pointKey
#print axioms P29.Profiles.pointKey
#check @P29.Profiles.point_inj
#print axioms P29.Profiles.point_inj
#check @P29.Profiles.edgeKey
#print axioms P29.Profiles.edgeKey
#check @P29.Profiles.edge_inj
#print axioms P29.Profiles.edge_inj
#check @P29.Profiles.before
#print axioms P29.Profiles.before
#check @P29.Profiles.decBefore
#print axioms P29.Profiles.decBefore
#check @P29.Profiles.transBefore
#print axioms P29.Profiles.transBefore
#check @P29.Profiles.antiBefore
#print axioms P29.Profiles.antiBefore
#check @P29.Profiles.totalBefore
#print axioms P29.Profiles.totalBefore
#check @P29.Profiles.orderedEdges
#print axioms P29.Profiles.orderedEdges
#check @P29.Profiles.ordered_spec
#print axioms P29.Profiles.ordered_spec
#check @P29.Profiles.ordered_total
#print axioms P29.Profiles.ordered_total
#check @P29.Profiles.orderedNumber
#print axioms P29.Profiles.orderedNumber
#check @P29.Profiles.orderedCodes
#print axioms P29.Profiles.orderedCodes
#check @P29.Profiles.ordered_output
#print axioms P29.Profiles.ordered_output
#check @P29.Profiles.ordered_recovery
#print axioms P29.Profiles.ordered_recovery
#check @P29.Profiles.orderedActive
#print axioms P29.Profiles.orderedActive
#check @P29.Profiles.ordered_include
#print axioms P29.Profiles.ordered_include
#check @P29.Profiles.ordered_iso
#print axioms P29.Profiles.ordered_iso
#check @P29.DP.trimmed
#print axioms P29.DP.trimmed
#check @P29.DP.trimmed_exact
#print axioms P29.DP.trimmed_exact
#check @P29.DP.trimmed_target
#print axioms P29.DP.trimmed_target
#check @P29.Orbits.trimmed_K
#print axioms P29.Orbits.trimmed_K
#check @P29.Orbits.shape_bound
#print axioms P29.Orbits.shape_bound
#check @P29.Orbits.cycles_bound
#print axioms P29.Orbits.cycles_bound
#check @P29.Orbits.states_bound
#print axioms P29.Orbits.states_bound
#check @P29.Orbits.factors_bound
#print axioms P29.Orbits.factors_bound
#check @P29.Orbits.choices_bound
#print axioms P29.Orbits.choices_bound
#check @P29.Profiles.trimmed_L
#print axioms P29.Profiles.trimmed_L
#check @P29.DP.pascal_sum
#print axioms P29.DP.pascal_sum
#check @P29.DP.grouped_step
#print axioms P29.DP.grouped_step
#check @P29.Profiles.one_active
#print axioms P29.Profiles.one_active
#check @P29.ReturnChecks.adj
#print axioms P29.ReturnChecks.adj
#check @P29.ReturnChecks.pins
#print axioms P29.ReturnChecks.pins
#check @P29.ReturnChecks.decPins
#print axioms P29.ReturnChecks.decPins
#check @P29.ReturnChecks.result
#print axioms P29.ReturnChecks.result
