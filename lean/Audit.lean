import Supplement
import Canonical
import Active
import Allocation
import AutoIso
import Balance
import Bridge
import Cases
import CasesScan
import Chart
import Controls
import Cut
import Cycles
import DP
import ExtraTests
import Extremal
import Families
import Force
import Formula
import Graph
import Main29
import Masked
import Optimum
import Orbits
import PartitionRow
import Profiles
import Quotients
import Ranking
import Ready
import Rotation
import Row
import Scalar
import Scan
import Shapes
import Size
import SmallGraphs
import Stabilize
import Standard
import Tables
import Tests
import Three
import ThreeCase
import Translate
import Upper

set_option pp.proofs false
set_option pp.universes true
set_option pp.explicit true
#check @P29.Orbits.Active
#print axioms P29.Orbits.Active
#check @P29.Orbits.aSize
#print axioms P29.Orbits.aSize
#check @P29.Orbits.aNeed
#print axioms P29.Orbits.aNeed
#check @P29.Orbits.includePoint
#print axioms P29.Orbits.includePoint
#check @P29.Orbits.includeEdge
#print axioms P29.Orbits.includeEdge
#check @P29.Orbits.include_left
#print axioms P29.Orbits.include_left
#check @P29.Orbits.include_right
#print axioms P29.Orbits.include_right
#check @P29.Orbits.degree_include
#print axioms P29.Orbits.degree_include
#check @P29.Orbits.size_pos
#print axioms P29.Orbits.size_pos
#check @P29.Orbits.excluded
#print axioms P29.Orbits.excluded
#check @P29.Orbits.degree_excluded
#print axioms P29.Orbits.degree_excluded
#check @P29.Orbits.includeRow
#print axioms P29.Orbits.includeRow
#check @P29.Orbits.row_edge_in_range
#print axioms P29.Orbits.row_edge_in_range
#check @P29.Orbits.includeRow_bijective
#print axioms P29.Orbits.includeRow_bijective
#check @P29.Orbits.restrictGroup
#print axioms P29.Orbits.restrictGroup
#check @P29.Orbits.restrictGroup_surj
#print axioms P29.Orbits.restrictGroup_surj
#check @P29.Orbits.restrict_intertwines
#print axioms P29.Orbits.restrict_intertwines
#check @P29.Orbits.active_orbit_iff
#print axioms P29.Orbits.active_orbit_iff
#check @P29.Orbits.activeOrbits
#print axioms P29.Orbits.activeOrbits
#check @P29.Orbits.active_formula
#print axioms P29.Orbits.active_formula
#check @P29.Orbits.active_table_formula
#print axioms P29.Orbits.active_table_formula
#check @P29.Balance.partition
#print axioms P29.Balance.partition
#check @P29.Balance.edge_sum
#print axioms P29.Balance.edge_sum
#check @P29.Balance.from_allocation
#print axioms P29.Balance.from_allocation
#check @P29.Balance.from_half
#print axioms P29.Balance.from_half
#check @P29.Three.rotation
#print axioms P29.Three.rotation
#check @P29.Three.rotation_free
#print axioms P29.Three.rotation_free
#check @P29.Three.split3
#print axioms P29.Three.split3
#check @P29.Three.emptyMap
#print axioms P29.Three.emptyMap
#check @P29.Three.autoSearch
#print axioms P29.Three.autoSearch
#check @P29.Three.autoSearch_iff
#print axioms P29.Three.autoSearch_iff
#check @P29.Three.pack
#print axioms P29.Three.pack
#check @P29.Three.bit_pack
#print axioms P29.Three.bit_pack
#check @P29.Three.and_nonzero
#print axioms P29.Three.and_nonzero
#check @P29.Three.pack_inter
#print axioms P29.Three.pack_inter
#check @P29.Balance.fiber
#print axioms P29.Balance.fiber
#check @P29.Balance.in_fiber
#print axioms P29.Balance.in_fiber
#check @P29.Balance.Valid
#print axioms P29.Balance.Valid
#check @P29.Balance.deg
#print axioms P29.Balance.deg
#check @P29.Balance.block
#print axioms P29.Balance.block
#check @P29.Balance.energy
#print axioms P29.Balance.energy
#check @P29.Balance.point
#print axioms P29.Balance.point
#check @P29.Balance.unit
#print axioms P29.Balance.unit
#check @P29.Balance.unit_sym
#print axioms P29.Balance.unit_sym
#check @P29.Balance.unit_deg
#print axioms P29.Balance.unit_deg
#check @P29.Balance.unit_block
#print axioms P29.Balance.unit_block
#check @P29.Balance.unit_le
#print axioms P29.Balance.unit_le
#check @P29.Balance.move
#print axioms P29.Balance.move
#check @P29.Balance.move_spec
#print axioms P29.Balance.move_spec
#check @P29.Balance.move_block
#print axioms P29.Balance.move_block
#check @P29.Balance.move_degrees
#print axioms P29.Balance.move_degrees
#check @P29.Balance.move_energy
#print axioms P29.Balance.move_energy
#check @P29.Balance.find_edge
#print axioms P29.Balance.find_edge
#check @P29.Balance.unequal_average
#print axioms P29.Balance.unequal_average
#check @P29.Balance.block_sum
#print axioms P29.Balance.block_sum
#check @P29.Balance.balance
#print axioms P29.Balance.balance
#check @P29.Balance.Quotas
#print axioms P29.Balance.Quotas
#check @P29.Balance.block_sym
#print axioms P29.Balance.block_sym
#check @P29.Balance.block_diag
#print axioms P29.Balance.block_diag
#check @P29.Balance.necessary
#print axioms P29.Balance.necessary
#check @P29.Balance.select_pairs
#print axioms P29.Balance.select_pairs
#check @P29.Balance.seed
#print axioms P29.Balance.seed
#check @P29.Balance.realize_iff
#print axioms P29.Balance.realize_iff
#check @P29.Balance.two_largest
#print axioms P29.Balance.two_largest
#check @P29.Balance.pair_demands
#print axioms P29.Balance.pair_demands
#check @P29.Balance.quota_allocation
#print axioms P29.Balance.quota_allocation
#check @P29.Balance.deletion
#print axioms P29.Balance.deletion
#check @P29.Balance.decDeletion
#print axioms P29.Balance.decDeletion
#check @P29.Balance.degree_deletion
#print axioms P29.Balance.degree_deletion
#check @P29.Balance.realize_graph
#print axioms P29.Balance.realize_graph
#check @P29.Balance.irregular
#print axioms P29.Balance.irregular
#check @P29.Balance.build
#print axioms P29.Balance.build
#check @P29.useD
#print axioms P29.useD
#check @P29.accum_sum
#print axioms P29.accum_sum
#check @P29.lowerVec
#print axioms P29.lowerVec
#check @P29.reverse_low
#print axioms P29.reverse_low
#check @P29.lower_legal
#print axioms P29.lower_legal
#check @P29.mass
#print axioms P29.mass
#check @P29.weighted
#print axioms P29.weighted
#check @P29.score_vec
#print axioms P29.score_vec
#check @P29.parameter
#print axioms P29.parameter
#check @P29.weak_bound
#print axioms P29.weak_bound
#check @P29.high_exact
#print axioms P29.high_exact
#check @P29.upper_full
#print axioms P29.upper_full
#check @P29.low_only
#print axioms P29.low_only
#check @P29.no_spare
#print axioms P29.no_spare
#check @P29.lower_bound
#print axioms P29.lower_bound
#check @P29.DP.Check.w
#print axioms P29.DP.Check.w
#check @P29.DP.Check.target
#print axioms P29.DP.Check.target
#check @P29.DP.Check.labels
#print axioms P29.DP.Check.labels
#check @P29.DP.Check.distinct
#print axioms P29.DP.Check.distinct
#check @P29.DP.Check.fetch
#print axioms P29.DP.Check.fetch
#check @P29.DP.Check.edges
#print axioms P29.DP.Check.edges
#check @P29.DP.Check.matrix
#print axioms P29.DP.Check.matrix
#check @P29.Orbits.Chart
#print axioms P29.Orbits.Chart
#check @P29.Orbits.genuineChart
#print axioms P29.Orbits.genuineChart
#check @P29.Orbits.Chart.Patch
#print axioms P29.Orbits.Chart.Patch
#check @P29.Orbits.Chart.Panel
#print axioms P29.Orbits.Chart.Panel
#check @P29.Orbits.Chart.pairEquiv
#print axioms P29.Orbits.Chart.pairEquiv
#check @P29.Orbits.Chart.pair_step
#print axioms P29.Orbits.Chart.pair_step
#check @P29.Orbits.Chart.Raw
#print axioms P29.Orbits.Chart.Raw
#check @P29.Orbits.Chart.StablePanels
#print axioms P29.Orbits.Chart.StablePanels
#check @P29.Orbits.Chart.panels
#print axioms P29.Orbits.Chart.panels
#check @P29.Orbits.Chart.stable_iff
#print axioms P29.Orbits.Chart.stable_iff
#check @P29.Orbits.Chart.coord_card
#print axioms P29.Orbits.Chart.coord_card
#check @P29.Orbits.Chart.subSigma
#print axioms P29.Orbits.Chart.subSigma
#check @P29.Orbits.Chart.panel_count
#print axioms P29.Orbits.Chart.panel_count
#check @P29.Orbits.Chart.panel_degree
#print axioms P29.Orbits.Chart.panel_degree
#check @P29.Orbits.Chart.panels_meet
#print axioms P29.Orbits.Chart.panels_meet
#check @P29.Orbits.Chart.rowToPanels
#print axioms P29.Orbits.Chart.rowToPanels
#check @P29.Orbits.Chart.panelsToRow
#print axioms P29.Orbits.Chart.panelsToRow
#check @P29.Orbits.Chart.fixedRowEquiv
#print axioms P29.Orbits.Chart.fixedRowEquiv
#check @P29.Orbits.Chart.fixed_count
#print axioms P29.Orbits.Chart.fixed_count
#check @P29.Orbits.real_fixed
#print axioms P29.Orbits.real_fixed
#check @P29.Controls.cell
#print axioms P29.Controls.cell
#check @P29.Controls.row
#print axioms P29.Controls.row
#check @P29.Controls.col
#print axioms P29.Controls.col
#check @P29.Controls.legal2
#print axioms P29.Controls.legal2
#check @P29.Controls.matchBlock
#print axioms P29.Controls.matchBlock
#check @P29.Controls.match2
#print axioms P29.Controls.match2
#check @P29.Controls.ok2
#print axioms P29.Controls.ok2
#check @P29.Controls.fixed2
#print axioms P29.Controls.fixed2
#check @P29.Controls.matrices
#print axioms P29.Controls.matrices
#check @P29.Controls.fixed_pair
#print axioms P29.Controls.fixed_pair
#check @P29.Controls.double_orbits
#print axioms P29.Controls.double_orbits
#check @P29.Controls.weight2
#print axioms P29.Controls.weight2
#check @P29.Controls.normalization
#print axioms P29.Controls.normalization
#check @P29.Controls.outer_zero
#print axioms P29.Controls.outer_zero
#check @P29.Controls.legal3
#print axioms P29.Controls.legal3
#check @P29.Controls.ok3
#print axioms P29.Controls.ok3
#check @P29.Controls.match3
#print axioms P29.Controls.match3
#check @P29.Controls.fixed3
#print axioms P29.Controls.fixed3
#check @P29.Controls.category
#print axioms P29.Controls.category
#check @P29.Controls.triple_matrices
#print axioms P29.Controls.triple_matrices
#check @P29.Controls.triple_pairs
#print axioms P29.Controls.triple_pairs
#check @P29.Controls.triple_weights
#print axioms P29.Controls.triple_weights
#check @P29.Controls.hue
#print axioms P29.Controls.hue
#check @P29.Controls.conflict
#print axioms P29.Controls.conflict
#check @P29.Controls.inconsistent
#print axioms P29.Controls.inconsistent
#check @P29.Controls.local_block_witnesses
#print axioms P29.Controls.local_block_witnesses
#check @P29.Controls.alternative
#print axioms P29.Controls.alternative
#check @P29.Controls.shade
#print axioms P29.Controls.shade
#check @P29.Controls.impossible
#print axioms P29.Controls.impossible
#check @P29.Controls.epsilon_even
#print axioms P29.Controls.epsilon_even
#check @P29.Controls.omitted_epsilon
#print axioms P29.Controls.omitted_epsilon
#check @P29.Controls.part6
#print axioms P29.Controls.part6
#check @P29.Controls.emptyRow
#print axioms P29.Controls.emptyRow
#check @P29.Controls.vacant
#print axioms P29.Controls.vacant
#check @P29.Controls.graphAdj
#print axioms P29.Controls.graphAdj
#check @P29.Controls.pinCheck
#print axioms P29.Controls.pinCheck
#check @P29.Controls.search_conflict
#print axioms P29.Controls.search_conflict
#check @P29.Controls.search_alternative
#print axioms P29.Controls.search_alternative
#check @P29.Controls.tripleInc
#print axioms P29.Controls.tripleInc
#check @P29.Controls.requests
#print axioms P29.Controls.requests
#check @P29.Controls.six
#print axioms P29.Controls.six
#check @P29.Controls.sixRanks
#print axioms P29.Controls.sixRanks
#check @P29.Controls.six_inverse
#print axioms P29.Controls.six_inverse
#check @P29.Controls.chosen
#print axioms P29.Controls.chosen
#check @P29.Controls.six_choices
#print axioms P29.Controls.six_choices
#check @P29.Controls.indexed4
#print axioms P29.Controls.indexed4
#check @P29.Controls.indexed5
#print axioms P29.Controls.indexed5
#check @P29.Controls.two_shifts
#print axioms P29.Controls.two_shifts
#check @P29.Controls.two_commute
#print axioms P29.Controls.two_commute
#check @P29.Controls.conjugate_singleton
#print axioms P29.Controls.conjugate_singleton
#check @P29.Controls.singleton_blocks
#print axioms P29.Controls.singleton_blocks
#check @P29.Controls.complete_six
#print axioms P29.Controls.complete_six
#check @P29.useDec
#print axioms P29.useDec
#check @P29.low
#print axioms P29.low
#check @P29.high
#print axioms P29.high
#check @P29.block
#print axioms P29.block
#check @P29.cross_swap
#print axioms P29.cross_swap
#check @P29.upper_each
#print axioms P29.upper_each
#check @P29.cross_bound
#print axioms P29.cross_bound
#check @P29.size
#print axioms P29.size
#check @P29.deficit
#print axioms P29.deficit
#check @P29.excess
#print axioms P29.excess
#check @P29.loss
#print axioms P29.loss
#check @P29.base
#print axioms P29.base
#check @P29.total
#print axioms P29.total
#check @P29.low_sum
#print axioms P29.low_sum
#check @P29.high_card
#print axioms P29.high_card
#check @P29.excess_sum
#print axioms P29.excess_sum
#check @P29.deficit_nonneg
#print axioms P29.deficit_nonneg
#check @P29.excess_nonneg
#print axioms P29.excess_nonneg
#check @P29.budget
#print axioms P29.budget
#check @P29.score
#print axioms P29.score
#check @P29.cut_bound
#print axioms P29.cut_bound
#check @P29.Orbits.Pieces
#print axioms P29.Orbits.Pieces
#check @P29.Orbits.spanCycle
#print axioms P29.Orbits.spanCycle
#check @P29.Orbits.span_nonzero
#print axioms P29.Orbits.span_nonzero
#check @P29.Orbits.span_support
#print axioms P29.Orbits.span_support
#check @P29.Orbits.span_fixed
#print axioms P29.Orbits.span_fixed
#check @P29.Orbits.pieces_count
#print axioms P29.Orbits.pieces_count
#check @P29.Orbits.pieces_parts
#print axioms P29.Orbits.pieces_parts
#check @P29.Orbits.pieces_card
#print axioms P29.Orbits.pieces_card
#check @P29.Orbits.zValEquiv
#print axioms P29.Orbits.zValEquiv
#check @P29.Orbits.onSupport
#print axioms P29.Orbits.onSupport
#check @P29.Orbits.onSupport_succ
#print axioms P29.Orbits.onSupport_succ
#check @P29.Orbits.locate
#print axioms P29.Orbits.locate
#check @P29.Orbits.locate_succ
#print axioms P29.Orbits.locate_succ
#check @P29.Orbits.locate_surj
#print axioms P29.Orbits.locate_surj
#check @P29.Orbits.cycleEquiv
#print axioms P29.Orbits.cycleEquiv
#check @P29.Orbits.Cycles
#print axioms P29.Orbits.Cycles
#check @P29.Orbits.belongs
#print axioms P29.Orbits.belongs
#check @P29.Orbits.duration
#print axioms P29.Orbits.duration
#check @P29.Orbits.duration_nonzero
#print axioms P29.Orbits.duration_nonzero
#check @P29.Orbits.coords
#print axioms P29.Orbits.coords
#check @P29.Orbits.coords_class
#print axioms P29.Orbits.coords_class
#check @P29.Orbits.coords_rotate
#print axioms P29.Orbits.coords_rotate
#check @P29.DP.Choice
#print axioms P29.DP.Choice
#check @P29.DP.count
#print axioms P29.DP.count
#check @P29.DP.count_nil
#print axioms P29.DP.count_nil
#check @P29.DP.count_cons
#print axioms P29.DP.count_cons
#check @P29.DP.skipHead
#print axioms P29.DP.skipHead
#check @P29.DP.includeHead
#print axioms P29.DP.includeHead
#check @P29.DP.splitHead
#print axioms P29.DP.splitHead
#check @P29.DP.branches
#print axioms P29.DP.branches
#check @P29.DP.terminal
#print axioms P29.DP.terminal
#check @P29.DP.terminalEquiv
#print axioms P29.DP.terminalEquiv
#check @P29.DP.coding
#print axioms P29.DP.coding
#check @P29.DP.rank
#print axioms P29.DP.rank
#check @P29.DP.unrank
#print axioms P29.DP.unrank
#check @P29.DP.rank_unrank
#print axioms P29.DP.rank_unrank
#check @P29.DP.unrank_rank
#print axioms P29.DP.unrank_rank
#check @P29.DP.rank_bound
#print axioms P29.DP.rank_bound
#check @P29.DP.rank_skip
#print axioms P29.DP.rank_skip
#check @P29.DP.rank_include
#print axioms P29.DP.rank_include
#check @P29.DP.unrank_skip
#print axioms P29.DP.unrank_skip
#check @P29.DP.residual_bound
#print axioms P29.DP.residual_bound
#check @P29.DP.unrank_include
#print axioms P29.DP.unrank_include
#check @P29.DP.feasible
#print axioms P29.DP.feasible
#check @P29.DP.count_eq_card
#print axioms P29.DP.count_eq_card
#check @P29.DP.count_eq_zero_iff
#print axioms P29.DP.count_eq_zero_iff
#check @P29.DP.negative_zero
#print axioms P29.DP.negative_zero
#check @P29.DP.signed
#print axioms P29.DP.signed
#check @P29.DP.signed_zero_iff
#print axioms P29.DP.signed_zero_iff
#check @P29.DP.signed_sub
#print axioms P29.DP.signed_sub
#check @P29.DP.count_coeff
#print axioms P29.DP.count_coeff
#check @P29.DP.coeff_card
#print axioms P29.DP.coeff_card
#check @P29.DP.pairWeight
#print axioms P29.DP.pairWeight
#check @P29.DP.pair_monomial
#print axioms P29.DP.pair_monomial
#check @P29.DP.edge_coeff
#print axioms P29.DP.edge_coeff
#check @P29.DP.degree
#print axioms P29.DP.degree
#check @P29.DP.degree_sum
#print axioms P29.DP.degree_sum
#check @P29.DP.mem_feasible_edges
#print axioms P29.DP.mem_feasible_edges
#check @P29.DP.orbitLabels
#print axioms P29.DP.orbitLabels
#check @P29.DP.orbit_coeff
#print axioms P29.DP.orbit_coeff
#check @P29.DP.incidence
#print axioms P29.DP.incidence
#check @P29.DP.incidence_eq
#print axioms P29.DP.incidence_eq
#check @P29.DP.degree_coeff
#print axioms P29.DP.degree_coeff
#check @P29.DP.terminal_index
#print axioms P29.DP.terminal_index
#check @P29.DP.empty_variables
#print axioms P29.DP.empty_variables
#check @P29.ExtraTests.empty
#print axioms P29.ExtraTests.empty
#check @P29.ExtraTests.line
#print axioms P29.ExtraTests.line
#check @P29.ExtraTests.twoTriangles
#print axioms P29.ExtraTests.twoTriangles
#check @P29.ExtraTests.hexagon
#print axioms P29.ExtraTests.hexagon
#check @P29.ExtraTests.both
#print axioms P29.ExtraTests.both
#check @P29.Extremal.Vec
#print axioms P29.Extremal.Vec
#check @P29.Extremal.U
#print axioms P29.Extremal.U
#check @P29.Extremal.Q
#print axioms P29.Extremal.Q
#check @P29.Extremal.S
#print axioms P29.Extremal.S
#check @P29.Extremal.F
#print axioms P29.Extremal.F
#check @P29.Extremal.L
#print axioms P29.Extremal.L
#check @P29.Extremal.R
#print axioms P29.Extremal.R
#check @P29.Extremal.pureVec
#print axioms P29.Extremal.pureVec
#check @P29.Extremal.Minimum
#print axioms P29.Extremal.Minimum
#check @P29.Extremal.UniquePure
#print axioms P29.Extremal.UniquePure
#check @P29.Extremal.budget
#print axioms P29.Extremal.budget
#check @P29.Extremal.Ready
#print axioms P29.Extremal.Ready
#check @P29.Extremal.change_sum
#print axioms P29.Extremal.change_sum
#check @P29.Extremal.U_up
#print axioms P29.Extremal.U_up
#check @P29.Extremal.Q_up
#print axioms P29.Extremal.Q_up
#check @P29.Extremal.S_up
#print axioms P29.Extremal.S_up
#check @P29.Extremal.U_pure
#print axioms P29.Extremal.U_pure
#check @P29.Extremal.Q_pure
#print axioms P29.Extremal.Q_pure
#check @P29.Extremal.S_pure
#print axioms P29.Extremal.S_pure
#check @P29.Extremal.pure_zero
#print axioms P29.Extremal.pure_zero
#check @P29.Extremal.F_pure
#print axioms P29.Extremal.F_pure
#check @P29.Extremal.R_identity
#print axioms P29.Extremal.R_identity
#check @P29.Extremal.U_nonneg
#print axioms P29.Extremal.U_nonneg
#check @P29.Extremal.gap
#print axioms P29.Extremal.gap
#check @P29.Extremal.gap_at
#print axioms P29.Extremal.gap_at
#check @P29.Extremal.U_le_Q
#print axioms P29.Extremal.U_le_Q
#check @P29.Extremal.Q_at
#print axioms P29.Extremal.Q_at
#check @P29.Extremal.U_at
#print axioms P29.Extremal.U_at
#check @P29.Extremal.anti
#print axioms P29.Extremal.anti
#check @P29.Extremal.Q_pure_of_eq
#print axioms P29.Extremal.Q_pure_of_eq
#check @P29.Extremal.unique_of_eq
#print axioms P29.Extremal.unique_of_eq
#check @P29.Extremal.feasible_D
#print axioms P29.Extremal.feasible_D
#check @P29.Extremal.Q_le_D
#print axioms P29.Extremal.Q_le_D
#check @P29.Extremal.min_exists
#print axioms P29.Extremal.min_exists
#check @P29.Extremal.sq_mod
#print axioms P29.Extremal.sq_mod
#check @P29.Extremal.S_mod
#print axioms P29.Extremal.S_mod
#check @P29.Extremal.F_mod
#print axioms P29.Extremal.F_mod
#check @P29.Extremal.R_at
#print axioms P29.Extremal.R_at
#check @P29.Extremal.first_max
#print axioms P29.Extremal.first_max
#check @P29.Extremal.first_pos
#print axioms P29.Extremal.first_pos
#check @P29.Extremal.F_upper
#print axioms P29.Extremal.F_upper
#check @P29.Extremal.pure_if_tail
#print axioms P29.Extremal.pure_if_tail
#check @P29.Extremal.Q_at_least_two
#print axioms P29.Extremal.Q_at_least_two
#check @P29.Extremal.Q_strict
#print axioms P29.Extremal.Q_strict
#check @P29.Extremal.multi
#print axioms P29.Extremal.multi
#check @P29.Extremal.mono
#print axioms P29.Extremal.mono
#check @P29.Extremal.large
#print axioms P29.Extremal.large
#check @P29.Extremal.small_min
#print axioms P29.Extremal.small_min
#check @P29.Extremal.small_one
#print axioms P29.Extremal.small_one
#check @P29.Extremal.Three
#print axioms P29.Extremal.Three
#check @P29.Extremal.case_one
#print axioms P29.Extremal.case_one
#check @P29.Extremal.case_two
#print axioms P29.Extremal.case_two
#check @P29.Extremal.epsilon
#print axioms P29.Extremal.epsilon
#check @P29.Extremal.target
#print axioms P29.Extremal.target
#check @P29.Extremal.construction
#print axioms P29.Extremal.construction
#check @P29.Extremal.base
#print axioms P29.Extremal.base
#check @P29.Extremal.base_mod
#print axioms P29.Extremal.base_mod
#check @P29.Extremal.attainment
#print axioms P29.Extremal.attainment
#check @P29.Orbits.Block
#print axioms P29.Orbits.Block
#check @P29.Orbits.nameSlots
#print axioms P29.Orbits.nameSlots
#check @P29.Orbits.makeBlock
#print axioms P29.Orbits.makeBlock
#check @P29.Orbits.makeBlock_size
#print axioms P29.Orbits.makeBlock_size
#check @P29.Orbits.mult
#print axioms P29.Orbits.mult
#check @P29.Orbits.Families
#print axioms P29.Orbits.Families
#check @P29.Orbits.IndexSets
#print axioms P29.Orbits.IndexSets
#check @P29.Orbits.Labels
#print axioms P29.Orbits.Labels
#check @P29.Orbits.makeFamily
#print axioms P29.Orbits.makeFamily
#check @P29.Orbits.flatten
#print axioms P29.Orbits.flatten
#check @P29.Orbits.labelBlocks
#print axioms P29.Orbits.labelBlocks
#check @P29.Orbits.incidentPair
#print axioms P29.Orbits.incidentPair
#check @P29.Orbits.pointDegree
#print axioms P29.Orbits.pointDegree
#check @P29.Orbits.Meets
#print axioms P29.Orbits.Meets
#check @P29.Orbits.FixedFamily
#print axioms P29.Orbits.FixedFamily
#check @P29.Orbits.exponents
#print axioms P29.Orbits.exponents
#check @P29.Orbits.incident_pair_count
#print axioms P29.Orbits.incident_pair_count
#check @P29.Orbits.increment
#print axioms P29.Orbits.increment
#check @P29.Orbits.degree_equation
#print axioms P29.Orbits.degree_equation
#check @P29.Orbits.meets_iff
#print axioms P29.Orbits.meets_iff
#check @P29.Orbits.allLabels
#print axioms P29.Orbits.allLabels
#check @P29.Orbits.label_universe
#print axioms P29.Orbits.label_universe
#check @P29.Orbits.fixedEquiv
#print axioms P29.Orbits.fixedEquiv
#check @P29.Orbits.K
#print axioms P29.Orbits.K
#check @P29.Orbits.family_coeff
#print axioms P29.Orbits.family_coeff
#check @P29.Orbits.Cross
#print axioms P29.Orbits.Cross
#check @P29.Orbits.target
#print axioms P29.Orbits.target
#check @P29.Orbits.target_apply
#print axioms P29.Orbits.target_apply
#check @P29.Orbits.Realizations
#print axioms P29.Orbits.Realizations
#check @P29.Orbits.fixed_family_coeff
#print axioms P29.Orbits.fixed_family_coeff
#check @P29.Three.Closed
#print axioms P29.Three.Closed
#check @P29.Three.force_full
#print axioms P29.Three.force_full
#check @P29.Three.full_closed
#print axioms P29.Three.full_closed
#check @P29.Profiles.formula
#print axioms P29.Profiles.formula
#check @P29.Profiles.answer
#print axioms P29.Profiles.answer
#check @P29.decAdj
#print axioms P29.decAdj
#check @P29.Local
#print axioms P29.Local
#check @P29.Cluster
#print axioms P29.Cluster
#check @P29.MaximalLocal
#print axioms P29.MaximalLocal
#check @P29.MinDeletion
#print axioms P29.MinDeletion
#check @P29.complement_eq
#print axioms P29.complement_eq
#check @P29.local_iff
#print axioms P29.local_iff
#check @P29.edge_balance
#print axioms P29.edge_balance
#check @P29.edge_dual
#print axioms P29.edge_dual
#check @P29.optimize_iff
#print axioms P29.optimize_iff
#check @P29.fibre
#print axioms P29.fibre
#check @P29.outside
#print axioms P29.outside
#check @P29.internal
#print axioms P29.internal
#check @P29.demand
#print axioms P29.demand
#check @P29.capacity
#print axioms P29.capacity
#check @P29.Realizes
#print axioms P29.Realizes
#check @P29.realizes_canonical
#print axioms P29.realizes_canonical
#check @P29.realizes_iff
#print axioms P29.realizes_iff
#check @P29.Profiles.term
#print axioms P29.Profiles.term
#check @P29.Profiles.active_count
#print axioms P29.Profiles.active_count
#check @P29.Profiles.all_classes
#print axioms P29.Profiles.all_classes
#check @P29.Profiles.classification
#print axioms P29.Profiles.classification
#check @P29.Three.rowKey
#print axioms P29.Three.rowKey
#check @P29.Three.rowKey_injective
#print axioms P29.Three.rowKey_injective
#check @P29.Three.pre
#print axioms P29.Three.pre
#check @P29.Three.decPre
#print axioms P29.Three.decPre
#check @P29.Three.transPre
#print axioms P29.Three.transPre
#check @P29.Three.antiPre
#print axioms P29.Three.antiPre
#check @P29.Three.totalPre
#print axioms P29.Three.totalPre
#check @P29.Three.sortedRows
#print axioms P29.Three.sortedRows
#check @P29.Three.mem_sortedRows
#print axioms P29.Three.mem_sortedRows
#check @P29.Three.Third
#print axioms P29.Three.Third
#check @P29.Three.masks
#print axioms P29.Three.masks
#check @P29.Three.bitSearch
#print axioms P29.Three.bitSearch
#check @P29.Three.pack_filtered
#print axioms P29.Three.pack_filtered
#check @P29.Three.bitSearch_auto
#print axioms P29.Three.bitSearch_auto
#check @P29.Three.bitSearch_iff
#print axioms P29.Three.bitSearch_iff
#check @P29.Three.all_graphs
#print axioms P29.Three.all_graphs
#check @P29.decO
#print axioms P29.decO
#check @P29.NonTri
#print axioms P29.NonTri
#check @P29.T
#print axioms P29.T
#check @P29.target
#print axioms P29.target
#check @P29.Params
#print axioms P29.Params
#check @P29.params_exist
#print axioms P29.params_exist
#check @P29.witness
#print axioms P29.witness
#check @P29.Params.card_int
#print axioms P29.Params.card_int
#check @P29.min_iff
#print axioms P29.min_iff
#check @P29.edges_total
#print axioms P29.edges_total
#check @P29.max_iff
#print axioms P29.max_iff
#check @P29.attainment
#print axioms P29.attainment
#check @P29.fixed_order
#print axioms P29.fixed_order
#check @P29.Orbits.reduced
#print axioms P29.Orbits.reduced
#check @P29.Orbits.split_parts
#print axioms P29.Orbits.split_parts
#check @P29.Orbits.restore_parts
#print axioms P29.Orbits.restore_parts
#check @P29.Orbits.reduced_injective
#print axioms P29.Orbits.reduced_injective
#check @P29.Orbits.shape
#print axioms P29.Orbits.shape
#check @P29.Orbits.reduced_shape
#print axioms P29.Orbits.reduced_shape
#check @P29.Orbits.valid_reduced
#print axioms P29.Orbits.valid_reduced
#check @P29.Orbits.shape_surjective
#print axioms P29.Orbits.shape_surjective
#check @P29.Orbits.weight
#print axioms P29.Orbits.weight
#check @P29.Orbits.shape_weight
#print axioms P29.Orbits.shape_weight
#check @P29.Orbits.Gamma
#print axioms P29.Orbits.Gamma
#check @P29.Orbits.Shapes
#print axioms P29.Orbits.Shapes
#check @P29.Orbits.profile
#print axioms P29.Orbits.profile
#check @P29.Orbits.rep
#print axioms P29.Orbits.rep
#check @P29.Orbits.profile_rep
#print axioms P29.Orbits.profile_rep
#check @P29.Orbits.profile_conjugate
#print axioms P29.Orbits.profile_conjugate
#check @P29.Orbits.profile_weight
#print axioms P29.Orbits.profile_weight
#check @P29.Orbits.group_card
#print axioms P29.Orbits.group_card
#check @P29.Orbits.fixed
#print axioms P29.Orbits.fixed
#check @P29.Orbits.fixed_conjugate
#print axioms P29.Orbits.fixed_conjugate
#check @P29.Orbits.grouped_fixed
#print axioms P29.Orbits.grouped_fixed
#check @P29.Orbits.weighted_sum
#print axioms P29.Orbits.weighted_sum
#check @P29.Orbits.row_average
#print axioms P29.Orbits.row_average
#check @P29.Orbits.Edge
#print axioms P29.Orbits.Edge
#check @P29.Orbits.diagonal
#print axioms P29.Orbits.diagonal
#check @P29.Orbits.Slot
#print axioms P29.Orbits.Slot
#check @P29.Orbits.slot
#print axioms P29.Orbits.slot
#check @P29.Orbits.slot_surjective
#print axioms P29.Orbits.slot_surjective
#check @P29.Orbits.same_slot
#print axioms P29.Orbits.same_slot
#check @P29.Orbits.diagonal_card
#print axioms P29.Orbits.diagonal_card
#check @P29.Orbits.edge_orbit_length
#print axioms P29.Orbits.edge_orbit_length
#check @P29.Orbits.orbit_count
#print axioms P29.Orbits.orbit_count
#check @P29.Orbits.atVertex
#print axioms P29.Orbits.atVertex
#check @P29.Orbits.atVertex_uniform
#print axioms P29.Orbits.atVertex_uniform
#check @P29.Orbits.atVertex_card
#print axioms P29.Orbits.atVertex_card
#check @P29.Orbits.left_card
#print axioms P29.Orbits.left_card
#check @P29.Orbits.right_card
#print axioms P29.Orbits.right_card
#check @P29.Orbits.Stable
#print axioms P29.Orbits.Stable
#check @P29.Orbits.stable_transport
#print axioms P29.Orbits.stable_transport
#check @P29.Orbits.stable_same_slot
#print axioms P29.Orbits.stable_same_slot
#check @P29.Orbits.slot_step
#print axioms P29.Orbits.slot_step
#check @P29.Orbits.blockEquiv
#print axioms P29.Orbits.blockEquiv
#check @P29.Orbits.block_choices
#print axioms P29.Orbits.block_choices
#check @P29.Orbits.incidentEquiv
#print axioms P29.Orbits.incidentEquiv
#check @P29.Orbits.incident_total
#print axioms P29.Orbits.incident_total
#check @P29.Orbits.block_contributions
#print axioms P29.Orbits.block_contributions
#check @P29.Orbits.weight_formula
#print axioms P29.Orbits.weight_formula
#check @P29.Orbits.average_omit_trivial
#print axioms P29.Orbits.average_omit_trivial
#check @P29.Orbits.rows_average
#print axioms P29.Orbits.rows_average
#check @P29.Orbits.Sizes
#print axioms P29.Orbits.Sizes
#check @P29.Orbits.Numbered
#print axioms P29.Orbits.Numbered
#check @P29.Orbits.lengthKey
#print axioms P29.Orbits.lengthKey
#check @P29.Orbits.key_count
#print axioms P29.Orbits.key_count
#check @P29.Orbits.toPiece
#print axioms P29.Orbits.toPiece
#check @P29.Orbits.toPiece_length
#print axioms P29.Orbits.toPiece_length
#check @P29.Orbits.CycleLabels
#print axioms P29.Orbits.CycleLabels
#check @P29.Orbits.labelClass
#print axioms P29.Orbits.labelClass
#check @P29.Orbits.labelLength
#print axioms P29.Orbits.labelLength
#check @P29.Orbits.label_nonzero
#print axioms P29.Orbits.label_nonzero
#check @P29.Orbits.identify
#print axioms P29.Orbits.identify
#check @P29.Orbits.identify_length
#print axioms P29.Orbits.identify_length
#check @P29.Orbits.cyclicIndex
#print axioms P29.Orbits.cyclicIndex
#check @P29.Orbits.cyclicIndex_step
#print axioms P29.Orbits.cyclicIndex_step
#check @P29.Orbits.partitionChart
#print axioms P29.Orbits.partitionChart
#check @P29.Orbits.coefficient
#print axioms P29.Orbits.coefficient
#check @P29.Orbits.fixed_eq_coeff
#print axioms P29.Orbits.fixed_eq_coeff
#check @P29.Orbits.multiplicity
#print axioms P29.Orbits.multiplicity
#check @P29.Orbits.partitionSum
#print axioms P29.Orbits.partitionSum
#check @P29.Orbits.row_formula
#print axioms P29.Orbits.row_formula
#check @P29.Orbits.table_formula
#print axioms P29.Orbits.table_formula
#check @P29.Profiles.decP
#print axioms P29.Profiles.decP
#check @P29.Profiles.label
#print axioms P29.Profiles.label
#check @P29.Profiles.inj
#print axioms P29.Profiles.inj
#check @P29.Profiles.color
#print axioms P29.Profiles.color
#check @P29.Profiles.prof
#print axioms P29.Profiles.prof
#check @P29.Profiles.prof_eq
#print axioms P29.Profiles.prof_eq
#check @P29.Profiles.prof_vol
#print axioms P29.Profiles.prof_vol
#check @P29.Profiles.extend
#print axioms P29.Profiles.extend
#check @P29.Profiles.extended
#print axioms P29.Profiles.extended
#check @P29.Profiles.mass
#print axioms P29.Profiles.mass
#check @P29.Profiles.profIso
#print axioms P29.Profiles.profIso
#check @P29.Profiles.iso_prof
#print axioms P29.Profiles.iso_prof
#check @P29.Profiles.classEquiv
#print axioms P29.Profiles.classEquiv
#check @P29.Profiles.standardize
#print axioms P29.Profiles.standardize
#check @P29.Profiles.standardize_color
#print axioms P29.Profiles.standardize_color
#check @P29.Profiles.lv
#print axioms P29.Profiles.lv
#check @P29.Profiles.uv
#print axioms P29.Profiles.uv
#check @P29.Profiles.tests
#print axioms P29.Profiles.tests
#check @P29.Profiles.score_parity
#print axioms P29.Profiles.score_parity
#check @P29.Profiles.Good
#print axioms P29.Profiles.Good
#check @P29.Profiles.Profile
#print axioms P29.Profiles.Profile
#check @P29.Profiles.good
#print axioms P29.Profiles.good
#check @P29.Profiles.characterization
#print axioms P29.Profiles.characterization
#check @P29.Profiles.need
#print axioms P29.Profiles.need
#check @P29.Profiles.Real
#print axioms P29.Profiles.Real
#check @P29.Profiles.Orb
#print axioms P29.Profiles.Orb
#check @P29.Profiles.Tagged
#print axioms P29.Profiles.Tagged
#check @P29.Profiles.Opt
#print axioms P29.Profiles.Opt
#check @P29.Profiles.rel
#print axioms P29.Profiles.rel
#check @P29.Profiles.Types
#print axioms P29.Profiles.Types
#check @P29.Profiles.N
#print axioms P29.Profiles.N
#check @P29.Profiles.opp
#print axioms P29.Profiles.opp
#check @P29.Profiles.cluster_pull
#print axioms P29.Profiles.cluster_pull
#check @P29.Profiles.reorder
#print axioms P29.Profiles.reorder
#check @P29.Profiles.profile_transport
#print axioms P29.Profiles.profile_transport
#check @P29.Profiles.decQ
#print axioms P29.Profiles.decQ
#check @P29.Profiles.deleted
#print axioms P29.Profiles.deleted
#check @P29.Profiles.restore
#print axioms P29.Profiles.restore
#check @P29.Profiles.profile_deleted
#print axioms P29.Profiles.profile_deleted
#check @P29.Profiles.minimal_deleted
#print axioms P29.Profiles.minimal_deleted
#check @P29.Profiles.original
#print axioms P29.Profiles.original
#check @P29.Profiles.equiv_rows
#print axioms P29.Profiles.equiv_rows
#check @P29.Profiles.decode
#print axioms P29.Profiles.decode
#check @P29.Profiles.decode_inj
#print axioms P29.Profiles.decode_inj
#check @P29.Profiles.represent
#print axioms P29.Profiles.represent
#check @P29.Profiles.decode_surj
#print axioms P29.Profiles.decode_surj
#check @P29.Profiles.quotient_equiv
#print axioms P29.Profiles.quotient_equiv
#check @P29.Profiles.profilesFinite
#print axioms P29.Profiles.profilesFinite
#check @P29.Profiles.orbit_count
#print axioms P29.Profiles.orbit_count
#check @P29.Profiles.weighted_count
#print axioms P29.Profiles.weighted_count
#check @P29.Profiles.available
#print axioms P29.Profiles.available
#check @P29.Profiles.request
#print axioms P29.Profiles.request
#check @P29.Profiles.w
#print axioms P29.Profiles.w
#check @P29.Profiles.L
#print axioms P29.Profiles.L
#check @P29.Profiles.coeff_L
#print axioms P29.Profiles.coeff_L
#check @P29.Profiles.support_edges
#print axioms P29.Profiles.support_edges
#check @P29.Profiles.score_edge
#print axioms P29.Profiles.score_edge
#check @P29.Profiles.valid_choice
#print axioms P29.Profiles.valid_choice
#check @P29.Profiles.numbering
#print axioms P29.Profiles.numbering
#check @P29.Profiles.build
#print axioms P29.Profiles.build
#check @P29.Profiles.rank_right
#print axioms P29.Profiles.rank_right
#check @P29.Profiles.rank_left
#print axioms P29.Profiles.rank_left
#check @P29.Profiles.exhaustive
#print axioms P29.Profiles.exhaustive
#check @P29.Build.X
#print axioms P29.Build.X
#check @P29.Build.A
#print axioms P29.Build.A
#check @P29.Build.lo
#print axioms P29.Build.lo
#check @P29.Build.label
#print axioms P29.Build.label
#check @P29.Build.count
#print axioms P29.Build.count
#check @P29.Build.b
#print axioms P29.Build.b
#check @P29.Build.x_bounds
#print axioms P29.Build.x_bounds
#check @P29.Build.lo_pos
#print axioms P29.Build.lo_pos
#check @P29.Build.span
#print axioms P29.Build.span
#check @P29.Build.inj
#print axioms P29.Build.inj
#check @P29.Build.lower_b
#print axioms P29.Build.lower_b
#check @P29.Build.upper_b
#print axioms P29.Build.upper_b
#check @P29.Build.sums
#print axioms P29.Build.sums
#check @P29.Build.range_sum
#print axioms P29.Build.range_sum
#check @P29.Build.volume
#print axioms P29.Build.volume
#check @P29.Build.amount
#print axioms P29.Build.amount
#check @P29.Build.dom
#print axioms P29.Build.dom
#check @P29.Build.bound
#print axioms P29.Build.bound
#check @P29.Build.cap_ordered
#print axioms P29.Build.cap_ordered
#check @P29.Build.realize
#print axioms P29.Build.realize
#check @P29.Three.load
#print axioms P29.Three.load
#check @P29.Three.residue
#print axioms P29.Three.residue
#check @P29.Three.pulse
#print axioms P29.Three.pulse
#check @P29.Three.pulse_iff
#print axioms P29.Three.pulse_iff
#check @P29.Three.load_formula
#print axioms P29.Three.load_formula
#check @P29.Three.load_bound
#print axioms P29.Three.load_bound
#check @P29.Three.load_add
#print axioms P29.Three.load_add
#check @P29.Three.colorLoad
#print axioms P29.Three.colorLoad
#check @P29.Three.continuous
#print axioms P29.Three.continuous
#check @P29.Three.continuous_bound
#print axioms P29.Three.continuous_bound
#check @P29.Three.split_card
#print axioms P29.Three.split_card
#check @P29.Three.split_bound
#print axioms P29.Three.split_bound
#check @P29.Orbits.Point
#print axioms P29.Orbits.Point
#check @P29.Orbits.Candidate
#print axioms P29.Orbits.Candidate
#check @P29.Orbits.degreeAt
#print axioms P29.Orbits.degreeAt
#check @P29.Orbits.Row
#print axioms P29.Orbits.Row
#check @P29.Orbits.rename
#print axioms P29.Orbits.rename
#check @P29.Orbits.rename_mk
#print axioms P29.Orbits.rename_mk
#check @P29.Orbits.rename_fst
#print axioms P29.Orbits.rename_fst
#check @P29.Orbits.moveEdge
#print axioms P29.Orbits.moveEdge
#check @P29.Orbits.moveEdge_fst
#print axioms P29.Orbits.moveEdge_fst
#check @P29.Orbits.moveEdge_snd
#print axioms P29.Orbits.moveEdge_snd
#check @P29.Orbits.degree_move
#print axioms P29.Orbits.degree_move
#check @P29.Orbits.shiftRow
#print axioms P29.Orbits.shiftRow
#check @P29.Orbits.rowAction
#print axioms P29.Orbits.rowAction
#check @P29.Orbits.mem_smul
#print axioms P29.Orbits.mem_smul
#check @P29.Orbits.row_orbits
#print axioms P29.Orbits.row_orbits
#check @P29.Scalar.Feasible
#print axioms P29.Scalar.Feasible
#check @P29.Scalar.attained
#print axioms P29.Scalar.attained
#check @P29.Scalar.pure
#print axioms P29.Scalar.pure
#check @P29.Scalar.pure_cut
#print axioms P29.Scalar.pure_cut
#check @P29.Scalar.exists_weight
#print axioms P29.Scalar.exists_weight
#check @P29.Scalar.minimum
#print axioms P29.Scalar.minimum
#check @P29.Scalar.minimal
#print axioms P29.Scalar.minimal
#check @P29.Scalar.attained_min
#print axioms P29.Scalar.attained_min
#check @P29.Scalar.Exceptional
#print axioms P29.Scalar.Exceptional
#check @P29.Scalar.I
#print axioms P29.Scalar.I
#check @P29.Scalar.slack
#print axioms P29.Scalar.slack
#check @P29.Scalar.two_iff
#print axioms P29.Scalar.two_iff
#check @P29.Scalar.bounds
#print axioms P29.Scalar.bounds
#check @P29.Scalar.compression
#print axioms P29.Scalar.compression
#check @P29.Scan.score
#print axioms P29.Scan.score
#check @P29.Scan.parts
#print axioms P29.Scan.parts
#check @P29.Scan.Good
#print axioms P29.Scan.Good
#check @P29.Scan.OnlyFirst
#print axioms P29.Scan.OnlyFirst
#check @P29.Scan.score_eq
#print axioms P29.Scan.score_eq
#check @P29.Scan.parts_weight
#print axioms P29.Scan.parts_weight
#check @P29.Scan.parts_feasible
#print axioms P29.Scan.parts_feasible
#check @P29.Scan.lower
#print axioms P29.Scan.lower
#check @P29.Scan.reduce
#print axioms P29.Scan.reduce
#check @P29.Scan.good_min
#print axioms P29.Scan.good_min
#check @P29.Scan.unique
#print axioms P29.Scan.unique
#check @P29.Scan.bounds
#print axioms P29.Scan.bounds
#check @P29.Scan.candidates
#print axioms P29.Scan.candidates
#check @P29.Scan.weights
#print axioms P29.Scan.weights
#check @P29.Scan.first
#print axioms P29.Scan.first
#check @P29.Scan.mem_candidates
#print axioms P29.Scan.mem_candidates
#check @P29.Scan.exists_candidates
#print axioms P29.Scan.exists_candidates
#check @P29.Scan.min_mem
#print axioms P29.Scan.min_mem
#check @P29.Scan.first_eq
#print axioms P29.Scan.first_eq
#check @P29.Scan.unique_test
#print axioms P29.Scan.unique_test
#check @P29.Scan.test
#print axioms P29.Scan.test
#check @P29.Scan.test_eq
#print axioms P29.Scan.test_eq
#check @P29.Scan.answer
#print axioms P29.Scan.answer
#check @P29.Scan.answer_eq
#print axioms P29.Scan.answer_eq
#check @P29.Scan.row_budget
#print axioms P29.Scan.row_budget
#check @Irregular29.accum
#print axioms Irregular29.accum
#check @Irregular29.down
#print axioms Irregular29.down
#check @Irregular29.accum_down
#print axioms Irregular29.accum_down
#check @Irregular29.accum_nonneg
#print axioms Irregular29.accum_nonneg
#check @Irregular29.Vec
#print axioms Irregular29.Vec
#check @Irregular29.Legal
#print axioms Irregular29.Legal
#check @Irregular29.weight
#print axioms Irregular29.weight
#check @Irregular29.cut
#print axioms Irregular29.cut
#check @Irregular29.splitAt
#print axioms Irregular29.splitAt
#check @Irregular29.split_legal
#print axioms Irregular29.split_legal
#check @Irregular29.split_weight
#print axioms Irregular29.split_weight
#check @Irregular29.split_cut
#print axioms Irregular29.split_cut
#check @Irregular29.split_improves
#print axioms Irregular29.split_improves
#check @Irregular29.Bounds
#print axioms Irregular29.Bounds
#check @Irregular29.split_bound
#print axioms Irregular29.split_bound
#check @Irregular29.support
#print axioms Irregular29.support
#check @Irregular29.high_tail_zero
#print axioms Irregular29.high_tail_zero
#check @Irregular29.accum_zero
#print axioms Irregular29.accum_zero
#check @Irregular29.Rows
#print axioms Irregular29.Rows
#check @Irregular29.upper_rows
#print axioms Irregular29.upper_rows
#check @Irregular29.weight_nonneg
#print axioms Irregular29.weight_nonneg
#check @Irregular29.shapes
#print axioms Irregular29.shapes
#check @P29.Width.active
#print axioms P29.Width.active
#check @P29.Width.span
#print axioms P29.Width.span
#check @P29.Width.five
#print axioms P29.Width.five
#check @P29.Width.graph_span
#print axioms P29.Width.graph_span
#check @P29.Width.full_prefix
#print axioms P29.Width.full_prefix
#check @P29.Width.graph_five
#print axioms P29.Width.graph_five
#check @P29.Width.graph_budget
#print axioms P29.Width.graph_budget
#check @P29.Width.mass_bound
#print axioms P29.Width.mass_bound
#check @P29.Small.index
#print axioms P29.Small.index
#check @P29.Small.edge
#print axioms P29.Small.edge
#check @P29.Small.edge_symm
#print axioms P29.Small.edge_symm
#check @P29.Small.graph
#print axioms P29.Small.graph
#check @P29.Small.classicalAdj
#print axioms P29.Small.classicalAdj
#check @P29.Small.deg
#print axioms P29.Small.deg
#check @P29.Small.eligible
#print axioms P29.Small.eligible
#check @P29.Small.eligibleDecision
#print axioms P29.Small.eligibleDecision
#check @P29.Small.twice
#print axioms P29.Small.twice
#check @P29.Small.wins
#print axioms P29.Small.wins
#check @P29.Small.winners
#print axioms P29.Small.winners
#check @P29.Small.deg_eq
#print axioms P29.Small.deg_eq
#check @P29.Small.twice_eq
#print axioms P29.Small.twice_eq
#check @P29.Small.eligible_iff
#print axioms P29.Small.eligible_iff
#check @P29.Small.wins_iff
#print axioms P29.Small.wins_iff
#check @P29.Small.Law
#print axioms P29.Small.Law
#check @P29.Small.law3
#print axioms P29.Small.law3
#check @P29.Small.law4
#print axioms P29.Small.law4
#check @P29.Small.law5
#print axioms P29.Small.law5
#check @P29.Small.encode_bits
#print axioms P29.Small.encode_bits
#check @P29.Small.encode
#print axioms P29.Small.encode
#check @P29.Small.injective
#print axioms P29.Small.injective
#check @P29.Small.Exact
#print axioms P29.Small.Exact
#check @P29.Small.exact3
#print axioms P29.Small.exact3
#check @P29.Small.param4
#print axioms P29.Small.param4
#check @P29.Small.param5
#print axioms P29.Small.param5
#check @P29.Small.exact4
#print axioms P29.Small.exact4
#check @P29.Small.exact5
#print axioms P29.Small.exact5
#check @P29.Small.selected
#print axioms P29.Small.selected
#check @P29.Small.exhaust
#print axioms P29.Small.exhaust
#check @P29.Three.Stage
#print axioms P29.Three.Stage
#check @P29.Three.iterate
#print axioms P29.Three.iterate
#check @P29.Three.joint
#print axioms P29.Three.joint
#check @P29.Three.forget
#print axioms P29.Three.forget
#check @P29.Three.forget_joint
#print axioms P29.Three.forget_joint
#check @P29.Three.palette
#print axioms P29.Three.palette
#check @P29.Three.Stable
#print axioms P29.Three.Stable
#check @P29.Three.project_palette
#print axioms P29.Three.project_palette
#check @P29.Three.strict_growth
#print axioms P29.Three.strict_growth
#check @P29.Three.finite_stop
#print axioms P29.Three.finite_stop
#check @P29.Three.iterate_iff
#print axioms P29.Three.iterate_iff
#check @P29.Three.stop_iff
#print axioms P29.Three.stop_iff
#check @P29.Standard.classEquiv
#print axioms P29.Standard.classEquiv
#check @P29.Standard.acts_by_classes
#print axioms P29.Standard.acts_by_classes
#check @P29.Standard.size
#print axioms P29.Standard.size
#check @P29.Standard.Color
#print axioms P29.Standard.Color
#check @P29.Standard.iso_iff_perms
#print axioms P29.Standard.iso_iff_perms
#check @P29.Standard.graph
#print axioms P29.Standard.graph
#check @P29.Standard.encode
#print axioms P29.Standard.encode
#check @P29.Standard.mem_encode
#print axioms P29.Standard.mem_encode
#check @P29.Standard.graph_lt
#print axioms P29.Standard.graph_lt
#check @P29.Standard.encode_graph
#print axioms P29.Standard.encode_graph
#check @P29.Standard.graph_injective
#print axioms P29.Standard.graph_injective
#check @P29.Standard.graph_encode
#print axioms P29.Standard.graph_encode
#check @P29.Standard.encode_degree
#print axioms P29.Standard.encode_degree
#check @P29.Standard.standard_iff
#print axioms P29.Standard.standard_iff
#check @P29.Standard.to_row
#print axioms P29.Standard.to_row
#check @P29.Standard.realizes_row
#print axioms P29.Standard.realizes_row
#check @P29.Standard.of_row
#print axioms P29.Standard.of_row
#check @P29.Standard.adj_smul
#print axioms P29.Standard.adj_smul
#check @P29.Standard.iso_iff
#print axioms P29.Standard.iso_iff
#check @P29.Small.labelled
#print axioms P29.Small.labelled
#check @P29.Small.perm
#print axioms P29.Small.perm
#check @P29.Small.Valid
#print axioms P29.Small.Valid
#check @P29.Small.validDecision
#print axioms P29.Small.validDecision
#check @P29.Small.valid_iso
#print axioms P29.Small.valid_iso
#check @P29.Small.counts
#print axioms P29.Small.counts
#check @P29.Small.counts_eq
#print axioms P29.Small.counts_eq
#check @P29.Small.distinct5
#print axioms P29.Small.distinct5
#check @P29.Small.iso_invariant
#print axioms P29.Small.iso_invariant
#check @P29.Small.Entry
#print axioms P29.Small.Entry
#check @P29.Small.select_rep
#print axioms P29.Small.select_rep
#check @P29.Small.table3
#print axioms P29.Small.table3
#check @P29.Small.table4
#print axioms P29.Small.table4
#check @P29.Small.table5
#print axioms P29.Small.table5
#check @P29.Small.cover3
#print axioms P29.Small.cover3
#check @P29.Small.cover4
#print axioms P29.Small.cover4
#check @P29.Small.cover5
#print axioms P29.Small.cover5
#check @P29.Small.valid3
#print axioms P29.Small.valid3
#check @P29.Small.valid4
#print axioms P29.Small.valid4
#check @P29.Small.valid5
#print axioms P29.Small.valid5
#check @P29.Small.num3
#print axioms P29.Small.num3
#check @P29.Small.num4
#print axioms P29.Small.num4
#check @P29.Small.num5
#print axioms P29.Small.num5
#check @P29.Small.iso3
#print axioms P29.Small.iso3
#check @P29.Small.iso4
#print axioms P29.Small.iso4
#check @P29.Small.iso5
#print axioms P29.Small.iso5
#check @P29.Small.row_sizes
#print axioms P29.Small.row_sizes
#check @P29.Small.split5
#print axioms P29.Small.split5
#check @P29.Small.pair5
#print axioms P29.Small.pair5
#check @P29.Checks.V
#print axioms P29.Checks.V
#check @P29.Checks.part
#print axioms P29.Checks.part
#check @P29.Checks.fixedMap
#print axioms P29.Checks.fixedMap
#check @P29.Checks.chain
#print axioms P29.Checks.chain
#check @P29.Checks.run
#print axioms P29.Checks.run
#check @P29.Checks.isolated
#print axioms P29.Checks.isolated
#check @P29.Three.Witness
#print axioms P29.Three.Witness
#check @P29.Three.Part
#print axioms P29.Three.Part
#check @P29.Three.Row
#print axioms P29.Three.Row
#check @P29.Three.Agree
#print axioms P29.Three.Agree
#check @P29.Three.agree_self
#print axioms P29.Three.agree_self
#check @P29.Three.agree_cross
#print axioms P29.Three.agree_cross
#check @P29.Three.Agree.flip
#print axioms P29.Three.Agree.flip
#check @P29.Three.Good
#print axioms P29.Three.Good
#check @P29.Three.Table
#print axioms P29.Three.Table
#check @P29.Three.Matches
#print axioms P29.Three.Matches
#check @P29.Three.Hit
#print axioms P29.Three.Hit
#check @P29.Three.Family
#print axioms P29.Three.Family
#check @P29.Three.hit_iff_family
#print axioms P29.Three.hit_iff_family
#check @P29.Three.hit_iff
#print axioms P29.Three.hit_iff
#check @P29.Three.witness_iff_hit
#print axioms P29.Three.witness_iff_hit
#check @P29.Three.singleton_iff
#print axioms P29.Three.singleton_iff
#check @P29.Three.pin_consistent
#print axioms P29.Three.pin_consistent
#check @P29.Three.count
#print axioms P29.Three.count
#check @P29.Three.count_congr
#print axioms P29.Three.count_congr
#check @P29.Three.sizes
#print axioms P29.Three.sizes
#check @P29.Three.same_sizes
#print axioms P29.Three.same_sizes
#check @P29.Three.refineColor
#print axioms P29.Three.refineColor
#check @P29.Three.refine_iff
#print axioms P29.Three.refine_iff
#check @P29.Three.complementIso
#print axioms P29.Three.complementIso
#check @P29.Three.degreeColor
#print axioms P29.Three.degreeColor
#check @P29.Three.degree_iff
#print axioms P29.Three.degree_iff
#check @P29.Three.original_iff
#print axioms P29.Three.original_iff
#check @P29.Three.decAgree
#print axioms P29.Three.decAgree
#check @P29.Three.decGood
#print axioms P29.Three.decGood
#check @P29.Three.decTable
#print axioms P29.Three.decTable
#check @P29.Three.rows
#print axioms P29.Three.rows
#check @P29.Three.mem_rows
#print axioms P29.Three.mem_rows
#check @P29.Three.catalog
#print axioms P29.Three.catalog
#check @P29.Three.search
#print axioms P29.Three.search
#check @P29.Three.search_iff
#print axioms P29.Three.search_iff
#check @P29.Three.search_correct
#print axioms P29.Three.search_correct
#check @P29.Balance.Index
#print axioms P29.Balance.Index
#check @P29.Balance.triple
#print axioms P29.Balance.triple
#check @P29.Balance.alloc
#print axioms P29.Balance.alloc
#check @P29.Balance.quota_nat
#print axioms P29.Balance.quota_nat
#check @P29.Balance.cap_nat
#print axioms P29.Balance.cap_nat
#check @P29.Balance.split_range
#print axioms P29.Balance.split_range
#check @P29.Balance.three_case
#print axioms P29.Balance.three_case
#check @P29.Translate.Deficit
#print axioms P29.Translate.Deficit
#check @P29.Translate.Fits
#print axioms P29.Translate.Fits
#check @P29.Translate.toShapes
#print axioms P29.Translate.toShapes
#check @P29.Translate.ofShapes
#print axioms P29.Translate.ofShapes
#check @P29.Translate.range_eq
#print axioms P29.Translate.range_eq
#check @P29.Translate.total
#print axioms P29.Translate.total
#check @P29.Translate.total_U
#print axioms P29.Translate.total_U
#check @P29.Translate.total_Q
#print axioms P29.Translate.total_Q
#check @P29.Translate.total_S
#print axioms P29.Translate.total_S
#check @P29.Translate.total_F
#print axioms P29.Translate.total_F
#check @P29.Translate.min_eq
#print axioms P29.Translate.min_eq
#check @P29.Translate.pure_iff
#print axioms P29.Translate.pure_iff
#check @P29.Translate.unique_iff
#print axioms P29.Translate.unique_iff
#check @P29.Translate.exceptional_iff
#print axioms P29.Translate.exceptional_iff
#check @P29.Translate.I_eq
#print axioms P29.Translate.I_eq
#check @P29.Translate.budget_eq
#print axioms P29.Translate.budget_eq
#check @P29.Translate.scalar_target
#print axioms P29.Translate.scalar_target
#check @P29.Translate.scalar_attainment
#print axioms P29.Translate.scalar_attainment
#check @P29.Translate.base_eq
#print axioms P29.Translate.base_eq
#check @P29.Translate.actual_attainment
#print axioms P29.Translate.actual_attainment
#check @P29.useDU
#print axioms P29.useDU
#check @P29.upperVec
#print axioms P29.upperVec
#check @P29.upper_legal
#print axioms P29.upper_legal
#check @P29.upper_sum
#print axioms P29.upper_sum
#check @P29.upper_mass
#print axioms P29.upper_mass
#check @P29.upper_weight
#print axioms P29.upper_weight
#check @P29.Restricted
#print axioms P29.Restricted
#check @P29.all_equalities
#print axioms P29.all_equalities
#check @P29.Profiles.Original
#print axioms P29.Profiles.Original
#check @P29.Profiles.solveOriginal
#print axioms P29.Profiles.solveOriginal
#check @P29.Profiles.Eight.first
#print axioms P29.Profiles.Eight.first
#check @P29.Profiles.Eight.second
#print axioms P29.Profiles.Eight.second
#check @P29.Profiles.Eight.forced
#print axioms P29.Profiles.Eight.forced
#check @P29.Profiles.Eight.forced_valid
#print axioms P29.Profiles.Eight.forced_valid
#check @P29.Profiles.Eight.saturated
#print axioms P29.Profiles.Eight.saturated
#check @P29.Profiles.Eight.lastPoint
#print axioms P29.Profiles.Eight.lastPoint
#check @P29.Profiles.Eight.capacity_gap
#print axioms P29.Profiles.Eight.capacity_gap
#check @P29.Profiles.Eight.same_end
#print axioms P29.Profiles.Eight.same_end
#check @P29.Profiles.Eight.forced_eq
#print axioms P29.Profiles.Eight.forced_eq
#check @P29.Profiles.Eight.empty_second
#print axioms P29.Profiles.Eight.empty_second
#check @P29.Profiles.Eight.L_first
#print axioms P29.Profiles.Eight.L_first
#check @P29.Profiles.Eight.L_second
#print axioms P29.Profiles.Eight.L_second
#check @P29.Profiles.decLabelled
#print axioms P29.Profiles.decLabelled
#check @P29.Profiles.Assignment
#print axioms P29.Profiles.Assignment
#check @P29.Profiles.assignmentOrder
#print axioms P29.Profiles.assignmentOrder
#check @P29.Profiles.assigned
#print axioms P29.Profiles.assigned
#check @P29.Profiles.assigned_inv
#print axioms P29.Profiles.assigned_inv
#check @P29.Profiles.assignmentOf
#print axioms P29.Profiles.assignmentOf
#check @P29.Profiles.orderedAssignment
#print axioms P29.Profiles.orderedAssignment
#check @P29.Profiles.recover_assignment
#print axioms P29.Profiles.recover_assignment
#check @P29.Profiles.ordered_injective
#print axioms P29.Profiles.ordered_injective
#check @P29.Profiles.ordered_surjective
#print axioms P29.Profiles.ordered_surjective
#check @P29.Profiles.assignmentEquiv
#print axioms P29.Profiles.assignmentEquiv
#check @P29.Profiles.assignment_card
#print axioms P29.Profiles.assignment_card
#check @P29.Profiles.lifted
#print axioms P29.Profiles.lifted
#check @P29.Profiles.lifted_class
#print axioms P29.Profiles.lifted_class
#check @P29.Profiles.lifted_profile
#print axioms P29.Profiles.lifted_profile
#check @P29.Profiles.lifted_minimal
#print axioms P29.Profiles.lifted_minimal
#check @P29.Profiles.comap_cancel
#print axioms P29.Profiles.comap_cancel
#check @P29.Profiles.lifted_inj
#print axioms P29.Profiles.lifted_inj
#check @P29.Profiles.LabelledRows
#print axioms P29.Profiles.LabelledRows
#check @P29.Profiles.assemble
#print axioms P29.Profiles.assemble
#check @P29.Profiles.assemble_inj
#print axioms P29.Profiles.assemble_inj
#check @P29.Profiles.assemble_surj
#print axioms P29.Profiles.assemble_surj
#check @P29.Profiles.labelledEquiv
#print axioms P29.Profiles.labelledEquiv
#check @P29.Profiles.labelled_count
#print axioms P29.Profiles.labelled_count
#check @P29.decCut
#print axioms P29.decCut
#check @P29.missingHigh
#print axioms P29.missingHigh
#check @P29.mixedLow
#print axioms P29.mixedLow
#check @P29.high_split
#print axioms P29.high_split
#check @P29.low_split
#print axioms P29.low_split
#check @P29.twice_inside
#print axioms P29.twice_inside
#check @P29.cross_exact
#print axioms P29.cross_exact
#check @P29.cut_exact
#print axioms P29.cut_exact
#check @P29.Profiles.Eight.parameters
#print axioms P29.Profiles.Eight.parameters
#check @P29.Profiles.Eight.totals
#print axioms P29.Profiles.Eight.totals
#check @P29.Profiles.Eight.scores
#print axioms P29.Profiles.Eight.scores
#check @P29.Profiles.Eight.same_scores
#print axioms P29.Profiles.Eight.same_scores
#check @P29.Profiles.Eight.screened
#print axioms P29.Profiles.Eight.screened
#check @P29.Profiles.Extended
#print axioms P29.Profiles.Extended
#check @P29.Profiles.extended_result
#print axioms P29.Profiles.extended_result
