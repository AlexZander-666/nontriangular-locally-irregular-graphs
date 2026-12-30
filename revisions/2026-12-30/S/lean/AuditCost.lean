import Uniform41
import ControlsCost

set_option pp.proofs false
set_option pp.universes true
set_option pp.explicit true
#check @P29.Profiles.G41.Digits
#print axioms P29.Profiles.G41.Digits
#check @P29.Profiles.G41.digits
#print axioms P29.Profiles.G41.digits
#check @P29.Profiles.G41.readDigits
#print axioms P29.Profiles.G41.readDigits
#check @P29.Profiles.G41.baseline
#print axioms P29.Profiles.G41.baseline
#check @P29.Profiles.G41.amount
#print axioms P29.Profiles.G41.amount
#check @P29.Profiles.G41.amount_eq
#print axioms P29.Profiles.G41.amount_eq
#check @P29.Profiles.G41.tail
#print axioms P29.Profiles.G41.tail
#check @P29.Profiles.G41.firstPart
#print axioms P29.Profiles.G41.firstPart
#check @P29.Profiles.G41.unpack
#print axioms P29.Profiles.G41.unpack
#check @P29.Profiles.G41.tail_eq
#print axioms P29.Profiles.G41.tail_eq
#check @P29.Profiles.G41.parts_eq
#print axioms P29.Profiles.G41.parts_eq
#check @P29.Profiles.G41.roundtrip
#print axioms P29.Profiles.G41.roundtrip
#check @P29.Profiles.G41.numeric
#print axioms P29.Profiles.G41.numeric
#check @P29.Profiles.G41.decNumeric
#print axioms P29.Profiles.G41.decNumeric
#check @P29.Profiles.G41.numeric_iff
#print axioms P29.Profiles.G41.numeric_iff
#check @P29.Profiles.G41.accepted
#print axioms P29.Profiles.G41.accepted
#check @P29.Profiles.G41.generate
#print axioms P29.Profiles.G41.generate
#check @P29.Profiles.G41.mem_generate
#print axioms P29.Profiles.G41.mem_generate
#check @P29.Profiles.G41.exact_list
#print axioms P29.Profiles.G41.exact_list
#check @P29.Profiles.G41.candidates
#print axioms P29.Profiles.G41.candidates
#check @P29.Profiles.G41.calls
#print axioms P29.Profiles.G41.calls
#check @P29.Profiles.G41.slots
#print axioms P29.Profiles.G41.slots
#check @P29.Profiles.G41.emit
#print axioms P29.Profiles.G41.emit
#check @P29.Profiles.G41.slots_length
#print axioms P29.Profiles.G41.slots_length
#check @P29.Profiles.G41.slots_nodup
#print axioms P29.Profiles.G41.slots_nodup
#check @P29.Profiles.G41.emit_nodup
#print axioms P29.Profiles.G41.emit_nodup
#check @P29.Profiles.G41.emit_spec
#print axioms P29.Profiles.G41.emit_spec
#check @P29.Profiles.G41.tri
#print axioms P29.Profiles.G41.tri
#check @P29.Profiles.G41.height
#print axioms P29.Profiles.G41.height
#check @P29.Profiles.G41.fromOrder
#print axioms P29.Profiles.G41.fromOrder
#check @P29.Profiles.G41.step
#print axioms P29.Profiles.G41.step
#check @P29.Profiles.G41.tri_mono
#print axioms P29.Profiles.G41.tri_mono
#check @P29.Profiles.G41.height_eq
#print axioms P29.Profiles.G41.height_eq
#check @P29.Profiles.G41.on_domain
#print axioms P29.Profiles.G41.on_domain
#check @P29.G41.W
#print axioms P29.G41.W
#check @P29.G41.M
#print axioms P29.G41.M
#check @P29.G41.R
#print axioms P29.G41.R
#check @P29.G41.S
#print axioms P29.G41.S
#check @P29.G41.B
#print axioms P29.G41.B
#check @P29.G41.fits
#print axioms P29.G41.fits
#check @P29.G41.width
#print axioms P29.G41.width
#check @P29.G41.factor_bits
#print axioms P29.G41.factor_bits
#check @P29.G41.subset_bits
#print axioms P29.G41.subset_bits
#check @P29.G41.trimmed_bits
#print axioms P29.G41.trimmed_bits
#check @P29.G41.merged_bits
#print axioms P29.G41.merged_bits
#check @P29.G41.choose_bits
#print axioms P29.G41.choose_bits
#check @P29.G41.mask_bits
#print axioms P29.G41.mask_bits
#check @P29.G41.intersection_bits
#print axioms P29.G41.intersection_bits
#check @P29.G41.Pairs
#print axioms P29.G41.Pairs
#check @P29.G41.LabelsOf
#print axioms P29.G41.LabelsOf
#check @P29.G41.Space
#print axioms P29.G41.Space
#check @P29.G41.span_card
#print axioms P29.G41.span_card
#check @P29.G41.embed
#print axioms P29.G41.embed
#check @P29.G41.embed_inj
#print axioms P29.G41.embed_inj
#check @P29.G41.label_bound
#print axioms P29.G41.label_bound
#check @P29.G41.labels_length
#print axioms P29.G41.labels_length
#check @P29.G41.space_bits
#print axioms P29.G41.space_bits
#check @P29.G41.coeff_bound
#print axioms P29.G41.coeff_bound
#check @P29.G41.orbit_bound
#print axioms P29.G41.orbit_bound
#check @P29.G41.factorials
#print axioms P29.G41.factorials
#check @P29.G41.partial_numerator
#print axioms P29.G41.partial_numerator
#check @P29.G41.centralizer
#print axioms P29.G41.centralizer
#check @P29.G41.sizes
#print axioms P29.G41.sizes
#check @P29.G41.demands
#print axioms P29.G41.demands
#check @P29.G41.size_le
#print axioms P29.G41.size_le
#check @P29.G41.demand_le
#print axioms P29.G41.demand_le
#check @P29.G41.upper_n
#print axioms P29.G41.upper_n
#check @P29.G41.order_bound
#print axioms P29.G41.order_bound
#check @P29.G41.edge_count
#print axioms P29.G41.edge_count
#check @P29.G41.suffix_bound
#print axioms P29.G41.suffix_bound
#check @P29.G41.L_bound
#print axioms P29.G41.L_bound
#check @P29.G41.rank_bits
#print axioms P29.G41.rank_bits
#check @P29.G41.term_bound
#print axioms P29.G41.term_bound
#check @P29.G41.prefix_bound
#print axioms P29.G41.prefix_bound
#check @P29.G41.labelled_prefix
#print axioms P29.G41.labelled_prefix
#check @P29.G41.ordinary_prefix
#print axioms P29.G41.ordinary_prefix
#check @P29.G41.outputs
#print axioms P29.G41.outputs
#check @P29.G41.Label
#print axioms P29.G41.Label
#check @P29.G41.group
#print axioms P29.G41.group
#check @P29.G41.inc
#print axioms P29.G41.inc
#check @P29.G41.group_len
#print axioms P29.G41.group_len
#check @P29.G41.in_group
#print axioms P29.G41.in_group
#check @P29.G41.in_list
#print axioms P29.G41.in_list
#check @P29.G41.distinct
#print axioms P29.G41.distinct
#check @P29.G41.Grid
#print axioms P29.G41.Grid
#check @P29.G41.coord
#print axioms P29.G41.coord
#check @P29.G41.topCell
#print axioms P29.G41.topCell
#check @P29.G41.fetch
#print axioms P29.G41.fetch
#check @P29.G41.layer
#print axioms P29.G41.layer
#check @P29.G41.run
#print axioms P29.G41.run
#check @P29.G41.fetch_exact
#print axioms P29.G41.fetch_exact
#check @P29.G41.run_exact
#print axioms P29.G41.run_exact
#check @P29.G41.slots_eq
#print axioms P29.G41.slots_eq
#check @P29.G41.cover
#print axioms P29.G41.cover
#check @P29.G41.count_slots
#print axioms P29.G41.count_slots
#check @P29.G41.sub_length
#print axioms P29.G41.sub_length
#check @P29.G41.modulus
#print axioms P29.G41.modulus
#check @P29.G41.delta
#print axioms P29.G41.delta
#check @P29.G41.goal
#print axioms P29.G41.goal
#check @P29.G41.circuit
#print axioms P29.G41.circuit
#check @P29.G41.positive
#print axioms P29.G41.positive
#check @P29.G41.result
#print axioms P29.G41.result
#check @P29.G41.saved_bits
#print axioms P29.G41.saved_bits
#check @P29.G41.grid_formula
#print axioms P29.G41.grid_formula
#check @P29.G41.transition_bound
#print axioms P29.G41.transition_bound
#check @P29.G41.gates
#print axioms P29.G41.gates
#check @P29.G41.value
#print axioms P29.G41.value
#check @P29.G41.perRow
#print axioms P29.G41.perRow
#check @P29.G41.total
#print axioms P29.G41.total
#check @P29.G41.typeCap
#print axioms P29.G41.typeCap
#check @P29.G41.gateCap
#print axioms P29.G41.gateCap
#check @P29.G41.exact_total
#print axioms P29.G41.exact_total
#check @P29.G41.type_bound
#print axioms P29.G41.type_bound
#check @P29.G41.same_card
#print axioms P29.G41.same_card
#check @P29.G41.row_bound
#print axioms P29.G41.row_bound
#check @P29.G41.total_bound
#print axioms P29.G41.total_bound
#check @P29.G41.pitch
#print axioms P29.G41.pitch
#check @P29.G41.gateBits
#print axioms P29.G41.gateBits
#check @P29.G41.circuit_width
#print axioms P29.G41.circuit_width
#check @P29.G41.numerator_width
#print axioms P29.G41.numerator_width
#check @P29.G41.address_width
#print axioms P29.G41.address_width
#check @P29.G41.code_width
#print axioms P29.G41.code_width
#check @P29.G41.gate_envelope
#print axioms P29.G41.gate_envelope
#check @P29.G41.count_and_cost
#print axioms P29.G41.count_and_cost
#check @P29.G41.words
#print axioms P29.G41.words
#check @P29.G41.least_words
#print axioms P29.G41.least_words
#check @P29.G41.words_mono
#print axioms P29.G41.words_mono
#check @P29.G41.mask_cover
#print axioms P29.G41.mask_cover
#check @P29.G41.T3
#print axioms P29.G41.T3
#check @P29.G41.visits
#print axioms P29.G41.visits
#check @P29.G41.join_exponent
#print axioms P29.G41.join_exponent
#check @P29.G41.table_join
#print axioms P29.G41.table_join
#check @P29.G41.Box
#print axioms P29.G41.Box
#check @P29.G41.box_bound
#print axioms P29.G41.box_bound
#check @P29.G41.index_tables
#print axioms P29.G41.index_tables
#check @P29.G41.digit_inj
#print axioms P29.G41.digit_inj
#check @P29.G41.code_image
#print axioms P29.G41.code_image
#check @P29.G41.codeEquiv
#print axioms P29.G41.codeEquiv
#check @P29.G41.sum_codes
#print axioms P29.G41.sum_codes
#check @P29.G41.code_cost
#print axioms P29.G41.code_cost
#check @P29.G41.low_legal
#print axioms P29.G41.low_legal
#check @P29.G41.surplus
#print axioms P29.G41.surplus
#check @P29.G41.branch_bits
#print axioms P29.G41.branch_bits
#check @P29.G41.all_n
#print axioms P29.G41.all_n
#check @P29.G41.macBits
#print axioms P29.G41.macBits
#check @P29.G41.mac_bound
#print axioms P29.G41.mac_bound
#check @P29.G41.cell_width
#print axioms P29.G41.cell_width
#check @P29.G41.fetch_bound
#print axioms P29.G41.fetch_bound
#check @P29.G41.update_bits
#print axioms P29.G41.update_bits
#check @P29.G41.type_weight
#print axioms P29.G41.type_weight
#check @P29.G41.weight_bits
#print axioms P29.G41.weight_bits
#check @P29.G41.setup
#print axioms P29.G41.setup
#check @P29.G41.indexCost
#print axioms P29.G41.indexCost
#check @P29.G41.envelope
#print axioms P29.G41.envelope
#check @P29.G41.indexCap
#print axioms P29.G41.indexCap
#check @P29.G41.fullCap
#print axioms P29.G41.fullCap
#check @P29.G41.envelope_le
#print axioms P29.G41.envelope_le
#check @P29.G41.overhead
#print axioms P29.G41.overhead
#check @P29.G41.capacity
#print axioms P29.G41.capacity
#check @P29.G41.arithmetic
#print axioms P29.G41.arithmetic
#check @P29.G41.bitTime
#print axioms P29.G41.bitTime
#check @P29.G41.whole
#print axioms P29.G41.whole
#check @P29.G41.input_bits
#print axioms P29.G41.input_bits
#check @P29.G41.digit_lengths
#print axioms P29.G41.digit_lengths
#check @P29.G41.short_storage
#print axioms P29.G41.short_storage
#check @P29.G41.big_index
#print axioms P29.G41.big_index
#check @P29.G41.scale
#print axioms P29.G41.scale
#check @P29.G41.ga
#print axioms P29.G41.ga
#check @P29.G41.gm
#print axioms P29.G41.gm
#check @P29.G41.gp
#print axioms P29.G41.gp
#check @P29.G41.gw
#print axioms P29.G41.gw
#check @P29.G41.scale_base
#print axioms P29.G41.scale_base
#check @P29.G41.uniform
#print axioms P29.G41.uniform
#check @P29.G41.join_uniform
#print axioms P29.G41.join_uniform
#check @P29.G41.original_domain
#print axioms P29.G41.original_domain
#check @P29.Profiles.G41.report
#print axioms P29.Profiles.G41.report
#check @P29.Profiles.G41.aliasCheck
#print axioms P29.Profiles.G41.aliasCheck
