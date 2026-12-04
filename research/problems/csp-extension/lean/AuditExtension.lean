import Theorem

-- Access.lean
#print axioms WeightedCSP.Access.Naming
#print axioms WeightedCSP.Access.emit
#print axioms WeightedCSP.Access.emit_value
#print axioms WeightedCSP.Access.emit_is
#print axioms WeightedCSP.Access.nodeMask
#print axioms WeightedCSP.Access.linkMask
#print axioms WeightedCSP.Access.merged
#print axioms WeightedCSP.Access.nodeLen
#print axioms WeightedCSP.Access.linkLen
#print axioms WeightedCSP.Access.states
#print axioms WeightedCSP.Access.mask_pair
#print axioms WeightedCSP.Access.lab_set
#print axioms WeightedCSP.Access.labels
#print axioms WeightedCSP.Access.naming
#print axioms WeightedCSP.Access.net
#print axioms WeightedCSP.Access.net_value
#print axioms WeightedCSP.Access.nodeLen_eq
#print axioms WeightedCSP.Access.cap_eq
#print axioms WeightedCSP.Access.net_is

-- Blocks.lean
#print axioms WeightedCSP.bucket
#print axioms WeightedCSP.slots
#print axioms WeightedCSP.bucket_bound
#print axioms WeightedCSP.slots_mass
#print axioms WeightedCSP.stateWidth
#print axioms WeightedCSP.valueWidth
#print axioms WeightedCSP.stateWidth_pos
#print axioms WeightedCSP.total_width

-- Compile.lean
#print axioms WeightedCSP.Compile.query_room
#print axioms WeightedCSP.Compile.reader
#print axioms WeightedCSP.Compile.reader_poly
#print axioms WeightedCSP.Compile.output
#print axioms WeightedCSP.Compile.output_poly
#print axioms WeightedCSP.Compile.host
#print axioms WeightedCSP.Compile.host_poly
#print axioms WeightedCSP.Compile.remove_oracle

-- Corollary.lean
#print axioms WeightedCSP.encoded_length_le
#print axioms WeightedCSP.count_weighted_two_csp

-- Correct.lean
#print axioms WeightedCSP.Reader.pairs_fin
#print axioms WeightedCSP.Reader.state_decode
#print axioms WeightedCSP.Reader.valid_node
#print axioms WeightedCSP.Reader.valid_label
#print axioms WeightedCSP.Reader.label_decode
#print axioms WeightedCSP.Reader.interaction_read
#print axioms WeightedCSP.Reader.half_read
#print axioms WeightedCSP.Reader.W_read
#print axioms WeightedCSP.Reader.psi_read
#print axioms WeightedCSP.Reader.f_read
#print axioms WeightedCSP.Reader.answers

-- Counted.lean
#print axioms WeightedCSP.Counted.Solver
#print axioms WeightedCSP.Counted.Counter
#print axioms WeightedCSP.Counted.indexArg
#print axioms WeightedCSP.Counted.index_reader
#print axioms WeightedCSP.Counted.width
#print axioms WeightedCSP.Counted.bits
#print axioms WeightedCSP.Counted.budget
#print axioms WeightedCSP.Counted.RunsAt
#print axioms WeightedCSP.Counted.compose

-- Encode.lean
#print axioms WeightedCSP.Instance.reindex
#print axioms WeightedCSP.Instance.reindex_value
#print axioms WeightedCSP.Instance.reindex_degree
#print axioms WeightedCSP.Instance.ext_data
#print axioms WeightedCSP.Encode.pair
#print axioms WeightedCSP.Encode.pair_pos
#print axioms WeightedCSP.Encode.paired
#print axioms WeightedCSP.Encode.paired_pair
#print axioms WeightedCSP.Encode.graph
#print axioms WeightedCSP.Encode.unaryRow
#print axioms WeightedCSP.Encode.binaryRow
#print axioms WeightedCSP.Encode.records
#print axioms WeightedCSP.Encode.word
#print axioms WeightedCSP.Encode.length_records
#print axioms WeightedCSP.Encode.un_at
#print axioms WeightedCSP.Encode.bin_at
#print axioms WeightedCSP.Encode.magnitude
#print axioms WeightedCSP.Encode.graph_read
#print axioms WeightedCSP.Encode.unary_read
#print axioms WeightedCSP.Encode.binary_read
#print axioms WeightedCSP.Encode.model_word
#print axioms WeightedCSP.Encode.word_length

-- Envelope.lean
#print axioms WeightedCSP.Rate.envelope

-- Factors.lean
#print axioms WeightedCSP.Factors.Factor
#print axioms WeightedCSP.Factors.binary
#print axioms WeightedCSP.Factors.unary
#print axioms WeightedCSP.Factors.eval
#print axioms WeightedCSP.Factors.eval_binary
#print axioms WeightedCSP.Factors.eval_unary
#print axioms WeightedCSP.Factors.Tables
#print axioms WeightedCSP.Factors.value
#print axioms WeightedCSP.Factors.OccurrenceLE
#print axioms WeightedCSP.Factors.BitsLE
#print axioms WeightedCSP.Factors.occupied
#print axioms WeightedCSP.Factors.cell
#print axioms WeightedCSP.Factors.normalize
#print axioms WeightedCSP.Factors.use_cell
#print axioms WeightedCSP.Factors.cell_eval
#print axioms WeightedCSP.Factors.one_cell
#print axioms WeightedCSP.Factors.normalize_value
#print axioms WeightedCSP.Factors.normalize_bits
#print axioms WeightedCSP.Factors.normalize_degree
#print axioms WeightedCSP.Factors.factor_count

-- Input.lean
#print axioms WeightedCSP.Input.Word
#print axioms WeightedCSP.Input.field
#print axioms WeightedCSP.Input.tail
#print axioms WeightedCSP.Input.vertices
#print axioms WeightedCSP.Input.domain
#print axioms WeightedCSP.Input.precision
#print axioms WeightedCSP.Input.payload
#print axioms WeightedCSP.Input.edge
#print axioms WeightedCSP.Input.signed
#print axioms WeightedCSP.Input.unaryWeight
#print axioms WeightedCSP.Input.pairWeight
#print axioms WeightedCSP.Input.model
#print axioms WeightedCSP.Input.signed_bound
#print axioms WeightedCSP.Input.model_bits
#print axioms WeightedCSP.Input.field_unary
#print axioms WeightedCSP.Input.field_poly
#print axioms WeightedCSP.Input.tail_poly
#print axioms WeightedCSP.Input.vertices_unary
#print axioms WeightedCSP.Input.vertices_poly
#print axioms WeightedCSP.Input.domain_unary
#print axioms WeightedCSP.Input.domain_poly
#print axioms WeightedCSP.Input.prec_unary
#print axioms WeightedCSP.Input.prec_poly
#print axioms WeightedCSP.Input.payload_poly
#print axioms WeightedCSP.Input.edge_poly
#print axioms WeightedCSP.Input.signed_poly
#print axioms WeightedCSP.Input.unaryWeight_poly
#print axioms WeightedCSP.Input.pairWeight_poly

-- Main.lean
#print axioms WeightedCSP.limits_mono
#print axioms WeightedCSP.padded_is
#print axioms WeightedCSP.simulation_budget
#print axioms WeightedCSP.machine_exp

-- Normalize.lean
#print axioms WeightedCSP.Raw.mask
#print axioms WeightedCSP.Raw.mergedWeight
#print axioms WeightedCSP.Raw.build
#print axioms WeightedCSP.Raw.preprocess
#print axioms WeightedCSP.Raw.mask_read
#print axioms WeightedCSP.Raw.weight_merged
#print axioms WeightedCSP.Raw.build_eq
#print axioms WeightedCSP.Raw.preprocess_encode
#print axioms WeightedCSP.Raw.entry_poly
#print axioms WeightedCSP.Raw.left_poly
#print axioms WeightedCSP.Raw.right_poly
#print axioms WeightedCSP.Raw.weight_poly
#print axioms WeightedCSP.Raw.mask_poly
#print axioms WeightedCSP.Raw.merged_poly
#print axioms WeightedCSP.Raw.header_poly
#print axioms WeightedCSP.Raw.packet_poly
#print axioms WeightedCSP.Raw.preprocess_poly

-- Ordinary.lean
#print axioms WeightedCSP.ordinary_preprocess
#print axioms WeightedCSP.ordinary_count

-- Prepare.lean
#print axioms WeightedCSP.Prepare.volume
#print axioms WeightedCSP.Prepare.metadata
#print axioms WeightedCSP.Prepare.map_range
#print axioms WeightedCSP.Prepare.metadata_eq
#print axioms WeightedCSP.Prepare.volume_unary
#print axioms WeightedCSP.Prepare.slots_unary
#print axioms WeightedCSP.Prepare.state_unary
#print axioms WeightedCSP.Prepare.value_unary
#print axioms WeightedCSP.Prepare.widths_sum_bound
#print axioms WeightedCSP.Prepare.node_sum_unary
#print axioms WeightedCSP.Prepare.link_sum_unary
#print axioms WeightedCSP.Prepare.metadata_poly
#print axioms WeightedCSP.Prepare.halfRate
#print axioms WeightedCSP.Prepare.half_ge
#print axioms WeightedCSP.Prepare.half_lt
#print axioms WeightedCSP.Prepare.schedule

-- Rate.lean
#print axioms WeightedCSP.Rate.Extras
#print axioms WeightedCSP.Rate.width_volume
#print axioms WeightedCSP.Rate.floor_le_pow
#print axioms WeightedCSP.Rate.scale
#print axioms WeightedCSP.Rate.vn_le_scale
#print axioms WeightedCSP.Rate.basic_extras

-- Raw.lean
#print axioms WeightedCSP.Raw.record
#print axioms WeightedCSP.Raw.record_length
#print axioms WeightedCSP.Raw.rows
#print axioms WeightedCSP.Raw.width
#print axioms WeightedCSP.Raw.encode
#print axioms WeightedCSP.Raw.entry
#print axioms WeightedCSP.Raw.left
#print axioms WeightedCSP.Raw.right
#print axioms WeightedCSP.Raw.weight
#print axioms WeightedCSP.Raw.drops
#print axioms WeightedCSP.Raw.flat_length
#print axioms WeightedCSP.Raw.rows_length
#print axioms WeightedCSP.Raw.rows_get
#print axioms WeightedCSP.Raw.entry_read
#print axioms WeightedCSP.Raw.endpoint_fits
#print axioms WeightedCSP.Raw.left_read
#print axioms WeightedCSP.Raw.right_read
#print axioms WeightedCSP.Raw.weight_read
#print axioms WeightedCSP.Raw.encode_length

-- Reader.lean
#print axioms WeightedCSP.Reader.widths
#print axioms WeightedCSP.Reader.chunk
#print axioms WeightedCSP.Reader.valid
#print axioms WeightedCSP.Reader.readDigit
#print axioms WeightedCSP.Reader.node
#print axioms WeightedCSP.Reader.link
#print axioms WeightedCSP.Reader.stateAt
#print axioms WeightedCSP.Reader.vertexProduct
#print axioms WeightedCSP.Reader.pairsProduct
#print axioms WeightedCSP.Reader.withinProduct
#print axioms WeightedCSP.Reader.across
#print axioms WeightedCSP.Reader.psi
#print axioms WeightedCSP.Reader.half
#print axioms WeightedCSP.Reader.labelAt
#print axioms WeightedCSP.Reader.side
#print axioms WeightedCSP.Reader.answer
#print axioms WeightedCSP.Reader.sum_widths
#print axioms WeightedCSP.Reader.chunk_eq
#print axioms WeightedCSP.Reader.valid_iff
#print axioms WeightedCSP.Reader.dig_poly
#print axioms WeightedCSP.Reader.maskN_poly
#print axioms WeightedCSP.Reader.maskL_poly
#print axioms WeightedCSP.Reader.widths_poly
#print axioms WeightedCSP.Reader.chunk_poly
#print axioms WeightedCSP.Reader.valid_poly
#print axioms WeightedCSP.Reader.read_poly
#print axioms WeightedCSP.Reader.node_poly
#print axioms WeightedCSP.Reader.link_poly
#print axioms WeightedCSP.Reader.at_poly
#print axioms WeightedCSP.Reader.pp_poly
#print axioms WeightedCSP.Reader.vertex_poly
#print axioms WeightedCSP.Reader.within_poly
#print axioms WeightedCSP.Reader.across_poly
#print axioms WeightedCSP.Reader.half_poly
#print axioms WeightedCSP.Reader.psi_poly
#print axioms WeightedCSP.Reader.label_poly
#print axioms WeightedCSP.Reader.side_poly
#print axioms WeightedCSP.Reader.answer_poly

-- Serial.lean
#print axioms WeightedCSP.Serial.header
#print axioms WeightedCSP.Serial.field_prefix
#print axioms WeightedCSP.Serial.tail_prefix
#print axioms WeightedCSP.Serial.packet
#print axioms WeightedCSP.Serial.packet_length
#print axioms WeightedCSP.Serial.drop_packets
#print axioms WeightedCSP.Serial.wrap
#print axioms WeightedCSP.Serial.v_wrap
#print axioms WeightedCSP.Serial.n_wrap
#print axioms WeightedCSP.Serial.w_wrap
#print axioms WeightedCSP.Serial.data_wrap
#print axioms WeightedCSP.Serial.at_edge
#print axioms WeightedCSP.Serial.signed_at
#print axioms WeightedCSP.Serial.wrap_length

-- Theorem.lean
#print axioms WeightedCSP.factor_network_value
#print axioms WeightedCSP.factor_sizes
#print axioms WeightedCSP.compare_exponents
#print axioms WeightedCSP.count_bounded_occurrence

-- Upstream.lean
#print axioms WeightedCSP.root17_spec
#print axioms WeightedCSP.sum_names

-- WeightedCSP.lean
#print axioms WeightedCSP.Instance
#print axioms WeightedCSP.Instance.DegreeLE
#print axioms WeightedCSP.Instance.BitsLE
#print axioms WeightedCSP.Instance.value
#print axioms WeightedCSP.Instance.network
#print axioms WeightedCSP.Instance.interaction
#print axioms WeightedCSP.Instance.value_network
#print axioms WeightedCSP.Instance.network_sized
#print axioms WeightedCSP.Instance.value_grouped
#print axioms WeightedCSP.Instance.grouped_sized

-- Wires.lean
#print axioms WeightedCSP.Wires.digWidth
#print axioms WeightedCSP.Wires.wordOK
#print axioms WeightedCSP.Wires.digit
#print axioms WeightedCSP.Wires.total
#print axioms WeightedCSP.Wires.chunksCode
#print axioms WeightedCSP.Wires.chunks_mem
#print axioms WeightedCSP.Wires.chunks_dec
#print axioms WeightedCSP.Wires.total_eq_sum
