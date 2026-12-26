import Accounting
import Algorithm
import Barrier
import Base
import Blocks
import Cuts
import Decomposition
import Exchange
import Forest
import Input
import Intervals
import Local
import Main
import Merge
import Normalize
import Opening
import Order
import PaperCore
import Prices
import Reassembly
import Residues
import Resource
import Responsibility
import Ring
import Shorten
import StarPrice
import StarRatio
import StarState
import Stopping
import Thin
import Tightness
import Tours
#print axioms RingAug.weight_nonneg
#print axioms RingAug.weight_sum
#print axioms RingAug.charge_identity
#print axioms RingAug.account
#print axioms RingAug.potential_bounds
#print axioms RingAug.loss_scalar
#print axioms RingAug.one_copy
#print axioms RingAug.remaining
#print axioms RingAug.exchange_bound
#print axioms RingAug.image_of_provenance
#print axioms RingAug.tree_output
#print axioms RingAug.implementation.maximum
#print axioms RingAug.implementation.chosen
#print axioms RingAug.implementation.fees_nonneg
#print axioms RingAug.implementation.aggregate
#print axioms RingAug.implementation.gain_decrease
#print axioms RingAug.implementation.initial_bound
#print axioms RingAug.implementation.feasible
#print axioms RingAug.implementation.trace
#print axioms RingAug.implementation.algorithm_one
#print axioms RingAug.Star.column
#print axioms RingAug.Star.row
#print axioms RingAug.Star.barrier
#print axioms RingAug.harm_le
#print axioms RingAug.Tree.numeric_convex
#print axioms RingAug.Tree.owned
#print axioms RingAug.Tree.root_out
#print axioms RingAug.Tree.not_touched
#print axioms RingAug.Tree.component_bounds
#print axioms RingAug.Tree.delete_iff
#print axioms RingAug.Tree.blocks
#print axioms RingAug.component_lift_iff
#print axioms RingAug.ring_coverage
#print axioms RingAug.recover
#print axioms RingAug.output_bound
#print axioms RingAug.certificate_recovers
#print axioms RingAug.optimum_exists
#print axioms RingAug.cover_sum
#print axioms RingAug.packing_sum
#print axioms RingAug.representatives
#print axioms RingAug.representative_gain
#print axioms RingAug.compare_best
#print axioms RingAug.assembly.membership
#print axioms RingAug.assembly.oldonly
#print axioms RingAug.assembly.emptyold
#print axioms RingAug.assembly.bound
#print axioms RingAug.assembly.bill
#print axioms RingAug.assembly.execute
#print axioms RingAug.Tours.restrict
#print axioms RingAug.Tours.nested
#print axioms RingAug.Tours.many
#print axioms RingAug.Tours.batch
#print axioms RingAug.tour_input.order
#print axioms RingAug.tour_input.root_kept
#print axioms RingAug.tour_input.higher
#print axioms RingAug.tour_input.span
#print axioms RingAug.tour_input.incidence
#print axioms RingAug.Interval.reroot
#print axioms RingAug.Interval.drop_at
#print axioms RingAug.Interval.deletion
#print axioms RingAug.Interval.local_drop
#print axioms RingAug.Interval.spans_iff
#print axioms RingAug.Tree.sandwich
#print axioms RingAug.Tree.subspan
#print axioms RingAug.Tree.extremes
#print axioms RingAug.Tree.member_descends
#print axioms RingAug.Tree.flag
#print axioms RingAug.Tree.contains_chain
#print axioms RingAug.Tree.local_unique
#print axioms RingAug.Tree.same_half
#print axioms RingAug.Tree.child_same
#print axioms RingAug.Tree.local_span
#print axioms RingAug.Initial.pricing.monotone
#print axioms RingAug.Initial.pricing.comparison_bound
#print axioms RingAug.premises.init
#print axioms RingAug.premises.certified_search
#print axioms RingAug.transport
#print axioms RingAug.Tours.extrema
#print axioms RingAug.Tours.cross_left
#print axioms RingAug.Tours.cross_right
#print axioms RingAug.Tours.from_left
#print axioms RingAug.Tours.can_switch
#print axioms RingAug.Tours.merge
#print axioms RingAug.merged.normalize
#print axioms RingAug.merged.certified_result
#print axioms RingAug.Tours.inject_on
#print axioms RingAug.Tours.break_exists
#print axioms RingAug.Tours.break_rank
#print axioms RingAug.Tours.last
#print axioms RingAug.Tours.unique_start
#print axioms RingAug.Tours.segment
#print axioms RingAug.Tours.open_and_compress
#print axioms RingAug.Tree.tail_below
#print axioms RingAug.Tree.lower_depth
#print axioms RingAug.Tree.nest
#print axioms RingAug.Tree.under_arc
#print axioms RingAug.Tree.last_interval
#print axioms RingAug.Tree.between_path
#print axioms RingAug.Tree.descendants_convex
#print axioms RingAug.Tree.child
#print axioms RingAug.Tree.sides
#print axioms RingAug.Tree.side
#print axioms SRAP.actual
#print axioms SRAP.forward
#print axioms SRAP.backward
#print axioms SRAP.intermediate
#print axioms SRAP.iterate
#print axioms SRAP.caps
#print axioms SRAP.shorten
#print axioms SRAP.splice
#print axioms SRAP.append
#print axioms SRAP.first_entry
#print axioms SRAP.open_path
#print axioms SRAP.open_cycle
#print axioms SRAP.glue
#print axioms SRAP.reach_cut
#print axioms SRAP.joint
#print axioms SRAP.flag_merge
#print axioms SRAP.sum_bound
#print axioms SRAP.budget
#print axioms SRAP.telescope
#print axioms SRAP.reverse_path
#print axioms SRAP.blocked_path
#print axioms SRAP.span_filled
#print axioms SRAP.drop_criterion
#print axioms SRAP.trap
#print axioms SRAP.linked_carry
#print axioms SRAP.exact_drop
#print axioms SRAP.untouched
#print axioms SRAP.up_depth
#print axioms SRAP.reattach
#print axioms SRAP.choose_crossing
#print axioms RingAug.Star.walk_lower
#print axioms RingAug.Star.quote_floor
#print axioms RingAug.Star.left_shorter
#print axioms RingAug.Star.right_shorter
#print axioms RingAug.Star.closer
#print axioms RingAug.Star.oriented
#print axioms RingAug.Star.closed_under_moves
#print axioms RingAug.Star.constant_bill
#print axioms RingAug.Star.best_price
#print axioms RingAug.Tree.back_to_base
#print axioms RingAug.Tree.simultaneous
#print axioms RingAug.Tree.preserved
#print axioms RingAug.merged.legal
#print axioms RingAug.merged.cycles
#print axioms RingAug.merged.compressors
#print axioms RingAug.merged.parent_exists
#print axioms RingAug.residues.cheap
#print axioms RingAug.comparison.restricted
#print axioms RingAug.Resource.fixed
#print axioms RingAug.Resource.input
#print axioms RingAug.Resource.poly.down
#print axioms RingAug.Resource.poly.mul
#print axioms RingAug.Resource.poly.add
#print axioms RingAug.Resource.poly.pow
#print axioms RingAug.Resource.copies
#print axioms RingAug.Resource.incidence
#print axioms RingAug.Resource.state_poly
#print axioms RingAug.Resource.search_poly
#print axioms RingAug.Tree.branch
#print axioms RingAug.Tree.outside_side
#print axioms RingAug.Tree.lca_between
#print axioms RingAug.Tree.meet_inside
#print axioms RingAug.Tree.unique_first
#print axioms RingAug.Tree.responsible_iff
#print axioms RingAug.Ring.proper
#print axioms RingAug.Ring.conditional_ring_search
#print axioms RingAug.Tree.length_exists
#print axioms RingAug.Tree.depth_exists
#print axioms RingAug.Tree.safe_move
#print axioms RingAug.Tree.special_or_move
#print axioms RingAug.Tree.decrease
#print axioms RingAug.Tree.finish
#print axioms RingAug.Tree.shorten_to_special
#print axioms RingAug.Star.path_cut
#print axioms RingAug.Star.two_sides
#print axioms RingAug.Star.valid_target
#print axioms RingAug.Star.terminal_suffix
#print axioms RingAug.Star.missing_edges
#print axioms RingAug.Star.lower
#print axioms RingAug.Star.exact_price
#print axioms RingAug.Star.param
#print axioms RingAug.Star.count
#print axioms RingAug.Star.strictly_cheaper
#print axioms RingAug.Star.optimum
#print axioms RingAug.Star.no_gain
#print axioms RingAug.Star.path_feasible
#print axioms RingAug.Star.path_cost
#print axioms RingAug.Star.approaches
#print axioms RingAug.Star.asymptotic
#print axioms RingAug.Star.supported.diff
#print axioms RingAug.Star.supported.singleton_cut
#print axioms RingAug.Star.supported.only_path
#print axioms RingAug.Star.supported.pair_end
#print axioms RingAug.Star.supported.interval_pair
#print axioms RingAug.Star.supported.both_ends
#print axioms RingAug.Star.supported.unique
#print axioms RingAug.Star.supported.trap
#print axioms RingAug.Star.supported.interval_hit
#print axioms RingAug.Star.supported.all_path
#print axioms RingAug.stopped_ratio
#print axioms RingAug.inexact_stop
#print axioms RingAug.prefix_bound
#print axioms RingAug.prefix_length
#print axioms RingAug.first_halt
#print axioms RingAug.Thin.revenue
#print axioms RingAug.Thin.compatible
#print axioms RingAug.Thin.boundary
#print axioms RingAug.Thin.flags
#print axioms RingAug.Thin.merge_value
#print axioms RingAug.Star.used
#print axioms RingAug.Star.locked
#print axioms RingAug.Star.private_phi
#print axioms RingAug.Star.tight
#print axioms RingAug.Star.subdivision
#print axioms RingAug.Tours.link
#print axioms RingAug.Tours.inside
#print axioms RingAug.Tours.incoming
#print axioms RingAug.Tours.route
#print axioms RingAug.Tours.reroute
#print axioms RingAug.Tours.join
#print axioms RingAug.Tours.switched
#print axioms RingAug.Tours.valid_switch
#print axioms RingAug.Tours.first_in
