// Package field is the aggregator for the field structure, the family
// field/field, and for field theory inside one field on a set: the
// extensions of a subfield and their degree, the algebraic
// elements and their minimal polynomials, finite-extension trace and its
// nondegenerate separable pairing, the norm, the lattice duals and
// codifferents, the automorphisms fixing a subfield,
// the Galois correspondence, the algebraic closure and the splitting
// fields inside it, finite fields with Frobenius and finite linear
// counting, the cyclotomic polynomials and their irreducibility over ℚ,
// the integer orders of powers and of finite sums, the completion of a
// field at an integer valuation, and the
// number fields with their rings of integers, ideals and class numbers. Subfields and automorphism groups remain subsets of
// a fixed carrier or its functions; the one field built in another type
// is the algebraic closure, in a host type fixed by the base field's.
// The trace proof also uses the ordinary polynomial quotient, a set of
// cosets of one polynomial carrier; none of these constructions mints a
// type. Each is one family, the number fields grouped under
// number_field/. quasi_closed_field holds the fields in which a form
// with more variables than its degree has a nontrivial zero, with
// Tsen's theorem; separable_closure the separable closure inside an
// algebraically closed field, the directed union of its finite Galois
// extensions; galois_cohomology the cohomology of its Galois group by
// cochains of finite level, with Hilbert's Theorem 90 for the units.
//
// The ordered fields are here as well: orderings and the sums of squares
// that bound them, order extension, the real closure, and the real
// closed fields, defined by polynomial intermediate values. First-order
// field transfer reads formulas over a ring and over an ordered ring at
// an explicit field carrier: the syntax is integer polynomial while the
// models keep arbitrary carrier types, and the syntax, the coefficient
// encoding and the composition of quantifier elimination are shared.
// Algebraically closed fields and real closed fields have independent
// elimination cores, the real closed one built on sign tables of
// polynomial lists, uniform in the parameters. Their customers are
// Lefschetz's principle, Ax–Grothendieck, the descent of polynomial
// systems along algebraically closed embeddings, polynomial extrema and
// Brouwer's fixed point over a real closed field, and Artin's theorem
// that a nonnegative polynomial is a sum of squares of rational
// functions. chart_ideal reads the ideals of a ring finite free over a
// polynomial line k[t] as linear equations over k[t] and tests membership
// and inclusion by one formula over k, uniformly in parameters.
//
// The number-field cards also cover the analytic continuation of
// Dedekind zeta, prime sums, and the selection of digit primes. The
// critical-line chapter combines these with the tensor price bounds.
package field

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/cyclic_reciprocity"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/cyclic_zero_lift"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_critical_line"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/digit_prime"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/frobenius_primes"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_double_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/idele_class"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/completion_product"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_decomposition_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_norm_index"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/norm_index_bounds"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/prime_excess"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/rational_double_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/rational_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/s_unit_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/short_row"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/two_slot_length"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/window_transform"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/witt_evaluation"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"

	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraically_closed_field_transfer"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraically_closed_quantifier_elimination"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/artin"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ax_grothendieck"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/chart_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/constant_splitting"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/cyclotomic"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_ordering"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/functional_dual"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/gauss_sum"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/laurent_polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/lefschetz"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/multivariate_rational_function"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/class_number"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/different"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/lattice_determinant"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ordered_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ordered_field_polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ordered_ring_formula"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ordered_ring_formula_combinators"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/parametric_sign_table"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/perfect_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_brouwer"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_optimization"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_quotient"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_sign_table"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_system_descent"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/quasi_closed_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/rational_function_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/rational_point_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/real_closed_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/real_closed_field_transfer"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/real_closed_quantifier_elimination"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/real_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/residue_points"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula_combinators"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/semialgebraic_properties"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/separating_parameter"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/uniform_sign_table"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/valued_series"
)
