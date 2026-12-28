// family.go — the two_slot_probe family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package two_slot_probe

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/two_slot_length"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/witt_evaluation"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/witt_vectors"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	_ "github.com/euc-ai/xugo/library/proofs/vector/dot"
	_ "github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed two_slot_probe.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding
// of the natural numbers into the real line. The chapter's table is written
// over the letters its statements bind: a frame 𝒥 with a coding R, χ of the
// integers of its field, a sector I, a floor a and a band of relative
// frequencies from l to u. Where an entry reads further letters of a
// statement, they are named with it.
//
//   - «near»(d) and «far»(j, d) are the two aligned bands as windows at the
//     floor: the rectangle of depth d on the frequencies from l to u, and the
//     one on the band p^j times higher, p the prime of the frame.
//   - «value»(v) says that v is a value of the contexts C in the additive
//     groups of R, and «on»(S, F) that F is a probe of the limit on the
//     additive groups of a coding S.
//   - «tap»(s) is the tap of R at the height s, «floor»(S) the tap of a coding
//     S at the floor, so that «floor»(R) is «tap»(a), and «prefix»(c, d) the
//     prefix of modulus c through the depth d above the floor.
//   - «jets»(d) are the jets of the r labels e at the orders k, in the frame
//     of length L and bound m, on the near band of depth d. «pair jets»(j, d)
//     reads the jets at the orders k₁ on the near band and at the orders k₂
//     on the far band on the first two coordinates of a triple, and «scaled»
//     is «pair jets»(j, h) pulled along multiplication by P.
//   - «taps» are the taps of the constraint rows on the triples, at the
//     heights a + U and a + t, and «contact»(j) the contact of the pairs of
//     labels j steps of the Frobenius apart.
var family = registry.NewFamily("vector/tensor/two_slot_probe", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "near", Text: "λd:real. " +
		"    window_rectangle(a, a + d, momentum_range(I, 𝒥.scale * l, 𝒥.scale * u))"},
	{Name: "far", Text: "λj:num. λd:real. " +
		"    window_rectangle(a, " +
		"        a + d, " +
		"        momentum_range(I, 𝒥.scale * (&𝒥.prime ^ j * l), 𝒥.scale * (&𝒥.prime ^ j * u)))"},
	{Name: "value", Text: "λv:(prod(num, D) → (num → num) → num). " +
		"    probe_limit_argument(jet_system(𝒥).filter, " +
		"        C, " +
		"        λz:prod(num, D). additive_group(R(z)), " +
		"        λz:prod(num, D). I, " +
		"        v)"},
	{Name: "on", Text: "λS:(prod(num, D) → ring_ops(num)). " +
		"λF:(prod(num, D) → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
		"    probe_limit_on(jet_system(𝒥).filter, " +
		"        window_field(jet_system(𝒥)), " +
		"        window_valuation(jet_system(𝒥)), " +
		"        λz:prod(num, D). additive_group(S(z)), " +
		"        λz:prod(num, D). I, " +
		"        F)"},
	{Name: "tap", Text: "λs:real. λz:prod(num, D). " +
		"    probe_tap(window_field(jet_system(𝒥), z), additive_group(R(z)), I, depth_site(s))"},
	{Name: "floor", Text: "λS:(prod(num, D) → ring_ops(num)). λz:prod(num, D). " +
		"    probe_tap(window_field(jet_system(𝒥), z), additive_group(S(z)), I, depth_site(a))"},
	{Name: "prefix", Text: "λc:num. λd:real. λz:prod(num, D). " +
		"    prefix_probe(window_field(jet_system(𝒥), z), additive_group(R(z)), c, I, a, a + d)"},
	{Name: "jets", Text: "λd:real. slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, «near»(d))"},
	{Name: "pair jets", Text: "λj:num. λd:real. λz:prod(num, D). " +
		"    tuple_pair_reading(window_field(jet_system(𝒥), z), " +
		"        R(z), " +
		"        a, " +
		"        slot_jet_join(𝒥, L, m, R, χ, r, e, k₁, I, a, «near»(d), z), " +
		"        slot_jet_join(𝒥, L, m, R, χ, r, e, k₂, I, a, «far»(j, d), z))"},
	{Name: "scaled", Text: "λz:prod(num, D). " +
		"    probe_pull(window_field(jet_system(𝒥), z), " +
		"        λy:num. " +
		"            monoid_pow(arithmetic_tuple_group(R(z), 3).mul, " +
		"                arithmetic_tuple_group(R(z), 3).one, " +
		"                y, " +
		"                P), " +
		"        arithmetic_tuple_group(R(z), 3), " +
		"        depth_site(a), " +
		"        «pair jets»(j, h, z))"},
	{Name: "taps", Text: "λz:prod(num, D). " +
		"    tuple_difference_taps(window_field(jet_system(𝒥), z), R(z), I, a, a + U, a + t)"},
	{Name: "contact", Text: "λj:num. " +
		"    slot_pair_contact(𝒥.prime, " +
		"        j, " +
		"        place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field), " +
		"        r, " +
		"        e, " +
		"        k₁, " +
		"        k₂, " +
		"        l, " +
		"        u)"},
})
