package tensor_spectrum_geometry

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_spectrum_geometry.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"vector/tensor/tensor_spectrum_geometry", familyCNF).WithAbbrev(Abbrev{
	// The words on the sites J with labels L: a label of L(s) at every site s of J, the default label off J.
	{Name: "Words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
		"    indexed_functions(J, λs:B. λk:num. 0, L)"},
	// The weight of the matrices M from the word z to the word y: the product over the sites of their entries.
	{Name: "Weight", Text: "λR:ring_ops(A). " +
		"λJ:set(B). " +
		"λM:(B → (num → num) → (num → num) → A). " +
		"λy:(B → num → num). " +
		"λz:(B → num → num). " +
		"    module_sum(R.mul, R.one, J, λs:B. M(s, y(s), z(s)))"},
	// The coefficient at the word y of U carried by the matrices M: the weighted sum of U's coefficients.
	{Name: "MatrixCoeff", Text: "λR:ring_ops(A). " +
		"λJ:set(B). " +
		"λU:site_tensor(A, B). " +
		"λM:(B → (num → num) → (num → num) → A). " +
		"λy:(B → num → num). " +
		"    module_sum(R.add, " +
		"        R.zero, " +
		"        «Words»(J, U.labels), " +
		"        λz:(B → num → num). R.mul(«Weight»(R, J, M, y, z), U.coeff(z)))"},
	// The tag of a label of a direct sum, read at its even places, and its payload, read at its odd places.
	{Name: "tag", Text: "λw:(num → num). λk:num. w(2 * k)"},
	{Name: "payload", Text: "λw:(num → num). λk:num. w(2 * k + 1)"},
	// The word x with its label at the site s replaced by w.
	{Name: "updated", Text: "λx:(B → num → num). λs:B. λw:(num → num). λt:B. COND(t = s, w, x(t))"},
	// The tensor T with its coefficients carried along the map i of scalars.
	{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
		"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
	// The price g of the target ring read back along i at the tensors on J, and zero off them.
	{Name: "Pull", Text: "λR:ring_ops(A). " +
		"λJ:set(B). " +
		"λi:(A → C). " +
		"λg:(site_tensor(C, B) → real). " +
		"λT:site_tensor(A, B). " +
		"    COND(site_tensor_on(R, J, T), g(«Lift»(i, T)), &0)"},
	// The restriction classes of the tensors on J, their sum, product and order read at representatives,
	// their zero, unit and numerals, and the Strassen order they make.
	{Name: "tensorDomain", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    {X:site_tensor(A, B) | site_tensor_on(R, J, X)}"},
	{Name: "mutualRestriction", Text: "λR:ring_ops(A). λJ:set(B). λX Y:site_tensor(A, B). " +
		"    site_restriction(R, J, X, Y) ∧ site_restriction(R, J, Y, X)"},
	{Name: "tensorClasses", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    quotient_on(«tensorDomain»(R, J), «mutualRestriction»(R, J))"},
	{Name: "restrictionRelation", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    relation_on(«tensorDomain»(R, J), «mutualRestriction»(R, J))"},
	{Name: "restrictionClass", Text: "λR:ring_ops(A). λJ:set(B). λT:site_tensor(A, B). " +
		"    equivalence_class(«restrictionRelation»(R, J), T)"},
	{Name: "representative", Text: "λC:set(site_tensor(A, B)). (εt:site_tensor(A, B). t ∈ C)"},
	{Name: "classSum", Text: "λR:ring_ops(A). λJ:set(B). λC D:set(site_tensor(A, B)). " +
		"    «restrictionClass»(R, J, site_direct_sum(R, J, «representative»(C), «representative»(D)))"},
	{Name: "classProduct", Text: "λR:ring_ops(A). λJ:set(B). λC D:set(site_tensor(A, B)). " +
		"    «restrictionClass»(R, J, site_product(R, «representative»(C), «representative»(D)))"},
	{Name: "classOrder", Text: "λR:ring_ops(A). λJ:set(B). λC D:set(site_tensor(A, B)). " +
		"    site_restriction(R, J, «representative»(C), «representative»(D))"},
	{Name: "zeroClass", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    «restrictionClass»(R, J, site_diagonal(R, J, ∅))"},
	{Name: "unitClass", Text: "λR:ring_ops(A). λJ:set(B). «restrictionClass»(R, J, site_unit(R))"},
	{Name: "numeralClass", Text: "λR:ring_ops(A). λJ:set(B). λn:num. " +
		"    monoid_pow(«classSum»(R, J), «zeroClass»(R, J), «unitClass»(R, J), n)"},
	{Name: "powerClass", Text: "λR:ring_ops(A). λJ:set(B). λT:site_tensor(A, B). λn:num. " +
		"    monoid_pow(«classProduct»(R, J), «unitClass»(R, J), «restrictionClass»(R, J, T), n)"},
	{Name: "tensorOrder", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    mk_strassen(«tensorClasses»(R, J), " +
		"        «classSum»(R, J), " +
		"        «classProduct»(R, J), " +
		"        «zeroClass»(R, J), " +
		"        «unitClass»(R, J), " +
		"        «classOrder»(R, J))"},
	{Name: "tensorStrassenOrder", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    strassen_order_on(«tensorOrder»(R, J))"},
}).WithCoerceDomain(RealDomain)
