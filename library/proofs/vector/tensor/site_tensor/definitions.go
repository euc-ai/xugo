// definitions.go — the chapter's definitional layer: tensors whose local
// spaces stand at sites, the one-site linear maps between them, the
// restriction order those maps generate, and the three operations a
// spectral point is asked to respect: the unit tensor, the tensor product
// and the direct sum; the sum of two tensors; and the factorizations of a
// tensor across a cut of its sites.

package site_tensor

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	// The equations below spell these chapters' constants: the imports
	// initialize their mints before the equations are read.
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_parity"
	_ "github.com/euc-ai/xugo/library/proofs/relations/closure"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// recordRows are the recursive-type universe's rows a record's
// derivations read, and the pair rows its two-part payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// SiteTensorData — the record `site_tensor(A, B)`: `site_tensor_of(L, c)`
// is the tensor whose local space at the site s has the labels `L(s)` as
// its basis and whose coefficient at a choice y of one label per site is
// `c(y)`. Under a binder T of the type, `T.labels(s)` and `T.coeff(y)`.
var SiteTensorData = family.DefineData(registry.DataEntry{
	Name:   "SiteTensor",
	Type:   "site_tensor",
	Params: []string{"A", "B"},
	Constructors: []proof.DataConstructorSpec{
		{Name: "site_tensor_of", Args: []string{"B → set(num → num)", "(B → num → num) → A"}},
	},
	Fields: []registry.DataField{
		{Name: "SiteLabelsDef", Const: "site_labels", Field: "labels"},
		{Name: "SiteCoeffDef", Const: "site_coeff", Field: "coeff"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "SiteTensorInduction",
		Recursion:      "SiteTensorRecursion",
		Injective:      "SiteTensorOfInjective",
		Extensionality: "SiteTensorEq",
	},
	Deps: recordRows,
})

// LabelPairDef — two labels as one: the first at the even places, the
// second at the odd. A label of a tensor product is the pair of a label
// of each factor, and the pair of the label `λk. 0` with itself is that
// label again.
var LabelPairDef = labelPairDefThm{family.Define(registry.DefEntry{
	Name:  "LabelPairDef",
	Key:   "prop_25576088367ee8b5",
	Const: "label_pair",
	Type:  "(num → num) → (num → num) → num → num",
	Equations: []string{
		"∀u v:(num → num). ∀k:num. label_pair(u, v, k) = COND(nat_even(k), u(div(k, 2)), v(div(k, 2)))",
	},
})}

// NumberLabelDef — the number a as a label: a at the first place, 0
// after it. The labels of a local space of dimension q are the numbers
// below q, and the number 0 is the label `λk. 0`.
var NumberLabelDef = numberLabelDefThm{family.Define(registry.DefEntry{
	Name:  "NumberLabelDef",
	Key:   "prop_e87aac9b43fa1a3",
	Const: "number_label",
	Type:  "num → num → num",
	Equations: []string{
		"∀a k:num. number_label(a, k) = COND(k = 0, a, 0)",
	},
})}

// NumberLabelsDef — the standard labels of a local space of dimension k:
// the numbers below k, read as labels.
var NumberLabelsDef = numberLabelsDefThm{family.Define(registry.DefEntry{
	Name:  "NumberLabelsDef",
	Key:   "prop_749bd09b19342142",
	Const: "number_labels",
	Type:  "num → set(num → num)",
	Equations: []string{
		"∀k:num. number_labels(k) = {number_label(i) | i | i < k}",
	},
	Deps: []registry.EntryLike{NumberLabelDef},
	// The closers read x ∈ number_labels(k) as ∃i. i < k ∧ x = number_label(i).
	MembershipRead: true,
})}

// SiteTensorOnDef — T is a tensor over the ring R on the finite set of
// sites J: each local space has finitely many labels, a site outside J
// has the one label `λk. 0`, and the coefficients lie in R's carrier at
// a choice of labels and are zero elsewhere.
var SiteTensorOnDef = siteTensorOnDefThm{family.Define(registry.DefEntry{
	Name:  "SiteTensorOnDef",
	Key:   "prop_e33b13f682d37cc8",
	Const: "site_tensor_on",
	Type:  "ring_ops(A) → set(B) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). " +
			"    site_tensor_on(R, J, T) ⇔ " +
			"    finite(J) ∧ " +
			"    (∀s:B. finite(T.labels(s))) ∧ " +
			"    (∀s:B. s ∉ J ⇒ T.labels(s) = {λk:num. 0}) ∧ " +
			"    (∀y:(B → num → num). " +
			"        y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ T.coeff(y) ∈ R.carrier) ∧ " +
			"    (∀y:(B → num → num). " +
			"        y ∉ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ T.coeff(y) = R.zero)",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
})}

// SiteUnitDef — the unit tensor: the label `λk. 0` at every site, and
// coefficient one at the one choice of labels.
var SiteUnitDef = siteUnitDefThm{family.Define(registry.DefEntry{
	Name:  "SiteUnitDef",
	Key:   "prop_81fdec8b03369c65",
	Const: "site_unit",
	Type:  "ring_ops(A) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"    site_unit(R) = " +
			"    site_tensor_of(λs:B. {λk:num. 0}, " +
			"        λy:(B → num → num). COND(y = (λs:B. λk:num. 0), R.one, R.zero))",
	},
})}

// SiteDiagonalDef — the diagonal tensor sharing one label among the
// sites S: the labels L at each site of S and the one label λk. 0 off S,
// and coefficient one exactly where every site of S carries the same label
// of L and every other site λk. 0. With S a pair of sites it is a wire, the
// identity matrix on L between them.
var SiteDiagonalDef = siteDiagonalDefThm{family.Define(registry.DefEntry{
	Name:  "SiteDiagonalDef",
	Key:   "prop_857b0d66a78b98a4",
	Const: "site_diagonal",
	Type:  "ring_ops(A) → set(B) → set(num → num) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀S:set(B). ∀L:set(num → num). " +
			"    site_diagonal(R, S, L) = " +
			"    site_tensor_of(λs:B. COND(s ∈ S, L, {λk:num. 0}), " +
			"        λy:(B → num → num). " +
			"            COND(∃l:(num → num). l ∈ L ∧ y = (λs:B. COND(s ∈ S, l, λk:num. 0)), R.one, R.zero))",
	},
})}

// SiteMapDef — the linear map M applied at the site s: the labels at s
// become L, and the new coefficient at a choice y is zero unless y(s) lies
// in L and y takes T's labels at the other sites; then it sums, over the
// old labels u at s, the entry `M(y(s), u)` times the old coefficient with
// u put at s.
var SiteMapDef = siteMapDefThm{family.Define(registry.DefEntry{
	Name:  "SiteMapDef",
	Key:   "prop_64972041bd5eb7d6",
	Const: "site_map",
	Type: "ring_ops(A) → " +
		"B → " +
		"set(num → num) → " +
		"((num → num) → (num → num) → A) → " +
		"site_tensor(A, B) → " +
		"site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀T:site_tensor(A, B). " +
			"    site_map(R, s, L, M, T) = " +
			"    site_tensor_of(λt:B. COND(t = s, L, T.labels(t)), " +
			"        λy:(B → num → num). " +
			"            COND(y(s) ∈ L ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)), " +
			"                module_sum(R.add, " +
			"                    R.zero, " +
			"                    T.labels(s), " +
			"                    λu:(num → num). M(y(s), u) * T.coeff(λt:B. COND(t = s, u, y(t)))), " +
			"                R.zero))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
})}

// SiteRestrictionDef — T is a restriction of U on the sites J: U is a
// tensor on J, and T comes from U by finitely many linear maps, each at
// one site of J with finitely many new labels and entries in R's
// carrier.
var SiteRestrictionDef = siteRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "SiteRestrictionDef",
	Key:   "prop_f33683a6634bee96",
	Const: "site_restriction",
	Type:  "ring_ops(A) → set(B) → site_tensor(A, B) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B). " +
			"    site_restriction(R, J, T, U) ⇔ " +
			"    site_tensor_on(R, J, U) ∧ " +
			"    reflexive_transitive_closure(λX:site_tensor(A, B). " +
			"        λY:site_tensor(A, B). " +
			"        ∃s:B. " +
			"        ∃L:set(num → num). " +
			"        ∃M:((num → num) → (num → num) → A). " +
			"            s ∈ J ∧ " +
			"            finite(L) ∧ " +
			"            (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ " +
			"            X = site_map(R, s, L, M, Y), " +
			"        T, " +
			"        U)",
	},
	Deps: []registry.EntryLike{SiteTensorOnDef, SiteMapDef},
})}

// SiteProductDef — the tensor product: at each site the pairs of a label
// of T and a label of U, and at a choice of pairs the product of T's
// coefficient at the first labels and U's at the second.
var SiteProductDef = siteProductDefThm{family.Define(registry.DefEntry{
	Name:  "SiteProductDef",
	Key:   "prop_693826f9d7ef2ac5",
	Const: "site_product",
	Type:  "ring_ops(A) → site_tensor(A, B) → site_tensor(A, B) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀T U:site_tensor(A, B). " +
			"    site_product(R, T, U) = " +
			"    site_tensor_of(λs:B. {label_pair(u, v) | u, v | u ∈ T.labels(s) ∧ v ∈ U.labels(s)}, " +
			"        λz:(B → num → num). " +
			"            COND(∀s:B. ∃u v:(num → num). " +
			"                    u ∈ T.labels(s) ∧ v ∈ U.labels(s) ∧ z(s) = label_pair(u, v), " +
			"                T.coeff(λs:B. λk:num. z(s)(2 * k)) * U.coeff(λs:B. λk:num. z(s)(2 * k + 1)), " +
			"                R.zero))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef, LabelPairDef},
})}

// SiteDirectSumDef — the direct sum on the sites J: at each site of J
// the labels of T tagged 0 and those of U tagged 1, so that the two
// summands occupy separate blocks of every local space; T's coefficients
// where every site of J carries a tag 0, U's where every one carries a
// tag 1, and zero at a mixed choice.
var SiteDirectSumDef = siteDirectSumDefThm{family.Define(registry.DefEntry{
	Name:  "SiteDirectSumDef",
	Key:   "prop_844021f514850a7",
	Const: "site_direct_sum",
	Type:  "ring_ops(A) → set(B) → site_tensor(A, B) → site_tensor(A, B) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B). " +
			"    site_direct_sum(R, J, T, U) = " +
			"    site_tensor_of(λs:B. " +
			"            COND(s ∈ J, " +
			"                {label_pair(number_label(0), u) | u | u ∈ T.labels(s)} ∪ " +
			"                {label_pair(number_label(1), v) | v | v ∈ U.labels(s)}, " +
			"                {λk:num. 0}), " +
			"        λz:(B → num → num). " +
			"            COND((∀s:B. " +
			"                    s ∈ J ⇒ " +
			"                    ∃u:(num → num). u ∈ T.labels(s) ∧ z(s) = label_pair(number_label(0), u)) ∧ " +
			"                (∀s:B. s ∉ J ⇒ z(s) = (λk:num. 0)), " +
			"                T.coeff(λs:B. λk:num. z(s)(2 * k + 1)), " +
			"                COND((∀s:B. " +
			"                        s ∈ J ⇒ " +
			"                        ∃v:(num → num). " +
			"                            v ∈ U.labels(s) ∧ z(s) = label_pair(number_label(1), v)) ∧ " +
			"                    (∀s:B. s ∉ J ⇒ z(s) = (λk:num. 0)), " +
			"                    U.coeff(λs:B. λk:num. z(s)(2 * k + 1)), " +
			"                    R.zero)))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef, LabelPairDef, NumberLabelDef},
})}

// SiteSumDef — the sum of two tensors, with T's labels: at each choice of
// labels the sum of T's coefficient and U's.
var SiteSumDef = siteSumDefThm{family.Define(registry.DefEntry{
	Name:  "SiteSumDef",
	Key:   "prop_520ac0966a9e6607",
	Const: "site_sum",
	Type:  "ring_ops(A) → site_tensor(A, B) → site_tensor(A, B) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀T U:site_tensor(A, B). " +
			"    site_sum(R, T, U) = site_tensor_of(T.labels, fun_add(R.add, T.coeff, U.coeff))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
})}

// SiteCutFactorizationDef — T factors across the cut S of its sites J
// through the index set K: there are functions p(i, ·) and q(i, ·) of a
// choice of labels, one pair for each index i of K, with values in R,
// such that at each choice x of T's labels on J the coefficient is the sum
// over K of p(i, x read on S) · q(i, x read on J ∖ S), a choice read on a
// side of the cut taking the label λk. 0 off that side. Through a single
// index it says that T is rank one across the cut.
var SiteCutFactorizationDef = siteCutFactorizationDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCutFactorizationDef",
	Key:   "prop_f540cd7033d597ed",
	Const: "site_cut_factorization",
	Type:  "ring_ops(A) → set(B) → set(B) → set(C) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀J S:set(B). ∀K:set(C). ∀T:site_tensor(A, B). " +
			"    site_cut_factorization(R, J, S, K, T) ⇔ " +
			"    ∃p q:(C → (B → num → num) → A). " +
			"        (∀i:C. ∀x:(B → num → num). p(i, x) ∈ R.carrier ∧ q(i, x) ∈ R.carrier) ∧ " +
			"        (∀x:(B → num → num). " +
			"            x ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ " +
			"            T.coeff(x) = " +
			"            module_sum(R.add, " +
			"                R.zero, " +
			"                K, " +
			"                λi:C. " +
			"                    p(i, normalize_on(S, λk:num. 0, x)) * " +
			"                    q(i, normalize_on(J ∖ S, λk:num. 0, x))))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
	Reading: "Only the choices of T's labels on J, with λk. 0 off J, are " +
		"constrained, and the factors are read on each side of the cut alone, so p(i, ·) " +
		"sees the labels on S and q(i, ·) those on J ∖ S. K is not asked to be finite. A " +
		"cut S reaching outside J reads as S ∩ J, since a choice takes λk. 0 off J.",
})}

// SiteNonzeroDef — T is nonzero over R: some choice of labels has a
// coefficient other than R's zero.
var SiteNonzeroDef = siteNonzeroDefThm{family.Define(registry.DefEntry{
	Name:  "SiteNonzeroDef",
	Key:   "prop_54c0334de4abe221",
	Const: "site_nonzero",
	Type:  "ring_ops(A) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀T:site_tensor(A, B). " +
			"    site_nonzero(R, T) ⇔ ∃x:(B → num → num). T.coeff(x) ≠ R.zero",
	},
	Deps: []registry.EntryLike{SiteCoeffDef},
})}
