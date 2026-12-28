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

// SiteScaleDef — the tensor T scaled by c over R: T's labels, and at every
// choice of labels c times T's coefficient, the product R's.
var SiteScaleDef = siteScaleDefThm{family.Define(registry.DefEntry{
	Name:  "SiteScaleDef",
	Key:   "prop_41e616a4b8cea4ca",
	Const: "site_scale",
	Type:  "ring_ops(A) → A → site_tensor(A, B) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀c:A. ∀T:site_tensor(A, B). " +
			"    site_scale(R, c, T) = site_tensor_of(T.labels, λy:(B → num → num). c * T.coeff(y))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
	Reading: "The labels are T's whatever c is, so scaling by zero keeps the format and makes " +
		"every coefficient zero. Over a field K the ring is field_ring(K), whose product is K's.",
})}

// SiteIndicatorDef — the indicator over R of the family of words W(x), x in
// E: at a site the letters the words carry there, and coefficient one at
// each word of the family and zero at every other choice of labels.
var SiteIndicatorDef = siteIndicatorDefThm{family.Define(registry.DefEntry{
	Name:  "SiteIndicatorDef",
	Key:   "prop_ba1d58905ce922fa",
	Const: "site_indicator",
	Type:  "ring_ops(A) → set(D) → (D → B → num → num) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀E:set(D). ∀W:(D → B → num → num). " +
			"    site_indicator(R, E, W) = " +
			"    site_tensor_of(λs:B. {W(x, s) | x | x ∈ E}, " +
			"        λz:(B → num → num). COND(∃x:D. x ∈ E ∧ z = W(x), R.one, R.zero))",
	},
	Reading: "The coefficient at a word is one however many members of E carry it. Where every " +
		"word carries λk. 0 that is the one label, so the indicator is a tensor on a finite set of sites " +
		"outside which every word carries λk. 0 (IndicatorOn). With E empty there is no label at any site.",
})}

// SiteCutDef — T is U cut down to its own labels: at every site T's labels
// are among U's, and at every choice of T's labels the two have one
// coefficient. Off T's labels U is not compared with T.
var SiteCutDef = siteCutDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCutDef",
	Key:   "prop_9d6d67addae103fa",
	Const: "site_cut",
	Type:  "site_tensor(A, B) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀T U:site_tensor(A, B). " +
			"    site_cut(T, U) ⇔ " +
			"    (∀s:B. T.labels(s) ⊆ U.labels(s)) ∧ " +
			"    (∀y:(B → num → num). (∀s:B. y(s) ∈ T.labels(s)) ⇒ T.coeff(y) = U.coeff(y))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
})}

// SiteRelabelingDef — φ relabels T onto U, site by site: at each site φ
// sends the labels of T to labels of U and reaches every label of U, and
// U has at the relabeled choice the coefficient T has at each choice of
// its labels.
var SiteRelabelingDef = siteRelabelingDefThm{family.Define(registry.DefEntry{
	Name:  "SiteRelabelingDef",
	Key:   "prop_81b0b258d4cbfe34",
	Const: "site_relabeling",
	Type:  "(B → (num → num) → num → num) → site_tensor(A, B) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀φ:(B → (num → num) → num → num). ∀T U:site_tensor(A, B). " +
			"    site_relabeling(φ, T, U) ⇔ " +
			"    (∀s:B. ∀w:(num → num). w ∈ T.labels(s) ⇒ φ(s, w) ∈ U.labels(s)) ∧ " +
			"    (∀s:B. ∀w:(num → num). w ∈ U.labels(s) ⇒ ∃u:(num → num). u ∈ T.labels(s) ∧ φ(s, u) = w) ∧ " +
			"    (∀y:(B → num → num). (∀s:B. y(s) ∈ T.labels(s)) ⇒ T.coeff(y) = U.coeff(λs:B. φ(s, y(s))))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
	Reading: "φ need not be one-to-one on T's labels at a site; where it is, a " +
		"relabeling is a renaming of the labels, and the two tensors restrict to each other.",
})}

// LabelMatrixDef — the matrix over R of a map ψ of labels: the entry at the
// new label u and the old label v is one where u is ψ(v) and zero
// elsewhere. Applied at a site it carries the basis label v to ψ(v).
var LabelMatrixDef = labelMatrixDefThm{family.Define(registry.DefEntry{
	Name:  "LabelMatrixDef",
	Key:   "prop_aef9dd7ad743b3b1",
	Const: "label_matrix",
	Type:  "ring_ops(A) → ((num → num) → num → num) → (num → num) → (num → num) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀ψ:((num → num) → num → num). " +
			"    label_matrix(R, ψ) = λu v:(num → num). COND(u = ψ(v), R.one, R.zero)",
	},
})}

// IndexCopyDef — the index m of V copies the index l of U, both indices of
// J: U has the label λk. 0 alone at m, V has l's labels at m and U's labels
// at every other index, and V reads U's coefficient, with the label at m
// dropped, where the labels at m and l agree, and zero where they do not.
var IndexCopyDef = indexCopyDefThm{family.Define(registry.DefEntry{
	Name:  "IndexCopyDef",
	Key:   "prop_f19bacc090be6660",
	Const: "index_copy",
	Type:  "ring_ops(A) → set(B) → site_tensor(A, B) → site_tensor(A, B) → B → B → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). ∀U V:site_tensor(A, B). ∀m l:B. " +
			"    index_copy(R, J, U, V, m, l) ⇔ " +
			"    m ∈ J ∧ " +
			"    l ∈ J ∧ " +
			"    l ≠ m ∧ " +
			"    U.labels(m) = {λk:num. 0} ∧ " +
			"    V.labels(m) = U.labels(l) ∧ " +
			"    (∀j:B. j ≠ m ⇒ V.labels(j) = U.labels(j)) ∧ " +
			"    (∀w:(B → num → num). " +
			"        V.coeff(w) = COND(w(m) = w(l), U.coeff(λj:B. COND(j = m, λk:num. 0, w(j))), R.zero))",
	},
	Deps: []registry.EntryLike{SiteLabelsDef, SiteCoeffDef},
})}

// SiteExplicitTapsDef — T, on legs below m placed at the sites z(j), has
// explicit taps of g at the sites of Z: at each point of Z stands a leg of
// T on which every nonzero coefficient carries the label of g at its
// choice of labels.
var SiteExplicitTapsDef = siteExplicitTapsDefThm{family.Define(registry.DefEntry{
	Name:  "SiteExplicitTapsDef",
	Key:   "prop_7b60dfc8920caf29",
	Const: "site_explicit_taps",
	Type: "ring_ops(A) → " +
		"num → " +
		"site_tensor(A, num) → " +
		"(num → B) → " +
		"((num → num → num) → num) → " +
		"set(B) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → B). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(B). " +
			"    site_explicit_taps(R, m, T, z, g, Z) ⇔ " +
			"    ∀c:B. " +
			"        c ∈ Z ⇒ " +
			"        ∃j:num. " +
			"            j < m ∧ " +
			"            z(j) = c ∧ " +
			"            (∀y:(num → num → num). T.coeff(y) ≠ R.zero ⇒ y(j) = number_label(g(y)))",
	},
	Deps: []registry.EntryLike{SiteCoeffDef, NumberLabelDef},
	Reading: "The points of Z are sites of legs of T, so Z is finite (SiteExplicitTapsFinite), " +
		"and it lies in every set holding the sites of the legs (SiteExplicitTapsWithin).",
})}
