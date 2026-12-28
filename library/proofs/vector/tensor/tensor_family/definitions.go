package tensor_family

import (
	"github.com/euc-ai/xugo/library/registry"
)

// SiteFamilySumDef — the sum of the tensors T(e), e in the finite set E:
// at each site the labels of all of them, which is their common format
// when they have one, and at each choice of labels the sum of their
// coefficients.
var SiteFamilySumDef = siteFamilySumDefThm{family.Define(registry.DefEntry{
	Name:  "SiteFamilySumDef",
	Key:   "prop_114c3edd80b060ad",
	Const: "site_family_sum",
	Type:  "ring_ops(A) → set(D) → (D → site_tensor(A, B)) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀E:set(D). ∀T:(D → site_tensor(A, B)). " +
			"    site_family_sum(R, E, T) = " +
			"    site_tensor_of(λs:B. ⋃{T(e).labels(s) | e | e ∈ E}, " +
			"        λy:(B → num → num). module_sum(R.add, R.zero, E, λe:D. T(e).coeff(y)))",
	},
})}

// SiteJuxtaposeDef — two tensors on numbered legs side by side: T on the
// legs below m and U, its legs renumbered from m on, after it. The
// coefficient at a choice of labels is T's at the labels of the legs below
// m times U's at the labels of the legs from m on.
var SiteJuxtaposeDef = siteJuxtaposeDefThm{family.Define(registry.DefEntry{
	Name:  "SiteJuxtaposeDef",
	Key:   "prop_f1f1ed1cfcb102c2",
	Const: "site_juxtapose",
	Type:  "ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num) → site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). ∀m:num. ∀T U:site_tensor(A, num). " +
			"    site_juxtapose(R, m, T, U) = " +
			"    site_tensor_of(λj:num. COND(j < m, T.labels(j), U.labels(j - m)), " +
			"        λy:(num → num → num). " +
			"            T.coeff(λj:num. COND(j < m, y(j), λk:num. 0)) * U.coeff(λj:num. y(m + j)))",
	},
})}

// SiteTruncateDef — a tensor on numbered legs with its infinite legs cut at
// the level n: a leg with infinitely many labels keeps those of its labels
// that are the labels of the numbers below n, a leg with finitely many labels
// is left alone, and the coefficient is kept where every infinite leg carries
// the label of a number below n and is zero at every other choice of labels.
var SiteTruncateDef = siteTruncateDefThm{family.Define(registry.DefEntry{
	Name:  "SiteTruncateDef",
	Key:   "prop_1cf8863322571773",
	Const: "site_truncate",
	Type:  "ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀T:site_tensor(A, num). " +
			"    site_truncate(R, n, T) = " +
			"    site_tensor_of( " +
			"        λj:num. COND(finite(T.labels(j)), T.labels(j), T.labels(j) ∩ number_labels(n)), " +
			"        λy:(num → num → num). " +
			"            COND(∀j:num. ¬finite(T.labels(j)) ⇒ y(j) ∈ number_labels(n), T.coeff(y), R.zero))",
	},
	Reading: "A leg indexed by all natural numbers carries the labels number_label(i), " +
		"i its index. Every leg of a truncation has finitely many labels, and a tensor whose " +
		"legs all have finitely many labels is its own truncation at every level.",
})}

// LabelCutDef — a choice of labels on numbered legs cut at m: the labels
// of the legs below m kept, the empty label λk. 0 from m on.
var LabelCutDef = labelCutDefThm{family.Define(registry.DefEntry{
	Name:  "LabelCutDef",
	Key:   "prop_b30d0297310c5f76",
	Const: "label_cut",
	Type:  "num → (num → num → num) → num → num → num",
	Equations: []string{
		"∀m:num. ∀y:(num → num → num). label_cut(m, y) = λj:num. COND(j < m, y(j), λk:num. 0)",
	},
})}

// SiteTappedDef — T with k taps of g: the tensor on numbered legs whose
// legs below m are T's and whose legs m to m + k - 1 each carry the label
// of the value g reads off the choice cut at m, among the labels of the
// numbers below q; past them the empty label alone. Its coefficient is T's
// at the cut choice where the taps carry that label and the legs past them
// the empty label, and zero elsewhere.
var SiteTappedDef = siteTappedDefThm{family.Define(registry.DefEntry{
	Name:  "SiteTappedDef",
	Key:   "prop_991b41ebec7eab1d",
	Const: "site_tapped",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"site_tensor(A, num) → " +
		"((num → num → num) → num) → " +
		"site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). ∀m q k:num. ∀T:site_tensor(A, num). ∀g:((num → num → num) → num). " +
			"    site_tapped(R, m, q, k, T, g) = " +
			"    site_tensor_of( " +
			"        λj:num. COND(j < m, T.labels(j), COND(j < m + k, number_labels(q), {λl:num. 0})), " +
			"        λy:(num → num → num). " +
			"            COND((∀r:num. r < k ⇒ y(m + r) = number_label(g(label_cut(m, y)))) ∧ " +
			"                (∀j:num. m + k ≤ j ⇒ y(j) = λl:num. 0), " +
			"                T.coeff(label_cut(m, y)), " +
			"                R.zero))",
	},
	Deps: []registry.EntryLike{LabelCutDef},
	Reading: "The value g is read off T's labels; where T does " +
		"not vanish and g is below q the taps carry labels of their legs.",
})}
