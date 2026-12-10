// quotient_complex.go — subcomplexes of a cochain complex and the quotient
// of a complex by a family of subsets, one in each degree, on a graded
// host: a class of degree n is a family of cosets that holds a coset of
// N(n) at n and N(m) itself at every other degree, so each degree has its
// own zero. The projection carries a vector to its class, and a map of
// complexes that carries the subsets into each other induces a map of the
// quotients. By a subcomplex, the quotient is a cochain complex and both
// maps are cochain maps (QuotientCochainComplex).

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/registry"
)

// CochainSubcomplexDef — `cochain_subcomplex(R, Q, N)`: N is a subcomplex
// of the cochain complex Q, a submodule of each degree that the coboundary
// carries into the next.
var CochainSubcomplexDef = cochainSubcomplexDefThm{family.Define(registry.DefEntry{
	Name:  "CochainSubcomplexDef",
	Key:   "prop_edbd82b0659cf612",
	Const: "cochain_subcomplex",
	Type:  "ring_ops(A) → complex_ops(A, B) → (num → set(B)) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)). " +
			"    cochain_subcomplex(R, Q, N) ⇔ " +
			"    cochain_complex(R, Q) ∧ " +
			"    (∀n:num. submodule(R, complex_module(Q, n), N(n))) ∧ " +
			"    (∀n:num. ∀u:B. u ∈ N(n) ⇒ Q.d(n, u) ∈ N(n + 1))",
	},
	Deps: []registry.EntryLike{CochainComplex},
	Reading: "The predicate holds cochain_complex(R, Q), so a subcomplex is one " +
		"of a cochain complex and a statement about it asks nothing more of Q. The " +
		"quotient of Q by a subcomplex is a cochain complex (QuotientCochainComplex).",
})}

// QuotientComplexDef — `quotient_complex(Q, N)`: the complex of the cosets
// of N(n) in Q.terms(n), on the host num → set(B).
var QuotientComplexDef = quotientComplexDefThm{family.Define(registry.DefEntry{
	Name:  "QuotientComplexDef",
	Key:   "prop_96583e9d4fc85db0",
	Const: "quotient_complex",
	Type:  "complex_ops(A, B) → (num → set(B)) → complex_ops(A, num → set(B))",
	Equations: []string{
		"∀Q:complex_ops(A, B). ∀N:(num → set(B)). " +
			"    quotient_complex(Q, N) = " +
			"    pack_complex(λγ:(num → set(B)). λδ:(num → set(B)). λm:num. set_mul(Q.add, γ(m), δ(m)), " +
			"        λm:num. N(m), " +
			"        λγ:(num → set(B)). λm:num. set_inv(Q.neg, γ(m)), " +
			"        λr:A. λγ:(num → set(B)). λm:num. quotient_smul(Q.add, Q.smul, N(m), r, γ(m)), " +
			"        λn:num. " +
			"            {γ:(num → set(B)) | " +
			"                γ(n) ∈ left_cosets(Q.add, Q.terms(n), N(n)) ∧ (∀m:num. m ≠ n ⇒ γ(m) = N(m))}, " +
			"        λn:num. λγ:(num → set(B)). λm:num. " +
			"            COND(m = n + 1, set_mul(Q.add, image(Q.d(n), γ(n)), N(n + 1)), N(m)))",
	},
	Reading: "A class of degree n is read at n; at every other degree it holds N " +
		"there, the zero of that degree, since one complex record has one zero. The " +
		"coboundary sends the coset at n to the coset of its image at n + 1, the set " +
		"product with N(n + 1) choosing no representative. It is a cochain complex when " +
		"N is a subcomplex of Q, cochain_subcomplex(R, Q, N); nothing is asked of N here.",
})}

// QuotientComplexClassDef — `quotient_complex_class(Q, N, n, u)`: the class
// of a vector of degree n in the quotient complex.
var QuotientComplexClassDef = quotientComplexClassDefThm{family.Define(registry.DefEntry{
	Name:  "QuotientComplexClassDef",
	Key:   "prop_cb5edc22ccb10e92",
	Const: "quotient_complex_class",
	Type:  "complex_ops(A, B) → (num → set(B)) → num → B → num → set(B)",
	Equations: []string{
		"∀Q:complex_ops(A, B). ∀N:(num → set(B)). ∀n:num. ∀u:B. " +
			"    quotient_complex_class(Q, N, n, u) = λm:num. COND(m = n, left_coset(Q.add, u, N(n)), N(m))",
	},
	Reading: "As n varies, quotient_complex_class(Q, N) is the " +
		"projection of Q onto quotient_complex(Q, N), degree by degree.",
})}

// QuotientComplexMapDef — `quotient_complex_map(Q', N', g, n, γ)`: the map of
// quotient complexes that a map g of the underlying complexes induces.
var QuotientComplexMapDef = quotientComplexMapDefThm{family.Define(registry.DefEntry{
	Name:  "QuotientComplexMapDef",
	Key:   "prop_ed7accc2ad020b6d",
	Const: "quotient_complex_map",
	Type: "complex_ops(A, C) → " +
		"(num → set(C)) → " +
		"(num → B → C) → " +
		"num → " +
		"(num → set(B)) → " +
		"num → " +
		"set(C)",
	Equations: []string{
		"∀Q':complex_ops(A, C). ∀N':(num → set(C)). ∀g:(num → B → C). ∀n:num. ∀γ:(num → set(B)). " +
			"    quotient_complex_map(Q', N', g, n, γ) = λm:num. set_mul(Q'.add, image(g(m), γ(m)), N'(m))",
	},
	Reading: "Each degree's coset is carried by g and widened by N' there, " +
		"so a g that carries N(m) into N'(m) sends the zero of every degree to the " +
		"zero there. Only the target complex is an argument, as for cohomology_map.",
})}

// QuotientCochainComplex — the quotient of a cochain complex by a
// subcomplex is a cochain complex; taking classes is a cochain map onto it,
// with kernel the subcomplex in each degree; and a cochain map carrying the
// subcomplex into a subcomplex of its target induces a cochain map of the
// quotients that takes the class of u to the class of its image.
var QuotientCochainComplex = quotientCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "QuotientCochainComplex",
	Key:  "prop_d67a44b8fe60dad3",
	Deps: []registry.EntryLike{
		CochainSubcomplexDef,
		QuotientComplexDef,
		QuotientComplexClassDef,
		QuotientComplexMapDef,
		CochainComplex,
		CochainMapDef,
		submodule.QuotientModuleOn,
		submodule.QuotientCarrierCoset,
		submodule.QuotientAddCoset,
		submodule.QuotientSmulCoset,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)).",
		Hypotheses: []string{
			"cochain_subcomplex(R, Q, N)",
		},
		Conclusion: "cochain_complex(R, quotient_complex(Q, N)) ∧ " +
			"cochain_map(R, Q, quotient_complex(Q, N), λn:num. quotient_complex_class(Q, N, n)) ∧ " +
			"(∀n:num. " +
			"    image(quotient_complex_class(Q, N, n), Q.terms(n)) = quotient_complex(Q, N).terms(n)) ∧ " +
			"(∀n:num. " +
			"    group_kernel(quotient_complex(Q, N).zero, Q.terms(n), quotient_complex_class(Q, N, n)) = " +
			"    N(n)) ∧ " +
			"(∀Q':complex_ops(A, C). ∀N':(num → set(C)). ∀g:(num → B → C). " +
			"    cochain_subcomplex(R, Q', N') ∧ " +
			"    cochain_map(R, Q, Q', g) ∧ " +
			"    (∀n:num. ∀u:B. u ∈ N(n) ⇒ g(n, u) ∈ N'(n)) ⇒ " +
			"    cochain_map(R, " +
			"        quotient_complex(Q, N), " +
			"        quotient_complex(Q', N'), " +
			"        λn:num. quotient_complex_map(Q', N', g, n)) ∧ " +
			"    (∀n:num. ∀u:B. " +
			"        u ∈ Q.terms(n) ⇒ " +
			"        quotient_complex_map(Q', N', g, n, quotient_complex_class(Q, N, n, u)) = " +
			"        quotient_complex_class(Q', N', n, g(n, u))))",
	}, "Degree by degree the quotient is the quotient module of complex_module(Q, n) by N(n) "+
		"(QuotientModuleOn, QuotientCarrierCoset), padded with N(m) at every other degree m, which is "+
		"the coset of zero there. The operations act on the cosets at n by QuotientAddCoset and "+
		"QuotientSmulCoset and keep N(m) elsewhere, N(m) being a submodule; the coboundary sends u + "+
		"N(n) to Q.d(n, u) + N(n + 1), since Q.d(n) carries N(n) into N(n + 1), so d ∘ d = 0 descends "+
		"from Q. The class map is onto by the carrier's description, and u + N(n) = N(n) exactly when u "+
		"∈ N(n). For g, the image of u + N(n) widened by N'(n) is g(n, u) + N'(n), and at every other "+
		"degree g(m) carries N(m) into N'(m), so the class of u goes to the class of g(n, u); every "+
		"element of a degree being a class, linearity and the coboundary square follow from those of g."),
	Reading: "The hypothesis is the one QuotientComplexDef's reading names: N a subcomplex of Q, a " +
		"submodule of each degree carried by the coboundary into the next. The zero of the quotient, " +
		"λm. N(m), lies in every degree, and the class of u differs from it at n alone, so the kernel " +
		"clause reads the one coset u + N(n). The induced map reads only the target's submodules; N' " +
		"being a subcomplex is what makes it land in the quotient's degrees. The submodules hold 0, " +
		"without which the coboundary's image of a coset, widened by N(n + 1), can be empty. The map " +
		"widens every degree, so g carries N(m) into N'(m) at every m, the padding of a class included.",
})}
