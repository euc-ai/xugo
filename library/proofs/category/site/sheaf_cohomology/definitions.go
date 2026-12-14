// definitions.go — sheaf cohomology as the cohomology of the complex of
// sections of the Godement resolution, and the sheaves without cohomology
// in positive degrees; the cohomology over an object vanishes in a degree
// exactly when that complex is exact there.

package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SheafCohomologyDef — The cohomology of a sheaf of modules over an object:
// the cohomology of the complex of sections of its Godement resolution.
var SheafCohomologyDef = sheafCohomologyDefThm{family.Define(registry.DefEntry{
	Name:  "SheafCohomologyDef",
	Key:   "prop_60401d515e3ccba2",
	Const: "sheaf_cohomology",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"num → " +
		"module_ops(B, set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num. " +
			"    sheaf_cohomology(R, C, X, P, a, F, res, U, n) = " +
			"    cohomology_module(godement_complex(R, C, X, P, a, F, res, U), n)",
	},
	Reading: "The family of points is part of the data: the definition reads the points " +
		"and no coverage. It is the cohomology of the sheaf when the family is conservative " +
		"for the coverage the sheaf is a sheaf for; that two conservative families give " +
		"isomorphic modules is true and is no member here. A class is a coset of cocycles.",
})}

// SheafAcyclicDef — A sheaf whose cohomology vanishes in positive degrees over
// every object.
var SheafAcyclicDef = sheafAcyclicDefThm{family.Define(registry.DefEntry{
	Name:  "SheafAcyclicDef",
	Key:   "prop_c3e51781d1554524",
	Const: "sheaf_acyclic",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"    sheaf_acyclic(R, C, X, P, a, F, res) ⇔ " +
			"    (∀U:A. ∀n:num. " +
			"        U ∈ C.objects ∧ 0 < n ⇒ " +
			"        cocycles(godement_complex(R, C, X, P, a, F, res, U), n) = " +
			"        coboundaries(godement_complex(R, C, X, P, a, F, res, U), n))",
	},
	Reading: "Vanishing is stated as cocycles being coboundaries, which for a " +
		"cochain complex says the cohomology module has one point. It is asked over " +
		"every object, not only a terminal one. A category with no object makes it hold.",
})}

// SheafCohomologyTrivialIffExact — the cohomology of a presheaf of modules
// on a pointed site over an object vanishes in a degree exactly when the
// complex of sections of its Godement resolution over the object is exact
// there: those sections form a cochain complex
// (godement_complex.GodementComplexes), whose cohomology module has the
// classes as carrier and the coboundaries as zero
// (cochain_complex.CohomologyClassCarrier), and a complex has the one class
// exactly when it is exact (cochain_complex.CohomologyTrivialIffExact).
var SheafCohomologyTrivialIffExact = sheafCohomologyTrivialIffExactThm{family.Add(registry.ProofEntry{
	Name: "SheafCohomologyTrivialIffExact",
	Key:  "prop_9fa4e38c0f1113da",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "«cohomology».carrier = {«cohomology».zero} ⇔ " +
			"cocycles(«complex», n) = coboundaries(«complex», n)",
		Abbrev: Abbrev{
			{Name: "cohomology", Text: "sheaf_cohomology(R, C, X, P, a, F, res, U, n)"},
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		n *Expr[Nat],
		coverage, points, presheaf, object Fact,
	) {
		complex := b.Have(
			"the sections of the Godement resolution of F over U form a cochain complex",
			"cochain_complex(R, «complex»)",
			By(
				coverage,
				points,
				presheaf,
				object,
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		b.Show(
			"its cohomology module has the classes as carrier and "+
				"the coboundaries as zero, and exactness is the one class",
			By(
				SheafCohomologyDef,
				cochain_complex.CochainExactAtDef,
				At(cochain_complex.CohomologyClassCarrier, b.Term("«complex»"), n),
				cochain_complex.CohomologyTrivialIffExact.Read(complex).AsFact().At(n)))
	}),
})}
