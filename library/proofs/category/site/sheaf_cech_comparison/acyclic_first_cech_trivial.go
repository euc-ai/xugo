package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/registry"
)

type acyclicCechCochain = Fun[Prod[Nat, Fun[Nat, Prod[M, M]]], D]

type acyclicCechClass = Set[Prod[Set[M], acyclicCechCochain]]

// acyclicFirstCechTrivial — a Čech-acyclic sheaf has no first Čech
// cohomology over an object: a first Čech class is represented by a
// cocycle on a cover, which acyclicity makes a coboundary, whose class is
// zero.
var acyclicFirstCechTrivial = acyclicFirstCechTrivialThm{family.Add(registry.ProofEntry{
	Name: "acyclicFirstCechTrivial",
	Key:  "prop_cd5041950c71543b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"cech_acyclic(R, C, J, F, res)",
			"γ ∈ «first».carrier",
		},
		Conclusion: "γ = «first».zero",
		Abbrev: Abbrev{
			{Name: "first", Text: "site_first_cohomology(R, C, J, F, res, U)"},
			{Name: "class", Text: "site_cech_class(R, C, J, F, res, U)"},
			{Name: "Q", Text: "site_cech_complex(R, C, F, res)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		γ *Expr[acyclicCechClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the module sheaf",
			"the object",
			"Čech acyclicity",
			"the first Čech class")
		S, c, rep := b.Obtain2As[Set[M], acyclicCechCochain](
			"take a Čech cocycle representing the class",
			"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). S∈J(U) ∧ c∈cocycles(«Q»(S),1) ∧ γ=«class»(S,c)",
			By(h[4], At(first_cech.FirstCechRepresented, R, C, J, F, res, U, γ)))
		parts := b.Conjuncts(
			rep,
			"the cover",
			"the cocycle",
			"the chosen representative gives the specified class")
		positive := b.Have(
			"degree one is positive",
			"0<1",
			ByArith())
		exact := b.Have(
			"the covering Čech complex is exact at degree one",
			"cocycles(«Q»(S),1)=coboundaries(«Q»(S),1)",
			By(
				h[2],
				parts[0],
				positive,
				b.Unfolded(h[3], godement_germ_families.CechAcyclicDef).At(U, S, b.Ctx().Nat(1))))
		bound := b.Have(
			"the representing cocycle is a boundary",
			"c∈coboundaries(«Q»(S),1)",
			By(exact, parts[1]))
		zero := b.Have(
			"a boundary represents the zero Čech class",
			"«class»(S,c)=«first».zero",
			By(
				h[0],
				h[1],
				h[2],
				parts[0],
				parts[1],
				bound,
				At(first_cech.FirstCechClassBoundary, R, C, J, F, res, U, S, c)))
		b.Show(
			"the given class is therefore zero",
			By(parts[2], zero))
	}),
})}
