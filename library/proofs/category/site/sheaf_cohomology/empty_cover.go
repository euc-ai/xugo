// empty_cover.go — exactness that needs no argument about the sheaf: a
// cochain complex with at most one cochain in a degree is exact there, and
// over an object the empty family covers, the Godement complex of a presheaf
// of modules has one cochain in each degree, so it is exact everywhere.

package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OneCochainExact — a cochain complex with at most one cochain in degree n is
// exact there: the zero cochain is a coboundary, and every cocycle is it.
var OneCochainExact = oneCochainExactThm{family.Add(registry.ProofEntry{
	Name: "OneCochainExact",
	Key:  "prop_6375277b87c646d2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀Q:complex_ops(B, C). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"∀u v:C. u ∈ Q.terms(n) ∧ v ∈ Q.terms(n) ⇒ u = v",
		},
		Conclusion: "cocycles(Q, n) = coboundaries(Q, n)",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[B]],
		Q *Expr[chain_complex.ComplexOps[B, C]],
		n *Expr[Nat],
		complex, single Fact,
	) {
		a.Show(
			"the zero cochain is a coboundary, and every cocycle is the zero cochain",
			BySets(
				single,
				cochain_complex.CoboundariesSubsetCocycles.Read(complex),
				cochain_complex.CohomologyZeroClass.Read(complex),
				cochain_complex.CocycleOwnClass.Read(complex),
				cochain_complex.CocyclesDef))
	}),
})}

// EmptyCoverGodementExact — over an object U that the empty family covers, the
// Godement complex of a presheaf of modules on a site with points is exact in
// every degree: each Godement term is a sheaf, so its sections over U agree on
// every member of the empty family and are equal; a cochain is a section in its
// own degree and zero in the others, so the complex has one cochain in each
// degree (OneCochainExact).
var EmptyCoverGodementExact = emptyCoverGodementExactThm{family.Add(registry.ProofEntry{
	Name: "EmptyCoverGodementExact",
	Key:  "prop_40ff7dcb2b01b7d9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀act:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀i:I. i ∈ X ⇒ site_point(C, J, P(i), act(i))",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"∅ ∈ J(U)",
		},
		Conclusion: "cocycles(godement_complex(R, C, X, P, act, F, res, U), n) = " +
			"coboundaries(godement_complex(R, C, X, P, act, F, res, U), n)",
	}, func(
		arg *Argument,
		R, C, J, X, P, act, F, res Term,
		U Term,
		n *Expr[Nat],
		coverage, points, presheaf, object, emptyCover Fact,
	) {
		degreeSheaf := arg.Have(
			"the Godement term of degree n is a sheaf of modules",
			"module_site_sheaf(R, "+
				"    C, "+
				"    J, "+
				"    godement_module(R, C, X, P, act, F, res, n), "+
				"    godement_restriction(R, C, X, P, act, F, res, n))",
			By(coverage, points, presheaf, godement_terms.GodementLevelsSheaves))
		oneSection := arg.Have(
			"over U, which the empty family covers, it has at most one section",
			Statement{
				Binders: "∀s t:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ godement_module(R, C, X, P, act, F, res, n, U).carrier",
					"t ∈ godement_module(R, C, X, P, act, F, res, n, U).carrier",
				},
				Conclusion: "s = t",
			},
			Derive(func(b *Argument) {
				s, t := b.Fix("s"), b.Fix("t")
				sections := b.Assume()
				b.Show(
					"two sections agree on every member of the empty family, so they are equal",
					By(
						object,
						emptyCover,
						sections,
						degreeSheaf,
						site.ModuleSheafSets,
						At(
							site.SheafSeparated,
							C,
							J,
							b.Term("λV:A. godement_module(R, C, X, P, act, F, res, n, V).carrier"),
							b.Term("godement_restriction(R, C, X, P, act, F, res, n)"),
							U,
							b.Term("∅⟨A:M⟩"),
							s,
							t),
						set_basic.NotInEmpty))
			}))
		oneCochain := arg.Have(
			"so the Godement complex over U has at most one cochain of degree n",
			Statement{
				Binders: "∀γ δ:num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"γ ∈ godement_complex(R, C, X, P, act, F, res, U).terms(n)",
					"δ ∈ godement_complex(R, C, X, P, act, F, res, U).terms(n)",
				},
				Conclusion: "γ = δ",
			},
			Derive(func(b *Argument) {
				b.Fix("γ")
				b.Fix("δ")
				cochains := b.Assume()
				coordinates := b.Have(
					"a cochain of degree n is a section of the term of degree n, and zero in the other degrees",
					"γ(n) ∈ godement_module(R, C, X, P, act, F, res, n, U).carrier ∧ "+
						"δ(n) ∈ godement_module(R, C, X, P, act, F, res, n, U).carrier ∧ "+
						"(∀m:num. "+
						"    m ≠ n ⇒ "+
						"    γ(m) = godement_module(R, C, X, P, act, F, res, m, U).zero ∧ "+
						"    δ(m) = godement_module(R, C, X, P, act, F, res, m, U).zero)",
					By(cochains, godement_complex.GodementCochainCoordinates))
				pointwise := b.Have(
					"the two cochains agree in every degree",
					"∀k:num. γ(k) = δ(k)",
					By(oneSection, coordinates))
				b.Show(
					"so they are equal",
					By(pointwise, cochains))
			}))
		complex := arg.Have(
			"the Godement complex over U is a cochain complex",
			"cochain_complex(R, godement_complex(R, C, X, P, act, F, res, U))",
			By(points, coverage, object, presheaf, godement_complex.GodementComplexes))
		arg.Show(
			"a complex with at most one cochain in degree n is exact there",
			By(oneCochain, complex, OneCochainExact))
	}),
})}
