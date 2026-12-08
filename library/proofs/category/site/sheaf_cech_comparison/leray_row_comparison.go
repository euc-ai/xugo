package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

type leraySheafCochain[V TypePhantom] = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, pointLift]], Prod[A, Prod[Z, V]]]]]

type lerayCechCoefficients[V TypePhantom] = Fun[lerayOverlapTuple, V]

// lerayFirstFromRows — two short exact rows of complexes, Čech and Godement,
// built from one short exact row of sheaves, with middle complexes exact in
// degree one, have isomorphic first cohomology on the left: both are the
// cokernel of the section projection.
var lerayFirstFromRows = lerayFirstFromRowsThm{family.Add(registry.ProofEntry{
	Name: "lerayFirstFromRows", Key: "prop_1c4364396f743f38",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀rest:(M → E → E). " +
			"∀H:(A → module_ops(B, H)). " +
			"∀rH:(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"«short»",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"short_exact_cochain_complexes(R, «C0», «C1», «C2», «ci», «cp»)",
			"short_exact_cochain_complexes(R, «Q0», «Q1», «Q2», «qi», «qp»)",
			"cocycles(«C1», 1) = coboundaries(«C1», 1)",
			"cocycles(«Q1», 1) = coboundaries(«Q1», 1)",
		},
		Conclusion: "module_isomorphic(R, cohomology_module(«C0», 1), cohomology_module(«Q0», 1))",
		Abbrev: Abbrev{
			{Name: "short", Text: "site_short_exact(R, C, J, F, res, G, rest, H, rH, i, p)"},
			{Name: "C0", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "C1", Text: "site_cech_complex(R, C, G, rest, S)"},
			{Name: "C2", Text: "site_cech_complex(R, C, H, rH, S)"},
			{Name: "ci", Text: "λn:num. site_cech_map(C, G, S, i)"},
			{Name: "cp", Text: "λn:num. site_cech_map(C, H, S, p)"},
			{Name: "Q0", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "Q1", Text: "godement_complex(R, C, X, P, a, G, rest, U)"},
			{Name: "Q2", Text: "godement_complex(R, C, X, P, a, H, rH, U)"},
			{Name: "qi", Text: "λn:num. godement_complex_map(R, C, X, P, a, G, rest, U, i)"},
			{Name: "qp", Text: "λn:num. godement_complex_map(R, C, X, P, a, H, rH, U, p)"},
			{Name: "uC1", Text: "site_cech_augmentation(C, G, rest, S)"},
			{Name: "uC2", Text: "site_cech_augmentation(C, H, rH, S)"},
			{Name: "uQ1", Text: "λs:E. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, G, rest, U, s), " +
				"        godement_module(R, C, X, P, a, G, rest, m, U).zero)"},
			{Name: "uQ2", Text: "λs:H. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, H, rH, U, s), " +
				"        godement_module(R, C, X, P, a, H, rH, m, U).zero)"},
			{Name: "cmpC1", Text: "coset_map(«C1».add, coboundaries(«C1», 0)) ∘ «uC1»"},
			{Name: "cmpC2", Text: "coset_map(«C2».add, coboundaries(«C2», 0)) ∘ «uC2»"},
			{Name: "cmpQ1", Text: "coset_map(«Q1».add, coboundaries(«Q1», 0)) ∘ «uQ1»"},
			{Name: "cmpQ2", Text: "coset_map(«Q2».add, coboundaries(«Q2», 0)) ∘ «uQ2»"},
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
		G *Arrow[A, ModuleOps[B, E]],
		rest *Arrow2[M, E, E],
		H *Arrow[A, ModuleOps[B, site.H]],
		rH *Arrow2[M, site.H, site.H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, site.H],
		U *Expr[A],
		S *Expr[Set[M]],
		given Fact,
	) {
		type C0 = lerayCechCoefficients[D]
		type C1 = lerayCechCoefficients[E]
		type C2 = lerayCechCoefficients[site.H]
		type Q0 = leraySheafCochain[D]
		type Q1 = leraySheafCochain[E]
		type Q2 = leraySheafCochain[site.H]
		h := b.Conjuncts(
			given,
			"coverage",
			"conservative points",
			"the sheaf row",
			"the covered object",
			"the cover",
			"Čech short exactness",
			"Godement short exactness",
			"degree-one Čech vanishing",
			"degree-one Godement vanishing")
		parts := b.Conjuncts(
			b.Unfolded(h[2], site.SiteShortExactDef),
			"first sheaf",
			"middle sheaf",
			"last sheaf",
			"inclusion",
			"projection",
			"left exactness",
			"local onto")
		c0, c1, c2 :=
			b.TermAs[chain_complex.ComplexOps[B, C0]]("«C0»"),
			b.TermAs[chain_complex.ComplexOps[B, C1]]("«C1»"),
			b.TermAs[chain_complex.ComplexOps[B, C2]]("«C2»")
		q0, q1, q2 :=
			b.TermAs[chain_complex.ComplexOps[B, Q0]]("«Q0»"),
			b.TermAs[chain_complex.ComplexOps[B, Q1]]("«Q1»"),
			b.TermAs[chain_complex.ComplexOps[B, Q2]]("«Q2»")
		ci, cp := b.TermAs[Fun2[Nat, C0, C1]]("«ci»"), b.TermAs[Fun2[Nat, C1, C2]]("«cp»")
		qi, qp := b.TermAs[Fun2[Nat, Q0, Q1]]("«qi»"), b.TermAs[Fun2[Nat, Q1, Q2]]("«qp»")
		section := b.TermAs[Fun[E, site.H]]("p(U)")
		C1sections := b.TermAs[Fun[E, Set[C1]]]("«cmpC1»")
		C2sections := b.TermAs[Fun[site.H, Set[C2]]]("«cmpC2»")
		Q1sections := b.TermAs[Fun[E, Set[Q1]]]("«cmpQ1»")
		Q2sections := b.TermAs[Fun[site.H, Set[Q2]]]("«cmpQ2»")
		linear := b.Have(
			"the projection is linear on sections over U",
			"module_homomorphism(R,G(U),H(U),p(U))",
			By(parts[4], h[3], site.SiteSheafMapDef.At(R, C, G, rest, H, rH, p)))
		cechMiddle := b.Have(
			"middle Čech degree zero is the section module",
			"module_isomorphism(R,G(U),cohomology_module(«C1»,0),«cmpC1»)",
			By(h[0], parts[1], h[3], h[4], At(lerayCechZeroSections, R, C, J, G, rest, U, S)))
		cechLast := b.Have(
			"last Čech degree zero is the section module",
			"module_isomorphism(R,H(U),cohomology_module(«C2»,0),«cmpC2»)",
			By(h[0], parts[2], h[3], h[4], At(lerayCechZeroSections, R, C, J, H, rH, U, S)))
		cechSquare := b.Have(
			"the induced Čech degree-zero projection is the section projection",
			"∀s:E. s∈G(U).carrier ⇒ «cmpC2»(p(U,s))=cohomology_map(«C2»,«cp»,0,«cmpC1»(s))",
			By(
				h[0],
				b.Unfolded(parts[1], site.ModuleSiteSheafDef),
				b.Unfolded(parts[2], site.ModuleSiteSheafDef),
				parts[4],
				h[3],
				h[4],
				At(lerayCechZeroSectionsNaturality, R, C, J, G, rest, H, rH, p, U, S)))
		godementMiddle := b.Have(
			"middle Godement degree zero is the section module",
			"module_isomorphism(R,G(U),cohomology_module(«Q1»,0),«cmpQ1»)",
			By(
				h[0],
				h[1],
				parts[1],
				h[3],
				At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, a, G, rest, U)))
		godementLast := b.Have(
			"last Godement degree zero is the section module",
			"module_isomorphism(R,H(U),cohomology_module(«Q2»,0),«cmpQ2»)",
			By(
				h[0],
				h[1],
				parts[2],
				h[3],
				At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, a, H, rH, U)))
		godementSquare := b.Have(
			"the induced Godement degree-zero projection is the section projection",
			"∀s:E. s∈G(U).carrier ⇒ «cmpQ2»(p(U,s))=cohomology_map(«Q2»,«qp»,0,«cmpQ1»(s))",
			By(
				h[0],
				h[1],
				parts[1],
				parts[2],
				parts[4],
				h[3],
				At(sheaf_cohomology.GodementZeroSectionsNaturality, R, C, J, X, P, a, G, rest, H, rH, p, U)))
		b.Show(
			"both first cohomology modules are the cokernel of the section projection",
			By(
				h[5],
				h[6],
				h[7],
				h[8],
				linear,
				cechMiddle,
				cechLast,
				cechSquare,
				godementMiddle,
				godementLast,
				godementSquare,
				At(
					cohomology_long_exact.FirstCohomologyComparison,
					R,
					c0,
					c1,
					c2,
					ci,
					cp,
					q0,
					q1,
					q2,
					qi,
					qp,
					G.Apply(U),
					H.Apply(U),
					section,
					C1sections,
					C2sections,
					Q1sections,
					Q2sections)))
	}),
})}
