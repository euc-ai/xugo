// local_quotient.go — the local quotient of K over an open set: its cochain
// complex, the class map onto it, and the two restrictions passed to classes,
// along an inclusion of open sets and to a simplicial subset of K; the second
// is a map of the resolutions of the locally constant functions.

package singular_local_cochain

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/registry"
)

type (
	singularSimplex = Fun[Fun[Nat, Real], A]
	singularCochain = Fun[singularSimplex, Real]
	openInclusion   = category.MorphismTriple[Set[A], Bool]
	// cochainCosets is an element of a local quotient: in each degree a coset
	// of the locally zero cochains.
	cochainCosets = Fun2[Nat, singularCochain, Bool]
)

// LocalQuotientComplex — for K a simplicial subset of the singular set with
// its faces and degeneracies, over an open set W the locally zero cochains of
// K inside W are a subcomplex, their quotient is a cochain complex, taking
// classes is a cochain map onto it, and a cochain map out of the cochains of K
// inside W that keeps the locally zero cochains passes to the quotient, class
// by class; restricting along an inclusion of open sets takes the class of a
// cochain to the class of its restriction. LocallyZeroSubcomplex makes the
// locally zero cochains over an open set a subcomplex, QuotientCochainComplex
// gives the quotient and the passage, and LocalCochainPresheaf has the
// restrictions keep the locally zero cochains, so they pass to the classes.
var LocalQuotientComplex = localQuotientComplexThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientComplex",
	Key:  "prop_20ca41be2d73c42b",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"is_topology(T)", "simplicial_subset(singular_set(T), K)"},
		Conclusion: "(∀W:set(A). " +
			"    W ∈ T ⇒ " +
			"    cochain_subcomplex(real_ring, «localCochains»(W), singular_local_zero(T, K, W)) ∧ " +
			"    cochain_complex(real_ring, «localQuotient»(W)) ∧ " +
			"    cochain_map(real_ring, «localCochains»(W), «localQuotient»(W), «localClass»(W)) ∧ " +
			"    (∀m:num. " +
			"        image(«localClass»(W, m), «localCochains»(W).terms(m)) = «localQuotient»(W).terms(m)) ∧ " +
			"    (∀Q':complex_ops(real, ((num → real) → A) → real). " +
			"    ∀N':(num → set(((num → real) → A) → real)). " +
			"    ∀g:(num → (((num → real) → A) → real) → ((num → real) → A) → real). " +
			"        cochain_subcomplex(real_ring, Q', N') ∧ " +
			"        cochain_map(real_ring, «localCochains»(W), Q', g) ∧ " +
			"        (∀n:num. ∀u:(((num → real) → A) → real). " +
			"            u ∈ singular_local_zero(T, K, W, n) ⇒ g(n, u) ∈ N'(n)) ⇒ " +
			"        cochain_map(real_ring, " +
			"            «localQuotient»(W), " +
			"            quotient_complex(Q', N'), " +
			"            λn:num. quotient_complex_map(Q', N', g, n)) ∧ " +
			"        (∀n:num. ∀u:(((num → real) → A) → real). " +
			"            u ∈ «localCochains»(W).terms(n) ⇒ " +
			"            quotient_complex_map(Q', N', g, n, «localClass»(W, n, u)) = " +
			"            quotient_complex_class(Q', N', n, g(n, u))))) ∧ " +
			"(∀f:morphism_triple(set(A), bool). ∀m:num. ∀c:(((num → real) → A) → real). " +
			"    f ∈ open_site(T).morphisms ∧ c ∈ «localCochains»(f.target).terms(m) ⇒ " +
			"    «quotientRestrict»(m, f, «localClass»(f.target, m, c)) = " +
			"    «localClass»(f.source, " +
			"        m, " +
			"        singular_cochain_restriction(singular_restricted_set(K, f.source), m, c)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		topology, inSingular Fact,
	) {
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		presheaf := a.Conjuncts(
			GroupPremises(topology, inSingular, LocalCochainPresheaf.At(T, K)),
			"the local cochains are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		quotients := a.Have(
			"on an open set the locally zero cochains form a subcomplex, its quotient "+
				"a complex the classes map onto, and maps keeping it pass to classes",
			Statement{
				Binders:    "∀W:set(A).",
				Hypotheses: []string{"W ∈ T"},
				Conclusion: "cochain_subcomplex(real_ring, «localCochains»(W), singular_local_zero(T, K, W)) ∧ " +
					"cochain_complex(real_ring, «localQuotient»(W)) ∧ " +
					"cochain_map(real_ring, «localCochains»(W), «localQuotient»(W), «localClass»(W)) ∧ " +
					"(∀m:num. " +
					"    image(«localClass»(W, m), «localCochains»(W).terms(m)) = «localQuotient»(W).terms(m)) ∧ " +
					"(∀Q':complex_ops(real, ((num → real) → A) → real). " +
					"∀N':(num → set(((num → real) → A) → real)). " +
					"∀g:(num → (((num → real) → A) → real) → ((num → real) → A) → real). " +
					"    cochain_subcomplex(real_ring, Q', N') ∧ " +
					"    cochain_map(real_ring, «localCochains»(W), Q', g) ∧ " +
					"    (∀n:num. ∀u:(((num → real) → A) → real). " +
					"        u ∈ singular_local_zero(T, K, W, n) ⇒ g(n, u) ∈ N'(n)) ⇒ " +
					"    cochain_map(real_ring, " +
					"        «localQuotient»(W), " +
					"        quotient_complex(Q', N'), " +
					"        λn:num. quotient_complex_map(Q', N', g, n)) ∧ " +
					"    (∀n:num. ∀u:(((num → real) → A) → real). " +
					"        u ∈ «localCochains»(W).terms(n) ⇒ " +
					"        quotient_complex_map(Q', N', g, n, «localClass»(W, n, u)) = " +
					"        quotient_complex_class(Q', N', n, g(n, u))))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				open := b.Assume()
				subcomplex := b.Simplified(
					GroupPremises(topology, inSingular, open, LocallyZeroSubcomplex.At(T, K, W)))
				quotient := b.Conjuncts(
					GroupPremises(
						subcomplex,
						cochain_complex.QuotientCochainComplex.At[Real, singularCochain, singularCochain](
							realRing,
							b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W)"),
							b.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(T, K, W)"))),
					"the local quotient over W is a cochain complex",
					"taking classes is a cochain map onto it",
					"every element of the quotient is a class",
					"the class map kills exactly the locally zero cochains",
					"a cochain map keeping the locally zero cochains passes to the quotients")
				b.Show(
					"the subcomplex, the quotient complex, the class map "+
						"onto it, and the passage of such maps to the classes",
					By(subcomplex, quotient[0], quotient[1], quotient[2], quotient[4]))
			}))
		a.Show(
			"the quotient complex of classes over an open set, and restriction along inclusions",
			SplitConj(
				Case(
					"over an open set the local quotient is a cochain "+
						"complex and taking classes is a cochain map onto it",
					By(quotients)),
				Case(
					"restricting along an inclusion takes a class to the class of the restriction",
					Derive(func(b *Argument) {
						f := b.FixAs[openInclusion]("f")
						b.FixAs[Nat]("m")
						b.FixAs[singularCochain]("c")
						given := b.Conjuncts(
							b.Assume(),
							"f is an inclusion of open sets",
							"c is a local cochain on its target")
						ends := b.Conjuncts(
							b.Have(
								"both ends of f are open",
								"f.source ∈ T ∧ f.target ∈ T",
								By(given[0], open_site.OpenSiteParts.At(T))),
							"the source of f is open",
							"the target of f is open")
						restriction := b.Conjuncts(
							GroupPremises(given[0], presheaf[1].At(f)),
							"restriction along f is a cochain map",
							"keeping the locally zero cochains")
						onTarget := b.Conjuncts(
							GroupPremises(ends[1], quotients.At(b.TermAs[Set[A]]("f.target"))),
							"on the target the locally zero cochains are a subcomplex",
							"the local quotient on the target is a cochain complex",
							"taking classes is a cochain map onto it",
							"every element of it is a class",
							"a cochain map keeping the locally zero cochains passes to the classes")
						passes := b.Conjuncts(
							GroupPremises(
								b.Simplified(
									GroupPremises(
										topology,
										inSingular,
										ends[0],
										LocallyZeroSubcomplex.At(T, K, b.TermAs[Set[A]]("f.source")))),
								restriction[0],
								restriction[1],
								onTarget[4].At(
									b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(f.source)"),
									b.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(T, K, f.source)"),
									b.TermAs[Fun2[Nat, singularCochain, singularCochain]](
										"λm:num. singular_cochain_restriction(singular_restricted_set(K, f.source), m)"))),
							"restriction along f passes to the local quotients",
							"taking the class of a cochain to the class of its restriction")
						b.Show(
							"the class of c restricts to the class of its restriction",
							By(given[1], passes[1]))
					}))))
	}),
})}

// LocalQuotientToSubset — for a simplicial subset K' of K, both with the faces
// and degeneracies of the singular set, over an open set W restricting the
// cochains of K inside W to the simplices of K' is a cochain map, and it
// passes to the local quotients: a cochain map from the quotient of K to that
// of K', taking the class of a cochain to the class of its restriction, and so
// on cohomology the class of a cohomology class to the class of its
// restriction. K' is a simplicial subset of the singular set too
// (SubSimplicialSetTrans); LocalCochainsToSubset makes the restriction a
// cochain map keeping the locally zero cochains, which LocalQuotientComplex
// makes subcomplexes, so the restriction passes to the classes; on cohomology
// the two ways round are the maps of two composites of cochain maps that agree
// cochain by cochain (CohomologyMapCompose, CohomologyMapCongruence).
var LocalQuotientToSubset = localQuotientToSubsetThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientToSubset",
	Key:  "prop_70b17855f419296e",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K K':simplicial_ops((num → real) → A). ∀W:set(A).",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"simplicial_subset(K, K')",
			"W ∈ T",
		},
		Conclusion: "cochain_map(real_ring, «localCochains»(W), «subCochains»(W), «toSub»(W)) ∧ " +
			"cochain_map(real_ring, «localQuotient»(W), «subQuotient»(W), λj:num. «toSubQuotient»(j, W)) ∧ " +
			"(∀m:num. ∀c:(((num → real) → A) → real). " +
			"    c ∈ «localCochains»(W).terms(m) ⇒ " +
			"    «toSubQuotient»(m, W, «localClass»(W, m, c)) = «subClass»(W, m, «toSub»(W, m, c))) ∧ " +
			"(∀k:num. ∀c:set(((num → real) → A) → real). " +
			"    c ∈ cohomology(«localCochains»(W), k) ⇒ " +
			"    cohomology_map(«subQuotient»(W), " +
			"        λj:num. «toSubQuotient»(j, W), " +
			"        k, " +
			"        cohomology_map(«localQuotient»(W), «localClass»(W), k, c)) = " +
			"    cohomology_map(«subQuotient»(W), " +
			"        «subClass»(W), " +
			"        k, " +
			"        cohomology_map(«subCochains»(W), «toSub»(W), k, c)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K, Kʹ *Expr[SimplicialOps[singularSimplex]],
		W *Expr[Set[A]],
		topology, inSingular, inK, open Fact,
	) {
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		singular := a.TermAs[SimplicialOps[singularSimplex]]("singular_set(T)")
		inSingularʹ := a.Have(
			"K' is a simplicial subset of the singular set too",
			"simplicial_subset(singular_set(T), K')",
			By(inSingular, inK, simplicial_set.SubSimplicialSetTrans.At(singular, K, Kʹ)))
		onK := a.Conjuncts(
			GroupPremises(topology, inSingular, LocalQuotientComplex.At(T, K)),
			"over an open set the local quotient of K is a cochain "+
				"complex, and maps keeping the locally zero cochains pass to it",
			"restriction along an inclusion passes to the classes")
		onKʹ := a.Conjuncts(
			GroupPremises(topology, inSingularʹ, LocalQuotientComplex.At(T, Kʹ)),
			"over an open set the local quotient of K' is a cochain complex",
			"restriction along an inclusion passes to the classes")
		toKʹ := a.Conjuncts(
			GroupPremises(topology, inSingular, inK, LocalCochainsToSubset.At(T, K, Kʹ)),
			"restriction to K' is a cochain map over each open set",
			"keeping the locally zero cochains",
			"and commuting with restriction along an inclusion")

		cochains := a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W)")
		subCochains := a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«subCochains»(W)")
		toSub := a.TermAs[Fun2[Nat, singularCochain, singularCochain]]("«toSub»(W)")
		atK := a.Conjuncts(
			GroupPremises(open, onK[0].At(W)),
			"over W the locally zero cochains of K are a subcomplex",
			"their quotient is a cochain complex",
			"taking classes is a cochain map onto it",
			"every element of the quotient is a class",
			"a cochain map keeping the locally zero cochains passes to the quotient")
		atKʹ := a.Conjuncts(
			GroupPremises(open, onKʹ[0].At(W)),
			"over W the locally zero cochains of K' are a subcomplex",
			"their quotient is a cochain complex",
			"taking classes is a cochain map onto it",
			"every element of the quotient is a class",
			"a cochain map keeping the locally zero cochains passes to the quotient")
		passes := a.Conjuncts(
			GroupPremises(
				atKʹ[0],
				toKʹ[0].At(W),
				toKʹ[1].At(W),
				atK[4].At(
					subCochains, a.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(T, K', W)"), toSub)),
			"restriction to K' passes to the local quotients as a cochain map",
			"taking the class of a cochain to the class of its restriction")
		a.Show(
			"restriction to K' is a cochain map keeping the locally zero cochains, "+
				"so it passes to the quotients class by class, and so on cohomology",
			SplitConj(
				Case(
					"restriction to K' and its passage to the local quotients",
					By(toKʹ[0].At(W), passes[0], passes[1])),
				Case(
					"on cohomology, taking classes commutes with restriction to K'",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						c := b.FixAs[Set[singularCochain]]("c")
						cohomologyClass := b.Assume()
						quotientOfK := b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(W)")
						quotientOfKʹ := b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«subQuotient»(W)")
						complexes := b.Have(
							"the cochains of K and of K' inside W are cochain complexes",
							"cochain_complex(real_ring, «localCochains»(W)) ∧ cochain_complex(real_ring, «subCochains»(W))",
							By(atK[0], atKʹ[0], cochain_complex.CochainSubcomplexDef))
						b.Show(
							"both ways round are the maps of composites of cochain maps that agree on every cochain",
							By(
								complexes,
								atK[1],
								atK[2],
								atKʹ[1],
								atKʹ[2],
								toKʹ[0].At(W),
								passes[0],
								passes[1],
								cohomologyClass,
								cochain_complex.CohomologyMapCompose.At(
									realRing,
									cochains,
									subCochains,
									quotientOfKʹ,
									toSub,
									b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«subClass»(W)"),
									k,
									c),
								cochain_complex.CohomologyMapCompose.At(
									realRing,
									cochains,
									quotientOfK,
									quotientOfKʹ,
									b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«localClass»(W)"),
									b.TermAs[Fun2[Nat, cochainCosets, cochainCosets]]("λj:num. «toSubQuotient»(j, W)"),
									k,
									c),
								cochain_complex.CohomologyMapCongruence.At(
									realRing,
									cochains,
									quotientOfKʹ,
									b.TermAs[Fun2[Nat, singularCochain, cochainCosets]](
										"λm:num. λx:(((num → real) → A) → real). «toSubQuotient»(m, W, «localClass»(W, m, x))"),
									b.TermAs[Fun2[Nat, singularCochain, cochainCosets]](
										"λm:num. λx:(((num → real) → A) → real). «subClass»(W, m, «toSub»(W, m, x))"),
									k,
									c)))
					}))))
	}),
})}

// LocalQuotientToSubsetResolutionMap — for a simplicial subset K' of K, both
// with the faces and degeneracies of the singular set, restricting to the
// simplices of K' is a map of resolutions from the local quotients of K to
// those of K', over the identity of the locally constant functions. Over each
// open set it is a cochain map of the local quotients (LocalQuotientToSubset);
// it is natural for the inclusions of open sets because restricting to K'
// commutes with restricting to a smaller open set cochain by cochain, and
// every element of a local quotient is a class; and the vertex cochain of a
// function restricts to its vertex cochain on K'.
var LocalQuotientToSubsetResolutionMap = localQuotientToSubsetResolutionMapThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientToSubsetResolutionMap",
	Key:  "prop_66d1ef0d2d8d0483",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K K':simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"simplicial_subset(K, K')",
		},
		Conclusion: "site_resolution_map(real_ring, " +
			"    open_site(T), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    «localQuotient», " +
			"    «quotientRestrict», " +
			"    «vertexAugmentation», " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    «subQuotient», " +
			"    «subQuotientRestrict», " +
			"    «subVertex», " +
			"    λW:set(A). λs:(A → real). s, " +
			"    «toSubQuotient»)",
		Abbrev: Abbrev{
			{Name: "subQuotientRestrict", Text: "λq:num. λf:morphism_triple(set(A), bool). " +
				"    quotient_complex_map(«subCochains»(f.source), " +
				"        singular_local_zero(T, K', f.source), " +
				"        «toSub»(f.source), " +
				"        q)"},
			{Name: "subVertex", Text: "λW:set(A). λs:(A → real). " +
				"    «subClass»(W, " +
				"        0, " +
				"        λσ:((num → real) → A). " +
				"            COND(σ ∈ singular_restricted_set(K', W).simplices(0), s(σ(basis_vector(0))), &0))"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K, Kʹ *Expr[SimplicialOps[singularSimplex]],
		topology, inSingular, inK Fact,
	) {
		singular := a.TermAs[SimplicialOps[singularSimplex]]("singular_set(T)")
		inSingularʹ := a.Have(
			"K' is a simplicial subset of the singular set too",
			"simplicial_subset(singular_set(T), K')",
			By(inSingular, inK, simplicial_set.SubSimplicialSetTrans.At(singular, K, Kʹ)))
		onK := a.Conjuncts(
			GroupPremises(topology, inSingular, LocalQuotientComplex.At(T, K)),
			"over an open set the local quotient of K is a cochain "+
				"complex, and taking classes a cochain map onto it",
			"restriction along an inclusion passes to the classes")
		onKʹ := a.Conjuncts(
			GroupPremises(topology, inSingularʹ, LocalQuotientComplex.At(T, Kʹ)),
			"over an open set the local quotient of K' is a cochain "+
				"complex, and taking classes a cochain map onto it",
			"restriction along an inclusion passes to the classes")
		quotientsToKʹ := GroupPremises(topology, inSingular, inK, At(LocalQuotientToSubset, T, K, Kʹ))
		cochains := a.Conjuncts(
			GroupPremises(topology, inSingular, LocalCochainPresheaf.At(T, K)),
			"the cochains of K are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		toKʹ := a.Conjuncts(
			GroupPremises(topology, inSingular, inK, LocalCochainsToSubset.At(T, K, Kʹ)),
			"restriction to K' is a cochain map over each open set",
			"keeping the locally zero cochains",
			"and commuting with restriction along an inclusion")
		restrictionNatural := a.Have(
			"restricting to K' commutes with restricting to a smaller open set",
			Statement{
				Binders: "∀j:num. ∀f:morphism_triple(set(A), bool). ∀γ:(num → set(((num → real) → A) → real)).",
				Hypotheses: []string{
					"f ∈ open_site(T).morphisms",
					"γ ∈ «localQuotient»(f.target).terms(j)",
				},
				Conclusion: "«toSubQuotient»(j, f.source, «quotientRestrict»(j, f, γ)) = " +
					"«subQuotientRestrict»(j, f, «toSubQuotient»(j, f.target, γ))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				f := b.FixAs[openInclusion]("f")
				b.FixAs[cochainCosets]("γ")
				given := b.Conjuncts(
					b.Assume(),
					"f is an inclusion of open sets",
					"γ is an element of the local quotient of K on the target")
				ends := b.Conjuncts(
					b.Have(
						"both ends of f are open",
						"f.source ∈ T ∧ f.target ∈ T",
						By(given[0], open_site.OpenSiteParts.At(T))),
					"the source of f is open",
					"the target of f is open")
				source := b.TermAs[Set[A]]("f.source")
				target := b.TermAs[Set[A]]("f.target")
				atSource := b.Conjuncts(
					GroupPremises(ends[0], quotientsToKʹ.At(source)),
					"on the source restriction to K' is a cochain map of the local cochains",
					"and of the local quotients",
					"taking a class to the class of the restriction",
					"and so on cohomology")
				atTarget := b.Conjuncts(
					GroupPremises(ends[1], quotientsToKʹ.At(target)),
					"on the target restriction to K' is a cochain map of the local cochains",
					"and of the local quotients",
					"taking a class to the class of the restriction",
					"and so on cohomology")
				quotientOnTarget := b.Conjuncts(
					GroupPremises(ends[1], onK[0].At(target)),
					"on the target the locally zero cochains of K are a subcomplex",
					"the local quotient of K is a cochain complex",
					"taking classes is a cochain map onto it",
					"every element of it is a class",
					"a cochain map keeping the locally zero cochains passes to it")
				cochain, represented := b.ObtainAs[singularCochain](
					"γ is the class of a cochain c of K on the target",
					"∃c:(((num → real) → A) → real). "+
						"    c ∈ «localCochains»(f.target).terms(j) ∧ γ = «localClass»(f.target, j, c)",
					By(b.Simplified(given[1], Rev(quotientOnTarget[3])), set_basic.InImage))
				c := b.Conjuncts(
					represented,
					"c is a cochain of K on the target",
					"γ is its class")
				restriction := b.Conjuncts(
					GroupPremises(given[0], cochains[1].At(f)),
					"restriction along f is a cochain map",
					"keeping the locally zero cochains")
				restricted := b.Have(
					"restricting c to the source gives a cochain of K there",
					"singular_cochain_restriction(singular_restricted_set(K, f.source), j, c) ∈ "+
						"«localCochains»(f.source).terms(j)",
					By(c[0], cochain_complex.CochainMapIn.Read(restriction[0]).At(j, cochain)))
				subRestricted := b.Have(
					"restricting c to K' gives a cochain of K' on the target",
					"«toSub»(f.target, j, c) ∈ «subCochains»(f.target).terms(j)",
					By(c[0], cochain_complex.CochainMapIn.Read(b.Simplified(toKʹ[0].At(target))).At(j, cochain)))
				b.Show(
					"both ways round γ goes to the class of c restricted to the simplices of K' inside the source",
					CalcEq(
						Leg(
							b.Term(
								"«toSubQuotient»(j, "+
									"    f.source, "+
									"    «localClass»(f.source, "+
									"        j, "+
									"        singular_cochain_restriction(singular_restricted_set(K, f.source), j, c)))"),
							"restricting the class of c to the source is the class of its restriction",
							By(given[0], c[1], c[0], onK[1])),
						Leg(
							b.Term(
								"«subClass»(f.source, "+
									"    j, "+
									"    «toSub»(f.source, "+
									"        j, "+
									"        singular_cochain_restriction(singular_restricted_set(K, f.source), j, c)))"),
							"on the source the restriction to K' takes a class to the class of the restriction",
							By(restricted, atSource[2])),
						Leg(
							b.Term(
								"«subClass»(f.source, "+
									"    j, "+
									"    singular_cochain_restriction(singular_restricted_set(K', f.source), "+
									"        j, "+
									"        «toSub»(f.target, j, c)))"),
							"restricting to K' commutes with restricting to the source, cochain by cochain",
							By(given[0], toKʹ[2])),
						Leg(
							b.Term("«subQuotientRestrict»(j, f, «subClass»(f.target, j, «toSub»(f.target, j, c)))"),
							"restricting a class of K' along f is the class of the restriction",
							By(given[0], subRestricted, onKʹ[1])),
						FinalLeg(
							"on the target the restriction to K' takes the class of c to the class of its restriction",
							By(c[0], c[1], atTarget[2]))))
			}))
		a.Show(
			"restriction to K' is a map of resolutions over the identity of the locally constant functions",
			acyclic_resolution.SiteResolutionMapDef.Intro(
				Case(
					"over the identity of the locally constant functions",
					By(
						open_site.LocallyConstantRealSheaf.Read(topology),
						site.ModuleSheafPresheaf,
						site.SiteSheafMapIdentity)),
				Case(
					"a cochain map of the local quotients over each open set, natural for the inclusions",
					By(quotientsToKʹ, restrictionNatural, site.SheafComplexMapOfCochainMaps)),
				Case(
					"taking the vertex class of a locally constant function to its vertex class on K'",
					Derive(func(b *Argument) {
						W := b.FixAs[Set[A]]("W")
						b.FixAs[Fun[A, Real]]("s")
						given := b.Conjuncts(
							b.Assume(),
							"W is an open set",
							"s is locally constant on W")
						atW := b.Conjuncts(
							GroupPremises(given[0], quotientsToKʹ.At(W)),
							"on W restriction to K' is a cochain map of the local cochains",
							"and of the local quotients",
							"taking a class to the class of the restriction",
							"and so on cohomology")
						vertexCochain := b.Have(
							"the vertex cochain of s is a cochain of K on W",
							"(λσ:((num → real) → A). "+
								"    COND(σ ∈ singular_restricted_set(K, W).simplices(0), s(σ(basis_vector(0))), &0)) ∈ "+
								"«localCochains»(W).terms(0)",
							Simp(Fwd(singular_cohomology.ComplexOfDef)),
							BySets())
						restrictedVertex := b.Have(
							"restricted to K' it is the vertex cochain of s on K'",
							"«toSub»(W, "+
								"    0, "+
								"    λσ:((num → real) → A). "+
								"        COND(σ ∈ singular_restricted_set(K, W).simplices(0), s(σ(basis_vector(0))), &0)) = "+
								"λσ:((num → real) → A). "+
								"    COND(σ ∈ singular_restricted_set(K', W).simplices(0), s(σ(basis_vector(0))), &0)",
							Simp(
								Fwd(singular_cohomology.RestrictionDef),
								Fwd(functions.NormalizeOnDef),
								Fwd(singular_set.RestrictedSetDef)),
							Funext(),
							BySets(
								simplicial_set.SimplicialSubsetClosed.Read(inK),
								simplicial_set.SubSimplicialSetIn.Inst[singularSimplex]()))
						b.Show(
							"the vertex class goes to the class of the restricted vertex cochain",
							By(vertexCochain, atW[2], restrictedVertex))
					}))))
	}),
})}
