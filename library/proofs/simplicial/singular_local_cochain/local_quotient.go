// local_quotient.go — the local quotient of K over an open set: its cochain
// complex, the class map onto it, and the two restrictions passed to classes,
// along an inclusion of open sets and to a simplicial subset of K; the second
// is a map of the resolutions of the locally constant functions; and, where K
// has the small-simplex theorem, the locally zero cochains have no cohomology,
// so taking classes is an isomorphism in cohomology.

package singular_local_cochain

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/registry"
)

// cochainCosets is an element of a local quotient: in each degree a coset of
// the locally zero cochains.
type cochainCosets = Fun2[Nat, singularCochain, Bool]

// localQuotientFacts reads, over an open set W, what QuotientCochainComplex
// gives for the locally zero cochains, a subcomplex (LocallyZeroSubcomplex):
// the quotient is a cochain complex, taking classes is a cochain map onto it
// that kills exactly the locally zero cochains, and a cochain map keeping them
// passes to the quotient.
func localQuotientFacts(
	a *Argument,
	T *Expr[Set[Set[A]]],
	K *Expr[SimplicialOps[singularSimplex]],
	W *Expr[Set[A]],
	topology, inSingular, open Fact,
) []Fact {
	return a.Conjuncts(
		GroupPremises(
			a.Simplified(GroupPremises(topology, inSingular, open, LocallyZeroSubcomplex.At(T, K, W))),
			cochain_complex.QuotientCochainComplex.At[Real, singularCochain, singularCochain](
				a.TermAs[module_record.RingOps[Real]]("real_ring"),
				a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W)"),
				a.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(T, K, W)"))),
		"the local quotient over W is a cochain complex",
		"taking classes is a cochain map onto it",
		"every element of the quotient is a class",
		"the class map kills exactly the locally zero cochains",
		"a cochain map keeping the locally zero cochains passes to the quotients")
}

// LocalQuotientCochainComplex — for K a simplicial subset of the singular set,
// over an open set W the quotient of the cochains of K inside W by the locally
// zero ones is a cochain complex, and taking classes is a cochain map onto it:
// the locally zero cochains are a subcomplex (LocallyZeroSubcomplex), and the
// quotient by a subcomplex is a cochain complex
// (cochain_complex.QuotientCochainComplex).
var LocalQuotientCochainComplex = localQuotientCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientCochainComplex",
	Key:  "prop_d2a0640bd57742c8",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀W:set(A).",
		Hypotheses: []string{"is_topology(T)", "simplicial_subset(singular_set(T), K)", "W ∈ T"},
		Conclusion: "cochain_complex(real_ring, «localQuotient»(W)) ∧ " +
			"cochain_map(real_ring, «localCochains»(W), «localQuotient»(W), «localClass»(W))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		W *Expr[Set[A]],
		topology, inSingular, open Fact,
	) {
		quotient := localQuotientFacts(a, T, K, W, topology, inSingular, open)
		a.Show(
			"the quotient by a subcomplex, and the class map onto it",
			By(quotient[0], quotient[1]))
	}),
})}

// LocalClassOnto — for K a simplicial subset of the singular set, over an
// open set W every element of the local quotient in degree m is the class of
// a cochain of K inside W of degree m (cochain_complex.QuotientCochainComplex
// on the locally zero cochains, a subcomplex by LocallyZeroSubcomplex).
var LocalClassOnto = localClassOntoThm{family.Add(registry.ProofEntry{
	Name: "LocalClassOnto",
	Key:  "prop_14f9a37704834232",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀W:set(A). ∀m:num.",
		Hypotheses: []string{"is_topology(T)", "simplicial_subset(singular_set(T), K)", "W ∈ T"},
		Conclusion: "image(«localClass»(W, m), «localCochains»(W).terms(m)) = «localQuotient»(W).terms(m)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		W *Expr[Set[A]],
		m *Expr[Nat],
		topology, inSingular, open Fact,
	) {
		quotient := localQuotientFacts(a, T, K, W, topology, inSingular, open)
		a.Show(
			"every element of the quotient by a subcomplex is a class",
			By(quotient[2].At(m)))
	}),
})}

// LocalQuotientPassage — for K a simplicial subset of the singular set, over
// an open set W a cochain map g out of the cochains of K inside W into a
// complex Q' that carries the locally zero cochains into a subcomplex N' of Q'
// passes to the quotients: a cochain map from the local quotient to the
// quotient of Q' by N' that takes the class of u to the class of g(n, u)
// (cochain_complex.QuotientCochainComplex on the locally zero cochains, a
// subcomplex by LocallyZeroSubcomplex).
var LocalQuotientPassage = localQuotientPassageThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientPassage",
	Key:  "prop_980068c8dbc880f2",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀W:set(A). " +
			"∀Q':complex_ops(real, ((num → real) → A) → real). " +
			"∀N':(num → set(((num → real) → A) → real)). " +
			"∀g:(num → (((num → real) → A) → real) → ((num → real) → A) → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"W ∈ T",
			"cochain_subcomplex(real_ring, Q', N')",
			"cochain_map(real_ring, «localCochains»(W), Q', g)",
			"∀n:num. ∀u:(((num → real) → A) → real). u ∈ singular_local_zero(T, K, W, n) ⇒ g(n, u) ∈ N'(n)",
		},
		Conclusion: "cochain_map(real_ring, " +
			"    «localQuotient»(W), " +
			"    quotient_complex(Q', N'), " +
			"    λn:num. quotient_complex_map(Q', N', g, n)) ∧ " +
			"(∀n:num. ∀u:(((num → real) → A) → real). " +
			"    u ∈ «localCochains»(W).terms(n) ⇒ " +
			"    quotient_complex_map(Q', N', g, n, «localClass»(W, n, u)) = " +
			"    quotient_complex_class(Q', N', n, g(n, u)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		W *Expr[Set[A]],
		Qʹ *Expr[chain_complex.ComplexOps[Real, singularCochain]],
		Nʹ *Arrow[Nat, Set[singularCochain]],
		g *Arrow2[Nat, singularCochain, singularCochain],
		topology, inSingular, open, subcomplex, cochainMap, keeps Fact,
	) {
		quotient := localQuotientFacts(a, T, K, W, topology, inSingular, open)
		a.Show(
			"a cochain map keeping a subcomplex passes to the quotients",
			By(GroupPremises(subcomplex, cochainMap, keeps, quotient[4].At(Qʹ, Nʹ, g))))
	}),
})}

// LocalQuotientComplex — for K a simplicial subset of the singular set with
// its faces and degeneracies, over an open set W the locally zero cochains of
// K inside W are a subcomplex, their quotient is a cochain complex, taking
// classes is a cochain map onto it, and a cochain map out of the cochains of K
// inside W that keeps the locally zero cochains passes to the quotient, class
// by class; restricting along an inclusion of open sets takes the class of a
// cochain to the class of its restriction. LocallyZeroSubcomplex makes the
// locally zero cochains over an open set a subcomplex, LocalQuotientCochainComplex,
// LocalClassOnto and LocalQuotientPassage give the quotient, the class map onto
// it and the passage, and LocalCochainPresheaf has the restrictions keep the
// locally zero cochains, so they pass to the classes.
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
		presheaf := a.Conjuncts(
			GroupPremises(inSingular, LocalCochainPresheaf.At(T, K)),
			"the local cochains are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		a.Show(
			"the quotient complex of classes over an open set, and restriction along inclusions",
			SplitConj(
				Case(
					"over an open set the local quotient is a cochain "+
						"complex and taking classes is a cochain map onto it",
					Derive(func(b *Argument) {
						W := b.FixAs[Set[A]]("W")
						open := b.Assume()
						b.Show(
							"the locally zero cochains are a subcomplex, the quotient by them a "+
								"complex the classes map onto, and maps keeping them pass to classes",
							By(
								b.Simplified(GroupPremises(topology, inSingular, open, LocallyZeroSubcomplex.At(T, K, W))),
								GroupPremises(topology, inSingular, open, LocalQuotientCochainComplex.At(T, K, W)),
								topology,
								inSingular,
								open,
								LocalClassOnto,
								LocalQuotientPassage))
					})),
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
								topology,
								inSingular,
								ends[1],
								LocalQuotientPassage.At(
									T,
									K,
									b.TermAs[Set[A]]("f.target"),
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
// cochain map keeping the locally zero cochains, a subcomplex for K'
// (LocallyZeroSubcomplex), so the restriction passes to the classes
// (LocalQuotientPassage); on cohomology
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
		toKʹ := a.Conjuncts(
			GroupPremises(inSingular, inK, LocalCochainsToSubset.At(T, K, Kʹ)),
			"restriction to K' is a cochain map over each open set",
			"keeping the locally zero cochains",
			"and commuting with restriction along an inclusion")

		cochains := a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W)")
		subCochains := a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«subCochains»(W)")
		toSub := a.TermAs[Fun2[Nat, singularCochain, singularCochain]]("«toSub»(W)")
		atK := a.Conjuncts(
			GroupPremises(topology, inSingular, open, LocalQuotientCochainComplex.At(T, K, W)),
			"over W the local quotient of K is a cochain complex",
			"taking classes is a cochain map onto it")
		atKʹ := a.Conjuncts(
			GroupPremises(topology, inSingularʹ, open, LocalQuotientCochainComplex.At(T, Kʹ, W)),
			"over W the local quotient of K' is a cochain complex",
			"taking classes is a cochain map onto it")
		passes := a.Conjuncts(
			GroupPremises(
				topology,
				inSingular,
				open,
				a.Simplified(GroupPremises(topology, inSingularʹ, open, LocallyZeroSubcomplex.At(T, Kʹ, W))),
				toKʹ[0].At(W),
				toKʹ[1].At(W),
				LocalQuotientPassage.At(
					T,
					K,
					W,
					subCochains,
					a.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(T, K', W)"),
					toSub)),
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
							By(inSingular, inSingularʹ, LocalCochainComplex))
						b.Show(
							"both ways round are the maps of composites of cochain maps that agree on every cochain",
							By(
								complexes,
								atK[0],
								atK[1],
								atKʹ[0],
								atKʹ[1],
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
			GroupPremises(inSingular, LocalCochainPresheaf.At(T, K)),
			"the cochains of K are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		toKʹ := a.Conjuncts(
			GroupPremises(inSingular, inK, LocalCochainsToSubset.At(T, K, Kʹ)),
			"restriction to K' is a cochain map over each open set",
			"keeping the locally zero cochains",
			"and commuting with restriction along an inclusion")
		classesToKʹ := a.Have(
			"over an open set restriction to K' takes the class of a cochain to the class of its restriction",
			Statement{
				Binders: "∀W:set(A). ∀m:num. ∀c:(((num → real) → A) → real).",
				Hypotheses: []string{
					"W ∈ T",
					"c ∈ «localCochains»(W).terms(m)",
				},
				Conclusion: "«toSubQuotient»(m, W, «localClass»(W, m, c)) = «subClass»(W, m, «toSub»(W, m, c))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				b.FixAs[Nat]("m")
				b.FixAs[singularCochain]("c")
				given := b.Conjuncts(
					b.Assume(),
					"W is an open set",
					"c is a cochain of K on W")
				atW := b.Conjuncts(
					GroupPremises(given[0], quotientsToKʹ.At(W)),
					"on W restriction to K' is a cochain map of the local cochains",
					"and of the local quotients",
					"taking a class to the class of the restriction",
					"and so on cohomology")
				b.Show(
					"on W restriction to K' takes the class of c to the class of its restriction",
					By(given[1], atW[2]))
			}))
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
				classesOnTarget := b.Have(
					"every element of the local quotient of K on the target is a class",
					"image(«localClass»(f.target, j), «localCochains»(f.target).terms(j)) = "+
						"«localQuotient»(f.target).terms(j)",
					By(topology, inSingular, ends[1], LocalClassOnto.At(T, K, target, j)))
				cochain, represented := b.ObtainAs[singularCochain](
					"γ is the class of a cochain c of K on the target",
					"∃c:(((num → real) → A) → real). "+
						"    c ∈ «localCochains»(f.target).terms(j) ∧ γ = «localClass»(f.target, j, c)",
					By(b.Simplified(given[1], Rev(classesOnTarget)), set_basic.InImage))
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
							By(
								restricted,
								ends[0],
								classesToKʹ.At(
									source,
									j,
									b.TermAs[singularCochain](
										"singular_cochain_restriction(singular_restricted_set(K, f.source), j, c)")))),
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
							By(c[0], c[1], ends[1], classesToKʹ.At(target, j, cochain)))))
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
						b.FixAs[Set[A]]("W")
						b.FixAs[Fun[A, Real]]("s")
						given := b.Conjuncts(
							b.Assume(),
							"W is an open set",
							"s is locally constant on W")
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
							By(vertexCochain, given[0], classesToKʹ, restrictedVertex))
					}))))
	}),
})}

// SmallKernelAcyclic — over a set U on which restricting the cochains of K
// inside U to the simplices small for a cover 𝒰 is an isomorphism in
// cohomology in every degree, the cochains restricting to zero on the 𝒰-small
// simplices have no cohomology. The small simplices are a simplicial subset
// (SmallSetSubset), so restriction is a cochain map of cochain complexes; it
// is onto in each degree, a cochain on the small simplices being a cochain of
// K inside U that restriction leaves; so its kernels and it make a short exact
// sequence (cohomology_long_exact.KernelShortExact), whose subcomplex has no
// cohomology as the projection is an isomorphism
// (cohomology_long_exact.SubcomplexAcyclic).
var SmallKernelAcyclic = smallKernelAcyclicThm{family.Add(registry.ProofEntry{
	Name: "SmallKernelAcyclic",
	Key:  "prop_48b9dab7edb38d47",
	Build: family.Theorem(Statement{
		Binders: "∀T 𝒰:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀n:num.",
		Hypotheses: []string{
			"simplicial_subset(singular_set(T), K)",
			"∀j:num. " +
				"    module_isomorphism(real_ring, " +
				"        cohomology_module(«localCochains»(U), j), " +
				"        cohomology_module(«smallCochains»(𝒰), j), " +
				"        singular_cohomology_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰), j))",
		},
		Conclusion: "cochain_exact_at(«smallKernel»(𝒰), n)",
		Abbrev: Abbrev{
			{Name: "smallCochains", Text: "λ𝒰:set(set(A)). " +
				"    singular_cochain_complex_of(singular_small_set(singular_restricted_set(K, U), 𝒰))"},
			{Name: "toSmall", Text: "λ𝒰:set(set(A)). " +
				"    singular_cochain_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰))"},
			{Name: "zeroOnSmall", Text: "λ𝒰:set(set(A)). λq:num. " +
				"    group_kernel(«smallCochains»(𝒰).zero, «localCochains»(U).terms(q), «toSmall»(𝒰, q))"},
			{Name: "smallKernel", Text: "λ𝒰:set(set(A)). subcomplex(«localCochains»(U), «zeroOnSmall»(𝒰))"},
		},
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		n *Expr[Nat],
		inSingular, isomorphisms Fact,
	) {
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		inside := a.TermAs[SimplicialOps[singularSimplex]]("singular_restricted_set(K, U)")
		insideSingular := a.Have(
			"the simplices of K inside U are a simplicial subset of the singular set",
			"simplicial_subset(singular_set(T), singular_restricted_set(K, U))",
			By(inSingular, At(RestrictedSetSubset, T, K, U), simplicial_set.SubSimplicialSetTrans))
		simplicial := a.Have(
			"they are a simplicial set",
			"simplicial_set(singular_restricted_set(K, U))",
			By(insideSingular, singular_set.SingularSubsetSimplicial.At(T, inside)))
		smallInside := a.Have(
			"those small for 𝒰 are a simplicial subset of them",
			"simplicial_subset(singular_restricted_set(K, U), "+
				"    singular_small_set(singular_restricted_set(K, U), 𝒰))",
			By(insideSingular, At(SmallSetSubset, T, 𝒰, inside)))
		complexes := a.Have(
			"so the cochains of both are cochain complexes",
			"cochain_complex(real_ring, «localCochains»(U)) ∧ cochain_complex(real_ring, «smallCochains»(𝒰))",
			By(
				simplicial,
				smallInside,
				simplicial_set.SimplicialSubsetSimplicial.Read(simplicial),
				singular_cohomology.CochainComplex))
		restriction := a.Have(
			"and restriction to the small simplices is a cochain map",
			"cochain_map(real_ring, «localCochains»(U), «smallCochains»(𝒰), «toSmall»(𝒰))",
			By(smallInside, singular_cohomology.RestrictionCochainMap))
		onto := a.Have(
			"restriction is onto in each degree: a cochain on "+
				"the small simplices is one inside U that it leaves",
			"∀q:num. image(«toSmall»(𝒰, q), «localCochains»(U).terms(q)) = «smallCochains»(𝒰).terms(q)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("q")
				restrict := b.TermAs[Fun[singularCochain, singularCochain]]("«toSmall»(𝒰, q)")
				cochains := b.TermAs[Set[singularCochain]]("«localCochains»(U).terms(q)")
				smallCochains := b.TermAs[Set[singularCochain]]("«smallCochains»(𝒰).terms(q)")
				maps := b.Have(
					"a cochain map takes a cochain of degree q to one of degree q",
					Statement{
						Binders:    "∀x:(((num → real) → A) → real).",
						Hypotheses: []string{"x ∈ «localCochains»(U).terms(q)"},
						Conclusion: "«toSmall»(𝒰, q, x) ∈ «smallCochains»(𝒰).terms(q)",
					},
					By(restriction, cochain_complex.CochainMapIn))
				into := b.Have(
					"so restriction takes the cochains inside U to those of the small simplices",
					"image(«toSmall»(𝒰, q), «localCochains»(U).terms(q)) ⊆ «smallCochains»(𝒰).terms(q)",
					By(maps, set_image.ImageSubsetIff.At(restrict, cochains, smallCochains)))
				vanishing := b.Have(
					"a cochain on the small simplices vanishes off the simplices inside U",
					"«smallCochains»(𝒰).terms(q) ⊆ «localCochains»(U).terms(q)",
					Simp(Fwd(singular_cohomology.ComplexOfDef), Fwd(singular_set.SmallSetDef)),
					BySets())
				// ImageEqOfSection reads the section through its image: here the
				// section is the identity, so its image is the small cochains.
				within := b.Have(
					"so the identity takes it to a cochain inside U",
					"image(λe:(((num → real) → A) → real). e, «smallCochains»(𝒰).terms(q)) ⊆ "+
						"«localCochains»(U).terms(q)",
					By(vanishing, set_image.ImageIdentity.At(smallCochains)))
				fixes := b.Have(
					"and restriction leaves it",
					"∀e:(((num → real) → A) → real). e ∈ «smallCochains»(𝒰).terms(q) ⇒ «toSmall»(𝒰, q, e) = e",
					Derive(func(c *Argument) {
						c.FixAs[singularCochain]("e")
						vanishes := c.Simplified(
							c.Assume(),
							Fwd(singular_cohomology.ComplexOfDef),
							Fwd(singular_set.SmallSetDef))
						c.Show(
							"off the small simplices it is zero already",
							Simp(Fwd(singular_cohomology.RestrictionDef), Fwd(functions.NormalizeOnDef)),
							Funext(),
							By(vanishes))
					}))
				b.Show(
					"restriction has the inclusion for a section",
					By(
						into,
						within,
						fixes,
						set_image.ImageEqOfSection.At(
							restrict,
							b.TermAs[Fun[singularCochain, singularCochain]]("λe:(((num → real) → A) → real). e"),
							smallCochains,
							cochains)))
			}))
		sequence := a.Have(
			"so the cochains restricting to zero, the cochains inside U "+
				"and those of the small simplices make a short exact sequence",
			"short_exact_cochain_complexes(real_ring, "+
				"    «smallKernel»(𝒰), "+
				"    «localCochains»(U), "+
				"    «smallCochains»(𝒰), "+
				"    λn:num. λu:(((num → real) → A) → real). u, "+
				"    «toSmall»(𝒰))",
			By(
				complexes,
				restriction,
				onto,
				At(
					cohomology_long_exact.KernelShortExact,
					realRing,
					a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(U)"),
					a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«smallCochains»(𝒰)"),
					a.TermAs[Fun2[Nat, singularCochain, singularCochain]]("«toSmall»(𝒰)"))))
		restricted := a.Simplified(isomorphisms, Fwd(singular_cohomology.CohomologyRestrictionDef))
		a.Show(
			"the projection of 0 → N → C(U) → C(U, 𝒰) → 0 is an isomorphism "+
				"in degrees n and n − 1, so N has no cohomology in degree n",
			By(
				restricted.At(n),
				restricted.At(a.TermAs[Nat]("n - 1")),
				Read(cohomology_long_exact.SubcomplexAcyclic, sequence).At(n)))
	}),
})}

// LocallyZeroAcyclic — over an open set U on which K has the small-simplex
// theorem for every open cover of U, the locally zero cochains have no
// cohomology. A locally zero cocycle u restricts to zero on the simplices
// small for one open cover 𝒰 of U, so it is a cocycle of the cochains that do,
// which have no cohomology (SmallKernelAcyclic): u is one of their
// coboundaries. Those are locally zero coboundaries: in degree 0 both
// complexes have the zero cochain alone for coboundary, and in degree m + 1 a
// coboundary of a cochain restricting to zero on the 𝒰-small simplices is the
// coboundary of a locally zero cochain.
var LocallyZeroAcyclic = locallyZeroAcyclicThm{family.Add(registry.ProofEntry{
	Name: "LocallyZeroAcyclic",
	Key:  "prop_33876d38eacb80ab",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀n:num.",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"U ∈ T",
			"∀𝒰:set(set(A)). ∀j:num. " +
				"    𝒰 ⊆ T ∧ U ⊆ ⋃𝒰 ⇒ " +
				"    module_isomorphism(real_ring, " +
				"        cohomology_module(«localCochains»(U), j), " +
				"        cohomology_module( " +
				"            singular_cochain_complex_of(singular_small_set(singular_restricted_set(K, U), 𝒰)), " +
				"            j), " +
				"        singular_cohomology_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰), j))",
		},
		Conclusion: "cochain_exact_at(«locallyZero», n)",
		Abbrev: Abbrev{
			{Name: "locallyZero", Text: "subcomplex(«localCochains»(U), singular_local_zero(T, K, U))"},
			{Name: "zeroOnSmall", Text: "λ𝒰:set(set(A)). λq:num. " +
				"    group_kernel( " +
				"        singular_cochain_complex_of(singular_small_set(singular_restricted_set(K, U), 𝒰)).zero, " +
				"        «localCochains»(U).terms(q), " +
				"        singular_cochain_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰), q))"},
			{Name: "smallKernel", Text: "λ𝒰:set(set(A)). subcomplex(«localCochains»(U), «zeroOnSmall»(𝒰))"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		n *Expr[Nat],
		topology, inSingular, open, smallSimplices Fact,
	) {
		complex := a.Have(
			"the locally zero cochains are a subcomplex, so a cochain complex",
			"cochain_complex(real_ring, «locallyZero»)",
			By(
				topology,
				inSingular,
				open,
				LocallyZeroSubcomplex.At(T, K, U),
				At(
					cohomology_long_exact.SubcomplexCochainComplex,
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(U)"),
					a.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(T, K, U)"))))
		zeroCochain := a.Have(
			"the zero cochain of the simplices small for a cover vanishes everywhere",
			"∀𝒰:set(set(A)). "+
				"    singular_cochain_complex_of(singular_small_set(singular_restricted_set(K, U), 𝒰)).zero = "+
				"    (λσ:((num → real) → A). &0)",
			Simp(Fwd(singular_cohomology.ComplexOfDef)),
			Basic())
		smallZeroIsLocal := a.Have(
			"a cochain restricting to zero on the simplices small for an open cover of U is locally zero",
			Statement{
				Binders:    "∀𝒰:set(set(A)). ∀q:num. ∀x:(((num → real) → A) → real).",
				Hypotheses: []string{"𝒰 ⊆ T", "U ⊆ ⋃𝒰", "x ∈ «zeroOnSmall»(𝒰, q)"},
				Conclusion: "x ∈ singular_local_zero(T, K, U, q)",
			},
			Derive(func(b *Argument) {
				𝒰 := b.FixAs[Set[Set[A]]]("𝒰")
				b.FixAs[Nat]("q")
				b.FixAs[singularCochain]("x")
				given := b.Conjuncts(
					b.Assume(),
					"𝒰 is open",
					"𝒰 covers U",
					"x restricts to zero on the 𝒰-small simplices")
				restricted := b.Conjuncts(
					b.Simplified(given[2], Fwd(group_homomorphism.InKernel)),
					"x is a cochain inside U",
					"its restriction to the 𝒰-small simplices is zero")
				b.Show(
					"x is locally zero for the cover 𝒰",
					Simp(Fwd(SingularLocalZeroDef)),
					By(restricted[0], restricted[1], zeroCochain.At(𝒰), given[0], given[1]))
			}))
		smallCoboundaries := a.Have(
			"the coboundaries of the cochains restricting to zero on the "+
				"simplices small for an open cover of U are locally zero coboundaries",
			Statement{
				Binders:    "∀𝒰:set(set(A)). ∀q:num.",
				Hypotheses: []string{"𝒰 ⊆ T", "U ⊆ ⋃𝒰"},
				Conclusion: "coboundaries(«smallKernel»(𝒰), q) ⊆ coboundaries(«locallyZero», q)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[Set[A]]]("𝒰")
				q := b.FixAs[Nat]("q")
				cover := b.Conjuncts(
					b.Assume(),
					"𝒰 is open",
					"𝒰 covers U")
				kernelComplex := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«smallKernel»(𝒰)")
				zeroComplex := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«locallyZero»")
				// The induction is a split into degree 0 and a successor degree: the step reads no hypothesis.
				b.Induct(q)
				b.Base(
					"in degree 0 the coboundaries of both are the zero cochain alone",
					By(
						cochain_complex.CoboundariesDef.At(kernelComplex, b.TermAs[Nat]("0")),
						cochain_complex.CoboundariesDef.At(zeroComplex, b.TermAs[Nat]("0")),
						set_order.SubsetRefl.At(b.TermAs[Set[singularCochain]]("coboundaries(«locallyZero», 0)"))))
				b.Step(
					"in degree q + 1 a coboundary of a cochain restricting "+
						"to zero is the coboundary of a locally zero cochain",
					func(c *Argument, _ Fact) {
						next := c.TermAs[Nat]("q + 1")
						kernel := c.TermAs[Set[singularCochain]]("«zeroOnSmall»(𝒰, q)")
						local := c.TermAs[Set[singularCochain]]("singular_local_zero(T, K, U, q)")
						within := c.Have(
							"in degree q the cochains restricting to zero are locally zero",
							"«zeroOnSmall»(𝒰, q) ⊆ singular_local_zero(T, K, U, q)",
							By(cover[0], cover[1], smallZeroIsLocal, set_basic.SubsetDef.At(kernel, local)))
						images := c.Have(
							"so their coboundaries are coboundaries of locally zero cochains",
							"image(«localCochains»(U).d(q), «zeroOnSmall»(𝒰, q)) ⊆ "+
								"image(«localCochains»(U).d(q), singular_local_zero(T, K, U, q))",
							By(
								within,
								set_image.ImageSubset.At(
									c.TermAs[Fun[singularCochain, singularCochain]]("«localCochains»(U).d(q)"),
									kernel,
									local)))
						c.Show(
							"the coboundaries of degree q + 1 of each are the images of its coboundary in degree q",
							ByArith(
								images,
								cochain_complex.CoboundariesDef.At(kernelComplex, next),
								cochain_complex.CoboundariesDef.At(zeroComplex, next)))
					})
			}))
		bound := a.Have(
			"a locally zero cocycle is a coboundary in the kernel of restricting "+
				"to the simplices small for its cover, so a locally zero coboundary",
			Statement{
				Binders:    "∀u:(((num → real) → A) → real).",
				Hypotheses: []string{"u ∈ cocycles(«locallyZero», n)"},
				Conclusion: "u ∈ coboundaries(«locallyZero», n)",
			},
			Derive(func(b *Argument) {
				b.FixAs[singularCochain]("u")
				cocycle := b.Conjuncts(
					b.Have(
						"u is a locally zero cochain whose coboundary is zero",
						"u ∈ singular_local_zero(T, K, U, n) ∧ «localCochains»(U).d(n, u) = «localCochains»(U).zero",
						BySets(
							b.Assume(),
							cochain_complex.CocyclesDef.At(
								b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«locallyZero»"),
								n))),
					"u is locally zero",
					"its coboundary is zero")
				opened := b.Conjuncts(
					b.Simplified(cocycle[0], Fwd(SingularLocalZeroDef)),
					"u is a cochain inside U",
					"u restricts to zero on the simplices small for some open cover of U")
				𝒰, cover := b.UnpackAs[Set[Set[A]]](opened[1], "𝒰")
				covers := b.Conjuncts(
					cover,
					"𝒰 is open",
					"𝒰 covers U",
					"u restricts to zero on the 𝒰-small simplices")
				isomorphisms := b.Have(
					"restricting to the 𝒰-small simplices is an isomorphism in every degree",
					"∀j:num. "+
						"    module_isomorphism(real_ring, "+
						"        cohomology_module(«localCochains»(U), j), "+
						"        cohomology_module( "+
						"            singular_cochain_complex_of(singular_small_set(singular_restricted_set(K, U), 𝒰)), "+
						"            j), "+
						"        singular_cohomology_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰), j))",
					By(covers[0], covers[1], smallSimplices))
				restrictsToZero := b.Have(
					"u restricts to the zero cochain of the 𝒰-small simplices",
					"u ∈ «zeroOnSmall»(𝒰, n)",
					By(opened[0], covers[2], zeroCochain.At(𝒰), group_homomorphism.InKernel))
				inKernel := b.Have(
					"so u is a cocycle of the cochains restricting to zero on the 𝒰-small simplices",
					"u ∈ cocycles(«smallKernel»(𝒰), n)",
					BySets(
						restrictsToZero,
						cocycle[1],
						cochain_complex.CocyclesDef.At(
							b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«smallKernel»(𝒰)"),
							n)))
				inCoboundaries := b.Have(
					"and one of their coboundaries, as they have no cohomology",
					"u ∈ coboundaries(«smallKernel»(𝒰), n)",
					By(
						inKernel,
						b.Unfolded(
							GroupPremises(inSingular, isomorphisms, At(SmallKernelAcyclic, T, 𝒰, K, U, n)),
							cochain_complex.CochainExactAtDef)))
				b.Show(
					"those are locally zero coboundaries",
					By(inCoboundaries, covers[0], covers[1], smallCoboundaries.At(𝒰, n), set_basic.SubsetDef))
			}))
		cocycles := a.TermAs[Set[singularCochain]]("cocycles(«locallyZero», n)")
		coboundaries := a.TermAs[Set[singularCochain]]("coboundaries(«locallyZero», n)")
		a.Show(
			"the cocycles lie among the coboundaries, which are cocycles",
			Unfold(cochain_complex.CochainExactAtDef),
			By(
				cochain_complex.CoboundariesSubsetCocycles.Read(complex).At(n),
				set_basic.SubsetDef.At(cocycles, coboundaries),
				bound,
				set_order.SubsetAntisym.At(cocycles, coboundaries)))
	}),
})}

// CochainsToLocalQuotient — over an open set on which K has the small-simplex
// theorem for every open cover, taking classes modulo the locally zero
// cochains is an isomorphism in cohomology. The locally zero cochains are a
// subcomplex (LocallyZeroSubcomplex), so they and the quotient by them make a
// short exact sequence (cohomology_long_exact.SubcomplexShortExact); they have
// no cohomology (LocallyZeroAcyclic), so taking classes is an isomorphism in
// every degree (cohomology_long_exact.ProjectionIsomorphism).
var CochainsToLocalQuotient = cochainsToLocalQuotientThm{family.Add(registry.ProofEntry{
	Name: "CochainsToLocalQuotient",
	Key:  "prop_f8a6ac4d65c38a73",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀k:num.",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"U ∈ T",
			"∀𝒰:set(set(A)). ∀j:num. " +
				"    𝒰 ⊆ T ∧ U ⊆ ⋃𝒰 ⇒ " +
				"    module_isomorphism(real_ring, " +
				"        cohomology_module(«localCochains»(U), j), " +
				"        cohomology_module( " +
				"            singular_cochain_complex_of(singular_small_set(singular_restricted_set(K, U), 𝒰)), " +
				"            j), " +
				"        singular_cohomology_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰), j))",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(«localCochains»(U), k), " +
			"    cohomology_module(«localQuotient»(U), k), " +
			"    cohomology_map(«localQuotient»(U), «localClass»(U), k))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		k *Expr[Nat],
		topology, inSingular, open, smallSimplices Fact,
	) {
		sequence := a.Have(
			"the locally zero cochains, the cochains inside U and the quotient make a short exact sequence",
			"short_exact_cochain_complexes(real_ring, "+
				"    subcomplex(«localCochains»(U), singular_local_zero(T, K, U)), "+
				"    «localCochains»(U), "+
				"    «localQuotient»(U), "+
				"    λn:num. λu:(((num → real) → A) → real). u, "+
				"    «localClass»(U))",
			By(
				topology,
				inSingular,
				open,
				LocallyZeroSubcomplex.At(T, K, U),
				At(
					cohomology_long_exact.SubcomplexShortExact,
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(U)"),
					a.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(T, K, U)"))))
		acyclic := func(degree *Expr[Nat]) Fact {
			return GroupPremises(
				topology, inSingular, open, smallSimplices, At(LocallyZeroAcyclic, T, K, U, degree))
		}
		a.Show(
			"the locally zero cochains have no cohomology in "+
				"degrees k and k + 1, so taking classes is an isomorphism",
			By(
				acyclic(k),
				acyclic(a.TermAs[Nat]("k + 1")),
				Read(cohomology_long_exact.ProjectionIsomorphism, sequence).At(k)))
	}),
	Reading: "The small-simplex theorem is asked at U for every open cover of U, the members " +
		"open in the space and not necessarily inside U, as singular_local_zero reads covers. " +
		"For K = singular_set(T) it is singular_cohomology.SmallCochainsQuasiIsomorphism on " +
		"subtopology(T, U) through SubspaceSingularSet, for K = smooth_singular_set⟨n⟩(T, 𝒜) it " +
		"is smooth_singular.SmoothSmallCochainsQuasiIsomorphism on the open submanifold through " +
		"OpenSubmanifoldSingularSet, the traces on U of the members of 𝒰 having the same small " +
		"simplices inside U.",
})}
