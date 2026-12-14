// local_cochains.go — the local cochains of K over an open set: the simplices
// of K inside a set, a simplicial subset of K and of those inside any larger
// set, and those small for a cover, a simplicial subset of K; the cochains
// vanishing on the simplices small for some open cover, a subcomplex of the
// cochains of K inside an open set; and the cochains over the open sets, a
// presheaf of cochain complexes under restriction, mapped to those of a
// simplicial subset K' of K by restricting to the simplices of K'.

package singular_local_cochain

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictedSetSubset — for K a simplicial subset of the singular set, the
// simplices of K inside a set U are a simplicial subset of K: a face of a
// simplex σ is σ after a coface of the standard simplex and a degeneracy σ
// after a codegeneracy, so each takes its standard simplex into the image of
// σ, and with it inside U.
var RestrictedSetSubset = restrictedSetSubsetThm{family.Add(registry.ProofEntry{
	Name: "RestrictedSetSubset",
	Key:  "prop_b3cebed476dacef8",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A).",
		Hypotheses: []string{"simplicial_subset(singular_set(T), K)"},
		Conclusion: "simplicial_subset(K, singular_restricted_set(K, U))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		inSingular Fact,
	) {
		simplicial := a.Have(
			"K is a simplicial set, a simplicial subset of the singular set",
			"simplicial_set(K)",
			By(inSingular, singular_set.SingularSubsetSimplicial.At(T, K)))
		singularMaps := simplicial_set.SimplicialSubsetFacesDegeneracies.Read(inSingular)
		faceImage := a.Have(
			"a face of σ is σ after a coface, which carries Δⁿ into Δⁿ⁺¹, so it takes Δⁿ into the image of σ",
			"∀n i:num. ∀σ:((num → real) → A). "+
				"    image(K.d(n + 1, i, σ), euclidean_simplex(n)) ⊆ image(σ, euclidean_simplex(n + 1))",
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				σ := b.FixAs[singularSimplex]("σ")
				b.Show(
					"a point t of Δⁿ goes to σ at the coface of t, a point of Δⁿ⁺¹",
					Simp(
						Fwd(singularMaps),
						Fwd(singular_set.SingularSetDef),
						Fwd(nat_monus.AddSubCancel),
						Fwd(set_image.ImageSubsetIff)),
					Derive(func(c *Argument) {
						t := c.FixAs[Fun[Nat, Real]]("t")
						inSimplex := c.Assume()
						c.Show(
							"σ takes the coface of t, a point of Δⁿ⁺¹, into its image",
							By(
								inSimplex,
								functions.NormalizeOnIn,
								functions.ComposeApply,
								euclidean_simplex.CofaceSimplex.At(n, i, t),
								set_image.FunInImage.At(
									σ,
									c.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(n + 1)"),
									c.TermAs[Fun[Nat, Real]]("euclidean_coface(i, t)"))))
					}))
			}))
		degeneracyImage := a.Have(
			"a degeneracy of σ is σ after a codegeneracy, which "+
				"carries Δⁿ⁺¹ into Δⁿ, so it takes Δⁿ⁺¹ into the image of σ",
			Statement{
				Binders:    "∀n i:num. ∀σ:((num → real) → A).",
				Hypotheses: []string{"i ≤ n"},
				Conclusion: "image(K.s(n, i, σ), euclidean_simplex(n + 1)) ⊆ image(σ, euclidean_simplex(n))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				σ := b.FixAs[singularSimplex]("σ")
				bound := b.Assume()
				b.Show(
					"a point t of Δⁿ⁺¹ goes to σ at the codegeneracy of t, a point of Δⁿ",
					Simp(Fwd(singularMaps), Fwd(singular_set.SingularSetDef), Fwd(set_image.ImageSubsetIff)),
					Derive(func(c *Argument) {
						t := c.FixAs[Fun[Nat, Real]]("t")
						inSimplex := c.Assume()
						c.Show(
							"σ takes the codegeneracy of t, a point of Δⁿ, into its image",
							By(
								inSimplex,
								bound,
								functions.NormalizeOnIn,
								functions.ComposeApply,
								euclidean_simplex.CodegeneracySimplex.At(n, i, t),
								set_image.FunInImage.At(
									σ,
									c.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(n)"),
									c.TermAs[Fun[Nat, Real]]("euclidean_codegeneracy(i, t)"))))
					}))
			}))
		a.Show(
			"the simplices inside U are closed under the faces and degeneracies of K, and carry them",
			simplicial_set.SimplicialSubsetDef.Intro(
				Case(
					"they are a sub-simplicial set of K",
					Simp(Fwd(singular_set.RestrictedSetDef), Fwd(simplicial_set.SubSimplicialSetDef)),
					SplitConjAll(
						Case(
							"each is a simplex of K",
							BySets()),
						Case(
							"a face of an (n + 1)-simplex inside U is an n-simplex inside U",
							By(simplicial_set.FaceIn.Read(simplicial), faceImage, set_order.SubsetTrans)),
						Case(
							"a degeneracy of an n-simplex inside U is an (n + 1)-simplex inside U",
							Derive(func(b *Argument) {
								n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
								x := b.FixAs[singularSimplex]("x")
								given := b.Assume()
								b.Show(
									"the degeneracy is a simplex of K whose image lies in that of x, inside U",
									By(
										given,
										simplicial_set.DegeneracyIn.Read(simplicial).At(n, i, x),
										degeneracyImage.At(n, i, x),
										set_order.SubsetTrans))
							})))),
				Case(
					"with the faces and degeneracies of K, they are K restricted to them",
					Simp(Fwd(singular_set.RestrictedSetDef), Fwd(simplicial_set.RestrictSimplicialSetDef)),
					Refl())))
	}),
})}

// LocalCochainComplex — for K a simplicial subset of the singular set, the
// cochains of K inside a set U are a cochain complex: the simplices of K
// inside U are a simplicial subset of K (RestrictedSetSubset), so of the
// singular set, and so a simplicial set, whose cochains are a complex.
var LocalCochainComplex = localCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainComplex",
	Key:  "prop_97eb1c237a956db4",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A).",
		Hypotheses: []string{"simplicial_subset(singular_set(T), K)"},
		Conclusion: "cochain_complex(real_ring, «localCochains»(U))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		inSingular Fact,
	) {
		inside := a.TermAs[SimplicialOps[singularSimplex]]("singular_restricted_set(K, U)")
		insideSingular := a.Have(
			"the simplices of K inside U are a simplicial subset of the singular set",
			"simplicial_subset(singular_set(T), singular_restricted_set(K, U))",
			By(inSingular, At(RestrictedSetSubset, T, K, U), simplicial_set.SubSimplicialSetTrans))
		a.Show(
			"a simplicial set's cochains are a complex",
			By(
				GroupPremises(insideSingular, singular_set.SingularSubsetSimplicial.At(T, inside)),
				singular_cohomology.CochainComplex))
	}),
})}

// RestrictedSetNested — for K a simplicial subset of the singular set and V
// inside U, the simplices of K inside V are a simplicial subset of those
// inside U: a simplex inside V lies inside U, the simplices inside V are
// closed under the faces and degeneracies of K (RestrictedSetSubset), and
// both carry the faces and degeneracies of K.
var RestrictedSetNested = restrictedSetNestedThm{family.Add(registry.ProofEntry{
	Name: "RestrictedSetNested",
	Key:  "prop_14c477956abda71a",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U V:set(A).",
		Hypotheses: []string{"simplicial_subset(singular_set(T), K)", "V ⊆ U"},
		Conclusion: "simplicial_subset(singular_restricted_set(K, U), singular_restricted_set(K, V))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U, V *Expr[Set[A]],
		inSingular, smaller Fact,
	) {
		closed := a.Have(
			"the simplices of K inside V are closed under the faces and degeneracies of K",
			"sub_simplicial_set(K, singular_restricted_set(K, V).simplices)",
			By(inSingular, At(RestrictedSetSubset, T, K, V), simplicial_set.SimplicialSubsetClosed))
		closure := a.Simplified(
			closed,
			Fwd(singular_set.RestrictedSetDef),
			Fwd(simplicial_set.SubSimplicialSetDef))
		a.Show(
			"the simplices inside V lie inside U, closed under the faces "+
				"and degeneracies of K, which both sets of simplices carry",
			simplicial_set.SimplicialSubsetDef.Intro(
				Case(
					"they are a sub-simplicial set of the simplices inside U",
					Simp(Fwd(singular_set.RestrictedSetDef), Fwd(simplicial_set.SubSimplicialSetDef)),
					BySets(smaller, closure)),
				Case(
					"with the faces and degeneracies of K, they are those inside U restricted to them",
					Simp(Fwd(singular_set.RestrictedSetDef), Fwd(simplicial_set.RestrictSimplicialSetDef)),
					Refl())))
	}),
})}

// RestrictedSetOfSubset — for K a simplicial subset of the singular set and K'
// one of K, the simplices of K' inside a set U are a simplicial subset of those
// of K inside U: they are a simplicial subset of K' (RestrictedSetSubset), so of
// K, and so they lie among the simplices of K inside U, closed under the faces
// and degeneracies of K, which both sets of simplices carry.
var RestrictedSetOfSubset = restrictedSetOfSubsetThm{family.Add(registry.ProofEntry{
	Name: "RestrictedSetOfSubset",
	Key:  "prop_1ed6e6ce3c0f6cc2",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K K':simplicial_ops((num → real) → A). ∀U:set(A).",
		Hypotheses: []string{"simplicial_subset(singular_set(T), K)", "simplicial_subset(K, K')"},
		Conclusion: "simplicial_subset(singular_restricted_set(K, U), singular_restricted_set(K', U))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K, Kʹ *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		inSingular, subset Fact,
	) {
		inK := a.Have(
			"the simplices of K' inside U are a simplicial subset of K', which is one of K",
			"simplicial_subset(K, singular_restricted_set(K', U))",
			By(inSingular, subset, simplicial_set.SubSimplicialSetTrans, At(RestrictedSetSubset, T, Kʹ, U)))
		a.Show(
			"they lie among the simplices of K inside U, closed under the "+
				"faces and degeneracies of K, which both sets of simplices carry",
			Simp(
				Fwd(singular_set.RestrictedSetDef),
				Fwd(simplicial_set.SimplicialSubsetDef),
				Fwd(simplicial_set.SubSimplicialSetDef),
				Fwd(simplicial_set.RestrictSimplicialSetDef)),
			BySets(a.Simplified(
				inK,
				Fwd(singular_set.RestrictedSetDef),
				Fwd(simplicial_set.SimplicialSubsetDef),
				Fwd(simplicial_set.SubSimplicialSetDef),
				Fwd(simplicial_set.RestrictSimplicialSetDef))))
	}),
})}

// SmallSetSubset — for K a simplicial subset of the singular set, the
// simplices of K small for a cover 𝒰 are a simplicial subset of K: a simplex
// small for 𝒰 lies inside a member V of 𝒰, the simplices of K inside V are
// closed under the faces and degeneracies of K (RestrictedSetSubset), and
// both sets of simplices carry the faces and degeneracies of K.
var SmallSetSubset = smallSetSubsetThm{family.Add(registry.ProofEntry{
	Name: "SmallSetSubset",
	Key:  "prop_d725f17c243eee7a",
	Build: family.Theorem(Statement{
		Binders:    "∀T 𝒰:set(set(A)). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"simplicial_subset(singular_set(T), K)"},
		Conclusion: "simplicial_subset(K, singular_small_set(K, 𝒰))",
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
	) {
		closed := a.Have(
			"inside any set V the simplices of K are closed under the faces and degeneracies of K",
			"∀V:set(A). sub_simplicial_set(K, singular_restricted_set(K, V).simplices)",
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				b.Show(
					"they are a simplicial subset of K",
					By(inSingular, At(RestrictedSetSubset, T, K, V), simplicial_set.SimplicialSubsetClosed))
			}))
		closure := a.Simplified(
			closed,
			Fwd(singular_set.RestrictedSetDef),
			Fwd(simplicial_set.SubSimplicialSetDef))
		a.Show(
			"a small simplex lies inside a member of 𝒰, where its faces and degeneracies lie too",
			Simp(
				Fwd(singular_set.SmallSetDef),
				Fwd(simplicial_set.SimplicialSubsetDef),
				Fwd(simplicial_set.SubSimplicialSetDef),
				Fwd(simplicial_set.RestrictSimplicialSetDef)),
			BySets(closure))
	}),
})}

// LocallyZeroIff — a cochain over U is locally zero exactly when it is a
// cochain of K inside U vanishing at every simplex small for some open cover
// of U: restricting to the small simplices gives zero exactly when the
// cochain vanishes on each of them.
var LocallyZeroIff = locallyZeroIffThm{family.Add(registry.ProofEntry{
	Name: "LocallyZeroIff",
	Key:  "prop_908ed0d43a1358ea",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀U:set(A). " +
			"∀q:num. " +
			"∀c:(((num → real) → A) → real).",
		Conclusion: "c ∈ singular_local_zero(T, K, U, q) ⇔ " +
			"c ∈ «localCochains»(U).terms(q) ∧ " +
			"(∃𝒰:set(set(A)). " +
			"    𝒰 ⊆ T ∧ " +
			"    U ⊆ ⋃𝒰 ∧ " +
			"    (∀σ:((num → real) → A). " +
			"        σ ∈ singular_small_set(singular_restricted_set(K, U), 𝒰).simplices(q) ⇒ c(σ) = &0))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		q *Expr[Nat],
		c *Expr[singularCochain],
	) {
		a.Show(
			"the restriction to the small simplices is zero exactly when the cochain vanishes on each",
			Simp(
				Fwd(SingularLocalZeroDef),
				Fwd(singular_cohomology.RestrictionDef),
				Fwd(functions.NormalizeOnDefaultIff)),
			BySets())
	}),
})}

// LocallyZeroSubcomplex — over an open set U, the cochains of a simplicial
// set K of singular simplices that vanish on the simplices small for some
// open cover of U are a subcomplex of the cochains of K inside U. The
// simplices inside U are a simplicial set (RestrictedSetSubset), so their
// cochains a complex; a locally zero cochain is one of them vanishing on the
// simplices small for an open cover (LocallyZeroIff). The zero cochain
// vanishes everywhere, a multiple of a cochain vanishes where it does, and the
// sum of two vanishes on the simplices small for the common refinement of
// their covers, two covers having one; and the coboundary vanishes on a small
// simplex, whose faces are small (SmallSetSubset).
var LocallyZeroSubcomplex = locallyZeroSubcomplexThm{family.Add(registry.ProofEntry{
	Name: "LocallyZeroSubcomplex",
	Key:  "prop_e9ca351b00a425ae",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A).",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"U ∈ T",
		},
		Conclusion: "cochain_subcomplex(real_ring, «localCochains»(U), singular_local_zero(T, K, U))",
		Abbrev: Abbrev{
			{Name: "small", Text: "λ𝒰:set(set(A)). λq:num. " +
				"    singular_small_set(singular_restricted_set(K, U), 𝒰).simplices(q)"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		topology, inSingular, open Fact,
	) {
		insideSingular := a.Have(
			"the simplices of K inside U are a simplicial subset of K, and so of the singular set",
			"simplicial_subset(singular_set(T), singular_restricted_set(K, U))",
			By(inSingular, At(RestrictedSetSubset, T, K, U), simplicial_set.SubSimplicialSetTrans))
		complex := a.Have(
			"the cochains of K inside U are a complex",
			"cochain_complex(real_ring, «localCochains»(U))",
			By(inSingular, At(LocalCochainComplex, T, K, U)))
		refinement := a.Have(
			"two open covers of U have a common open refinement, the pairwise intersections of their members",
			Statement{
				Binders: "∀𝒰 𝒱:set(set(A)).",
				Hypotheses: []string{
					"𝒰 ⊆ T",
					"U ⊆ ⋃𝒰",
					"𝒱 ⊆ T",
					"U ⊆ ⋃𝒱",
				},
				Conclusion: "∃𝒲:set(set(A)). " +
					"    𝒲 ⊆ T ∧ U ⊆ ⋃𝒲 ∧ (∀s:set(A). (∃W. W ∈ 𝒲 ∧ s ⊆ W) ⇒ (∃V. V ∈ 𝒰 ∧ s ⊆ V) ∧ (∃V. V ∈ 𝒱 ∧ s ⊆ V))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[Set[A]]]("𝒰")
				b.FixAs[Set[Set[A]]]("𝒱")
				covers := b.Conjuncts(
					b.Assume(),
					"𝒰 is open",
					"𝒰 covers U",
					"𝒱 is open",
					"𝒱 covers U")
				b.Take(b.TermAs[Set[Set[A]]]("{V ∩ W | V, W | V ∈ 𝒰 ∧ W ∈ 𝒱}"))
				b.Show(
					"the intersections are open, cover U, and each lies in a member of either cover",
					SplitConjAll(
						Case(
							"the intersection of two open sets is open",
							BySets(covers[0], covers[2], topological_space.InterOpen.Read(topology))),
						Case(
							"a point of U lies in a member of each cover, so in their intersection",
							BySets(covers[1], covers[3])),
						Case(
							"a set inside V ∩ W lies inside V and inside W",
							BySets())))
			}))
		a.Show(
			"the cochains inside U are a complex, the locally zero "+
				"ones a submodule in each degree, kept by the coboundary",
			Simp(Fwd(cochain_complex.CochainSubcomplexDef)),
			SplitConjAll(
				Case(
					"the cochains of K inside U are a cochain complex",
					By(complex)),
				Case(
					"in each degree the locally zero cochains are a submodule",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						cochains := b.Have(
							"in degree n the cochains of K inside U are a module",
							"module_on(real_ring, complex_module(«localCochains»(U), n))",
							By(cochain_complex.CochainModules.Read(complex).At(n)))
						within := b.Have(
							"the locally zero cochains are cochains of K inside U",
							"singular_local_zero(T, K, U, n) ⊆ «localCochains»(U).terms(n)",
							By(LocallyZeroIff, set_basic.SubsetDef))
						coverU := b.Have(
							"U alone is an open cover of U",
							"{U} ⊆ T ∧ U ⊆ ⋃{U}",
							BySets(open))
						zero := b.Have(
							"the zero cochain vanishes everywhere, so it is locally zero for the cover {U}",
							"(λσ:((num → real) → A). &0) ∈ singular_local_zero(T, K, U, n)",
							By(coverU, LocallyZeroIff.At(T, K, U, n, b.TermAs[singularCochain]("λσ:((num → real) → A). &0"))))
						sums := b.Have(
							"a sum of locally zero cochains vanishes on the simplices small for the common refinement",
							Statement{
								Binders: "∀u v:(((num → real) → A) → real).",
								Hypotheses: []string{
									"u ∈ singular_local_zero(T, K, U, n)",
									"v ∈ singular_local_zero(T, K, U, n)",
								},
								Conclusion: "(λσ:((num → real) → A). u(σ) + v(σ)) ∈ singular_local_zero(T, K, U, n)",
							},
							Derive(func(c *Argument) {
								u := c.FixAs[singularCochain]("u")
								v := c.FixAs[singularCochain]("v")
								given := c.Conjuncts(
									c.Assume(),
									"u is locally zero",
									"v is locally zero")
								𝒰, uCover := c.ObtainAs[Set[Set[A]]](
									"u is a cochain inside U vanishing on the simplices small for an open cover 𝒰 of U",
									"∃𝒰:set(set(A)). "+
										"    u ∈ «localCochains»(U).terms(n) ∧ "+
										"    𝒰 ⊆ T ∧ "+
										"    U ⊆ ⋃𝒰 ∧ "+
										"    (∀σ:((num → real) → A). σ ∈ «small»(𝒰, n) ⇒ u(σ) = &0)",
									By(given[0], LocallyZeroIff.At(T, K, U, n, u)))
								uParts := c.Conjuncts(
									uCover,
									"u is a cochain inside U",
									"𝒰 is open",
									"𝒰 covers U",
									"u vanishes on the 𝒰-small simplices")
								𝒱, vCover := c.ObtainAs[Set[Set[A]]](
									"v is a cochain inside U vanishing on the simplices small for an open cover 𝒱 of U",
									"∃𝒱:set(set(A)). "+
										"    v ∈ «localCochains»(U).terms(n) ∧ "+
										"    𝒱 ⊆ T ∧ "+
										"    U ⊆ ⋃𝒱 ∧ "+
										"    (∀σ:((num → real) → A). σ ∈ «small»(𝒱, n) ⇒ v(σ) = &0)",
									By(given[1], LocallyZeroIff.At(T, K, U, n, v)))
								vParts := c.Conjuncts(
									vCover,
									"v is a cochain inside U",
									"𝒱 is open",
									"𝒱 covers U",
									"v vanishes on the 𝒱-small simplices")
								_, wCover := c.UnpackAs[Set[Set[A]]](
									GroupPremises(uParts[1], uParts[2], vParts[1], vParts[2], refinement.At(𝒰, 𝒱)),
									"𝒲")
								wParts := c.Conjuncts(
									wCover,
									"𝒲 is open",
									"𝒲 covers U",
									"a set inside a member of 𝒲 lies inside a member of 𝒰 and one of 𝒱")
								sumIn := c.Have(
									"u + v is a cochain inside U",
									"(λσ:((num → real) → A). u(σ) + v(σ)) ∈ «localCochains»(U).terms(n)",
									By(uParts[0], vParts[0], group.MulIn.Read(module.AddGroupOn.Read(cochains))))
								vanishes := c.Have(
									"u + v vanishes on the 𝒲-small simplices, which are 𝒰-small and 𝒱-small",
									"∀σ:((num → real) → A). σ ∈ «small»(𝒲, n) ⇒ u(σ) + v(σ) = &0",
									Derive(func(d *Argument) {
										d.FixAs[singularSimplex]("σ")
										small := d.Assume()
										both := d.Have(
											"σ is 𝒰-small and 𝒱-small",
											"σ ∈ «small»(𝒰, n) ∧ σ ∈ «small»(𝒱, n)",
											Simp(Fwd(singular_set.SmallSetDef)),
											By(d.Simplified(small, Fwd(singular_set.SmallSetDef)), wParts[2]))
										d.Show(
											"both u and v vanish at σ",
											By(both, uParts[3], vParts[3], real_ring.AddRightId.At(d.TermAs[Real]("&0"))))
									}))
								c.Show(
									"so u + v is locally zero for the cover 𝒲",
									By(
										sumIn,
										wParts[0],
										wParts[1],
										vanishes,
										LocallyZeroIff.At(
											T,
											K,
											U,
											n,
											c.TermAs[singularCochain]("λσ:((num → real) → A). u(σ) + v(σ)"))))
							}))
						scaled := b.Have(
							"a multiple of a locally zero cochain vanishes where the cochain does",
							Statement{
								Binders:    "∀r:real. ∀u:(((num → real) → A) → real).",
								Hypotheses: []string{"u ∈ singular_local_zero(T, K, U, n)"},
								Conclusion: "(λσ:((num → real) → A). r * u(σ)) ∈ singular_local_zero(T, K, U, n)",
							},
							Derive(func(c *Argument) {
								r := c.FixAs[Real]("r")
								u := c.FixAs[singularCochain]("u")
								_, uCover := c.ObtainAs[Set[Set[A]]](
									"u is a cochain inside U vanishing on the simplices small for an open cover 𝒰 of U",
									"∃𝒰:set(set(A)). "+
										"    u ∈ «localCochains»(U).terms(n) ∧ "+
										"    𝒰 ⊆ T ∧ "+
										"    U ⊆ ⋃𝒰 ∧ "+
										"    (∀σ:((num → real) → A). σ ∈ «small»(𝒰, n) ⇒ u(σ) = &0)",
									By(c.Assume(), LocallyZeroIff.At(T, K, U, n, u)))
								uParts := c.Conjuncts(
									uCover,
									"u is a cochain inside U",
									"𝒰 is open",
									"𝒰 covers U",
									"u vanishes on the 𝒰-small simplices")
								c.Show(
									"so r · u is locally zero for the same cover 𝒰",
									By(
										uParts[0],
										uParts[1],
										uParts[2],
										uParts[3],
										real_ring.MulRightZero.At(r),
										LocallyZeroIff.At(T, K, U, n, c.TermAs[singularCochain]("λσ:((num → real) → A). r * u(σ)"))))
							}))
						b.Show(
							"they hold zero and are closed under sums and multiples",
							By(within, zero, sums, scaled, submodule.SubmoduleCriterion.Read(cochains)))
					})),
				Case(
					"the coboundary of a locally zero cochain is locally zero, for the same cover",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						u := b.FixAs[singularCochain]("u")
						𝒰, uCover := b.ObtainAs[Set[Set[A]]](
							"u is a cochain inside U vanishing on the simplices small for an open cover 𝒰 of U",
							"∃𝒰:set(set(A)). "+
								"    u ∈ «localCochains»(U).terms(n) ∧ "+
								"    𝒰 ⊆ T ∧ "+
								"    U ⊆ ⋃𝒰 ∧ "+
								"    (∀σ:((num → real) → A). σ ∈ «small»(𝒰, n) ⇒ u(σ) = &0)",
							By(b.Assume(), LocallyZeroIff.At(T, K, U, n, u)))
						uParts := b.Conjuncts(
							uCover,
							"u is a cochain inside U",
							"𝒰 is open",
							"𝒰 covers U",
							"u vanishes on the 𝒰-small n-simplices")
						smallInside := b.Have(
							"the 𝒰-small simplices inside U are a simplicial subset of those inside U",
							"simplicial_subset(singular_restricted_set(K, U), "+
								"    singular_small_set(singular_restricted_set(K, U), 𝒰))",
							By(
								insideSingular,
								At(
									SmallSetSubset, T, 𝒰, b.TermAs[SimplicialOps[singularSimplex]]("singular_restricted_set(K, U)"))))
						closure := b.Conjuncts(
							b.Unfolded(
								simplicial_set.SimplicialSubsetClosed.Read(smallInside), simplicial_set.SubSimplicialSetDef),
							"the 𝒰-small simplices are simplices inside U",
							"closed under the faces of K",
							"and under its degeneracies")
						smallFaces := b.Have(
							"so a face of a 𝒰-small (n + 1)-simplex is a 𝒰-small n-simplex",
							Statement{
								Binders:    "∀σ:((num → real) → A). ∀i:num.",
								Hypotheses: []string{"σ ∈ «small»(𝒰, n + 1)", "i ≤ n + 1"},
								Conclusion: "K.d(n + 1, i, σ) ∈ «small»(𝒰, n)",
							},
							By(closure[1]))
						vanishes := b.Have(
							"the coboundary of u vanishes on the 𝒰-small simplices: each term reads u at a 𝒰-small face",
							"∀σ:((num → real) → A). σ ∈ «small»(𝒰, n + 1) ⇒ «localCochains»(U).d(n, u, σ) = &0",
							Derive(func(c *Argument) {
								c.FixAs[singularSimplex]("σ")
								small := c.Assume()
								insideU := c.Have(
									"σ is an (n + 1)-simplex of K inside U",
									"σ ∈ singular_restricted_set(K, U).simplices(n + 1)",
									By(small, singular_set.SmallSetDef))
								sum := c.BigOpAs[Nat, Real]("Σ_{i∈{i:num | i ≤ n + 1}} (-&1) ^ i * u(K.d(n + 1, i, σ))")
								terms := c.Have(
									"each signed term reads u at a 𝒰-small face, where u vanishes",
									"∀i:num. i ∈ {i:num | i ≤ n + 1} ⇒ (-&1) ^ i * u(K.d(n + 1, i, σ)) = &0",
									By(small, smallFaces, uParts[3], real_ring.MulRightZero))
								c.Show(
									"so their sum, the coboundary of u at σ, vanishes",
									By(insideU, terms, real_sum.EqZero.At(sum.Range(), sum.Summand())))
							}))
						coboundary := b.TermAs[singularCochain]("«localCochains»(U).d(n, u)")
						b.Show(
							"the coboundary of u is a cochain inside U vanishing on the 𝒰-small simplices",
							By(
								cochain_complex.CochainCoboundaryIn.Read(complex).At(n, u),
								uParts[0],
								uParts[1],
								uParts[2],
								vanishes,
								LocallyZeroIff.At(T, K, U, b.TermAs[Nat]("n + 1"), coboundary)))
					}))))
	}),
})}

// LocalCochainPresheaf — over the open sets of a space, the cochains of a
// simplicial set K of singular simplices form a presheaf of cochain complexes
// under restriction: in each degree a presheaf of modules, and along each
// inclusion of open sets a cochain map, which keeps the locally zero
// cochains. The simplices inside the smaller set are a simplicial subset of
// those inside the larger (RestrictedSetNested), so restriction is a cochain
// map (RestrictionCochainMap); restricting to the simplices inside U leaves a
// cochain inside U, and restricting in two steps is restricting to the
// smaller set at once; and a cochain vanishing on the simplices small for an
// open cover of the target restricts to one vanishing on those small for the
// same cover, which covers the source.
var LocalCochainPresheaf = localCochainPresheafThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainPresheaf",
	Key:  "prop_ae656c9bca297748",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"simplicial_subset(singular_set(T), K)"},
		Conclusion: "(∀m:num. " +
			"    module_site_presheaf(real_ring, " +
			"        open_site(T), " +
			"        λU:set(A). complex_module(«localCochains»(U), m), " +
			"        «restrictCochain»(m))) ∧ " +
			"(∀f:morphism_triple(set(A), bool). " +
			"    f ∈ open_site(T).morphisms ⇒ " +
			"    cochain_map(real_ring, " +
			"        «localCochains»(f.target), " +
			"        «localCochains»(f.source), " +
			"        λm:num. «restrictCochain»(m, f)) ∧ " +
			"    (∀m:num. ∀c:(((num → real) → A) → real). " +
			"        c ∈ singular_local_zero(T, K, f.target, m) ⇒ " +
			"        «restrictCochain»(m, f, c) ∈ singular_local_zero(T, K, f.source, m)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
	) {
		complexes := a.Have(
			"the cochains of K inside a set are a complex",
			"∀U:set(A). cochain_complex(real_ring, «localCochains»(U))",
			By(inSingular, LocalCochainComplex))
		siteCategory := a.Have(
			"the open sets of T and their inclusions are a category, inclusion being a preorder",
			"category(open_site(T))",
			Simp(Fwd(open_site.OpenSiteDef)),
			By(order.SubsetPreorder, preorder_category.PreorderCategory))
		along := a.Have(
			"restriction along an inclusion is a cochain map: the simplices "+
				"inside the source are a simplicial subset of those inside the target",
			Statement{
				Binders:    "∀f:morphism_triple(set(A), bool).",
				Hypotheses: []string{"f ∈ open_site(T).morphisms"},
				Conclusion: "cochain_map(real_ring, " +
					"    «localCochains»(f.target), " +
					"    «localCochains»(f.source), " +
					"    λm:num. «restrictCochain»(m, f))",
			},
			Derive(func(b *Argument) {
				b.FixAs[openInclusion]("f")
				morphism := b.Assume()
				inside := b.Have(
					"the source of f lies inside its target",
					"f.source ⊆ f.target",
					By(morphism, open_site.OpenSiteParts.At(T)))
				b.Show(
					"restricting to a simplicial subset is a cochain map",
					By(
						inSingular,
						inside,
						At(RestrictedSetNested, T, K, b.TermAs[Set[A]]("f.target"), b.TermAs[Set[A]]("f.source")),
						singular_cohomology.RestrictionCochainMap))
			}))
		presheaves := a.Have(
			"in each degree the cochains over the open sets are a presheaf of modules under restriction",
			"∀m:num. "+
				"    module_site_presheaf(real_ring, "+
				"        open_site(T), "+
				"        λU:set(A). complex_module(«localCochains»(U), m), "+
				"        «restrictCochain»(m))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				carrier := b.Have(
					"in degree m the module of cochains inside a set is carried by the cochains of degree m",
					"∀U:set(A). complex_module(«localCochains»(U), m).carrier = «localCochains»(U).terms(m)",
					Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
					Basic())
				unchanged := b.Have(
					"restricting a cochain inside U to the simplices inside U leaves it",
					Statement{
						Binders:    "∀U:set(A). ∀s:(((num → real) → A) → real).",
						Hypotheses: []string{"s ∈ «localCochains»(U).terms(m)"},
						Conclusion: "singular_cochain_restriction(singular_restricted_set(K, U), m, s) = s",
					},
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("U")
						c.FixAs[singularCochain]("s")
						cochain := c.Assume()
						c.Show(
							"off the simplices inside U the cochain is zero already",
							Funext(),
							By(
								c.Simplified(cochain, Fwd(singular_cohomology.ComplexOfDef)),
								singular_set.RestrictedSetDef,
								singular_cohomology.RestrictionDef,
								functions.NormalizeOnDef))
					}))
				twoSteps := b.Have(
					"restricting to the simplices inside V and then to those inside W ⊆ V is restricting to W",
					Statement{
						Binders:    "∀V W:set(A). ∀s:(((num → real) → A) → real).",
						Hypotheses: []string{"W ⊆ V"},
						Conclusion: "singular_cochain_restriction(singular_restricted_set(K, W), " +
							"    m, " +
							"    singular_cochain_restriction(singular_restricted_set(K, V), m, s)) = " +
							"singular_cochain_restriction(singular_restricted_set(K, W), m, s)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("V")
						c.FixAs[Set[A]]("W")
						c.FixAs[singularCochain]("s")
						smaller := c.Assume()
						c.Show(
							"the two restrictions agree on the simplices inside W, which lie inside V",
							Simp(
								Fwd(singular_cohomology.RestrictionDef),
								Fwd(singular_set.RestrictedSetDef),
								Fwd(functions.NormalizeOnEqIff)),
							By(smaller, functions.NormalizeOnIn, set_order.SubsetTrans))
					}))
				b.Show(
					"ℝ is a commutative ring, the cochains a presheaf of "+
						"sets, a module over each open set, and restriction linear",
					site.ModuleSitePresheafDef.Intro(
						Case(
							"ℝ is a commutative ring",
							By(real_ring.CommRingOn)),
						Case(
							"under restriction the cochains are a presheaf of sets",
							site.SitePresheafDef.Intro(
								Case(
									"on the category of open sets",
									By(siteCategory)),
								Case(
									"restriction along an inclusion takes a cochain on the target to one on the source",
									Derive(func(c *Argument) {
										f := c.FixAs[openInclusion]("f")
										s := c.FixAs[singularCochain]("s")
										given := c.Conjuncts(
											c.Assume(),
											"f is an inclusion of open sets",
											"s is a cochain inside its target")
										c.Show(
											"a cochain map takes cochains to cochains",
											By(
												given[1],
												carrier,
												open_site.OpenSiteParts.At(T),
												cochain_complex.CochainMapIn.Read(c.Simplified(GroupPremises(given[0], along.At(f)))).At(m, s)))
									})),
								Case(
									"restriction along the identity of U leaves a cochain inside U",
									Derive(func(c *Argument) {
										U := c.FixAs[Set[A]]("U")
										s := c.FixAs[singularCochain]("s")
										given := c.Conjuncts(
											c.Assume(),
											"U is an open set",
											"s is a cochain inside U")
										c.Show(
											"the identity of U runs from U",
											By(
												given[0],
												given[1],
												carrier,
												open_site.OpenSiteParts.At(T),
												category.IdentityMorphism.Read(siteCategory),
												unchanged.At(U, s)))
									})),
								Case(
									"restriction along a composite is restriction along each in turn",
									Derive(func(c *Argument) {
										f := c.FixAs[openInclusion]("f")
										g := c.FixAs[openInclusion]("g")
										s := c.FixAs[singularCochain]("s")
										given := c.Conjuncts(
											c.Assume(),
											"f is an inclusion of open sets",
											"so is g",
											"f ends where g starts",
											"s is a cochain inside the target of g")
										composite := c.Have(
											"the composite runs from the source of f, which lies inside the source of g",
											"open_site(T).compose(g, f).source = f.source ∧ f.source ⊆ g.source",
											By(
												given[0],
												given[1],
												given[2],
												open_site.OpenSiteParts.At(T),
												category.CompositeMorphism.Read(siteCategory).AsFact().At(f, g)))
										c.Show(
											"restricting to the simplices inside the source of g "+
												"and then inside that of f is restricting to the latter",
											By(composite, twoSteps.At(c.TermAs[Set[A]]("g.source"), c.TermAs[Set[A]]("f.source"), s)))
									})))),
						Case(
							"over each open set the cochains of degree m are a module",
							Derive(func(c *Argument) {
								U := c.FixAs[Set[A]]("U")
								c.Assume()
								c.Show(
									"a cochain complex is a module in each degree",
									By(complexes.At(U), cochain_complex.CochainModules))
							})),
						Case(
							"restriction along an inclusion is linear",
							Derive(func(c *Argument) {
								f := c.FixAs[openInclusion]("f")
								morphism := c.Assume()
								c.Show(
									"a cochain map is linear in each degree",
									By(
										open_site.OpenSiteParts.At(T),
										cochain_complex.CochainMapHom.Read(c.Simplified(GroupPremises(morphism, along.At(f))))))
							}))))
			}))
		keepsLocallyZero := a.Have(
			"restriction along an inclusion keeps the locally zero cochains, for the same cover",
			Statement{
				Binders: "∀f:morphism_triple(set(A), bool). ∀m:num. ∀c:(((num → real) → A) → real).",
				Hypotheses: []string{
					"f ∈ open_site(T).morphisms",
					"c ∈ singular_local_zero(T, K, f.target, m)",
				},
				Conclusion: "«restrictCochain»(m, f, c) ∈ singular_local_zero(T, K, f.source, m)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[openInclusion]("f")
				m := b.FixAs[Nat]("m")
				cochain := b.FixAs[singularCochain]("c")
				given := b.Conjuncts(
					b.Assume(),
					"f is an inclusion of open sets",
					"c is locally zero on its target")
				source := b.TermAs[Set[A]]("f.source")
				target := b.TermAs[Set[A]]("f.target")
				inside := b.Have(
					"the source of f lies inside its target",
					"f.source ⊆ f.target",
					By(given[0], open_site.OpenSiteParts.At(T)))
				_, cover := b.ObtainAs[Set[Set[A]]](
					"c is a cochain inside the target vanishing on the simplices small for an open cover 𝒰 of it",
					"∃𝒰:set(set(A)). "+
						"    c ∈ «localCochains»(f.target).terms(m) ∧ "+
						"    𝒰 ⊆ T ∧ "+
						"    f.target ⊆ ⋃𝒰 ∧ "+
						"    (∀σ:((num → real) → A). "+
						"        σ ∈ singular_small_set(singular_restricted_set(K, f.target), 𝒰).simplices(m) ⇒ c(σ) = &0)",
					By(given[1], At(LocallyZeroIff, T, K, target, m, cochain)))
				parts := b.Conjuncts(
					cover,
					"c is a cochain inside the target",
					"𝒰 is open",
					"𝒰 covers the target",
					"c vanishes on the 𝒰-small simplices inside the target")
				restricted := b.Have(
					"its restriction is a cochain inside the source",
					"«restrictCochain»(m, f, c) ∈ «localCochains»(f.source).terms(m)",
					By(
						parts[0],
						cochain_complex.CochainMapIn.Read(b.Simplified(GroupPremises(given[0], along.At(f)))).At(
							m, cochain)))
				vanishes := b.Have(
					"the restriction vanishes on the 𝒰-small simplices inside the source",
					Statement{
						Binders: "∀σ:((num → real) → A).",
						Hypotheses: []string{
							"σ ∈ singular_small_set(singular_restricted_set(K, f.source), 𝒰).simplices(m)",
						},
						Conclusion: "«restrictCochain»(m, f, c, σ) = &0",
					},
					Derive(func(c *Argument) {
						c.FixAs[singularSimplex]("σ")
						small := c.Assume()
						where := c.Have(
							"σ lies inside the source, and is a 𝒰-small simplex inside the target",
							"σ ∈ singular_restricted_set(K, f.source).simplices(m) ∧ "+
								"σ ∈ singular_small_set(singular_restricted_set(K, f.target), 𝒰).simplices(m)",
							BySets(small, inside, singular_set.SmallSetDef, singular_set.RestrictedSetDef))
						c.Show(
							"there the restriction reads c, which vanishes",
							By(where, parts[3], singular_cohomology.RestrictionDef, functions.NormalizeOnIn))
					}))
				b.Show(
					"so it is locally zero for the same cover 𝒰, which covers the source",
					By(
						restricted,
						parts[1],
						parts[2],
						inside,
						vanishes,
						set_order.SubsetTrans,
						At(LocallyZeroIff, T, K, source, m, b.TermAs[singularCochain]("«restrictCochain»(m, f, c)"))))
			}))
		a.Show(
			"a presheaf of modules in each degree, and along each "+
				"inclusion a cochain map keeping the locally zero cochains",
			By(presheaves, along, keepsLocallyZero))
	}),
	Reading: "Restriction along f reads f's source alone: «restrictCochain»(m, f) " +
		"restricts to the simplices of K inside f.source, forgetting the others. The " +
		"hypothesis on K says it is a simplicial subset of the singular set with its " +
		"faces and degeneracies; an arbitrary simplicial_ops need not carry a simplex " +
		"inside U to faces inside U. The complexes and the restrictions need no topology.",
})}

// LocalCochainsToSubset — for a simplicial subset K' of K, both with the
// faces and degeneracies of the singular set, restricting the cochains of K
// to the simplices of K' is a map of the presheaves of cochain complexes over
// the open sets: over each open set a cochain map keeping the locally zero
// cochains, and commuting with restriction to a smaller open set. The
// simplices of K' inside U are a simplicial subset of those of K inside U
// (RestrictedSetOfSubset), so restriction is a cochain map
// (RestrictionCochainMap); a cochain vanishing on the simplices of K inside U
// small for an open cover vanishes on those of K', which are among them; and
// both sides of the square read the cochain on the simplices of K' inside the
// source, which are simplices of K inside the source and of K' inside the
// target.
var LocalCochainsToSubset = localCochainsToSubsetThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainsToSubset",
	Key:  "prop_69868595f5248dca",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K K':simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(T), K)",
			"simplicial_subset(K, K')",
		},
		Conclusion: "(∀U:set(A). " +
			"    cochain_map(real_ring, «localCochains»(U), «subCochains»(U), «toSub»(U))) ∧ " +
			"(∀U:set(A). ∀m:num. ∀c:(((num → real) → A) → real). " +
			"    c ∈ singular_local_zero(T, K, U, m) ⇒ " +
			"    «toSub»(U, m, c) ∈ singular_local_zero(T, K', U, m)) ∧ " +
			"(∀f:morphism_triple(set(A), bool). ∀m:num. ∀c:(((num → real) → A) → real). " +
			"    f ∈ open_site(T).morphisms ⇒ " +
			"    «toSub»(f.source, m, «restrictCochain»(m, f, c)) = " +
			"    «toSub»(f.source, m, «toSub»(f.target, m, c)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K, Kʹ *Expr[SimplicialOps[singularSimplex]],
		inSingular, subset Fact,
	) {
		simplices := a.Have(
			"the simplices of K' are simplices of K",
			"∀n:num. K'.simplices(n) ⊆ K.simplices(n)",
			By(subset, simplicial_set.SimplicialSubsetClosed, simplicial_set.SubSimplicialSetDef))
		cochainMaps := a.Have(
			"over each set U restriction to the simplices of K' inside U is a "+
				"cochain map: they are a simplicial subset of the simplices of K inside U",
			"∀U:set(A). cochain_map(real_ring, «localCochains»(U), «subCochains»(U), «toSub»(U))",
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				b.Show(
					"restricting to a simplicial subset is a cochain map",
					By(
						inSingular,
						subset,
						At(RestrictedSetOfSubset, T, K, Kʹ, U),
						singular_cohomology.RestrictionCochainMap))
			}))
		keepsLocallyZero := a.Have(
			"restriction to K' keeps the locally zero cochains, for the same cover",
			Statement{
				Binders:    "∀U:set(A). ∀m:num. ∀c:(((num → real) → A) → real).",
				Hypotheses: []string{"c ∈ singular_local_zero(T, K, U, m)"},
				Conclusion: "«toSub»(U, m, c) ∈ singular_local_zero(T, K', U, m)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				m := b.FixAs[Nat]("m")
				cochain := b.FixAs[singularCochain]("c")
				locallyZero := b.Assume()
				_, cover := b.ObtainAs[Set[Set[A]]](
					"c is a cochain of K inside U vanishing on the simplices small for an open cover 𝒰 of U",
					"∃𝒰:set(set(A)). "+
						"    c ∈ «localCochains»(U).terms(m) ∧ "+
						"    𝒰 ⊆ T ∧ "+
						"    U ⊆ ⋃𝒰 ∧ "+
						"    (∀σ:((num → real) → A). "+
						"        σ ∈ singular_small_set(singular_restricted_set(K, U), 𝒰).simplices(m) ⇒ c(σ) = &0)",
					By(locallyZero, At(LocallyZeroIff, T, K, U, m, cochain)))
				parts := b.Conjuncts(
					cover,
					"c is a cochain of K inside U",
					"𝒰 is open",
					"𝒰 covers U",
					"c vanishes on the 𝒰-small simplices of K inside U")
				restricted := b.Have(
					"its restriction is a cochain of K' inside U",
					"«toSub»(U, m, c) ∈ «subCochains»(U).terms(m)",
					By(parts[0], cochainMaps.At(U), cochain_complex.CochainMapIn))
				vanishes := b.Have(
					"the restriction vanishes on the 𝒰-small simplices of K' inside U",
					Statement{
						Binders:    "∀σ:((num → real) → A).",
						Hypotheses: []string{"σ ∈ singular_small_set(singular_restricted_set(K', U), 𝒰).simplices(m)"},
						Conclusion: "«toSub»(U, m, c, σ) = &0",
					},
					Derive(func(c *Argument) {
						c.FixAs[singularSimplex]("σ")
						small := c.Assume()
						where := c.Have(
							"σ is a simplex of K' inside U, and a 𝒰-small simplex of K inside U",
							"σ ∈ singular_restricted_set(K', U).simplices(m) ∧ "+
								"σ ∈ singular_small_set(singular_restricted_set(K, U), 𝒰).simplices(m)",
							BySets(simplices, small, singular_set.SmallSetDef, singular_set.RestrictedSetDef))
						c.Show(
							"there the restriction reads c, which vanishes",
							By(where, parts[3], singular_cohomology.RestrictionDef, functions.NormalizeOnIn))
					}))
				b.Show(
					"so it is locally zero for the same cover 𝒰",
					By(
						restricted,
						parts[1],
						parts[2],
						vanishes,
						At(LocallyZeroIff, T, Kʹ, U, m, b.TermAs[singularCochain]("«toSub»(U, m, c)"))))
			}))
		natural := a.Have(
			"restricting to K' over the source of an inclusion f commutes with restriction along f",
			Statement{
				Binders:    "∀f:morphism_triple(set(A), bool). ∀m:num. ∀c:(((num → real) → A) → real).",
				Hypotheses: []string{"f ∈ open_site(T).morphisms"},
				Conclusion: "«toSub»(f.source, m, «restrictCochain»(m, f, c)) = " +
					"«toSub»(f.source, m, «toSub»(f.target, m, c))",
			},
			Derive(func(b *Argument) {
				b.FixAs[openInclusion]("f")
				b.FixAs[Nat]("m")
				b.FixAs[singularCochain]("c")
				morphism := b.Assume()
				inside := b.Have(
					"the source of f lies inside its target",
					"f.source ⊆ f.target",
					By(morphism, open_site.OpenSiteParts.At(T)))
				b.Show(
					"both sides read c on the simplices of K' inside the source of f",
					Simp(Fwd(singular_cohomology.RestrictionDef), Fwd(functions.NormalizeOnEqIff)),
					Derive(func(c *Argument) {
						c.FixAs[singularSimplex]("σ")
						given := c.Assume()
						where := c.Have(
							"a simplex of K' inside the source is one of K inside the source and of K' inside the target",
							"σ ∈ singular_restricted_set(K, f.source).simplices(m) ∧ "+
								"σ ∈ singular_restricted_set(K', f.target).simplices(m)",
							BySets(simplices, given, inside, singular_set.RestrictedSetDef))
						c.Show(
							"so both restrictions read c at σ",
							By(where, functions.NormalizeOnIn))
					}))
			}))
		a.Show(
			"over each open set a cochain map keeping the locally "+
				"zero cochains, and natural in the inclusions of open sets",
			By(cochainMaps, keepsLocallyZero, natural))
	}),
	Reading: "K' is any simplicial subset of K, as the smooth singular simplices of a manifold " +
		"are of its continuous ones. The last clause is the naturality that makes restriction to " +
		"K' a map of the presheaves of LocalCochainPresheaf at K and at K'; it needs no topology.",
})}
