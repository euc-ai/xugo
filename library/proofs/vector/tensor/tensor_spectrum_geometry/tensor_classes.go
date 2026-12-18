package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/strassen_preorder"
	"github.com/euc-ai/xugo/library/registry"
)

// The tensors on a set of sites that are restrictions of each other form a class. The classes, with the
// sum, product and order of their representatives, make a commutative semiring ordered by restriction,
// over a field a Strassen preorder, and a character of that preorder read at the classes is a point of
// the normalized spectrum.

// TensorClassRepresentative — the representative chosen in the restriction class of a tensor on the
// sites lies on the sites and restricts both ways with the tensor: the tensor is related to itself,
// so to the chosen representative of its class, and being related is lying on the sites and
// restricting both ways.
var TensorClassRepresentative = tensorClassRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "TensorClassRepresentative",
	Key:  "prop_a3926643b7fabfb9",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "site_tensor_on(R, J, «representative»(«restrictionClass»(R, J, T))) ∧ " +
			"site_restriction(R, J, T, «representative»(«restrictionClass»(R, J, T))) ∧ " +
			"site_restriction(R, J, «representative»(«restrictionClass»(R, J, T)), T)",
	}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]], onT Fact) {
		domain := a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)")
		mutual := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«mutualRestriction»(R, J)")
		inDomain := a.Have(
			"the tensor lies in the domain",
			"T ∈ «tensorDomain»(R, J)",
			SetTacMembership())
		selfRelated := a.Have(
			"the tensor is related to itself, restriction being reflexive",
			"relation_on(«tensorDomain»(R, J), «mutualRestriction»(R, J), T, T)",
			By(
				inDomain,
				onT,
				equivalence.RelationOnDef.At(domain, mutual, T, T),
				site_tensor.RestrictionRefl.At(R, J, T)))
		chosen := a.Have(
			"the tensor is related to the chosen representative of its class",
			"relation_on(«tensorDomain»(R, J), "+
				"    «mutualRestriction»(R, J), "+
				"    T, "+
				"    «representative»(«restrictionClass»(R, J, T)))",
			By(
				selfRelated,
				At(equivalence.ChosenRepresentative.Inst[SiteTensor[A, B]](),
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«restrictionRelation»(R, J)"), T)))
		related := a.Have(
			"the representative lies in the domain and restricts both ways with the tensor",
			"«representative»(«restrictionClass»(R, J, T)) ∈ «tensorDomain»(R, J) ∧ "+
				"site_restriction(R, J, T, «representative»(«restrictionClass»(R, J, T))) ∧ "+
				"site_restriction(R, J, «representative»(«restrictionClass»(R, J, T)), T)",
			By(
				chosen,
				equivalence.RelationOnDef.At(
					domain, mutual, T, a.TermAs[SiteTensor[A, B]]("«representative»(«restrictionClass»(R, J, T))"))))
		a.Show(
			"membership in the domain is lying on the sites",
			BySets(related))
	}),
})}

// TensorClassInQuotient — the restriction class of a tensor on the sites is one of the restriction
// classes: the class of a point of the domain lies in the quotient.
var TensorClassInQuotient = tensorClassInQuotientThm{family.Add(registry.ProofEntry{
	Name: "TensorClassInQuotient",
	Key:  "prop_c855724af552e1bc",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "«restrictionClass»(R, J, T) ∈ «tensorClasses»(R, J)",
	}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]], onT Fact) {
		inDomain := a.Have(
			"the tensor lies in the domain",
			"T ∈ «tensorDomain»(R, J)",
			BySets(onT))
		a.Show(
			"the class of an element of the domain is a class",
			By(
				inDomain,
				equivalence.ClassInQuotientOn.Inst[SiteTensor[A, B]]().At(
					a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)"),
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«mutualRestriction»(R, J)"),
					T)))
	}),
})}

// TensorClassEquality — two tensors on the sites have the same restriction class exactly when each
// is a restriction of the other: mutual restriction is an equivalence on the tensors on the sites,
// and the classes of an equivalence agree exactly at related points.
var TensorClassEquality = tensorClassEqualityThm{family.Add(registry.ProofEntry{
	Name: "TensorClassEquality",
	Key:  "prop_d70f81e2c6337e4c",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
		Conclusion: "«restrictionClass»(R, J, T) = «restrictionClass»(R, J, U) ⇔ " +
			"site_restriction(R, J, T, U) ∧ site_restriction(R, J, U, T)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU Fact,
	) {
		inDomain := a.Have(
			"both tensors lie in the domain",
			"T ∈ «tensorDomain»(R, J) ∧ U ∈ «tensorDomain»(R, J)",
			BySets(onT, onU))
		equivalent := a.Have(
			"mutual restriction is an equivalence on the domain",
			"equivalence_on(«tensorDomain»(R, J), «mutualRestriction»(R, J))",
			By(MutualRestrictionEquivalence.At(R, J)))
		a.Show(
			"classes agree exactly for related tensors",
			By(inDomain, At(equivalence.ClassOnEqIff.Read(equivalent), T, U)))
	}),
})}

// TensorClassOrder — the restriction class of one tensor on the sites lies below that of another
// exactly when the first tensor is a restriction of the second: the representatives restrict both
// ways with the tensors, and restriction is unchanged when source and target are replaced by tensors
// restricting both ways with them.
var TensorClassOrder = tensorClassOrderThm{family.Add(registry.ProofEntry{
	Name: "TensorClassOrder",
	Key:  "prop_ee168e6caaac2094",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
		Conclusion: "«classOrder»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) ⇔ " +
			"site_restriction(R, J, T, U)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		restrictionAcrossRepresentatives := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U X Y:site_tensor(A,B).",
			Hypotheses: []string{
				"site_restriction(R,J,T,X)", "site_restriction(R,J,X,T)",
				"site_restriction(R,J,U,Y)", "site_restriction(R,J,Y,U)",
			},
			Conclusion: "site_restriction(R,J,T,U) ⇔ site_restriction(R,J,X,Y)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U, X, Y *Expr[SiteTensor[A, B]],
			tx, xt, uy, yu Fact,
		) {
			a.Iff()
			a.Forward(
				"change the source and target representatives",
				func(b *Argument, tu Fact) {
					xu := b.Have(
						"compose the first comparison with the source change",
						"site_restriction(R,J,X,U)",
						By(xt, tu, site_tensor.RestrictionTrans.At(R, J, X, T, U)))
					b.Show(
						"compose with the target change",
						By(xu, uy, site_tensor.RestrictionTrans.At(R, J, X, U, Y)))
				})
			a.Backward(
				"change back to the original representatives",
				func(b *Argument, xy Fact) {
					ty := b.Have(
						"compose the comparison with the original source",
						"site_restriction(R,J,T,Y)",
						By(tx, xy, site_tensor.RestrictionTrans.At(R, J, T, X, Y)))
					b.Show(
						"compose with the original target",
						By(ty, yu, site_tensor.RestrictionTrans.At(R, J, T, Y, U)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			onT, onU Fact,
		) {
			nearT := a.Have(
				"the representative of the first class restricts both ways with the tensor",
				"site_tensor_on(R, J, «representative»(«restrictionClass»(R, J, T))) ∧ "+
					"site_restriction(R, J, T, «representative»(«restrictionClass»(R, J, T))) ∧ "+
					"site_restriction(R, J, «representative»(«restrictionClass»(R, J, T)), T)",
				By(onT, TensorClassRepresentative.At(R, J, T)))
			nearU := a.Have(
				"the representative of the second class restricts both ways with the tensor",
				"site_tensor_on(R, J, «representative»(«restrictionClass»(R, J, U))) ∧ "+
					"site_restriction(R, J, U, «representative»(«restrictionClass»(R, J, U))) ∧ "+
					"site_restriction(R, J, «representative»(«restrictionClass»(R, J, U)), U)",
				By(onU, TensorClassRepresentative.At(R, J, U)))
			a.Show(
				"restriction between the representatives is restriction between the tensors",
				By(
					nearT,
					nearU,
					At(
						ctx.AtTypeVars(restrictionAcrossRepresentatives, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						J,
						T,
						U,
						a.TermAs[SiteTensor[A, B]]("«representative»(«restrictionClass»(R, J, T))"),
						a.TermAs[SiteTensor[A, B]]("«representative»(«restrictionClass»(R, J, U))"))))
		})
	}),
})}

// TensorClassProduct — over a commutative ring, the product of the restriction classes of two
// tensors on the sites is the class of their tensor product: the product of the representatives and
// the product of the tensors are restrictions of each other, products keeping restriction in both
// factors.
var TensorClassProduct = tensorClassProductThm{family.Add(registry.ProofEntry{
	Name: "TensorClassProduct",
	Key:  "prop_5b8e8a49810d425d",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
		Conclusion: "«classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) = " +
			"«restrictionClass»(R, J, site_product(R, T, U))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		repT := a.TermAs[SiteTensor[A, B]]("«representative»(«restrictionClass»(R, J, T))")
		repU := a.TermAs[SiteTensor[A, B]]("«representative»(«restrictionClass»(R, J, U))")
		nearT := a.Have(
			"the representative of the first class restricts both ways with the tensor",
			"site_tensor_on(R, J, «representative»(«restrictionClass»(R, J, T))) ∧ "+
				"site_restriction(R, J, T, «representative»(«restrictionClass»(R, J, T))) ∧ "+
				"site_restriction(R, J, «representative»(«restrictionClass»(R, J, T)), T)",
			By(onT, TensorClassRepresentative.At(ops, J, T)))
		nearU := a.Have(
			"the representative of the second class restricts both ways with the tensor",
			"site_tensor_on(R, J, «representative»(«restrictionClass»(R, J, U))) ∧ "+
				"site_restriction(R, J, U, «representative»(«restrictionClass»(R, J, U))) ∧ "+
				"site_restriction(R, J, «representative»(«restrictionClass»(R, J, U)), U)",
			By(onU, TensorClassRepresentative.At(ops, J, U)))
		productInDomain := a.Have(
			"the product of the tensors lies in the domain",
			"site_product(R, T, U) ∈ «tensorDomain»(R, J)",
			BySets(onT, onU, At(site_tensor.ProductOn.Read(R), J, T, U)))
		onRepresentatives := a.Have(
			"the product of the representatives lies on the sites",
			"site_tensor_on(R, "+
				"    J, "+
				"    site_product(R, "+
				"        «representative»(«restrictionClass»(R, J, T)), "+
				"        «representative»(«restrictionClass»(R, J, U))))",
			By(nearT, nearU, At(site_tensor.ProductOn.Read(R), J, repT, repU)))
		representativesInDomain := a.Have(
			"the product of the representatives lies in the domain",
			"site_product(R, "+
				"    «representative»(«restrictionClass»(R, J, T)), "+
				"    «representative»(«restrictionClass»(R, J, U))) ∈ "+
				"«tensorDomain»(R, J)",
			BySets(onRepresentatives))
		down := a.Have(
			"the product of the representatives restricts to the product of the tensors",
			"site_restriction(R, "+
				"    J, "+
				"    site_product(R, "+
				"        «representative»(«restrictionClass»(R, J, T)), "+
				"        «representative»(«restrictionClass»(R, J, U))), "+
				"    site_product(R, T, U))",
			By(
				R,
				nearT,
				nearU,
				onRepresentatives,
				ProductPreservesBothRestrictions.At(ops, J, repT, T, repU, U)))
		up := a.Have(
			"the product of the tensors restricts to the product of the representatives",
			"site_restriction(R, "+
				"    J, "+
				"    site_product(R, T, U), "+
				"    site_product(R, "+
				"        «representative»(«restrictionClass»(R, J, T)), "+
				"        «representative»(«restrictionClass»(R, J, U))))",
			By(
				R,
				nearT,
				nearU,
				onRepresentatives,
				ProductPreservesBothRestrictions.At(ops, J, T, repT, U, repU)))
		equivalent := a.Have(
			"mutual restriction is an equivalence on the domain",
			"equivalence_on(«tensorDomain»(R, J), «mutualRestriction»(R, J))",
			By(MutualRestrictionEquivalence.At(ops, J)))
		a.Show(
			"the two products restrict to each other, so their classes agree",
			By(
				productInDomain,
				representativesInDomain,
				up,
				down,
				At(
					equivalence.ClassOnEqIff.Read(equivalent),
					a.TermAs[SiteTensor[A, B]]("site_product(R, "+
						"    «representative»(«restrictionClass»(R, J, T)), "+
						"    «representative»(«restrictionClass»(R, J, U)))"),
					a.TermAs[SiteTensor[A, B]]("site_product(R, T, U)"))))
	}),
})}

// TensorClassSum — over a commutative ring, on a nonempty set of sites, the sum of the restriction
// classes of two tensors on the sites is the class of their direct sum: the direct sum of the
// representatives and that of the tensors are restrictions of each other, direct sums keeping
// restriction in both summands.
var TensorClassSum = tensorClassSumThm{family.Add(registry.ProofEntry{
	Name: "TensorClassSum",
	Key:  "prop_91e9f81d205e606b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "«classSum»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) = " +
			"«restrictionClass»(R, J, site_direct_sum(R, J, T, U))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		nonempty, onT, onU Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		repT := a.TermAs[SiteTensor[A, B]]("«representative»(«restrictionClass»(R, J, T))")
		repU := a.TermAs[SiteTensor[A, B]]("«representative»(«restrictionClass»(R, J, U))")
		nearT := a.Have(
			"the representative of the first class restricts both ways with the tensor",
			"site_tensor_on(R, J, «representative»(«restrictionClass»(R, J, T))) ∧ "+
				"site_restriction(R, J, T, «representative»(«restrictionClass»(R, J, T))) ∧ "+
				"site_restriction(R, J, «representative»(«restrictionClass»(R, J, T)), T)",
			By(onT, TensorClassRepresentative.At(ops, J, T)))
		nearU := a.Have(
			"the representative of the second class restricts both ways with the tensor",
			"site_tensor_on(R, J, «representative»(«restrictionClass»(R, J, U))) ∧ "+
				"site_restriction(R, J, U, «representative»(«restrictionClass»(R, J, U))) ∧ "+
				"site_restriction(R, J, «representative»(«restrictionClass»(R, J, U)), U)",
			By(onU, TensorClassRepresentative.At(ops, J, U)))
		sumOn := a.Have(
			"the direct sum of the tensors lies on the sites",
			"site_tensor_on(R, J, site_direct_sum(R, J, T, U))",
			By(onT, onU, At(site_tensor.DirectSumOn.Read(R), J, T, U)))
		representativesOn := a.Have(
			"the direct sum of the representatives lies on the sites",
			"site_tensor_on(R, "+
				"    J, "+
				"    site_direct_sum(R, "+
				"        J, "+
				"        «representative»(«restrictionClass»(R, J, T)), "+
				"        «representative»(«restrictionClass»(R, J, U))))",
			By(nearT, nearU, At(site_tensor.DirectSumOn.Read(R), J, repT, repU)))
		down := a.Have(
			"the sum of the representatives restricts to the sum of the tensors",
			"site_restriction(R, "+
				"    J, "+
				"    site_direct_sum(R, "+
				"        J, "+
				"        «representative»(«restrictionClass»(R, J, T)), "+
				"        «representative»(«restrictionClass»(R, J, U))), "+
				"    site_direct_sum(R, J, T, U))",
			By(R, nonempty, nearT, nearU, DirectSumPreservesBothRestrictions.At(ops, J, repT, T, repU, U)))
		up := a.Have(
			"the sum of the tensors restricts to the sum of the representatives",
			"site_restriction(R, "+
				"    J, "+
				"    site_direct_sum(R, J, T, U), "+
				"    site_direct_sum(R, "+
				"        J, "+
				"        «representative»(«restrictionClass»(R, J, T)), "+
				"        «representative»(«restrictionClass»(R, J, U))))",
			By(R, nonempty, nearT, nearU, DirectSumPreservesBothRestrictions.At(ops, J, T, repT, U, repU)))
		a.Show(
			"the two sums restrict to each other, so their classes agree",
			By(
				sumOn,
				representativesOn,
				up,
				down,
				TensorClassEquality.At(ops, J, a.TermAs[SiteTensor[A, B]](
					"site_direct_sum(R, "+
						"    J, "+
						"    «representative»(«restrictionClass»(R, J, T)), "+
						"    «representative»(«restrictionClass»(R, J, U)))"),
					a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)"))))
	}),
})}

// TensorClassProductMonoid — over a commutative ring, on a finite set of sites, the restriction
// classes form a commutative monoid under the product with the class of the unit tensor as unit: the
// product of classes is the class of the tensor product, and the tensor product is associative,
// commutative and unital up to restriction.
var TensorClassProductMonoid = tensorClassProductMonoidThm{family.Add(registry.ProofEntry{
	Name: "TensorClassProductMonoid",
	Key:  "prop_8f832451a75e89ec",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B).",
		Hypotheses: []string{"finite(J)"},
		Conclusion: "comm_monoid_on(«tensorClasses»(R, J), «classProduct»(R, J), «unitClass»(R, J))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], finiteJ Fact) {
		ops := a.TermAs[RingOps[A]]("R")
		domain := a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)")
		mutual := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«mutualRestriction»(R, J)")
		unit := a.TermAs[SiteTensor[A, B]]("site_unit(R)")
		unitOn := a.Have(
			"the unit tensor lies on the sites",
			"site_tensor_on(R, J, site_unit(R))",
			By(finiteJ, At(site_tensor.UnitOn.Read(R), J)))
		unitClass := a.Have(
			"so the unit class is a class",
			"«unitClass»(R, J) ∈ «tensorClasses»(R, J)",
			By(unitOn, TensorClassInQuotient.At(ops, J, unit)))
		productOfClasses := a.Have(
			"the product of the classes of two tensors is a class",
			Statement{
				Binders:    "∀T U:site_tensor(A, B).",
				Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
				Conclusion: "«classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) ∈ " +
					"«tensorClasses»(R, J)",
			},
			Derive(func(b *Argument) {
				T := b.FixAs[SiteTensor[A, B]]("T")
				U := b.FixAs[SiteTensor[A, B]]("U")
				onBoth := b.Assume()
				productOn := b.Have(
					"the product lies on the sites",
					"site_tensor_on(R, J, site_product(R, T, U))",
					By(onBoth, At(site_tensor.ProductOn.Read(R), J, T, U)))
				productClass := b.Have(
					"so its class is a class",
					"«restrictionClass»(R, J, site_product(R, T, U)) ∈ «tensorClasses»(R, J)",
					By(
						productOn,
						TensorClassInQuotient.At(ops, J, b.TermAs[SiteTensor[A, B]]("site_product(R, T, U)"))))
				b.Show(
					"the product of the classes is the class of the product",
					By(R, productClass, onBoth, TensorClassProduct.At(ops, J, T, U)))
			}))
		commutative := a.Have(
			"the product of classes is commutative",
			Statement{
				Binders:    "∀T U:site_tensor(A, B).",
				Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
				Conclusion: "«classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) = " +
					"«classProduct»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, T))",
			},
			Derive(func(b *Argument) {
				T := b.FixAs[SiteTensor[A, B]]("T")
				U := b.FixAs[SiteTensor[A, B]]("U")
				onBoth := b.Assume()
				productsOn := b.Have(
					"both products lie on the sites",
					"site_tensor_on(R, J, site_product(R, T, U)) ∧ site_tensor_on(R, J, site_product(R, U, T))",
					By(onBoth, At(site_tensor.ProductOn.Read(R), J, T, U), At(site_tensor.ProductOn.Read(R), J, U, T)))
				swapped := b.Have(
					"the two products restrict to each other",
					"site_restriction(R, J, site_product(R, T, U), site_product(R, U, T)) ∧ "+
						"site_restriction(R, J, site_product(R, U, T), site_product(R, T, U))",
					By(
						R,
						onBoth,
						ProductCommutativeUpToRestriction.At(ops, J, T, U),
						ProductCommutativeUpToRestriction.At(ops, J, U, T)))
				sameProducts := b.Have(
					"so they have the same class",
					"«restrictionClass»(R, J, site_product(R, T, U)) = «restrictionClass»(R, J, site_product(R, U, T))",
					By(
						productsOn,
						swapped,
						TensorClassEquality.At(
							ops,
							J,
							b.TermAs[SiteTensor[A, B]]("site_product(R, T, U)"),
							b.TermAs[SiteTensor[A, B]]("site_product(R, U, T)"))))
				b.Show(
					"each product of classes is the class of a product",
					By(
						R,
						onBoth,
						sameProducts,
						TensorClassProduct.At(ops, J, T, U),
						TensorClassProduct.At(ops, J, U, T)))
			}))
		unitLaw := a.Have(
			"the unit class is a unit",
			Statement{
				Binders:    "∀T:site_tensor(A, B).",
				Hypotheses: []string{"site_tensor_on(R, J, T)"},
				Conclusion: "«classProduct»(R, J, «unitClass»(R, J), «restrictionClass»(R, J, T)) = " +
					"«restrictionClass»(R, J, T)",
			},
			Derive(func(b *Argument) {
				T := b.FixAs[SiteTensor[A, B]]("T")
				onT := b.Assume()
				withUnit := b.TermAs[SiteTensor[A, B]]("site_product(R, T, site_unit(R))")
				withUnitOn := b.Have(
					"the product with the unit lies on the sites",
					"site_tensor_on(R, J, site_product(R, T, site_unit(R)))",
					By(onT, unitOn, At(site_tensor.ProductOn.Read(R), J, T, unit)))
				unitDrops := b.Have(
					"the product with the unit restricts both ways with the tensor",
					"site_restriction(R, J, T, site_product(R, T, site_unit(R))) ∧ "+
						"site_restriction(R, J, site_product(R, T, site_unit(R)), T)",
					By(
						R,
						onT,
						At(
							ProductUnitUpToRestriction.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ops,
							J,
							T)))
				sameAsT := b.Have(
					"so it has the class of the tensor",
					"«restrictionClass»(R, J, site_product(R, T, site_unit(R))) = «restrictionClass»(R, J, T)",
					By(unitDrops, withUnitOn, onT, TensorClassEquality.At(ops, J, withUnit, T)))
				b.Show(
					"move the unit class to the right and read the class of the product",
					By(R, onT, unitOn, sameAsT, commutative.At(unit, T), TensorClassProduct.At(ops, J, T, unit)))
			}))
		associative := a.Have(
			"the product of classes is associative",
			Statement{
				Binders: "∀T U V:site_tensor(A, B).",
				Hypotheses: []string{
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, U)",
					"site_tensor_on(R, J, V)",
				},
				Conclusion: "«classProduct»(R, " +
					"    J, " +
					"    «restrictionClass»(R, J, T), " +
					"    «classProduct»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, V))) = " +
					"«classProduct»(R, " +
					"    J, " +
					"    «classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)), " +
					"    «restrictionClass»(R, J, V))",
			},
			Derive(func(b *Argument) {
				T := b.FixAs[SiteTensor[A, B]]("T")
				U := b.FixAs[SiteTensor[A, B]]("U")
				V := b.FixAs[SiteTensor[A, B]]("V")
				onAll := b.Assume()
				TU := b.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")
				UV := b.TermAs[SiteTensor[A, B]]("site_product(R, U, V)")
				rightFirst := b.TermAs[SiteTensor[A, B]]("site_product(R, T, site_product(R, U, V))")
				leftFirst := b.TermAs[SiteTensor[A, B]]("site_product(R, site_product(R, T, U), V)")
				productsOn := b.Have(
					"the partial and the full products lie on the sites",
					"site_tensor_on(R, J, site_product(R, T, U)) ∧ "+
						"site_tensor_on(R, J, site_product(R, U, V)) ∧ "+
						"site_tensor_on(R, J, site_product(R, T, site_product(R, U, V))) ∧ "+
						"site_tensor_on(R, J, site_product(R, site_product(R, T, U), V))",
					By(
						onAll,
						At(site_tensor.ProductOn.Read(R), J, T, U),
						At(site_tensor.ProductOn.Read(R), J, U, V),
						At(site_tensor.ProductOn.Read(R), J, T, UV),
						At(site_tensor.ProductOn.Read(R), J, TU, V)))
				regrouped := b.Have(
					"the two bracketings restrict to each other",
					"site_restriction(R, "+
						"    J, "+
						"    site_product(R, site_product(R, T, U), V), "+
						"    site_product(R, T, site_product(R, U, V))) ∧ "+
						"site_restriction(R, "+
						"    J, "+
						"    site_product(R, T, site_product(R, U, V)), "+
						"    site_product(R, site_product(R, T, U), V))",
					By(R, onAll, ProductAssociativeUpToRestriction.At(ops, J, T, U, V)))
				sameProducts := b.Have(
					"so they have the same class",
					"«restrictionClass»(R, J, site_product(R, T, site_product(R, U, V))) = "+
						"«restrictionClass»(R, J, site_product(R, site_product(R, T, U), V))",
					By(productsOn, regrouped, TensorClassEquality.At(ops, J, rightFirst, leftFirst)))
				b.Show(
					"each product of classes is the class of a product",
					By(
						R,
						onAll,
						productsOn,
						sameProducts,
						TensorClassProduct.At(ops, J, T, U),
						TensorClassProduct.At(ops, J, U, V),
						TensorClassProduct.At(ops, J, T, UV),
						TensorClassProduct.At(ops, J, TU, V)))
			}))
		classes := a.TermAs[Set[Set[SiteTensor[A, B]]]]("«tensorClasses»(R, J)")
		closed := a.Have(
			"the product of two classes is a class",
			Statement{
				Binders:    "∀X Y:set(site_tensor(A, B)).",
				Hypotheses: []string{"X ∈ «tensorClasses»(R, J)", "Y ∈ «tensorClasses»(R, J)"},
				Conclusion: "«classProduct»(R, J, X, Y) ∈ «tensorClasses»(R, J)",
			},
			By(
				productOfClasses,
				equivalence.ForallInQuotientOnPair.At(
					domain,
					mutual,
					a.TermAs[Fun2[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Bool]](
						"λX Y:set(site_tensor(A,B)). «classProduct»(R, J, X, Y) ∈ «tensorClasses»(R, J)"))))
		commutes := a.Have(
			"two classes commute",
			Statement{
				Binders:    "∀X Y:set(site_tensor(A, B)).",
				Hypotheses: []string{"X ∈ «tensorClasses»(R, J)", "Y ∈ «tensorClasses»(R, J)"},
				Conclusion: "«classProduct»(R, J, X, Y) = «classProduct»(R, J, Y, X)",
			},
			By(
				commutative,
				equivalence.ForallInQuotientOnPair.At(
					domain,
					mutual,
					a.TermAs[Fun2[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Bool]](
						"λX Y:set(site_tensor(A,B)). «classProduct»(R, J, X, Y) = «classProduct»(R, J, Y, X)"))))
		associates := a.Have(
			"three classes associate",
			Statement{
				Binders: "∀X Y Z:set(site_tensor(A, B)).",
				Hypotheses: []string{
					"X ∈ «tensorClasses»(R, J)",
					"Y ∈ «tensorClasses»(R, J)",
					"Z ∈ «tensorClasses»(R, J)",
				},
				Conclusion: "«classProduct»(R, J, X, «classProduct»(R, J, Y, Z)) = " +
					"«classProduct»(R, J, «classProduct»(R, J, X, Y), Z)",
			},
			By(
				associative,
				ForallInQuotientOnTriple.At(
					domain,
					mutual,
					a.TermAs[Fun3[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Bool]](
						"λX Y Z:set(site_tensor(A, B)). "+
							"    «classProduct»(R, J, X, «classProduct»(R, J, Y, Z)) = "+
							"    «classProduct»(R, J, «classProduct»(R, J, X, Y), Z)"))))
		unitOnClasses := a.Have(
			"the unit class is a unit on every class",
			Statement{
				Binders:    "∀X:set(site_tensor(A, B)).",
				Hypotheses: []string{"X ∈ «tensorClasses»(R, J)"},
				Conclusion: "«classProduct»(R, J, «unitClass»(R, J), X) = X",
			},
			By(
				unitLaw,
				equivalence.ForallInQuotientOn.At(
					domain,
					mutual,
					a.TermAs[Set[Set[SiteTensor[A, B]]]](
						"λX:set(site_tensor(A, B)). «classProduct»(R, J, «unitClass»(R, J), X) = X"))))
		a.Show(
			"the classes form a commutative monoid under the product",
			By(
				associates,
				commutes,
				closed,
				unitOnClasses,
				unitClass,
				comm_monoid.CommMonoidOn.Inst[Set[SiteTensor[A, B]]]().At(
					classes,
					a.TermAs[Fun3[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], SiteTensor[A, B], Bool]](
						"«classProduct»(R, J)"),
					a.TermAs[Set[SiteTensor[A, B]]]("«unitClass»(R, J)"))))
	}),
})}

// TensorNumeralClassDiagonal — over a commutative ring, on a finite nonempty set of sites, the n-th
// numeral class, n copies of the unit class summed, is the class of the diagonal with n labels: by
// induction on n, the direct sum of the diagonals with m and n labels restricts both ways with the
// diagonal with m + n labels, its labels being the two tagged copies.
var TensorNumeralClassDiagonal = tensorNumeralClassDiagonalThm{family.Add(registry.ProofEntry{
	Name: "TensorNumeralClassDiagonal",
	Key:  "prop_a60c79aae3b48506",
	Build: family.Sections(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀n:num.",
		Hypotheses: []string{"finite(J)", "J ≠ ∅"},
		Conclusion: "«numeralClass»(R, J, n) = " +
			"«restrictionClass»(R, J, site_diagonal(R, J, number_labels(n)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		taggedUnionCard := ctx.Lemma(Statement{
			Binders:    "∀L K:set(num → num).",
			Hypotheses: []string{"finite(L)", "finite(K)"},
			Conclusion: "finite({label_pair(number_label(0), u):num → num | u:num → num | u ∈ L} ∪ " +
				"    {label_pair(number_label(1), v):num → num | v:num → num | v ∈ K}) ∧ " +
				"card({label_pair(number_label(0), u):num → num | u:num → num | u ∈ L} ∪ " +
				"    {label_pair(number_label(1), v):num → num | v:num → num | v ∈ K}) = " +
				"card(L) + card(K)",
		}, func(a *Argument, L, K *Expr[Set[Fun[Nat, Nat]]], finiteL, finiteK Fact) {
			tagFirst := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
				"λu:(num → num). label_pair(number_label(0), u)")
			tagSecond := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
				"λu:(num → num). label_pair(number_label(1), u)")
			injectiveTagging := func(tag *Expr[Fun[Nat, Nat]]) Action {
				return Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					sameTagged := b.Assume()
					b.Show(
						"a pair determines its halves",
						By(sameTagged, site_tensor.LabelPairInjective.At(tag, x, tag, y)))
				})
			}
			firstInjective := a.Have(
				"tagging by the first tag is one-to-one",
				"injective_on(L, λu:(num → num). label_pair(number_label(0), u))",
				Simp(Fwd(functions.InjectiveOnDef)),
				injectiveTagging(a.TermAs[Fun[Nat, Nat]]("number_label(0)")))
			firstBlock := a.Have(
				"the first block is finite with as many labels as L",
				"finite(image(λu:(num → num). label_pair(number_label(0), u), L)) ∧ "+
					"card(image(λu:(num → num). label_pair(number_label(0), u), L)) = card(L)",
				By(
					finiteL,
					firstInjective,
					finite_set.FiniteImage.At(tagFirst, L),
					cardinality.CardImageInj.At(tagFirst, L)))
			secondInjective := a.Have(
				"tagging by the second tag is one-to-one",
				"injective_on(K, λu:(num → num). label_pair(number_label(1), u))",
				Simp(Fwd(functions.InjectiveOnDef)),
				injectiveTagging(a.TermAs[Fun[Nat, Nat]]("number_label(1)")))
			secondBlock := a.Have(
				"the second block is finite with as many labels as K",
				"finite(image(λu:(num → num). label_pair(number_label(1), u), K)) ∧ "+
					"card(image(λu:(num → num). label_pair(number_label(1), u), K)) = card(K)",
				By(
					finiteK,
					secondInjective,
					finite_set.FiniteImage.At(tagSecond, K),
					cardinality.CardImageInj.At(tagSecond, K)))
			apart := a.Have(
				"labels with different tags are different",
				"image(λu:(num → num). label_pair(number_label(0), u), L) ∩ "+
					"image(λu:(num → num). label_pair(number_label(1), u), K) = "+
					"∅",
				BySets(site_tensor.TaggedLabelsApart))
			asImages := a.Have(
				"the tagged union is the union of the two blocks",
				"{label_pair(number_label(0), u):num → num | u:num → num | u ∈ L} ∪ "+
					"{label_pair(number_label(1), v):num → num | v:num → num | v ∈ K} = "+
					"image(λu:(num → num). label_pair(number_label(0), u), L) ∪ "+
					"image(λu:(num → num). label_pair(number_label(1), u), K)",
				SetTacMembership())
			firstImage := a.TermAs[Set[Fun[Nat, Nat]]](
				"image(λu:(num → num). label_pair(number_label(0), u), L)")
			secondImage := a.TermAs[Set[Fun[Nat, Nat]]](
				"image(λu:(num → num). label_pair(number_label(1), u), K)")
			a.Show(
				"the cardinality of a disjoint union of finite sets adds",
				By(
					firstBlock,
					secondBlock,
					apart,
					asImages,
					cardinality.CardUnion.At(firstImage, secondImage),
					finite_set.FiniteUnion.At(firstImage, secondImage)))
		})
		sameDiagonalSizeAfterSum := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀m n:num.",
			Hypotheses: []string{
				"finite(J)",
				"J ≠ ∅",
				"0 < m + n",
			},
			Conclusion: "site_restriction(R, " +
				"    J, " +
				"    site_diagonal(R, J, number_labels(m + n)), " +
				"    site_direct_sum(R, " +
				"        J, " +
				"        site_diagonal(R, J, number_labels(m)), " +
				"        site_diagonal(R, J, number_labels(n)))) ∧ " +
				"site_restriction(R, " +
				"    J, " +
				"    site_direct_sum(R, " +
				"        J, " +
				"        site_diagonal(R, J, number_labels(m)), " +
				"        site_diagonal(R, J, number_labels(n))), " +
				"    site_diagonal(R, J, number_labels(m + n)))",
			Abbrev: Abbrev{
				{Name: "taggedLabels", Text: "{label_pair(number_label(0), u):num → num | " +
					"    u:num → num | " +
					"    u ∈ number_labels(m)} ∪ " +
					"{label_pair(number_label(1), v):num → num | v:num → num | v ∈ number_labels(n)}"},
			},
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			m, n *Expr[Nat],
			finiteJ, nonempty, positive Fact,
		) {
			labelsM := a.Have(
				"there are m numbered labels",
				"finite(number_labels(m)) ∧ card(number_labels(m)) = m",
				By(At(site_tensor.NumberLabelsCard, m)))
			labelsN := a.Have(
				"there are n numbered labels",
				"finite(number_labels(n)) ∧ card(number_labels(n)) = n",
				By(At(site_tensor.NumberLabelsCard, n)))
			labelsSum := a.Have(
				"there are m + n numbered labels",
				"finite(number_labels(m + n)) ∧ card(number_labels(m + n)) = m + n",
				By(At(site_tensor.NumberLabelsCard, a.TermAs[Nat]("m + n"))))
			tagged := a.Have(
				"the tagged labels of the sum are m + n in number",
				"finite(«taggedLabels») ∧ card(«taggedLabels») = m + n",
				By(
					labelsM,
					labelsN,
					labelsSum,
					At(
						taggedUnionCard,
						a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)"),
						a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)"))))
			someLabels := a.Have(
				"both label sets have labels, their count being positive",
				"card(«taggedLabels») ≠ 0 ∧ card(number_labels(m + n)) ≠ 0",
				ByArith(Normalized, finiteJ, positive, labelsM, labelsN, labelsSum, tagged))
			nonemptyLabels := a.Have(
				"so neither label set is empty",
				"«taggedLabels» ≠ ∅ ∧ number_labels(m + n) ≠ ∅",
				By(someLabels, cardinality.CardClauses.Inst[Fun[Nat, Nat]]()))
			sumIsDiagonal := a.Have(
				"the direct sum of two diagonals is the diagonal on the tagged labels",
				"site_direct_sum(R, "+
					"    J, "+
					"    site_diagonal(R, J, number_labels(m)), "+
					"    site_diagonal(R, J, number_labels(n))) = "+
					"site_diagonal(R, J, «taggedLabels»)",
				By(
					nonempty,
					site_tensor.DiagonalDirectSum.At(
						a.TermAs[RingOps[A]]("R"),
						J,
						a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)"),
						a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)"))))
			numbered := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m + n)")
			taggedSet := a.TermAs[Set[Fun[Nat, Nat]]]("«taggedLabels»")
			a.Show(
				"diagonals with equally many labels restrict to each other",
				sumIsDiagonal.Rw(),
				SplitConj(
					Case(
						"the numbered diagonal restricts to the tagged one",
						ByArith(
							Normalized,
							finiteJ,
							labelsM,
							labelsN,
							labelsSum,
							tagged,
							nonemptyLabels,
							At(site_tensor.DiagonalBelow.Read(R), J, J, numbered, taggedSet),
							set_order.SubsetRefl.Inst[B]().At(J))),
					Case(
						"the tagged diagonal restricts to the numbered one",
						ByArith(
							Normalized,
							finiteJ,
							labelsM,
							labelsN,
							labelsSum,
							tagged,
							nonemptyLabels,
							At(site_tensor.DiagonalBelow.Read(R), J, J, taggedSet, numbered),
							set_order.SubsetRefl.Inst[B]().At(J)))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			finiteJ, nonempty Fact,
			n *Expr[Nat],
		) {
			ops := a.TermAs[RingOps[A]]("R")
			one := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(1)")
			zeroLabel := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
			singleZero := a.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")
			diagonalOne := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, number_labels(1))")
			noLabels := a.Have(
				"there are no numbered labels below zero",
				"number_labels(0) = ∅",
				Simp(Fwd(site_tensor.NumberLabelsDef)),
				Derive(func(b *Argument) {
					noneBelowZero := b.Have(
						"no number lies below zero",
						"∀m:num. ¬(m < 0)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("m")
							c.Show(
								"a number is at least zero",
								ByArith(Normalized))
						}))
					b.Show(
						"the set of labels below zero is empty",
						BySets(noneBelowZero))
				}))
			zeroDiagonal := a.Have(
				"the diagonal with no labels is the empty diagonal",
				"site_diagonal(R, J, number_labels(0)) = site_diagonal(R, J, ∅)",
				By(Normalized, noLabels))
			oneLabel := a.Have(
				"there is one numbered label below one",
				"finite(number_labels(1)) ∧ card(number_labels(1)) = 1",
				By(At(site_tensor.NumberLabelsCard, a.TermAs[Nat]("1"))))
			oneLabelExists := a.Have(
				"so that label set is not empty",
				"number_labels(1) ≠ ∅",
				ByArith(Normalized, oneLabel, cardinality.CardClauses.Inst[Fun[Nat, Nat]]()))
			zeroLabelAlone := a.Have(
				"the zero label alone is a finite set of one label",
				"finite({λk:num. 0}) ∧ card({λk:num. 0}) = 1 ∧ {λk:num. 0} ≠ ∅",
				SplitConjAll(
					Case(
						"a singleton is finite",
						By(finite_set.FiniteSing.Inst[Fun[Nat, Nat]]().At(zeroLabel))),
					Case(
						"a singleton has one element",
						By(cardinality.CardSing.Inst[Fun[Nat, Nat]]().At(zeroLabel))),
					Case(
						"a singleton is not empty",
						SetTacMembership())))
			diagonalOneOn := a.Have(
				"the diagonal with one numbered label lies on the sites",
				"site_tensor_on(R, J, site_diagonal(R, J, number_labels(1)))",
				By(
					finiteJ,
					oneLabel,
					zeroLabelAlone,
					set_order.SubsetRefl.Inst[B]().At(J),
					At(site_tensor.DiagonalOn.Read(R), J, J, one)))
			unitDiagonalOn := a.Have(
				"the diagonal on the zero label lies on the sites",
				"site_tensor_on(R, J, site_diagonal(R, J, {λk:num. 0}))",
				By(
					finiteJ,
					oneLabel,
					zeroLabelAlone,
					set_order.SubsetRefl.Inst[B]().At(J),
					At(site_tensor.DiagonalOn.Read(R), J, J, singleZero)))
			downToUnit := a.Have(
				"the diagonal with one numbered label restricts to the diagonal on the zero label",
				"site_restriction(R, J, site_diagonal(R, J, number_labels(1)), site_diagonal(R, J, {λk:num. 0}))",
				ByArith(
					Normalized,
					finiteJ,
					oneLabelExists,
					oneLabel,
					zeroLabelAlone,
					set_order.SubsetRefl.Inst[B]().At(J),
					At(site_tensor.DiagonalBelow.Read(R), J, J, one, singleZero)))
			upFromUnit := a.Have(
				"and back, the two having one label each",
				"site_restriction(R, J, site_diagonal(R, J, {λk:num. 0}), site_diagonal(R, J, number_labels(1)))",
				ByArith(
					Normalized,
					finiteJ,
					oneLabelExists,
					oneLabel,
					zeroLabelAlone,
					set_order.SubsetRefl.Inst[B]().At(J),
					At(site_tensor.DiagonalBelow.Read(R), J, J, singleZero, one)))
			sameAsUnitDiagonal := a.Have(
				"so the two diagonals have one class",
				"«restrictionClass»(R, J, site_diagonal(R, J, number_labels(1))) = "+
					"«restrictionClass»(R, J, site_diagonal(R, J, {λk:num. 0}))",
				By(
					diagonalOneOn,
					unitDiagonalOn,
					downToUnit,
					upFromUnit,
					TensorClassEquality.At(
						ops, J, diagonalOne, a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, {λk:num. 0})"))))
			oneIsUnit := a.Have(
				"the class of the diagonal with one label is the unit class",
				"«restrictionClass»(R, J, site_diagonal(R, J, number_labels(1))) = «unitClass»(R, J)",
				By(sameAsUnitDiagonal, site_tensor.UnitDiagonal.At(ops, J)))
			a.Induct(n)
			a.Base(
				"the zeroth numeral is the zero class, the class of the empty diagonal",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				By(zeroDiagonal))
			a.Step(
				"one more unit class is one more numbered label",
				func(b *Argument, previous Fact) {
					diagonalN := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, number_labels(n))")
					numeralStep := b.Have(
						"the next numeral adds the unit class",
						"«numeralClass»(R, J, suc(n)) = «classSum»(R, J, «unitClass»(R, J), «numeralClass»(R, J, n))",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						Refl())
					diagonalNOn := b.Have(
						"the diagonal with n labels lies on the sites",
						"site_tensor_on(R, J, site_diagonal(R, J, number_labels(n)))",
						By(
							finiteJ,
							set_order.SubsetRefl.Inst[B]().At(J),
							At(site_tensor.NumberLabelsCard, n),
							At(site_tensor.DiagonalOn.Read(R), J, J, b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)"))))
					diagonalNextOn := b.Have(
						"the diagonal with n + 1 labels lies on the sites",
						"site_tensor_on(R, J, site_diagonal(R, J, number_labels(suc(n))))",
						By(
							finiteJ,
							set_order.SubsetRefl.Inst[B]().At(J),
							At(site_tensor.NumberLabelsCard, b.TermAs[Nat]("suc(n)")),
							At(site_tensor.DiagonalOn.Read(R), J, J, b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(suc(n))"))))
					sumOn := b.Have(
						"the sum of the two diagonals lies on the sites",
						"site_tensor_on(R, "+
							"    J, "+
							"    site_direct_sum(R, "+
							"        J, "+
							"        site_diagonal(R, J, number_labels(1)), "+
							"        site_diagonal(R, J, number_labels(n))))",
						By(diagonalOneOn, diagonalNOn, At(site_tensor.DirectSumOn.Read(R), J, diagonalOne, diagonalN)))
					sumClass := b.Have(
						"the sum of their classes is the class of their sum",
						"«classSum»(R, "+
							"    J, "+
							"    «restrictionClass»(R, J, site_diagonal(R, J, number_labels(1))), "+
							"    «restrictionClass»(R, J, site_diagonal(R, J, number_labels(n)))) = "+
							"«restrictionClass»(R, "+
							"    J, "+
							"    site_direct_sum(R, "+
							"        J, "+
							"        site_diagonal(R, J, number_labels(1)), "+
							"        site_diagonal(R, J, number_labels(n))))",
						By(R, nonempty, diagonalOneOn, diagonalNOn, TensorClassSum.At(ops, J, diagonalOne, diagonalN)))
					oneMore := b.Have(
						"one more label is the successor",
						"1 + n = suc(n) ∧ 0 < 1 + n",
						ByArith(Normalized))
					sumIsNext := b.Have(
						"the sum of the diagonals restricts both ways with the diagonal on n + 1 labels",
						"site_restriction(R, "+
							"    J, "+
							"    site_direct_sum(R, "+
							"        J, "+
							"        site_diagonal(R, J, number_labels(1)), "+
							"        site_diagonal(R, J, number_labels(n))), "+
							"    site_diagonal(R, J, number_labels(suc(n)))) ∧ "+
							"site_restriction(R, "+
							"    J, "+
							"    site_diagonal(R, J, number_labels(suc(n))), "+
							"    site_direct_sum(R, "+
							"        J, "+
							"        site_diagonal(R, J, number_labels(1)), "+
							"        site_diagonal(R, J, number_labels(n))))",
						By(
							R,
							finiteJ,
							nonempty,
							oneMore,
							At(
								ctx.AtTypeVars(sameDiagonalSizeAfterSum, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								ops,
								J,
								b.TermAs[Nat]("1"),
								n)))
					sameNext := b.Have(
						"so the sum has the class of that diagonal",
						"«restrictionClass»(R, "+
							"    J, "+
							"    site_direct_sum(R, "+
							"        J, "+
							"        site_diagonal(R, J, number_labels(1)), "+
							"        site_diagonal(R, J, number_labels(n)))) = "+
							"«restrictionClass»(R, J, site_diagonal(R, J, number_labels(suc(n))))",
						By(
							sumOn,
							diagonalNextOn,
							sumIsNext,
							TensorClassEquality.At(ops, J, b.TermAs[SiteTensor[A, B]](
								"site_direct_sum(R, "+
									"    J, "+
									"    site_diagonal(R, J, number_labels(1)), "+
									"    site_diagonal(R, J, number_labels(n)))"),
								b.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, number_labels(suc(n)))"))))
					b.Show(
						"combine with the induction hypothesis",
						By(oneIsUnit, sameAsUnitDiagonal, sumClass, sameNext, previous, numeralStep))
				})
		})
	}),
})}

// TensorClassesStrassenOrder — over a field, on a finite set of at least two sites, the restriction
// classes with the sum, product and order of their representatives are a Strassen preorder: they
// form commutative monoids under the sum and the product, the product distributes over the sum and
// kills the zero class, the order is reflexive and transitive and kept by sums and products, every
// class lies below a numeral and every nonzero class above the unit, and numeral classes are ordered
// as their numbers, standard diagonals being ordered by their numbers of labels.
var TensorClassesStrassenOrder = tensorClassesStrassenOrderThm{family.Add(registry.ProofEntry{
	Name: "TensorClassesStrassenOrder",
	Key:  "prop_1769eb4a337b4055",
	Build: family.Sections(Statement{
		Binders:    "∀F:field_on(A). ∀J:set(B).",
		Hypotheses: []string{"finite(J)", "J ≠ ∅", "2 ≤ card(J)"},
		Conclusion: "«tensorStrassenOrder»(field_ring(F), J)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		tensorClassSumMonoid := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀J:set(B).",
			Hypotheses: []string{"finite(J)", "J ≠ ∅"},
			Conclusion: "comm_monoid_on(«tensorClasses»(R, J), «classSum»(R, J), «zeroClass»(R, J))",
		}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], finiteJ, nonempty Fact) {
			ops := a.TermAs[RingOps[A]]("R")
			domain := a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)")
			mutual := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«mutualRestriction»(R, J)")
			zero := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, ∅)")
			zeroOn := a.Have(
				"the empty diagonal lies on the sites",
				"site_tensor_on(R, J, site_diagonal(R, J, ∅))",
				By(
					finiteJ,
					set_order.SubsetRefl.Inst[B]().At(J),
					finite_set.FiniteRules.Inst[Fun[Nat, Nat]](),
					At(site_tensor.DiagonalOn.Read(R), J, J, a.TermAs[Set[Fun[Nat, Nat]]]("∅"))))
			zeroClass := a.Have(
				"so the zero class is a class",
				"«zeroClass»(R, J) ∈ «tensorClasses»(R, J)",
				By(zeroOn, TensorClassInQuotient.At(ops, J, zero)))
			sumOfClasses := a.Have(
				"the sum of the classes of two tensors is a class",
				Statement{
					Binders:    "∀T U:site_tensor(A, B).",
					Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
					Conclusion: "«classSum»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) ∈ " +
						"«tensorClasses»(R, J)",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[SiteTensor[A, B]]("T")
					U := b.FixAs[SiteTensor[A, B]]("U")
					onBoth := b.Assume()
					sumOn := b.Have(
						"the direct sum lies on the sites",
						"site_tensor_on(R, J, site_direct_sum(R, J, T, U))",
						By(onBoth, At(site_tensor.DirectSumOn.Read(R), J, T, U)))
					sumClass := b.Have(
						"so its class is a class",
						"«restrictionClass»(R, J, site_direct_sum(R, J, T, U)) ∈ «tensorClasses»(R, J)",
						By(
							sumOn,
							TensorClassInQuotient.At(ops, J, b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)"))))
					b.Show(
						"the sum of the classes is the class of the sum",
						By(R, nonempty, onBoth, sumClass, TensorClassSum.At(ops, J, T, U)))
				}))
			commutative := a.Have(
				"the sum of classes is commutative",
				Statement{
					Binders:    "∀T U:site_tensor(A, B).",
					Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
					Conclusion: "«classSum»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) = " +
						"«classSum»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, T))",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[SiteTensor[A, B]]("T")
					U := b.FixAs[SiteTensor[A, B]]("U")
					onBoth := b.Assume()
					sumsOn := b.Have(
						"both sums lie on the sites",
						"site_tensor_on(R, J, site_direct_sum(R, J, T, U)) ∧ "+
							"site_tensor_on(R, J, site_direct_sum(R, J, U, T))",
						By(
							onBoth,
							At(site_tensor.DirectSumOn.Read(R), J, T, U),
							At(site_tensor.DirectSumOn.Read(R), J, U, T)))
					swapped := b.Have(
						"the two sums restrict to each other",
						"site_restriction(R, J, site_direct_sum(R, J, T, U), site_direct_sum(R, J, U, T)) ∧ "+
							"site_restriction(R, J, site_direct_sum(R, J, U, T), site_direct_sum(R, J, T, U))",
						By(R, nonempty, onBoth, DirectSumCommutativeUpToRestriction.At(ops, J, T, U)))
					sameSums := b.Have(
						"so they have the same class",
						"«restrictionClass»(R, J, site_direct_sum(R, J, T, U)) = "+
							"«restrictionClass»(R, J, site_direct_sum(R, J, U, T))",
						By(
							sumsOn,
							swapped,
							TensorClassEquality.At(
								ops,
								J,
								b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)"),
								b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, T)"))))
					b.Show(
						"each sum of classes is the class of a sum",
						By(R, nonempty, onBoth, sameSums, TensorClassSum.At(ops, J, T, U), TensorClassSum.At(ops, J, U, T)))
				}))
			zeroLaw := a.Have(
				"the zero class is a zero",
				Statement{
					Binders:    "∀T:site_tensor(A, B).",
					Hypotheses: []string{"site_tensor_on(R, J, T)"},
					Conclusion: "«classSum»(R, J, «zeroClass»(R, J), «restrictionClass»(R, J, T)) = " +
						"«restrictionClass»(R, J, T)",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[SiteTensor[A, B]]("T")
					onT := b.Assume()
					withZero := b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, site_diagonal(R, J, ∅))")
					withZeroOn := b.Have(
						"the sum with the empty diagonal lies on the sites",
						"site_tensor_on(R, J, site_direct_sum(R, J, T, site_diagonal(R, J, ∅)))",
						By(onT, zeroOn, At(site_tensor.DirectSumOn.Read(R), J, T, zero)))
					zeroDrops := b.Have(
						"the sum with the empty diagonal restricts both ways with the tensor",
						"site_restriction(R, J, T, site_direct_sum(R, J, T, site_diagonal(R, J, ∅))) ∧ "+
							"site_restriction(R, J, site_direct_sum(R, J, T, site_diagonal(R, J, ∅)), T)",
						By(R, onT, DirectSumWithEmptyDiagonal.At(ops, J, T)))
					sameAsT := b.Have(
						"so it has the class of the tensor",
						"«restrictionClass»(R, J, site_direct_sum(R, J, T, site_diagonal(R, J, ∅))) = "+
							"«restrictionClass»(R, J, T)",
						By(zeroDrops, withZeroOn, onT, TensorClassEquality.At(ops, J, withZero, T)))
					b.Show(
						"move the zero class to the right and read the class of the sum",
						By(R, nonempty, onT, zeroOn, sameAsT, commutative.At(zero, T), TensorClassSum.At(ops, J, T, zero)))
				}))
			associative := a.Have(
				"the sum of classes is associative",
				Statement{
					Binders: "∀T U V:site_tensor(A, B).",
					Hypotheses: []string{
						"site_tensor_on(R, J, T)",
						"site_tensor_on(R, J, U)",
						"site_tensor_on(R, J, V)",
					},
					Conclusion: "«classSum»(R, " +
						"    J, " +
						"    «restrictionClass»(R, J, T), " +
						"    «classSum»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, V))) = " +
						"«classSum»(R, " +
						"    J, " +
						"    «classSum»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)), " +
						"    «restrictionClass»(R, J, V))",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[SiteTensor[A, B]]("T")
					U := b.FixAs[SiteTensor[A, B]]("U")
					V := b.FixAs[SiteTensor[A, B]]("V")
					onAll := b.Assume()
					TU := b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")
					UV := b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)")
					rightFirst := b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, site_direct_sum(R, J, U, V))")
					leftFirst := b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, site_direct_sum(R, J, T, U), V)")
					sumsOn := b.Have(
						"the partial and the full sums lie on the sites",
						"site_tensor_on(R, J, site_direct_sum(R, J, T, U)) ∧ "+
							"site_tensor_on(R, J, site_direct_sum(R, J, U, V)) ∧ "+
							"site_tensor_on(R, J, site_direct_sum(R, J, T, site_direct_sum(R, J, U, V))) ∧ "+
							"site_tensor_on(R, J, site_direct_sum(R, J, site_direct_sum(R, J, T, U), V))",
						By(
							onAll,
							At(site_tensor.DirectSumOn.Read(R), J, T, U),
							At(site_tensor.DirectSumOn.Read(R), J, U, V),
							At(site_tensor.DirectSumOn.Read(R), J, T, UV),
							At(site_tensor.DirectSumOn.Read(R), J, TU, V)))
					regrouped := b.Have(
						"the two bracketings restrict to each other",
						"site_restriction(R, "+
							"    J, "+
							"    site_direct_sum(R, J, site_direct_sum(R, J, T, U), V), "+
							"    site_direct_sum(R, J, T, site_direct_sum(R, J, U, V))) ∧ "+
							"site_restriction(R, "+
							"    J, "+
							"    site_direct_sum(R, J, T, site_direct_sum(R, J, U, V)), "+
							"    site_direct_sum(R, J, site_direct_sum(R, J, T, U), V))",
						By(R, nonempty, onAll, DirectSumAssociativityUpToRestriction.At(ops, J, T, U, V)))
					sameSums := b.Have(
						"so they have the same class",
						"«restrictionClass»(R, J, site_direct_sum(R, J, T, site_direct_sum(R, J, U, V))) = "+
							"«restrictionClass»(R, J, site_direct_sum(R, J, site_direct_sum(R, J, T, U), V))",
						By(sumsOn, regrouped, TensorClassEquality.At(ops, J, rightFirst, leftFirst)))
					b.Show(
						"each sum of classes is the class of a sum",
						By(
							R,
							nonempty,
							onAll,
							sumsOn,
							sameSums,
							TensorClassSum.At(ops, J, T, U),
							TensorClassSum.At(ops, J, U, V),
							TensorClassSum.At(ops, J, T, UV),
							TensorClassSum.At(ops, J, TU, V)))
				}))
			closed := a.Have(
				"the sum of two classes is a class",
				Statement{
					Binders:    "∀X Y:set(site_tensor(A, B)).",
					Hypotheses: []string{"X ∈ «tensorClasses»(R, J)", "Y ∈ «tensorClasses»(R, J)"},
					Conclusion: "«classSum»(R, J, X, Y) ∈ «tensorClasses»(R, J)",
				},
				By(
					sumOfClasses,
					equivalence.ForallInQuotientOnPair.At(
						domain,
						mutual,
						a.TermAs[Fun2[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Bool]](
							"λX Y:set(site_tensor(A,B)). «classSum»(R, J, X, Y) ∈ «tensorClasses»(R, J)"))))
			commutes := a.Have(
				"two classes commute",
				Statement{
					Binders:    "∀X Y:set(site_tensor(A, B)).",
					Hypotheses: []string{"X ∈ «tensorClasses»(R, J)", "Y ∈ «tensorClasses»(R, J)"},
					Conclusion: "«classSum»(R, J, X, Y) = «classSum»(R, J, Y, X)",
				},
				By(
					commutative,
					equivalence.ForallInQuotientOnPair.At(
						domain,
						mutual,
						a.TermAs[Fun2[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Bool]](
							"λX Y:set(site_tensor(A,B)). «classSum»(R, J, X, Y) = «classSum»(R, J, Y, X)"))))
			associates := a.Have(
				"three classes associate",
				Statement{
					Binders: "∀X Y Z:set(site_tensor(A, B)).",
					Hypotheses: []string{
						"X ∈ «tensorClasses»(R, J)",
						"Y ∈ «tensorClasses»(R, J)",
						"Z ∈ «tensorClasses»(R, J)",
					},
					Conclusion: "«classSum»(R, J, X, «classSum»(R, J, Y, Z)) = " +
						"«classSum»(R, J, «classSum»(R, J, X, Y), Z)",
				},
				By(
					associative,
					ForallInQuotientOnTriple.At(
						domain,
						mutual,
						a.TermAs[Fun3[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], Bool]](
							"λX Y Z:set(site_tensor(A, B)). "+
								"    «classSum»(R, J, X, «classSum»(R, J, Y, Z)) = «classSum»(R, J, «classSum»(R, J, X, Y), Z)"))))
			zeroOnClasses := a.Have(
				"the zero class is a zero on every class",
				"∀X:set(site_tensor(A, B)). X ∈ «tensorClasses»(R, J) ⇒ «classSum»(R, J, «zeroClass»(R, J), X) = X",
				By(
					zeroLaw,
					equivalence.ForallInQuotientOn.At(
						domain,
						mutual,
						a.TermAs[Set[Set[SiteTensor[A, B]]]](
							"λX:set(site_tensor(A, B)). «classSum»(R, J, «zeroClass»(R, J), X) = X"))))
			a.Show(
				"the classes form a commutative monoid under the sum",
				By(
					associates,
					commutes,
					closed,
					zeroOnClasses,
					zeroClass,
					comm_monoid.CommMonoidOn.Inst[Set[SiteTensor[A, B]]]().At(
						a.TermAs[Set[Set[SiteTensor[A, B]]]]("«tensorClasses»(R, J)"),
						a.TermAs[Fun3[Set[SiteTensor[A, B]], Set[SiteTensor[A, B]], SiteTensor[A, B], Bool]](
							"«classSum»(R, J)"),
						a.TermAs[Set[SiteTensor[A, B]]]("«zeroClass»(R, J)"))))
		})
		zeroTensorClass := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
			Hypotheses: []string{"finite(J)", "site_tensor_on(R, J, T)", "¬site_nonzero(R, T)"},
			Conclusion: "«restrictionClass»(R, J, T) = «zeroClass»(R, J)",
		}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]],
			finiteSites, onT, notNonzero Fact) {
			ops := a.TermAs[RingOps[A]]("R")
			empty := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, ∅)")
			onEmpty := a.Have(
				"the empty diagonal lies on the sites",
				"site_tensor_on(R, J, site_diagonal(R, J, ∅))",
				By(
					finiteSites,
					set_order.SubsetRefl.At(J),
					finite_set.FiniteRules.Inst[Fun[Nat, Nat]](),
					At(site_tensor.DiagonalOn.Read(R), J, J, a.TermAs[Set[Fun[Nat, Nat]]]("∅"))))
			emptyZero := a.Have(
				"the empty diagonal is a zero tensor",
				"∀y:(B → num → num). site_diagonal(R, J, ∅).coeff(y) = R.zero",
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					b.Show(
						"no label of the empty set is selected",
						Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
						SetTacMembership())
				}))
			zero := a.Have(
				"every coefficient of the tensor is zero",
				"∀y:(B → num → num). T.coeff(y) = R.zero",
				By(Normalized, notNonzero, site_tensor.SiteNonzeroDef.At(ops, T)))
			both := a.Have(
				"two zero tensors restrict to each other",
				"site_restriction(R, J, T, site_diagonal(R, J, ∅)) ∧ "+
					"site_restriction(R, J, site_diagonal(R, J, ∅), T)",
				By(onEmpty, onT, zero, emptyZero, At(site_tensor.ZeroRestriction.Read(R), J, T, empty)))
			a.Show(
				"mutually restricting tensors have one class",
				By(onEmpty, onT, both, TensorClassEquality.At(ops, J, T, empty)))
		})
		zeroRightProduct := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"∀y:(B → num → num). U.coeff(y) = R.zero",
			},
			Conclusion: "site_product(R, T, U).coeff(y) = R.zero",
		}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], T, U *Expr[SiteTensor[A, B]],
			onT, zero Fact, y *Arrow2[B, Nat, Nat]) {
			first := a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k)")
			a.Show(
				"the second factor's coefficient vanishes, so the product does",
				Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteCoeffDef)),
				By(
					zero.At(a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k + 1)")),
					onT,
					At(site_tensor.OnCoeffIn.Read(R), J, T, first),
					At(comm_ring.MulRightZeroOn.Read(R), a.TermAs[A]("T.coeff(λs:B. λk:num. y(s, 2 * k))"))))
		})
		tensorClassZeroAbsorbs := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
			Hypotheses: []string{"finite(J)", "site_tensor_on(R, J, T)"},
			Conclusion: "«classProduct»(R, J, «restrictionClass»(R, J, T), «zeroClass»(R, J)) = " +
				"«zeroClass»(R, J)",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			finiteSites, onT Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			empty := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, ∅)")
			product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, site_diagonal(R, J, ∅))")
			onEmpty := a.Have(
				"the empty diagonal lies on the sites",
				"site_tensor_on(R, J, site_diagonal(R, J, ∅))",
				By(
					finiteSites,
					set_order.SubsetRefl.At(J),
					finite_set.FiniteRules.Inst[Fun[Nat, Nat]](),
					At(site_tensor.DiagonalOn.Read(R), J, J, a.TermAs[Set[Fun[Nat, Nat]]]("∅"))))
			emptyZero := a.Have(
				"the empty diagonal is a zero tensor",
				"∀y:(B → num → num). site_diagonal(R, J, ∅).coeff(y) = R.zero",
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					b.Show(
						"no label of the empty set is selected",
						Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
						SetTacMembership())
				}))
			onProduct := a.Have(
				"the product with the empty diagonal lies on the sites",
				"site_tensor_on(R, J, site_product(R, T, site_diagonal(R, J, ∅)))",
				By(onEmpty, onT, At(site_tensor.ProductOn.Read(R), J, T, empty)))
			productZero := a.Have(
				"the product with the empty diagonal is a zero tensor",
				"∀y:(B → num → num). site_product(R, T, site_diagonal(R, J, ∅)).coeff(y) = R.zero",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					b.Show(
						"the second factor vanishes",
						By(
							R,
							onEmpty,
							onT,
							emptyZero,
							At(ctx.AtTypeVars(zeroRightProduct, TypeBinder.BindA[A](),
								TypeBinder.BindB[B]()), ops, J, T, empty, y)))
				}))
			both := a.Have(
				"two zero tensors restrict to each other",
				"site_restriction(R, J, site_product(R, T, site_diagonal(R, J, ∅)), site_diagonal(R, J, ∅)) ∧ "+
					"site_restriction(R, J, site_diagonal(R, J, ∅), site_product(R, T, site_diagonal(R, J, ∅)))",
				By(
					emptyZero,
					productZero,
					onEmpty,
					onProduct,
					At(site_tensor.ZeroRestriction.Read(R), J, product, empty)))
			productClass := a.Have(
				"the product lies in the zero class",
				"«restrictionClass»(R, J, site_product(R, T, site_diagonal(R, J, ∅))) = «zeroClass»(R, J)",
				By(both, onEmpty, onProduct, TensorClassEquality.At(ops, J, product, empty)))
			a.Show(
				"the class product is the class of the tensor product",
				By(R, productClass, onT, onEmpty, onProduct, TensorClassProduct.At(ops, J, T, empty)))
		})
		classOrderUnaryLaws := ctx.Lemma(Statement{
			Binders: "∀F:field_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
			Hypotheses: []string{
				"finite(J)",
				"J ≠ ∅",
				"site_tensor_on(field_ring(F), J, T)",
			},
			Conclusion: "«classProduct»(field_ring(F), " +
				"    J, " +
				"    «restrictionClass»(field_ring(F), J, T), " +
				"    «zeroClass»(field_ring(F), J)) = " +
				"«zeroClass»(field_ring(F), J) ∧ " +
				"«classOrder»(field_ring(F), " +
				"    J, " +
				"    «restrictionClass»(field_ring(F), J, T), " +
				"    «restrictionClass»(field_ring(F), J, T)) ∧ " +
				"(«restrictionClass»(field_ring(F), J, T) ≠ «zeroClass»(field_ring(F), J) ⇒ " +
				"    «classOrder»(field_ring(F), " +
				"        J, " +
				"        «unitClass»(field_ring(F), J), " +
				"        «restrictionClass»(field_ring(F), J, T))) ∧ " +
				"(∃n:num. " +
				"    «classOrder»(field_ring(F), " +
				"        J, " +
				"        «restrictionClass»(field_ring(F), J, T), " +
				"        «numeralClass»(field_ring(F), J, n)))",
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			finiteJ, nonempty, onT Fact,
		) {
			ops := a.TermAs[RingOps[A]]("field_ring(F)")
			ring := a.Have(
				"the field operations give a commutative ring",
				"comm_ring_on(field_ring(F))",
				By(F, At(field.RingOn.Inst[A](), a.TermAs[FieldOps[A]]("F"))))
			unitOn := a.Have(
				"the unit tensor lies on the sites",
				"site_tensor_on(field_ring(F), J, site_unit(field_ring(F)))",
				By(finiteJ, At(site_tensor.UnitOn.Read(ring), J)))
			a.Show(
				"the four laws for one class",
				SplitConjAll(
					Case(
						"the zero class absorbs the class in a product",
						By(
							ring,
							finiteJ,
							onT,
							At(
								ctx.AtTypeVars(tensorClassZeroAbsorbs, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J, T))),
					Case(
						"the class lies below itself, restriction being reflexive",
						By(onT, site_tensor.RestrictionRefl.At(ops, J, T), TensorClassOrder.At(ops, J, T, T))),
					Case(
						"a class other than zero lies above the unit class",
						Derive(func(b *Argument) {
							nonzeroClass := b.Assume()
							nonzero := b.Have(
								"a class other than zero has a nonzero representative",
								"site_nonzero(field_ring(F), T)",
								Derive(func(c *Argument) {
									zero := c.SupposeNot()
									zeroClass := c.Have(
										"a zero representative belongs to the zero class",
										"«restrictionClass»(field_ring(F), J, T) = «zeroClass»(field_ring(F), J)",
										By(
											ring,
											finiteJ,
											onT,
											zero,
											At(ctx.AtTypeVars(zeroTensorClass, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J, T)))
									c.Show(
										"the class differs from the zero class",
										By(nonzeroClass, zeroClass))
								}))
							unitBelow := b.Have(
								"the unit tensor restricts to every nonzero tensor over a field",
								"site_restriction(field_ring(F), J, site_unit(field_ring(F)), T)",
								By(F, nonempty, onT, nonzero, UnitRestrictsFromNonzero.At(a.TermAs[FieldOps[A]]("F"), J, T)))
							b.Show(
								"compare the classes by their representatives",
								By(
									unitOn,
									onT,
									unitBelow,
									TensorClassOrder.At(ops, J, a.TermAs[SiteTensor[A, B]]("site_unit(field_ring(F))"), T)))
						})),
					Case(
						"the class lies below the numeral of its number of words",
						Derive(func(b *Argument) {
							words := b.TermAs[Nat]("card(indexed_functions(J, λt:B. λk:num. 0, T.labels))")
							diagonal := b.TermAs[SiteTensor[A, B]](
								"site_diagonal(field_ring(F), " +
									"    J, " +
									"    number_labels(card(indexed_functions(J, λt:B. λk:num. 0, T.labels))))")
							diagonalOn := b.Have(
								"the diagonal with one label per word lies on the sites",
								"site_tensor_on(field_ring(F), "+
									"    J, "+
									"    site_diagonal(field_ring(F), "+
									"        J, "+
									"        number_labels(card(indexed_functions(J, λt:B. λk:num. 0, T.labels)))))",
								By(
									finiteJ,
									set_order.SubsetRefl.Inst[B]().At(J),
									At(site_tensor.NumberLabelsCard, words),
									At(site_tensor.DiagonalOn.Read(ring), J, J,
										b.TermAs[Set[Fun[Nat, Nat]]](
											"number_labels(card(indexed_functions(J, λt:B. λk:num. 0, T.labels)))"))))
							dominated := b.Have(
								"the tensor restricts to that diagonal",
								"site_restriction(field_ring(F), "+
									"    J, "+
									"    T, "+
									"    site_diagonal(field_ring(F), "+
									"        J, "+
									"        number_labels(card(indexed_functions(J, λt:B. λk:num. 0, T.labels)))))",
								By(ring, nonempty, onT, site_tensor.RestrictsFromWordDiagonal.At(ops, J, T)))
							below := b.Have(
								"so its class lies below the class of the diagonal",
								"«classOrder»(field_ring(F), "+
									"    J, "+
									"    «restrictionClass»(field_ring(F), J, T), "+
									"    «restrictionClass»(field_ring(F), "+
									"        J, "+
									"        site_diagonal(field_ring(F), "+
									"            J, "+
									"            number_labels(card(indexed_functions(J, λt:B. λk:num. 0, T.labels))))))",
								By(onT, diagonalOn, dominated, TensorClassOrder.At(ops, J, T, diagonal)))
							numeral := b.Have(
								"the class of that diagonal is a numeral class",
								"«numeralClass»(field_ring(F), J, card(indexed_functions(J, λt:B. λk:num. 0, T.labels))) = "+
									"«restrictionClass»(field_ring(F), "+
									"    J, "+
									"    site_diagonal(field_ring(F), "+
									"        J, "+
									"        number_labels(card(indexed_functions(J, λt:B. λk:num. 0, T.labels)))))",
								By(
									ring,
									finiteJ,
									nonempty,
									At(TensorNumeralClassDiagonal.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J)))
							b.Take(words)
							b.Show(
								"take the number of words",
								numeral.Rw(),
								By(below))
						})),
				))
		})
		productRestrictionInLeftFactor := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U V:site_tensor(A, B).",
			Hypotheses: []string{
				"site_restriction(R, J, T, U)",
				"site_tensor_on(R, J, V)",
			},
			Conclusion: "site_restriction(R, J, site_product(R, T, V), site_product(R, U, V))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			fromU, validV Fact,
		) {
			sameV := a.Have(
				"the unchanged factor restricts to itself",
				"site_restriction(R, J, V, V)",
				By(validV, site_tensor.RestrictionRefl.At(a.TermAs[RingOps[A]]("R"), J, V)),
			)
			a.Show(
				"multiply the restrictions in both factors",
				By(fromU, sameV, At(ProductPreservesBothRestrictions.Read(R), J, T, U, V, V)),
			)
		})
		classOrderThreeTensorLaws := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀X Y Z:set(site_tensor(A, B)).",
			Hypotheses: []string{
				"finite(J)",
				"J ≠ ∅",
				"X ∈ «tensorClasses»(R, J)",
				"Y ∈ «tensorClasses»(R, J)",
				"Z ∈ «tensorClasses»(R, J)",
			},
			Conclusion: "«classProduct»(R, J, X, «classSum»(R, J, Y, Z)) = " +
				"«classSum»(R, J, «classProduct»(R, J, X, Y), «classProduct»(R, J, X, Z)) ∧ " +
				"«classOrder»(R, J, X, «classSum»(R, J, X, Y)) ∧ " +
				"(«classOrder»(R, J, X, Y) ∧ «classOrder»(R, J, Y, Z) ⇒ «classOrder»(R, J, X, Z)) ∧ " +
				"(«classOrder»(R, J, X, Y) ⇒ " +
				"    «classOrder»(R, J, «classSum»(R, J, X, Z), «classSum»(R, J, Y, Z)) ∧ " +
				"    «classOrder»(R, J, «classProduct»(R, J, X, Z), «classProduct»(R, J, Y, Z)))",
		}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], finiteJ, nonempty Fact) {
			ops := a.TermAs[RingOps[A]]("R")
			perRepresentative := a.Have(
				"the laws hold at the classes of any three tensors",
				Statement{
					Binders: "∀T U V:site_tensor(A, B).",
					Hypotheses: []string{
						"site_tensor_on(R, J, T)",
						"site_tensor_on(R, J, U)",
						"site_tensor_on(R, J, V)",
					},
					Conclusion: "«classProduct»(R, " +
						"    J, " +
						"    «restrictionClass»(R, J, T), " +
						"    «classSum»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, V))) = " +
						"«classSum»(R, " +
						"    J, " +
						"    «classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)), " +
						"    «classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, V))) ∧ " +
						"«classOrder»(R, " +
						"    J, " +
						"    «restrictionClass»(R, J, T), " +
						"    «classSum»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U))) ∧ " +
						"(«classOrder»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) ∧ " +
						"    «classOrder»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, V)) ⇒ " +
						"    «classOrder»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, V))) ∧ " +
						"(«classOrder»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) ⇒ " +
						"    «classOrder»(R, " +
						"        J, " +
						"        «classSum»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, V)), " +
						"        «classSum»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, V))) ∧ " +
						"    «classOrder»(R, " +
						"        J, " +
						"        «classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, V)), " +
						"        «classProduct»(R, J, «restrictionClass»(R, J, U), «restrictionClass»(R, J, V))))",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[SiteTensor[A, B]]("T")
					U := b.FixAs[SiteTensor[A, B]]("U")
					V := b.FixAs[SiteTensor[A, B]]("V")
					onAll := b.Assume()
					on := b.Conjuncts(
						onAll,
						"the first tensor lies on the sites",
						"the second tensor lies on the sites",
						"the third tensor lies on the sites")
					onT, onU, onV := on[0], on[1], on[2]
					b.Show(
						"the four laws, read on representatives",
						SplitConjAll(
							Case(
								"the product distributes over the sum",
								Derive(func(c *Argument) {
									UV := c.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)")
									TU := c.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")
									TV := c.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
									sumOn := c.Have(
										"the sum of the last two lies on the sites",
										"site_tensor_on(R, J, site_direct_sum(R, J, U, V))",
										By(onU, onV, At(site_tensor.DirectSumOn.Read(R), J, U, V)))
									productsOn := c.Have(
										"the products with the first lie on the sites",
										"site_tensor_on(R, J, site_product(R, T, U)) ∧ site_tensor_on(R, J, site_product(R, T, V))",
										By(
											onT,
											onU,
											onV,
											At(site_tensor.ProductOn.Read(R), J, T, U),
											At(site_tensor.ProductOn.Read(R), J, T, V)))
									leftOn := c.Have(
										"the product with the sum lies on the sites",
										"site_tensor_on(R, J, site_product(R, T, site_direct_sum(R, J, U, V)))",
										By(onT, sumOn, At(site_tensor.ProductOn.Read(R), J, T, UV)))
									rightOn := c.Have(
										"the sum of the products lies on the sites",
										"site_tensor_on(R, J, site_direct_sum(R, J, site_product(R, T, U), site_product(R, T, V)))",
										By(productsOn, At(site_tensor.DirectSumOn.Read(R), J, TU, TV)))
									distributes := c.Have(
										"the product distributes over the sum up to restriction",
										"site_restriction(R, "+
											"    J, "+
											"    site_product(R, T, site_direct_sum(R, J, U, V)), "+
											"    site_direct_sum(R, J, site_product(R, T, U), site_product(R, T, V))) ∧ "+
											"site_restriction(R, "+
											"    J, "+
											"    site_direct_sum(R, J, site_product(R, T, U), site_product(R, T, V)), "+
											"    site_product(R, T, site_direct_sum(R, J, U, V)))",
										By(R, nonempty, onT, onU, onV, TensorDistributivityUpToRestriction.At(ops, J, T, U, V)))
									sameClasses := c.Have(
										"so both sides have one class",
										"«restrictionClass»(R, J, site_product(R, T, site_direct_sum(R, J, U, V))) = "+
											"«restrictionClass»(R, J, site_direct_sum(R, J, site_product(R, T, U), site_product(R, T, V)))",
										By(
											leftOn,
											rightOn,
											distributes,
											TensorClassEquality.At(
												ops,
												J,
												c.TermAs[SiteTensor[A, B]]("site_product(R, T, site_direct_sum(R, J, U, V))"),
												c.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, site_product(R, T, U), site_product(R, T, V))"))))
									c.Show(
										"each class operation is the class of the tensor operation",
										By(
											R,
											nonempty,
											onT,
											onU,
											onV,
											sumOn,
											productsOn,
											sameClasses,
											TensorClassSum.At(ops, J, U, V),
											TensorClassProduct.At(ops, J, T, UV),
											TensorClassProduct.At(ops, J, T, U),
											TensorClassProduct.At(ops, J, T, V),
											TensorClassSum.At(ops, J, TU, TV)))
								})),
							Case(
								"a class lies below its sum with another",
								Derive(func(c *Argument) {
									TU := c.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")
									sumOn := c.Have(
										"the sum lies on the sites",
										"site_tensor_on(R, J, site_direct_sum(R, J, T, U))",
										By(onT, onU, At(site_tensor.DirectSumOn.Read(R), J, T, U)))
									below := c.Have(
										"a tensor restricts from its sum with another",
										"site_restriction(R, J, T, site_direct_sum(R, J, T, U))",
										By(R, onT, onU, LeftSummandRestricts.At(ops, J, T, U)))
									c.Show(
										"the class of the sum is the sum of the classes",
										By(
											R,
											nonempty,
											onT,
											onU,
											sumOn,
											below,
											TensorClassSum.At(ops, J, T, U),
											TensorClassOrder.At(ops, J, T, TU)))
								})),
							Case(
								"the order of classes is transitive",
								Derive(func(c *Argument) {
									twoSteps := c.Assume()
									firstStep := c.Have(
										"the first comparison is a restriction of representatives",
										"site_restriction(R, J, T, U)",
										By(twoSteps, onT, onU, TensorClassOrder.At(ops, J, T, U)))
									secondStep := c.Have(
										"the second comparison is a restriction of representatives",
										"site_restriction(R, J, U, V)",
										By(twoSteps, onU, onV, TensorClassOrder.At(ops, J, U, V)))
									c.Show(
										"compose the two restrictions",
										By(
											onT,
											onV,
											TensorClassOrder.At(ops, J, T, V),
											site_tensor.RestrictionTrans.At(ops, J, T, U, V),
											firstStep,
											secondStep))
								})),
							Case(
								"addition and multiplication preserve the order of classes",
								Derive(func(c *Argument) {
									classBelow := c.Assume()
									restricts := c.Have(
										"the comparison is a restriction of representatives",
										"site_restriction(R, J, T, U)",
										By(classBelow, onT, onU, TensorClassOrder.At(ops, J, T, U)))
									c.Show(
										"add the third class or multiply by it on both sides",
										SplitConj(
											Case(
												"add the third class to both sides",
												Derive(func(d *Argument) {
													TV := d.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)")
													UV := d.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)")
													sumsOn := d.Have(
														"both sums lie on the sites",
														"site_tensor_on(R, J, site_direct_sum(R, J, T, V)) ∧ "+
															"site_tensor_on(R, J, site_direct_sum(R, J, U, V))",
														By(
															onT,
															onU,
															onV,
															At(site_tensor.DirectSumOn.Read(R), J, T, V),
															At(site_tensor.DirectSumOn.Read(R), J, U, V)))
													sumsRestrict := d.Have(
														"the restriction extends to the sums",
														"site_restriction(R, J, site_direct_sum(R, J, T, V), site_direct_sum(R, J, U, V))",
														By(
															R,
															nonempty,
															onV,
															restricts,
															site_tensor.RestrictionRefl.At(ops, J, V),
															DirectSumPreservesBothRestrictions.At(ops, J, T, U, V, V)))
													d.Show(
														"the classes of the sums are the sums of the classes",
														By(
															R,
															nonempty,
															onT,
															onU,
															onV,
															sumsOn,
															sumsRestrict,
															TensorClassSum.At(ops, J, T, V),
															TensorClassSum.At(ops, J, U, V),
															TensorClassOrder.At(ops, J, TV, UV)))
												})),
											Case(
												"multiply both sides by the third class",
												Derive(func(d *Argument) {
													TV := d.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
													UV := d.TermAs[SiteTensor[A, B]]("site_product(R, U, V)")
													productsOn := d.Have(
														"both products lie on the sites",
														"site_tensor_on(R, J, site_product(R, T, V)) ∧ site_tensor_on(R, J, site_product(R, U, V))",
														By(
															onT,
															onU,
															onV,
															At(site_tensor.ProductOn.Read(R), J, T, V),
															At(site_tensor.ProductOn.Read(R), J, U, V)))
													productsRestrict := d.Have(
														"the restriction extends to the products",
														"site_restriction(R, J, site_product(R, T, V), site_product(R, U, V))",
														By(
															R,
															onV,
															restricts,
															At(
																ctx.AtTypeVars(productRestrictionInLeftFactor, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
																ops,
																J,
																T,
																U,
																V)))
													d.Show(
														"the classes of the products are the products of the classes",
														By(
															R,
															onT,
															onU,
															onV,
															productsOn,
															productsRestrict,
															TensorClassProduct.At(ops, J, T, V),
															TensorClassProduct.At(ops, J, U, V),
															TensorClassOrder.At(ops, J, TV, UV)))
												}))))
								}))))
				}))
			a.Show(
				"every class is the class of a tensor on the sites",
				Simp(Fwd(ForallInQuotientOnTriple.Inst[SiteTensor[A, B]]())),
				Derive(func(b *Argument) {
					x := b.FixAs[SiteTensor[A, B]]("x")
					y := b.FixAs[SiteTensor[A, B]]("y")
					z := b.FixAs[SiteTensor[A, B]]("z")
					members := b.Assume()
					onSites := b.Have(
						"the three tensors lie on the sites",
						"site_tensor_on(R, J, x) ∧ site_tensor_on(R, J, y) ∧ site_tensor_on(R, J, z)",
						BySets(members))
					b.Show(
						"the laws hold at the classes of the three tensors",
						By(onSites, perRepresentative.At(x, y, z)))
				}))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F field.FieldFact[on.F],
			J *Expr[Set[B]],
			finiteJ, nonempty, twoSites Fact,
		) {
			ops := a.TermAs[RingOps[A]]("field_ring(F)")
			fieldOps := a.TermAs[FieldOps[A]]("F")
			ring := a.Have(
				"the field operations give a commutative ring",
				"comm_ring_on(field_ring(F))",
				By(F, At(field.RingOn.Inst[A](), fieldOps)))
			sumMonoid := a.Have(
				"the classes form a commutative monoid under the sum",
				"comm_monoid_on(«tensorClasses»(field_ring(F), J), "+
					"    «classSum»(field_ring(F), J), "+
					"    «zeroClass»(field_ring(F), J))",
				By(
					ring,
					finiteJ,
					nonempty,
					At(ctx.AtTypeVars(tensorClassSumMonoid, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J)))
			productMonoid := a.Have(
				"the classes form a commutative monoid under the product",
				"comm_monoid_on(«tensorClasses»(field_ring(F), J), "+
					"    «classProduct»(field_ring(F), J), "+
					"    «unitClass»(field_ring(F), J))",
				By(ring, finiteJ, TensorClassProductMonoid.At(ops, J)))
			atEachTensor := a.Have(
				"the laws for one class hold at the class of each tensor",
				Statement{
					Binders:    "∀T:site_tensor(A, B).",
					Hypotheses: []string{"site_tensor_on(field_ring(F), J, T)"},
					Conclusion: "«classProduct»(field_ring(F), " +
						"    J, " +
						"    «restrictionClass»(field_ring(F), J, T), " +
						"    «zeroClass»(field_ring(F), J)) = " +
						"«zeroClass»(field_ring(F), J) ∧ " +
						"«classOrder»(field_ring(F), " +
						"    J, " +
						"    «restrictionClass»(field_ring(F), J, T), " +
						"    «restrictionClass»(field_ring(F), J, T)) ∧ " +
						"(«restrictionClass»(field_ring(F), J, T) ≠ «zeroClass»(field_ring(F), J) ⇒ " +
						"    «classOrder»(field_ring(F), " +
						"        J, " +
						"        «unitClass»(field_ring(F), J), " +
						"        «restrictionClass»(field_ring(F), J, T))) ∧ " +
						"(∃n:num. " +
						"    «classOrder»(field_ring(F), " +
						"        J, " +
						"        «restrictionClass»(field_ring(F), J, T), " +
						"        «numeralClass»(field_ring(F), J, n)))",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[SiteTensor[A, B]]("T")
					onT := b.Assume()
					b.Show(
						"apply the laws for one class",
						By(
							F,
							finiteJ,
							nonempty,
							onT,
							At(
								ctx.AtTypeVars(classOrderUnaryLaws, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), fieldOps, J, T)))
				}))
			oneClass := a.Have(
				"the laws for one class",
				Statement{
					Binders:    "∀X:set(site_tensor(A, B)).",
					Hypotheses: []string{"X ∈ «tensorClasses»(field_ring(F), J)"},
					Conclusion: "«classProduct»(field_ring(F), J, X, «zeroClass»(field_ring(F), J)) = " +
						"«zeroClass»(field_ring(F), J) ∧ " +
						"«classOrder»(field_ring(F), J, X, X) ∧ " +
						"(X ≠ «zeroClass»(field_ring(F), J) ⇒ " +
						"    «classOrder»(field_ring(F), J, «unitClass»(field_ring(F), J), X)) ∧ " +
						"(∃n:num. «classOrder»(field_ring(F), J, X, «numeralClass»(field_ring(F), J, n)))",
				},
				Simp(Fwd(equivalence.ForallInQuotientOn.Inst[SiteTensor[A, B]]())),
				Derive(func(b *Argument) {
					x := b.FixAs[SiteTensor[A, B]]("x")
					member := b.Assume()
					onSites := b.Have(
						"the tensor lies on the sites",
						"site_tensor_on(field_ring(F), J, x)",
						BySets(member))
					b.Show(
						"the laws hold at the class of the tensor",
						By(onSites, atEachTensor.At(x)))
				}))
			threeClasses := a.Have(
				"the laws for three classes",
				Statement{
					Binders: "∀X Y Z:set(site_tensor(A, B)).",
					Hypotheses: []string{
						"X ∈ «tensorClasses»(field_ring(F), J)",
						"Y ∈ «tensorClasses»(field_ring(F), J)",
						"Z ∈ «tensorClasses»(field_ring(F), J)",
					},
					Conclusion: "«classProduct»(field_ring(F), J, X, «classSum»(field_ring(F), J, Y, Z)) = " +
						"«classSum»(field_ring(F), " +
						"    J, " +
						"    «classProduct»(field_ring(F), J, X, Y), " +
						"    «classProduct»(field_ring(F), J, X, Z)) ∧ " +
						"«classOrder»(field_ring(F), J, X, «classSum»(field_ring(F), J, X, Y)) ∧ " +
						"(«classOrder»(field_ring(F), J, X, Y) ∧ «classOrder»(field_ring(F), J, Y, Z) ⇒ " +
						"    «classOrder»(field_ring(F), J, X, Z)) ∧ " +
						"(«classOrder»(field_ring(F), J, X, Y) ⇒ " +
						"    «classOrder»(field_ring(F), " +
						"        J, " +
						"        «classSum»(field_ring(F), J, X, Z), " +
						"        «classSum»(field_ring(F), J, Y, Z)) ∧ " +
						"    «classOrder»(field_ring(F), " +
						"        J, " +
						"        «classProduct»(field_ring(F), J, X, Z), " +
						"        «classProduct»(field_ring(F), J, Y, Z)))",
				},
				Derive(func(b *Argument) {
					X := b.FixAs[Set[SiteTensor[A, B]]]("X")
					Y := b.FixAs[Set[SiteTensor[A, B]]]("Y")
					Z := b.FixAs[Set[SiteTensor[A, B]]]("Z")
					classes := b.Assume()
					b.Show(
						"apply the laws for three classes",
						By(
							ring,
							finiteJ,
							nonempty,
							classes,
							At(
								ctx.AtTypeVars(classOrderThreeTensorLaws, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								ops,
								J,
								X,
								Y,
								Z)))
				}))
			numerals := a.Have(
				"numeral classes are ordered as their numbers",
				"∀i j:num. "+
					"    «classOrder»(field_ring(F), "+
					"        J, "+
					"        «numeralClass»(field_ring(F), J, i), "+
					"        «numeralClass»(field_ring(F), J, j)) ⇔ "+
					"    i ≤ j",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					numeralAsDiagonal := At(
						TensorNumeralClassDiagonal.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J)
					diagonalsOn := b.Have(
						"the two standard diagonals lie on the sites",
						"site_tensor_on(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(i))) ∧ "+
							"site_tensor_on(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(j)))",
						By(
							finiteJ,
							nonempty,
							set_order.SubsetRefl.Inst[B]().At(J),
							At(site_tensor.NumberLabelsCard, i),
							At(site_tensor.NumberLabelsCard, j),
							At(site_tensor.DiagonalOn.Read(ring), J, J, b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(i)")),
							At(site_tensor.DiagonalOn.Read(ring), J, J, b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(j)"))))
					numeralI := b.Have(
						"the numeral class of i is the class of the diagonal with i labels",
						"«numeralClass»(field_ring(F), J, i) = "+
							"«restrictionClass»(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(i)))",
						By(ring, finiteJ, nonempty, numeralAsDiagonal))
					numeralJ := b.Have(
						"the numeral class of j is the class of the diagonal with j labels",
						"«numeralClass»(field_ring(F), J, j) = "+
							"«restrictionClass»(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(j)))",
						By(ring, finiteJ, nonempty, numeralAsDiagonal))
					byDiagonals := b.Have(
						"so the classes compare as the diagonals do",
						"«classOrder»(field_ring(F), "+
							"    J, "+
							"    «restrictionClass»(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(i))), "+
							"    «restrictionClass»(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(j)))) ⇔ "+
							"site_restriction(field_ring(F), "+
							"    J, "+
							"    site_diagonal(field_ring(F), J, number_labels(i)), "+
							"    site_diagonal(field_ring(F), J, number_labels(j)))",
						By(
							diagonalsOn,
							TensorClassOrder.At(
								ops,
								J,
								b.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(i))"),
								b.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(j))"))))
					b.Show(
						"standard diagonals are ordered by their numbers of labels",
						numeralI.Rw(),
						numeralJ.Rw(),
						By(ring, finiteJ, nonempty, F, twoSites, byDiagonals, StandardDiagonalOrder.At(fieldOps, J, i, j)))
				}))
			a.Show(
				"the class order is a Strassen order",
				Simp(Fwd(strassen_preorder.StrassenOrderOn)),
				By(threeClasses, oneClass, numerals, productMonoid, sumMonoid))
		})
	}),
})}

// TensorClassCharacterSpectrumPoint — over a commutative ring, on a finite nonempty set of sites, a
// character of the Strassen order of the restriction classes, read at the class of each tensor on the
// sites and as zero off them, is a point of the normalized spectrum: the character is nonnegative,
// one at the unit, additive, multiplicative and monotone on classes, and the classes carry the sum,
// product and restriction of the tensors.
var TensorClassCharacterSpectrumPoint = tensorClassCharacterSpectrumPointThm{family.Add(registry.ProofEntry{
	Name: "TensorClassCharacterSpectrumPoint",
	Key:  "prop_71376eabfcbaafb5",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀f:(set(site_tensor(A, B)) → real).",
		Hypotheses: []string{
			"finite(J)",
			"J ≠ ∅",
			"strassen_character(«tensorOrder»(R, J), f)",
		},
		Conclusion: "(λS:site_tensor(A, B). " +
			"    COND(site_tensor_on(R, J, S), f(«restrictionClass»(R, J, S)), &0)) ∈ " +
			"compact_spectrum(R, J)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		f *Arrow[Set[SiteTensor[A, B]], Real],
		finiteJ, nonempty, character Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		record := a.TermAs[strassen_preorder.StrassenOps[Set[SiteTensor[A, B]]]]("«tensorOrder»(R, J)")
		_, priceDefinition := a.LetAs[Fun[SiteTensor[A, B], Real]](
			"price", "λS:site_tensor(A, B). COND(site_tensor_on(R, J, S), f(«restrictionClass»(R, J, S)), &0)")
		priceValues := a.Have(
			"the price reads the character at the class on the sites, and vanishes off them",
			"∀T:site_tensor(A, B). "+
				"    (site_tensor_on(R, J, T) ⇒ price(T) = f(«restrictionClass»(R, J, T))) ∧ "+
				"    (¬site_tensor_on(R, J, T) ⇒ price(T) = &0)",
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("T")
				b.Show(
					"unfold the price",
					priceDefinition.Rw(),
					By(priceDefinition))
			}))
		unitValue := a.Have(
			"the character is one at the unit class",
			"f(«unitClass»(R, J)) = &1",
			By(character, strassen_preorder.StrassenCharacterDef.At(record, f)))
		classLaws := a.Have(
			"on classes the character is nonnegative, additive, multiplicative and monotone",
			Statement{
				Binders:    "∀C D:set(site_tensor(A, B)).",
				Hypotheses: []string{"C ∈ «tensorClasses»(R, J)", "D ∈ «tensorClasses»(R, J)"},
				Conclusion: "&0 ≤ f(C) ∧ " +
					"f(«classSum»(R, J, C, D)) = f(C) + f(D) ∧ " +
					"f(«classProduct»(R, J, C, D)) = f(C) * f(D) ∧ " +
					"(«classOrder»(R, J, C, D) ⇒ f(C) ≤ f(D))",
			},
			By(character, strassen_preorder.StrassenCharacterDef.At(record, f)))
		spectral := a.Have(
			"the price is an asymptotic spectral point",
			"asymptotic_spectrum(R, J, price)",
			Simp(Fwd(asymptotic_spectrum.AsymptoticSpectrumDef)),
			SplitConjAll(
				Case(
					"the price is nonnegative on the sites",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						onT := b.Assume()
						classT := b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)")
						b.Show(
							"the character is nonnegative at the class",
							By(onT, priceValues.At(T), TensorClassInQuotient.At(ops, J, T), classLaws.At(classT, classT)))
					})),
				Case(
					"the price of the unit tensor is one",
					Derive(func(b *Argument) {
						unitOn := b.Have(
							"the unit tensor lies on the sites",
							"site_tensor_on(R, J, site_unit(R))",
							By(finiteJ, At(site_tensor.UnitOn.Read(R), J)))
						b.Show(
							"the character is one at the unit class",
							By(unitOn, priceValues.At(a.TermAs[SiteTensor[A, B]]("site_unit(R)")), unitValue))
					})),
				Case(
					"the price is monotone under restriction",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						restricts := b.Assume()
						onBoth := b.Have(
							"both tensors lie on the sites",
							"site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U)",
							By(
								restricts,
								At(site_tensor.RestrictionOn.Read(R), J, T, U),
								site_tensor.SiteRestrictionDef.At(ops, J, T, U)))
						classesOrdered := b.Have(
							"so their classes are ordered",
							"«classOrder»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U))",
							By(onBoth, restricts, TensorClassOrder.At(ops, J, T, U)))
						b.Show(
							"the character is monotone on the classes",
							By(
								onBoth,
								classesOrdered,
								priceValues.At(T),
								priceValues.At(U),
								TensorClassInQuotient.At(ops, J, T),
								TensorClassInQuotient.At(ops, J, U),
								classLaws.At(
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)"),
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)"))))
					})),
				Case(
					"the price is multiplicative",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						onBoth := b.Assume()
						productOn := b.Have(
							"the product lies on the sites",
							"site_tensor_on(R, J, site_product(R, T, U))",
							By(onBoth, At(site_tensor.ProductOn.Read(R), J, T, U)))
						productClass := b.Have(
							"the class of the product is the product of the classes",
							"«classProduct»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) = "+
								"«restrictionClass»(R, J, site_product(R, T, U))",
							By(R, onBoth, TensorClassProduct.At(ops, J, T, U)))
						b.Show(
							"the character is multiplicative on the classes",
							By(
								onBoth,
								productOn,
								priceValues.At(T),
								priceValues.At(U),
								priceValues.At(b.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")),
								TensorClassInQuotient.At(ops, J, T),
								TensorClassInQuotient.At(ops, J, U),
								classLaws.At(
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)"),
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)")),
								productClass))
					})),
				Case(
					"the price is additive",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						onBoth := b.Assume()
						sumOn := b.Have(
							"the direct sum lies on the sites",
							"site_tensor_on(R, J, site_direct_sum(R, J, T, U))",
							By(onBoth, At(site_tensor.DirectSumOn.Read(R), J, T, U)))
						sumClass := b.Have(
							"the class of the sum is the sum of the classes",
							"«classSum»(R, J, «restrictionClass»(R, J, T), «restrictionClass»(R, J, U)) = "+
								"«restrictionClass»(R, J, site_direct_sum(R, J, T, U))",
							By(R, nonempty, onBoth, TensorClassSum.At(ops, J, T, U)))
						b.Show(
							"the character is additive on the classes",
							By(
								onBoth,
								sumOn,
								priceValues.At(T),
								priceValues.At(U),
								priceValues.At(b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")),
								TensorClassInQuotient.At(ops, J, T),
								TensorClassInQuotient.At(ops, J, U),
								classLaws.At(
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)"),
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)")),
								sumClass))
					}))))
		a.Show(
			"an asymptotic spectral point vanishing off the sites is a normalized spectral point",
			Simp(Fwd(CompactSpectrumDef)),
			BySets(spectral, priceValues))
	}),
})}
