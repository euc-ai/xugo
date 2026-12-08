// divisor_pair_image.go — a chart automorphism of a curve over the line
// carries the pair of a divisor to the pair of the divisor carried along it.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// DivisorPairImage — a chart automorphism f of a curve over the line carries
// the pair of a divisor D to the pair of the divisor E carried along it, E
// being supported on the transports of the points of D's support with the
// same multiplicities: the pair of each is the product over its support of
// the powers of the points' pairs (DivisorLatticeProduct), the product over
// E's support is the product over D's of the transported powers, f being
// one-to-one on pairs in the field, and the transport is an automorphism of
// the group of invertible pairs (ChartAutomorphismAction), which carries a
// product of powers to the product of the powers of the images.
var DivisorPairImage = divisorPairImageThm{family.Add(registry.ProofEntry{
	Name: "DivisorPairImage",
	Key:  "prop_ccdc98f04e557266",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀f:(A → A). " +
			"∀D E:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"chart_automorphism(L, A₀, A₁, A₀₁, f)",
			"curve_divisor(field_ring(L), k, A₀, A₁, A₀₁, D)",
			"fun_support(int_of_num(0), E) = image(lattice_pair_image(f), fun_support(int_of_num(0), D))",
			"∀P:prod(set(A), set(A)). P ∈ fun_support(int_of_num(0), D) ⇒ E(lattice_pair_image(f, P)) = D(P)",
		},
		Conclusion: "curve_divisor_pair(field_ring(L), A₀, A₁, A₀₁, E) = " +
			"lattice_pair_image(f, curve_divisor_pair(field_ring(L), A₀, A₁, A₀₁, D))",
		Abbrev: Abbrev{
			// The invertible pairs over the charts, their product, and their group.
			{Name: "invertibleOver", Text: "invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "pairProduct", Text: "lattice_pair_mul(field_ring(L), A₀, A₁)"},
			{Name: "invertibleGroup", Text: "invertible_pair_group(field_ring(L), A₀, A₁, A₀₁)"},
			// The factor of a point in the pair of a divisor: its pair to the power minus the multiplicity.
			{Name: "pointFactor", Text: "λX:prod(set(A), set(A)). λi:int. " +
				"    COND(&0 ≤ i, " +
				"        monoid_pow(«pairProduct», " +
				"            (A₀, A₁), " +
				"            lattice_pair_inverse(field_ring(L), A₀, A₁, X), " +
				"            num_of_int(i)), " +
				"        monoid_pow(«pairProduct», (A₀, A₁), X, num_of_int(-i)))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		f *Arrow[A, A],
		D, E *Arrow[Prod[Set[A], Set[A]], Int],
		curve, automorphism, divisor, support, values Fact,
	) {
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		transport := a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]]("lattice_pair_image(f)")
		supportD := a.TermAs[Set[Prod[Set[A], Set[A]]]]("fun_support(int_of_num(0), D)")
		pairGroup := a.TermAs[group.GroupOps[Prod[Set[A], Set[A]]]]("«invertibleGroup»")
		data := a.Conjuncts(
			GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
			"the overlap lies in the field",
			"the charts and their overlap are a biaffine datum",
			"k is a subfield",
			"the structure pair is a lattice pair",
			"its ambient is the overlap",
			"the structure pair is invertible",
			"the constants form a field under L's operations",
			"the constants lie in both charts")
		monoid := a.Have(
			"the invertible pairs are a commutative monoid under the product, the structure pair its unit",
			"comm_monoid_on({N:prod(set(A), set(A)) | «invertibleOver»(N)}, «pairProduct», (A₀, A₁))",
			By(data[0], data[1], invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))
		action := a.Conjuncts(
			GroupPremises(
				curve, automorphism, ChartAutomorphismAction.Read(L).At(k, A0, A1, A01, t, f)),
			"the transport is an automorphism of the group of invertible pairs",
			"of the classes",
			"of the classes of degree zero",
			"and keeps invertible pairs, degrees and classes")
		hom := a.Have(
			"so it is a homomorphism of the group of invertible pairs",
			"group_homomorphism(«invertibleGroup», «invertibleGroup», lattice_pair_image(f))",
			By(action[0], group_homomorphism.IsomorphismHomomorphism.At(pairGroup, pairGroup, transport)))
		points := a.Have(
			"the support of D is a finite set of invertible pairs, regular points being invertible",
			"finite(fun_support(int_of_num(0), D)) ∧ "+
				"(∀P:prod(set(A), set(A)). D(P) ≠ &0 ⇒ «invertibleOver»(P))",
			By(
				divisor,
				CurveDivisorDef.At(ring, k, A0, A1, A01, D),
				lattice_pair_twist.BiaffineRegularPointDef))
		finiteE := a.Have(
			"the support of E, the transport of D's support, is finite",
			"finite(fun_support(int_of_num(0), E))",
			By(Normalized, support, points, finite_set.FiniteImage.At(transport, supportD)))
		invertibleE := a.Have(
			"and made of invertible pairs, the transports of invertible pairs",
			"∀Q:prod(set(A), set(A)). E(Q) ≠ &0 ⇒ «invertibleOver»(Q)",
			BySets(support, points, action[3], functions.FunSupportDef))
		fieldPairs := a.Have(
			"the transport is one-to-one on the pairs of subsets "+
				"of the field, among which lies the support of D",
			"injective_on({N:prod(set(A), set(A)) | fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier}, "+
				"    lattice_pair_image(f)) ∧ "+
				"fun_support(int_of_num(0), D) ⊆ "+
				"{N:prod(set(A), set(A)) | fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier}",
			BySets(
				points,
				automorphism,
				invertible_lattice_pair.ChartAutomorphismParts.Read(automorphism),
				invertible_lattice_pair.LatticePairImageInjective.At(f, a.TermAs[Set[A]]("L.carrier")),
				At(Read(invertible_lattice_pair.InvertibleChartsInField, L), A0, A1, A01)))
		injective := a.Have(
			"so it is one-to-one on the support of D",
			"injective_on(fun_support(int_of_num(0), D), lattice_pair_image(f))",
			By(
				fieldPairs,
				functions.InjectiveOnSubset.At(
					transport,
					supportD,
					a.TermAs[Set[Prod[Set[A], Set[A]]]](
						"{N:prod(set(A), set(A)) | fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier}"))))
		powers := a.Have(
			"a power of an invertible pair is invertible",
			"∀X:prod(set(A), set(A)). ∀i:int. «invertibleOver»(X) ⇒ «invertibleOver»(«pointFactor»(X, i))",
			Derive(func(b *Argument) {
				X := b.FixAs[Prod[Set[A], Set[A]]]("X")
				b.Fix("i")
				invertible := b.Assume()
				inverse := b.Conjuncts(
					GroupPremises(
						data[0],
						data[1],
						invertible,
						invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, X)),
					"its inverse is invertible",
					"and inverse to it",
					"with inverse the pair")
				b.Show(
					"the powers of an invertible pair and of its inverse are invertible",
					By(invertible, inverse[0], comm_monoid.PowIn.Read(monoid)))
			}))
		factorsIn := a.Have(
			"the factors of the points of D's support, and of their transports, are invertible",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ fun_support(int_of_num(0), D)"},
				Conclusion: "«invertibleOver»(«pointFactor»(P, D(P))) ∧ " +
					"«invertibleOver»(«pointFactor»(lattice_pair_image(f, P), E(lattice_pair_image(f, P))))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				point := b.Assume()
				transported := b.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(f, P)")
				b.Show(
					"P is invertible, so is its transport, and so are their powers",
					By(
						point,
						points,
						functions.FunSupportDef,
						action[3].At(P),
						powers.At(P, b.TermAs[Int]("D(P)")),
						powers.At(transported, b.TermAs[Int]("E(lattice_pair_image(f, P))"))))
			}))
		productD := a.Conjuncts(
			GroupPremises(curve, points, DivisorLatticeProduct.Read(L).At(k, A0, A1, A01, t, D)),
			"the pair of D is invertible",
			"and the product of the powers over its support")
		productE := a.Conjuncts(
			GroupPremises(
				curve, finiteE, invertibleE, DivisorLatticeProduct.Read(L).At(k, A0, A1, A01, t, E)),
			"the pair of E is invertible",
			"and the product of the powers over its support")
		reindexed := a.Have(
			"the product over the support of E is the product over the support of D of the transported factors",
			"module_sum(«pairProduct», "+
				"    (A₀, A₁), "+
				"    fun_support(int_of_num(0), E), "+
				"    λQ:prod(set(A), set(A)). «pointFactor»(Q, E(Q))) = "+
				"module_sum(«pairProduct», "+
				"    (A₀, A₁), "+
				"    fun_support(int_of_num(0), D), "+
				"    λP:prod(set(A), set(A)). "+
				"        «pointFactor»(lattice_pair_image(f, P), E(lattice_pair_image(f, P))))",
			By(
				support,
				points,
				injective,
				factorsIn,
				functions.FunSupportDef,
				finite_sum.ModuleSumImage.Read(monoid).AsFact().At(
					supportD,
					transport,
					a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]](
						"λQ:prod(set(A), set(A)). «pointFactor»(Q, E(Q))"))))
		carried := a.Have(
			"the transport of the product over the support of "+
				"D is the product of the transports of its factors",
			"lattice_pair_image(f, "+
				"    module_sum(«pairProduct», "+
				"        (A₀, A₁), "+
				"        fun_support(int_of_num(0), D), "+
				"        λP:prod(set(A), set(A)). «pointFactor»(P, D(P)))) = "+
				"module_sum(«pairProduct», "+
				"    (A₀, A₁), "+
				"    fun_support(int_of_num(0), D), "+
				"    λP:prod(set(A), set(A)). lattice_pair_image(f, «pointFactor»(P, D(P))))",
			By(
				points,
				factorsIn,
				functions.FunSupportDef,
				group_homomorphism.MapOne.Read(hom),
				group_homomorphism.MapMul.Read(hom),
				invertible_lattice_pair.InvertiblePairGroupDef,
				finite_sum.ModuleSumMonoidHomomorphism.Read(monoid).AsFact().At(
					a.TermAs[Fun2[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]]("«pairProduct»"),
					a.TermAs[Prod[Set[A], Set[A]]]("(A₀, A₁)"),
					transport,
					supportD,
					a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]](
						"λP:prod(set(A), set(A)). «pointFactor»(P, D(P))"))))
		factors := a.Have(
			"the transport of the factor of a point is the factor of its transport, at the same multiplicity",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ fun_support(int_of_num(0), D)"},
				Conclusion: "lattice_pair_image(f, «pointFactor»(P, D(P))) = " +
					"«pointFactor»(lattice_pair_image(f, P), E(lattice_pair_image(f, P)))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				point := b.Assume()
				inverseP := b.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_inverse(field_ring(L), A₀, A₁, P)")
				at := b.Have(
					"E has D's multiplicity at the transport of P, and P and its inverse are invertible",
					"E(lattice_pair_image(f, P)) = D(P) ∧ "+
						"«invertibleOver»(P) ∧ "+
						"«invertibleOver»(lattice_pair_inverse(field_ring(L), A₀, A₁, P))",
					By(
						point,
						points,
						values.At(P),
						functions.FunSupportDef,
						data[0],
						data[1],
						invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, P)))
				b.Show(
					"the transport keeps powers and inverses of invertible pairs",
					By(
						at,
						invertible_lattice_pair.InvertiblePairGroupDef,
						group_homomorphism.MapPow.Read(hom).AsFact().At(inverseP, b.TermAs[Nat]("num_of_int(D(P))")),
						group_homomorphism.MapPow.Read(hom).AsFact().At(P, b.TermAs[Nat]("num_of_int(-D(P))")),
						group_homomorphism.MapInv.Read(hom).AsFact().At(P)))
			}))
		a.Show(
			"both are the product over the support of D of the transported factors",
			By(
				productD[1],
				productE[1],
				reindexed,
				carried,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Fun2[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]]("«pairProduct»"),
					a.TermAs[Prod[Set[A], Set[A]]]("(A₀, A₁)"),
					supportD,
					a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]](
						"λP:prod(set(A), set(A)). lattice_pair_image(f, «pointFactor»(P, D(P)))"),
					a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]](
						"λP:prod(set(A), set(A)). «pointFactor»(lattice_pair_image(f, P), E(lattice_pair_image(f, P)))")),
				factors))
	}),
})}
