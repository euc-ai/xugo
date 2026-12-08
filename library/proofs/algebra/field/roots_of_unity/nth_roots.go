// nth_roots.go — the n-th roots of unity and the polynomial xⁿ − 1. In a
// field of characteristic zero an n-th root of unity is algebraic over ℚ, its
// minimal polynomial dividing xⁿ − 1. An element of a field of positive
// order n is a unit and an n-th root of unity; xⁿ − 1 splits in a field
// holding such an element ζ, and the elements of order n there are the φ(n)
// powers ζᵏ with k < n prime to n.

package roots_of_unity

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/totient"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// RootOfUnityMinimalPolynomial — an n-th root of unity z in a field of
// characteristic zero, n positive, is algebraic over ℚ and its minimal
// polynomial over ℚ divides xⁿ − 1: z is a root of xⁿ − 1, monic with integer
// coefficients, so nonzero over ℚ.
var RootOfUnityMinimalPolynomial = rootOfUnityMinimalPolynomialThm{family.Add(registry.ProofEntry{
	Name: "RootOfUnityMinimalPolynomial",
	Key:  "prop_f504eed8aa23807d",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀z:A. ∀n:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"z ∈ L.carrier",
			"0 < n",
			"monoid_pow(L.mul, L.one, z, n) = L.one",
		},
		Conclusion: "algebraic_over(L, rational_image(L), z) ∧ " +
			"polynomial_divides(restrict_ring(field_ring(L), rational_image(L)), " +
			"    minimal_polynomial(L, rational_image(L), z), " +
			"    «xⁿ−1»)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		z *Expr[A],
		n *Expr[Nat],
		characteristic, zIn, positive, root Fact,
	) {
		zm := a.MemberOf[on.L](z, zIn)
		powerMinusOne := a.Conjuncts(
			GroupPremises(
				field.OneNotZeroOn.Read(L),
				positive,
				separable_polynomial.PowerMinusOneMonic.Read(field.RingOn.Read(L)).At(n)),
			"xⁿ − 1 has integer coefficients",
			"it is monic",
			"of degree n")
		atZ := a.Have(
			"z is a root of xⁿ − 1",
			"polynomial_eval(«xⁿ−1», z) = L.zero",
			By(root, separable_polynomial.PowerMinusOneRoot.Read(field.RingOn.Read(L)).At(n, zm)))
		rational := a.Have(
			"ℚ is a subfield of L, over which xⁿ − 1 lies, its integer coefficients being rational",
			"subfield(L, rational_image(L)) ∧ polynomial_over(rational_image(L), «xⁿ−1»)",
			By(
				characteristic,
				powerMinusOne[0],
				characteristic_zero.RationalEmbedding.Read(L),
				int_lattice.IntegerRationalImagesStructure.Read(L),
				polynomial.PolynomialOverMono))
		algebraic := a.Have(
			"so z is algebraic over ℚ, a root of the nonzero xⁿ − 1",
			"algebraic_over(L, rational_image(L), z)",
			By(
				atZ,
				rational,
				powerMinusOne[1],
				powerMinusOne[2],
				field.OneNotZeroOn.Read(L),
				polynomial.PolynomialMonicDef,
				vec_space.VecZeroDef,
				algebraic_element.AlgebraicOverDef))
		a.Show(
			"and its minimal polynomial over ℚ divides xⁿ − 1",
			By(
				algebraic,
				rational,
				zm,
				atZ,
				algebraic_element.MinimalPolynomialDivides.Read(L).At(
					a.TermAs[Set[A]]("rational_image(L)"),
					zm,
					a.TermAs[Fun[Nat, A]]("«xⁿ−1»"))))
	}),
})}

// PositiveOrderRootOfUnity — an element ζ of a field L of positive
// multiplicative order n is a unit and an n-th root of unity: ζ to its order
// is one, and ζ · ζⁿ⁻¹ = 1 keeps ζ away from zero.
var PositiveOrderRootOfUnity = positiveOrderRootOfUnityThm{family.Add(registry.ProofEntry{
	Name: "PositiveOrderRootOfUnity",
	Key:  "prop_82d1e8c8466f07e5",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀ζ:A. ∀n:num.",
		Hypotheses: []string{
			"ζ ∈ L.carrier",
			"0 < n",
			"group_element_order(field_units(L), ζ) = n",
		},
		Conclusion: "ζ ∈ field_units(L).carrier ∧ monoid_pow(L.mul, L.one, ζ, n) = L.one",
	}, func(a *Argument, L field.FieldFact[on.L], ζ *Expr[A], n *Expr[Nat], ζIn, positive, order Fact) {
		ζm := a.MemberOf[on.L](ζ, ζIn)
		powers := comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))
		root := a.Have(
			"ζ to its order is one",
			"monoid_pow(L.mul, L.one, ζ, n) = L.one",
			By(
				order,
				cyclic_group.PowOrderIsOne.At(a.TermAs[group.GroupOps[A]]("field_units(L)"), ζ),
				field.FieldUnitsDef))
		m, successor := a.ObtainAs[Nat](
			"n, being positive, is a successor",
			"∃m:num. n = suc(m)",
			Witness(a.TermAs[Nat]("n - 1")),
			ByArith(positive))
		nonzero := a.Have(
			"so ζ · ζᵐ = 1, and ζ is not zero",
			"ζ ≠ L.zero",
			ByArith(
				field.RingOn.Read(L),
				root,
				successor,
				ζm,
				comm_monoid.PowIn.Read(powers).At(ζm, m),
				comm_monoid.MonoidPowDef))
		a.Show(
			"a nonzero element of L is a unit",
			BySets(nonzero, ζm, root))
	}),
})}

// PowerMinusOneSplits — xⁿ − 1 splits in a field holding an element ζ of
// order n > 0: its n roots in L include the n distinct powers of ζ below n,
// so it has as many roots as its degree and is the product of x − a over
// them, a product of distinct linear factors.
var PowerMinusOneSplits = powerMinusOneSplitsThm{family.Add(registry.ProofEntry{
	Name: "PowerMinusOneSplits",
	Key:  "prop_53f566a81c111e83",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀ζ:A. ∀n:num.",
		Hypotheses: []string{
			"ζ ∈ L.carrier",
			"0 < n",
			"group_element_order(field_units(L), ζ) = n",
		},
		Conclusion: "polynomial_splits(field_ring(L), «xⁿ−1»)",
		Abbrev: Abbrev{
			{Name: "roots", Text: "polynomial_roots(L.carrier, «xⁿ−1»)"},
			{Name: "powers", Text: "image(λk:num. monoid_pow(L.mul, L.one, ζ, k), {k:num | k < n})"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], ζ *Expr[A], n *Expr[Nat], ζIn, positive, order Fact) {
		ring := field.RingOn.Read(L)
		domain := integral_domain.FieldIntegralDomain.Read(L)
		powersMonoid := comm_ring.MulMonoidOn.Read(ring)
		units := abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(L))
		ζm := a.MemberOf[on.L](ζ, ζIn)
		xn1 := a.TermAs[Fun[Nat, A]]("«xⁿ−1»")
		rootSet := a.TermAs[Set[A]]("«roots»")
		powerSet := a.TermAs[Set[A]]("«powers»")
		unit := a.Conjuncts(
			GroupPremises(positive, order, PositiveOrderRootOfUnity.Read(L).At(ζm, n)),
			"ζ is a unit",
			"ζ is an n-th root of unity")
		size := a.Have(
			"ζ has n distinct powers below its order",
			"has_size(«powers», n)",
			By(
				positive,
				order,
				unit[0],
				cyclic_group.CardCyclicSubgroup.Read(units).AsFact().At(ζ),
				cyclic_group.CyclicSubgroupPowersBelowOrder.Read(units).AsFact().At(ζ)))
		powersAreRoots := a.Have(
			"every power of ζ is an n-th root of unity, so a root of xⁿ − 1",
			"∀k:num. monoid_pow(L.mul, L.one, ζ, k) ∈ «roots»",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				ζkm := comm_monoid.PowIn.Read(powersMonoid).At(ζm, k)
				b.Show(
					"ζᵏ is again an n-th root of unity, so a root of xⁿ − 1",
					Simp(Fwd(polynomial_roots.PolynomialRootsDef)),
					By(
						ζkm,
						unit[1],
						comm_monoid.RootOfUnityPowOn.Read(powersMonoid).At(ζm, n, k),
						separable_polynomial.PowerMinusOneRoot.Read(ring).At(n, ζkm)))
			}))
		monic := a.Have(
			"xⁿ − 1 is a monic polynomial of degree n over L",
			"polynomial_over(L.carrier, «xⁿ−1») ∧ polynomial_monic(«xⁿ−1») ∧ polynomial_degree(«xⁿ−1») = n",
			By(
				positive,
				field.OneNotZeroOn.Read(L),
				separable_polynomial.PowerMinusOneMonic.Read(ring).At(n),
				polynomial.BasisVectorOver.Read(ring).At(n),
				polynomial.BasisVectorOver.Read(ring).At(a.TermAs[Nat]("0")),
				comm_ring.SubIn.Read(polynomial.PolynomialRingOn.Read(ring)).AsFact().At(
					a.TermAs[Fun[Nat, A]]("basis_vector(n)"),
					a.TermAs[Fun[Nat, A]]("basis_vector(0)"))))
		bound := a.Have(
			"so xⁿ − 1, nonzero, has finitely many roots in L, at most n",
			"finite(«roots») ∧ card(«roots») ≤ n",
			By(
				monic,
				polynomial.MonicNonzero.Read(domain).At(xn1),
				polynomial_roots.RootBound.Read(domain).At(xn1)))
		inclusion := a.Have(
			"the n powers of ζ below n are among them",
			"«powers» ⊆ «roots»",
			By(powersAreRoots, set_image.ImageSubsetIff))
		count := a.Have(
			"so xⁿ − 1 has exactly n roots in L",
			"has_size(«roots», n)",
			ByArith(
				size,
				inclusion,
				bound,
				cardinality.HasSizeDef.At(powerSet, n),
				cardinality.CardSubset.At(powerSet, rootSet),
				cardinality.HasSizeDef.At(rootSet, n)))
		a.Show(
			"a monic polynomial with as many roots as its degree splits",
			By(monic, count, separable_polynomial.MonicRootsSplits.Read(L).At(xn1)))
	}),
})}

// PrimitiveRootsArePowers — in a field holding an element ζ of order n > 0,
// the elements of order n are the powers ζᵏ with k below n and prime to n,
// and there are φ(n) of them: an element of order n is an n-th root of unity,
// so a power of ζ, and a power of ζ has order n exactly when its exponent is
// prime to n; the powers below the order are distinct.
var PrimitiveRootsArePowers = primitiveRootsArePowersThm{family.Add(registry.ProofEntry{
	Name: "PrimitiveRootsArePowers",
	Key:  "prop_902c4a1cd94fc90",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀ζ:A. ∀n:num.",
		Hypotheses: []string{
			"ζ ∈ L.carrier",
			"0 < n",
			"group_element_order(field_units(L), ζ) = n",
		},
		Conclusion: "«primitive» = image(λk:num. monoid_pow(L.mul, L.one, ζ, k), «coprime») ∧ " +
			"has_size(«primitive», totient(n))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "{z:A | z ∈ L.carrier ∧ group_element_order(field_units(L), z) = n}"},
			{Name: "coprime", Text: "{k:num | k < n ∧ nat_coprime(k, n)}"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], ζ *Expr[A], n *Expr[Nat], ζIn, positive, order Fact) {
		units := abelian_group.GroupOn.Read(field.FieldUnitsAbelianGroupOn.Read(L))
		powersMonoid := comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))
		ζm := a.MemberOf[on.L](ζ, ζIn)
		unit := a.Have(
			"ζ, of positive order, is a unit",
			"ζ ∈ field_units(L).carrier",
			By(ζm, positive, order, PositiveOrderRootOfUnity.Read(L).At(ζm, n)))
		powersOfζ := a.Have(
			"an element of order n is an n-th root of unity, so a power of ζ below n",
			Statement{
				Binders: "∀z:A.",
				Hypotheses: []string{
					"z ∈ L.carrier",
					"group_element_order(field_units(L), z) = n",
				},
				Conclusion: "∃j:num. j < n ∧ z = monoid_pow(L.mul, L.one, ζ, j)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				zOrder := b.Conjuncts(
					b.Assume(),
					"z lies in L",
					"z has order n")
				zm := b.MemberOf[on.L](z, zOrder[0])
				b.Show(
					"z is an n-th root of unity, and the n-th roots of unity are the powers of ζ",
					By(
						unit,
						order,
						positive,
						zOrder[1],
						PositiveOrderRootOfUnity.Read(L).At(zm, n),
						RootOfUnityIsPower.Read(L).At(ζ, zm, n)))
			}))
		equation := a.Have(
			"a power ζᵏ has order n exactly when k is prime to n",
			"«primitive» = image(λk:num. monoid_pow(L.mul, L.one, ζ, k), «coprime»)",
			BySets(
				powersOfζ,
				positive,
				order,
				unit,
				cyclic_group.OrderOfPowerCoprime.Read(units).AsFact().At(ζ),
				comm_monoid.PowIn.Read(powersMonoid).AsFact().At(ζ)))
		below := a.Have(
			"those exponents are below n",
			"«coprime» ⊆ {k:num | k < n}",
			BySets())
		distinct := a.Have(
			"so their powers are distinct, as all the powers of ζ below its order are",
			"injective_on(«coprime», λk:num. monoid_pow(L.mul, L.one, ζ, k))",
			By(
				below,
				order,
				unit,
				cyclic_group.PowersBelowOrderInjective.Read(units).AsFact().At(ζ),
				functions.InjectiveOnSubset.At(
					a.TermAs[Fun[Nat, A]]("λk:num. monoid_pow(L.mul, L.one, ζ, k)"),
					a.TermAs[Set[Nat]]("«coprime»"),
					a.TermAs[Set[Nat]]("{k:num | k < n}"))))
		a.Show(
			"so they are as many as the residues below n prime to n: φ(n)",
			equation.Rw(),
			By(distinct, cardinality.HasSizeImageInj, totient.TotientHasSize.At(n)))
	}),
})}

// RootsOfUnityCyclic — in an algebraically closed field where n·1 ≠ 0 the
// n-th roots of unity number exactly n and form a cyclic group: xⁿ − 1 is
// separable there and splits, so it has n distinct roots, and these are the
// n-torsion of the units, a finite subgroup of the units, which is cyclic.
var RootsOfUnityCyclic = rootsOfUnityCyclicThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityCyclic",
	Key:  "prop_3a765fef90f0bda9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"monoid_pow(M.add, M.zero, M.one, n) ≠ M.zero",
		},
		Conclusion: "has_size(«roots», n) ∧ cyclic_group(restrict_group(field_units(M), «roots»))",
		Abbrev: Abbrev{
			{Name: "roots", Text: "{u:A | u ∈ M.carrier ∧ monoid_pow(M.mul, M.one, u, n) = M.one}"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], n *Expr[Nat], closed, characteristic Fact) {
		ring := field.RingOn.Read(M)
		xn1 := a.TermAs[Fun[Nat, A]]("«xⁿ−1»")
		rootSet := a.TermAs[Set[A]]("«roots»")
		positive := a.Have(
			"n is positive, since 0·1 = 0",
			"0 < n",
			By(characteristic, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero.At(n)))
		monic := a.Have(
			"xⁿ − 1 is a monic polynomial of degree n over M",
			"polynomial_over(M.carrier, «xⁿ−1») ∧ polynomial_monic(«xⁿ−1») ∧ polynomial_degree(«xⁿ−1») = n",
			By(
				positive,
				field.OneNotZeroOn.Read(M),
				separable_polynomial.PowerMinusOneMonic.Read(ring).At(n),
				polynomial.BasisVectorOver.Read(ring).At(n),
				polynomial.BasisVectorOver.Read(ring).At(a.TermAs[Nat]("0")),
				comm_ring.SubIn.Read(polynomial.PolynomialRingOn.Read(ring)).AsFact().At(
					a.TermAs[Fun[Nat, A]]("basis_vector(n)"),
					a.TermAs[Fun[Nat, A]]("basis_vector(0)"))))
		roots := a.Have(
			"the roots of xⁿ − 1 are the n-th roots of unity",
			"polynomial_roots(M.carrier, «xⁿ−1») = «roots»",
			BySets(polynomial_roots.PolynomialRootsDef, separable_polynomial.PowerMinusOneRoot.Read(ring)))
		count := a.Have(
			"separable and split, xⁿ − 1 has n distinct roots",
			"has_size(«roots», n)",
			By(
				closed,
				characteristic,
				roots,
				monic,
				separable_polynomial.PowerMinusOneSeparable.Read(M).At(n),
				algebraic_closure.ClosedFieldSplits.Read(M).At(xn1),
				separable_polynomial.SeparableSplitsRoots.Read(M).At(xn1)))
		torsion := a.Have(
			"they are the n-torsion of the units, as 0ⁿ = 0 ≠ 1",
			"group_torsion(field_units(M), n) = «roots»",
			Simp(Fwd(abelian_torsion.GroupTorsionDef), Fwd(field.FieldUnitsDef)),
			BySets(positive, comm_ring.ZeroPowOn.Read(ring).At(n), field.OneNotZeroOn.Read(M)))
		a.Show(
			"a finite subgroup of the units of a field is cyclic",
			By(
				count,
				torsion,
				cardinality.HasSizeDef,
				abelian_torsion.GroupTorsionSubgroup.Read(field.FieldUnitsAbelianGroupOn.Read(M)).At(n),
				FiniteSubgroupCyclic.Read(M).At(rootSet)))
	}),
})}
