// fourier.go — the bounded Fourier selector: over an algebraically closed field, a Fourier length
// just above a cutoff and a root of unity whose finite Fourier sums test equality of indices.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// rootOfUnitySum computes the geometric sum at each power of a primitive root.
func rootOfUnitySum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀ω:A. ∀L k:num.",
		Hypotheses: []string{
			"ω ∈ F.carrier",
			"∀n:num. monoid_pow(F.mul, F.one, ω, n) = F.one ⇔ L ∣ n",
		},
		Conclusion: "module_sum(F.add, " +
			"    F.zero, " +
			"    {j:num | j < L}, " +
			"    λj:num. monoid_pow(F.mul, F.one, ω, j * k)) = " +
			"COND(L ∣ k, monoid_pow(F.add, F.zero, F.one, L), F.zero)",
	}, func(a *Argument, F field.FieldFact[on.F], ω *Expr[A], L, k *Expr[Nat], rootIn, rootOrder Fact) {
		ringLaw := field.RingOn.Read(F)
		additive := comm_ring.AddMonoidOn.Read(ringLaw)
		multiplicative := comm_ring.MulMonoidOn.Read(ringLaw)
		fieldOps := a.TermAs[field.FieldOps[A]]("F")
		one := a.TermAs[A]("F.one")
		indices := a.TermAs[Set[Nat]]("{j:num | j < L}")
		w, powerDef := a.LetAs[A]("w", "monoid_pow(F.mul, F.one, ω, k)")
		geometric, sumDef := a.LetAs[A](
			"G", "module_sum(F.add, F.zero, {j:num | j < L}, λj:num. monoid_pow(F.mul, F.one, w, j))")
		powerPowers := a.Have(
			"the summands are successive powers of w",
			"∀j:num. j < L ⇒ monoid_pow(F.mul, F.one, ω, j * k) = monoid_pow(F.mul, F.one, w, j)",
			By(
				Normalized,
				rootIn,
				powerDef,
				At(comm_monoid.PowPowOn.Read(multiplicative), ω, k),
				nat_arith.MulSym))
		originalSum := a.Have(
			"the Fourier sum is the geometric sum in w",
			"module_sum(F.add, F.zero, {j:num | j < L}, λj:num. monoid_pow(F.mul, F.one, ω, j * k)) = G",
			By(
				sumDef,
				powerPowers,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("F.add"), a.TermAs[A]("F.zero"), indices,
					a.TermAs[Fun[Nat, A]]("λj:num. monoid_pow(F.mul, F.one, ω, j * k)"),
					a.TermAs[Fun[Nat, A]]("λj:num. monoid_pow(F.mul, F.one, w, j)"))))
		a.Cases(a.TermAs[Bool]("L ∣ k"))
		a.When(
			"a multiple of L makes every summand one",
			func(b *Argument, multiple Fact) {
				unitPower := b.Have(
					"w is the multiplicative identity",
					"w = F.one",
					By(Normalized, powerDef, rootOrder.At(k), multiple))
				sumOfOnes := b.Have(
					"the sum of L copies of one is the additive numeral L",
					"G = monoid_pow(F.add, F.zero, F.one, L)",
					By(
						comm_monoid.IdentityPowOn.Read(multiplicative),
						comm_ring.OneIn.Read(ringLaw),
						sumDef,
						unitPower,
						At(finite_sum.ModuleSumConstant.Read(additive), indices, one),
						num_segment.FiniteBelowStrict.At(L),
						num_segment.CardBelowStrict.At(L)))
				b.Show(
					"read the selected value",
					By(originalSum, sumOfOnes, multiple))
			})
		a.Otherwise(
			"a nontrivial ratio with L-th power one has zero geometric sum",
			func(b *Argument, notMultiple Fact) {
				nontrivial := b.Have(
					"w differs from one",
					"w ≠ F.one",
					By(Normalized, powerDef, rootOrder.At(k), notMultiple))
				wIn := b.Have(
					"w belongs to the field",
					"w ∈ F.carrier",
					By(Normalized, rootIn, powerDef, At(comm_monoid.PowIn.Read(multiplicative), ω, k)))
				period := b.Have(
					"the L-th power of the primitive root is one",
					"monoid_pow(F.mul, F.one, ω, L) = F.one",
					By(rootOrder.At(L), nat_divides.DividesRefl.At(L)))
				wPeriod := b.Have(
					"the L-th power of w is one as well",
					"monoid_pow(F.mul, F.one, w, L) = F.one",
					By(
						Normalized,
						rootIn,
						powerDef,
						period,
						At(comm_monoid.RootOfUnityPowOn.Read(multiplicative), ω, L, k)))
				sumIn := b.Have(
					"the geometric sum belongs to the field",
					"G ∈ F.carrier",
					By(
						sumDef,
						wIn,
						At(
							finite_sum.ModuleSumIn.Read(additive),
							indices,
							b.TermAs[Fun[Nat, A]]("λj:num. monoid_pow(F.mul, F.one, w, j)")),
						num_segment.FiniteBelowStrict.At(L),
						At(comm_monoid.PowIn.Read(multiplicative), w)))
				telescoping := b.Have(
					"multiplying by w minus one telescopes the sum",
					"field_ring(F).sub(w, F.one) * G = field_ring(F).sub(monoid_pow(F.mul, F.one, w, L), F.one)",
					By(sumDef, wIn, At(comm_ring.GeometricSum.Read(ringLaw), w, L), field.FieldRingDef.At(fieldOps)))
				zeroProduct := b.Have(
					"the telescoped difference is zero",
					"field_ring(F).sub(w, F.one) * G = F.zero",
					ByArith(F, telescoping, wPeriod, sumIn, wIn, field.FieldRingDef.At(fieldOps)))
				factor := b.TermAs[A]("field_ring(F).sub(w, F.one)")
				nonzeroFactor := b.Have(
					"w minus one is nonzero",
					"field_ring(F).sub(w, F.one) ≠ F.zero",
					ByArith(F, nontrivial, wIn, field.FieldRingDef.At(fieldOps)))
				zeroSum := b.Have(
					"cancel the nonzero factor",
					"G = F.zero",
					By(
						comm_ring.OneIn.Read(ringLaw),
						wIn,
						sumIn,
						nonzeroFactor,
						zeroProduct,
						At(field.MulEqZeroOn.Read(F), factor, geometric),
						At(comm_ring.SubIn.Read(ringLaw), w, one),
						field.FieldRingDef.At(fieldOps)))
				b.Show(
					"read the zero value",
					By(originalSum, zeroSum, notMultiple))
			})
	})
}

// primitiveRoot chooses a generator of the cyclic group of all L-th roots.
func primitiveRoot(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F:algebraically_closed_field_on(A). ∀L:num.",
		Hypotheses: []string{"monoid_pow(F.add, F.zero, F.one, L) ≠ F.zero"},
		Conclusion: "∃ω:A. ω ∈ F.carrier ∧ (∀n:num. monoid_pow(F.mul, F.one, ω, n) = F.one ⇔ L ∣ n)",
	}, func(
		a *Argument,
		F algebraic_closure.AlgebraicallyClosedFieldFact[on.F],
		L *Expr[Nat],
		sizeNonzero Fact,
	) {
		fieldOps := a.TermAs[field.FieldOps[A]]("F")
		units := a.TermAs[group.GroupOps[A]]("field_units(F)")
		roots, rootsDef := a.LetAs[Set[A]](
			"Q", "{u:A | u ∈ F.carrier ∧ monoid_pow(F.mul, F.one, u, L) = F.one}")
		rootGroup, groupDef := a.LetAs[group.GroupOps[A]]("G", "restrict_group(field_units(F), Q)")
		cyclic := a.Have(
			"the L-th roots form a cyclic group of size L",
			"has_size(Q, L) ∧ cyclic_group(G)",
			By(
				F,
				groupDef,
				rootsDef,
				sizeNonzero,
				roots_of_unity.RootsOfUnityCyclic.At(fieldOps, L),
				algebraic_closure.AlgebraicallyClosedFieldOnIff.At(fieldOps)))
		carrierSize := a.Have(
			"the group's carrier is the set of L roots",
			"finite(G.carrier) ∧ card(G.carrier) = L ∧ G.carrier = Q",
			By(
				Normalized,
				groupDef,
				cyclic,
				group.RestrictGroupDef.At(units, roots),
				group.GroupCarrierDef,
				cardinality.HasSizeDef.At(roots, L)))
		operations := a.Have(
			"the group inherits multiplication and one from the field",
			"G.mul = F.mul ∧ G.one = F.one",
			By(
				Normalized,
				groupDef,
				group.RestrictGroupDef.At(units, roots),
				field.FieldUnitsDef.At(fieldOps),
				group.GroupMulDef,
				group.GroupOneDef))
		groupLaw := a.Have(
			"the roots form a multiplicative group",
			"group_on(G)",
			By(cyclic, cyclic_group.CyclicGroupDef.At(rootGroup)))
		ω, generator := a.ObtainAs[A](
			"choose a generator of the group of roots",
			"∃ω:A. ω ∈ G.carrier ∧ G.carrier = cyclic_subgroup(G, ω)",
			By(cyclic, cyclic_group.CyclicGroupDef.At(rootGroup)))
		positiveOrder := a.Have(
			"a generator of a finite group has positive order",
			"0 < group_element_order(G, ω)",
			By(groupLaw, generator, carrierSize, cyclic_group.OrderDividesCard.At(rootGroup, ω)))
		order := a.Have(
			"the generator has order L, the size of the whole group",
			"group_element_order(G, ω) = L",
			By(
				Normalized,
				groupLaw,
				generator,
				carrierSize,
				positiveOrder,
				cyclic_group.CardCyclicSubgroup.At(rootGroup, ω),
				cardinality.HasSizeDef.At(
					a.TermAs[Set[A]]("cyclic_subgroup(G, ω)"), a.TermAs[Nat]("group_element_order(G, ω)"))))
		inField := a.Have(
			"every root, including the generator, belongs to the field",
			"ω ∈ F.carrier",
			BySets(generator, carrierSize, rootsDef))
		a.Show(
			"a power equals one exactly at a multiple of the generator's order",
			Witness(ω),
			By(
				Normalized,
				groupLaw,
				generator,
				order,
				operations,
				inField,
				At(cyclic_group.OrderDividesIff.Inst[A](), rootGroup, ω)))
	})
}

// consecutiveFourierLength finds a Fourier length L among the two integers just above the cutoff B:
// one that is nonzero in the field and carries a primitive L-th root of unity.
func consecutiveFourierLength(ctx *Script, primitive *GoalStackNode) *GoalStackNode {
	return ctx.Lemma("∀F:algebraically_closed_field_on(A). ∀B:num. ∃L:num. ∃ω:A. "+
		"    «fourierLength»(L, ω) ∧ (∀n:num. monoid_pow(F.mul, F.one, ω, n) = F.one ⇔ L ∣ n)",
		func(a *Argument, F algebraic_closure.AlgebraicallyClosedFieldFact[on.F], B *Expr[Nat]) {
			fieldOps := a.TermAs[field.FieldOps[A]]("F")
			fieldLaw := algebraic_closure.FieldOn.Read(F)
			a.Cases(a.TermAs[Bool]("monoid_pow(F.add, F.zero, F.one, B + 1) = F.zero"))
			a.When(
				"if B plus one is zero in the field, B plus two is one",
				func(b *Argument, firstZero Fact) {
					length := b.TermAs[Nat]("B + 2")
					secondOne := b.Have(
						"the next additive numeral is one",
						"monoid_pow(F.add, F.zero, F.one, B + 2) = F.one",
						ByArith(fieldLaw, firstZero, comm_monoid.MonoidPowDef))
					secondNonzero := b.Have(
						"the second candidate is nonzero",
						"monoid_pow(F.add, F.zero, F.one, B + 2) ≠ F.zero",
						By(fieldLaw, secondOne, field.OneNotZeroOn.At(fieldOps)))
					ω, root := b.UnpackAs[A](GroupPremises(F, secondNonzero, At(primitive, fieldOps, length)), "ω")
					b.Show(
						"take L to be B plus two, with a primitive L-th root of unity",
						Witness(length),
						Witness(ω),
						ByArith(root, secondNonzero))
				})
			a.Otherwise(
				"a nonzero B plus one is a permissible length",
				func(b *Argument, firstNonzero Fact) {
					length := b.TermAs[Nat]("B + 1")
					ω, root := b.UnpackAs[A](GroupPremises(F, firstNonzero, At(primitive, fieldOps, length)), "ω")
					b.Show(
						"take L to be B plus one, with a primitive L-th root of unity",
						Witness(length),
						Witness(ω),
						ByArith(root, firstNonzero))
				})
		})
}

// centeredDivisibility tests equality of two indices below L by divisibility of their shifted
// difference.
func centeredDivisibility(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀L i k:num.",
		Hypotheses: []string{"i < L", "k < L"},
		Conclusion: "L ∣ i + L - k ⇔ i = k",
	}, func(a *Argument, L, i, k *Expr[Nat], leftBound, rightBound Fact) {
		a.Cases(a.TermAs[Bool]("k ≤ i"))
		a.When(
			"the shifted index is at least L",
			func(b *Argument, ordered Fact) {
				distance := b.TermAs[Nat]("i - k")
				shift := b.Have(
					"separate L from the distance",
					"i + L - k = L + (i - k)",
					ByArith(ordered))
				residue := b.Have(
					"adding L preserves divisibility by L",
					"L ∣ i + L - k ⇔ L ∣ i - k",
					By(
						Normalized,
						shift,
						nat_divides.DividesAddCancel.At(L, L, distance),
						nat_divides.DividesRefl.At(L)))
				b.Show(
					"the only divisible distance in range is zero",
					ByArith(
						ordered,
						residue,
						shift,
						leftBound,
						rightBound,
						nat_divides.DividesLessEq.At(L, distance),
						nat_divides.DividesMod.At(L, distance)))
			})
		a.Otherwise(
			"the shifted index lies strictly between zero and L",
			func(b *Argument, reversed Fact) {
				b.Show(
					"a strictly intermediate index is not divisible",
					ByArith(
						reversed,
						leftBound,
						rightBound,
						nat_divides.DividesLessEq.At(L, b.TermAs[Nat]("i + L - k"))))
			})
	})
}

// BoundedFourierSelector — over an algebraically closed field, every cutoff B has a Fourier length
// L at most two above it and nonzero in the field, with a field element ω whose Fourier sum over
// j < L at the shifted difference of two indices up to B is L where they agree and zero where they
// differ.
var BoundedFourierSelector = boundedFourierSelectorThm{family.Add(registry.ProofEntry{
	Name: "BoundedFourierSelector",
	Key:  "prop_32d06743a99adf72",
	Build: family.Sections(Statement{
		Binders: "∀F:algebraically_closed_field_on(A). ∀B:num.",
		Conclusion: "∃L:num. ∃ω:A. " +
			"    «fourierLength»(L, ω) ∧ " +
			"    (∀a k:num. " +
			"        a ≤ B ∧ k ≤ B ⇒ " +
			"        module_sum(F.add, " +
			"            F.zero, " +
			"            {j:num | j < L}, " +
			"            λj:num. monoid_pow(F.mul, F.one, ω, j * (a + L - k))) = " +
			"        COND(a = k, monoid_pow(F.add, F.zero, F.one, L), F.zero))",
		Abbrev: Abbrev{
			// L lies above the cutoff B and at most two above it, the additive numeral L is nonzero in
			// the field, and ω is a field element.
			{Name: "fourierLength", Text: "λL:num. λω:A. " +
				"    B < L ∧ L ≤ B + 2 ∧ monoid_pow(F.add, F.zero, F.one, L) ≠ F.zero ∧ ω ∈ F.carrier"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			geometricSum := rootOfUnitySum(ctx)
			primitive := primitiveRoot(ctx)
			length := consecutiveFourierLength(ctx, primitive)
			divisibility := centeredDivisibility(ctx)
			return ctx.Theorem(headline, func(
				a *Argument,
				F algebraic_closure.AlgebraicallyClosedFieldFact[on.F],
				B *Expr[Nat],
			) {
				fieldOps := a.TermAs[field.FieldOps[A]]("F")
				L, ω, lengthAndRoot := a.Unpack2As[Nat, A](GroupPremises(F, At(length, fieldOps, B)), "L", "ω")
				a.Show(
					"the root of unity detects equality of indices below the Fourier length",
					Witness(L),
					Witness(ω),
					SplitConj(
						Case(
							"L is a Fourier length above the cutoff and ω a field element",
							By(lengthAndRoot)),
						Case(
							"the Fourier sum vanishes except at equality",
							Derive(func(b *Argument) {
								x := b.FixAs[Nat]("x")
								k := b.FixAs[Nat]("k")
								bounded := b.Assume()
								belowLength := b.Have(
									"both indices are below the Fourier length",
									"x < L ∧ k < L",
									ByArith(bounded, lengthAndRoot))
								selected := b.Have(
									"the shifted exponent is a multiple of L precisely at equality",
									"L ∣ x + L - k ⇔ x = k",
									By(belowLength, At(divisibility, L, x, k)))
								b.Show(
									"evaluate the geometric sum and apply the equality test",
									By(
										algebraic_closure.FieldOn.Read(F),
										selected,
										lengthAndRoot,
										At(geometricSum, fieldOps, ω, L, b.TermAs[Nat]("x + L - k"))))
							})),
					))
			})
		}),
})}

// centeredFourierSum applies a bounded Fourier selector to a phase e = i + L − c, the index i
// translated so that its center c lands on L. Each displacement of i from c is a difference of
// indices in [0, D], even when i exceeds D, so the sum is k exactly where the phase is L.
func centeredFourierSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_ops(A). ∀D L:num. ∀ω k:A. ∀i c e:num.",
		Hypotheses: []string{
			"D < L",
			"∀x y:num. " +
				"    x ≤ D ∧ y ≤ D ⇒ " +
				"    module_sum(F.add, " +
				"        F.zero, " +
				"        {j:num | j < L}, " +
				"        λj:num. monoid_pow(F.mul, F.one, ω, j * (x + L - y))) = " +
				"    COND(x = y, k, F.zero)",
			"c ≤ D",
			"i ≤ 2 * c",
			"e = i + L - c",
		},
		Conclusion: "module_sum(F.add, " +
			"    F.zero, " +
			"    {j:num | j < L}, " +
			"    λj:num. monoid_pow(F.mul, F.one, ω, j * e)) = " +
			"COND(e = L, k, F.zero)",
	}, func(
		a *Argument,
		F *Expr[field.FieldOps[A]],
		D, L *Expr[Nat],
		ω, k *Expr[A],
		i, c, e *Expr[Nat],
		boundBelowLength, selector, centerBound, indexBound, translated Fact,
	) {
		zero := a.TermAs[Nat]("0")
		a.Cases(a.TermAs[Bool]("c ≤ i"))
		a.When(
			"a nonnegative displacement is the difference of i minus c and zero",
			func(b *Argument, above Fact) {
				difference := b.TermAs[Nat]("i - c")
				reduced := b.Have(
					"replace the two indices by their nonnegative difference and zero",
					"i - c ≤ D ∧ 0 ≤ D ∧ e = i - c + L - 0 ∧ (e = L ⇔ i - c = 0)",
					ByArith(above, boundBelowLength, centerBound, indexBound, translated))
				b.Show(
					"apply the selector at the reduced indices",
					By(reduced, selector.At(difference, zero)))
			})
		a.Otherwise(
			"a negative displacement is the difference of zero and c minus i",
			func(b *Argument, below Fact) {
				difference := b.TermAs[Nat]("c - i")
				reduced := b.Have(
					"the reduction keeps the shifted exponent and fits both indices in range",
					"0 ≤ D ∧ c - i ≤ D ∧ e = 0 + L - (c - i) ∧ (e = L ⇔ 0 = c - i)",
					ByArith(below, boundBelowLength, centerBound, indexBound, translated))
				b.Show(
					"apply the selector at the reduced indices",
					By(reduced, selector.At(zero, difference)))
			})
	})
}
