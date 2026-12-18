package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ArchChartWeightedSum — an archimedean chart u enumerates the places one to
// one, and a weighted sum over the places of a function read through the
// chart's inverse is the same sum over the chart's indices.
var ArchChartWeightedSum = archChartWeightedSumThm{family.Add(registry.ProofEntry{
	Name: "ArchChartWeightedSum",
	Key:  "prop_2e19596ef2a975ba",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀x:(num → real).",
		Hypotheses: []string{"nf_arch_chart(K, n, u)"},
		Conclusion: "injective_on({j:num | j < n}, u) ∧ " +
			"Σ_{v∈nf_arch(K)} &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v)) = " +
			"Σ_{i<n} &nf_mult(u(i)) * x(i)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		x *Arrow[Nat, Real],
		chart Fact,
	) {
		type place = Fun[Complex, Complex]
		indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
		enumerates := a.Have(
			"u enumerates the n archimedean places",
			"n = card(nf_arch(K)) ∧ image(u, {j:num | j < n}) = nf_arch(K)",
			By(chart, unit_theorem.NfArchChartDef))
		counted := a.Have(
			"the indices below n are n in number",
			"finite({j:num | j < n}) ∧ card({j:num | j < n}) = n",
			By(num_segment.HasSizeBelowStrict, cardinality.HasSizeDef))
		injective := a.Have(
			"so u is one-to-one on them",
			"injective_on({j:num | j < n}, u)",
			By(
				enumerates,
				counted,
				At(
					cardinality.ImageImpInjectiveGen.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()),
					indices,
					a.TermAs[Set[place]]("nf_arch(K)"),
					u)))
		termwise := a.Have(
			"read through the chart's inverse, the summand at u(i) is the indexed one",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {j:num | j < n}"},
				Conclusion: "&nf_mult(u(i)) * x(inverse_on({j:num | j < n}, u, u(i))) = &nf_mult(u(i)) * x(i)",
			},
			By(injective, functions.InverseOnLeft))
		reindexed := a.Have(
			"summing over the places is summing over the chart's indices",
			"Σ_{v∈nf_arch(K)} &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v)) = "+
				"Σ_{i<n} &nf_mult(u(i)) * x(inverse_on({j:num | j < n}, u, u(i)))",
			By(
				enumerates,
				injective,
				At(
					real_sum.Image.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()),
					indices,
					u,
					a.TermAs[Fun[place, Real]](
						"λv:(complex → complex). &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v))")),
				functions.ComposeApply))
		a.Show(
			"so the weighted sum over the places is the indexed weighted sum",
			By(
				injective,
				termwise,
				reindexed,
				At(
					real_sum.Congruence.Inst[Nat](),
					indices,
					a.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(u(i)) * x(inverse_on({j:num | j < n}, u, u(i)))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(u(i)) * x(i)"))))
	}),
})}

// ArchChartTransition — two archimedean charts u and v list the same places,
// so σ = v⁻¹ ∘ u permutes the indices below n, its inverse is u⁻¹ ∘ v, and
// u⁻¹ = σ⁻¹ ∘ v⁻¹ on the places: each chart is one to one onto the places, and
// the two composites undo each other.
var ArchChartTransition = archChartTransitionThm{family.Add(registry.ProofEntry{
	Name: "ArchChartTransition",
	Key:  "prop_7e0e6dbbdfb6a155",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u v:(num → complex → complex).",
		Hypotheses: []string{"nf_arch_chart(K, n, u)", "nf_arch_chart(K, n, v)"},
		Conclusion: "injective_on({j:num | j < n}, «archChartPerm») ∧ " +
			"image(«archChartPerm», {j:num | j < n}) = {j:num | j < n} ∧ " +
			"(∀i:num. " +
			"    i ∈ {j:num | j < n} ⇒ " +
			"    inverse_on({j:num | j < n}, «archChartPerm», i) = «archChartPermBack»(i)) ∧ " +
			"(∀w:(complex → complex). " +
			"    w ∈ nf_arch(K) ⇒ " +
			"    «archChartPermBack»(inverse_on({j:num | j < n}, v, w)) = inverse_on({j:num | j < n}, u, w))",
		Abbrev: Abbrev{
			{Name: "archChartPerm", Text: "λi:num. inverse_on({j:num | j < n}, v, u(i))"},
			{Name: "archChartPermBack", Text: "λi:num. inverse_on({j:num | j < n}, u, v(i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u, v *Arrow2[Nat, Complex, Complex],
		chartU, chartV Fact,
	) {
		type place = Fun[Complex, Complex]
		indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
		forward := a.TermAs[Fun[Nat, Nat]]("«archChartPerm»")
		backward := a.TermAs[Fun[Nat, Nat]]("«archChartPermBack»")
		listsU := a.Have(
			"u lists the places one to one",
			"injective_on({j:num | j < n}, u) ∧ image(u, {j:num | j < n}) = nf_arch(K)",
			By(
				chartU,
				unit_theorem.NfArchChartDef.At(K, n, u),
				At(ArchChartWeightedSum, K, n, u, a.TermAs[Fun[Nat, Real]]("λi:num. &0"))))
		listsV := a.Have(
			"and so does v",
			"injective_on({j:num | j < n}, v) ∧ image(v, {j:num | j < n}) = nf_arch(K)",
			By(
				chartV,
				unit_theorem.NfArchChartDef.At(K, n, v),
				At(ArchChartWeightedSum, K, n, v, a.TermAs[Fun[Nat, Real]]("λi:num. &0"))))
		placesU := a.Have(
			"u⁻¹ sends a place to an index below n, which u sends back to it",
			Statement{
				Binders:    "∀w:(complex → complex).",
				Hypotheses: []string{"w ∈ nf_arch(K)"},
				Conclusion: "inverse_on({j:num | j < n}, u, w) ∈ {j:num | j < n} ∧ " +
					"u(inverse_on({j:num | j < n}, u, w)) = w",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[place]("w")
				wIn := b.Assume()
				listed := b.Have(
					"w is listed by u",
					"w ∈ image(u, {j:num | j < n})",
					By(wIn, listsU))
				b.Show(
					"so its index lies below n and u sends it back to w",
					By(
						listed,
						At(functions.InverseOnIn.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, u, w),
						At(
							functions.InverseOnRight.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, u, w)))
			}))
		indicesU := a.Have(
			"u sends an index below n to a place, which u⁻¹ sends back to it",
			"∀i:num. i ∈ {j:num | j < n} ⇒ u(i) ∈ nf_arch(K) ∧ inverse_on({j:num | j < n}, u, u(i)) = i",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				iIn := b.Assume()
				listed := b.Have(
					"u(i) is listed by u",
					"u(i) ∈ image(u, {j:num | j < n})",
					BySets(iIn))
				b.Show(
					"so it is a place, and u is one to one",
					By(
						listed,
						iIn,
						listsU,
						At(
							functions.InverseOnLeft.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, u, i)))
			}))
		placesV := a.Have(
			"v⁻¹ sends a place to an index below n, which v sends back to it",
			Statement{
				Binders:    "∀w:(complex → complex).",
				Hypotheses: []string{"w ∈ nf_arch(K)"},
				Conclusion: "inverse_on({j:num | j < n}, v, w) ∈ {j:num | j < n} ∧ " +
					"v(inverse_on({j:num | j < n}, v, w)) = w",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[place]("w")
				wIn := b.Assume()
				listed := b.Have(
					"w is listed by v",
					"w ∈ image(v, {j:num | j < n})",
					By(wIn, listsV))
				b.Show(
					"so its index lies below n and v sends it back to w",
					By(
						listed,
						At(functions.InverseOnIn.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, v, w),
						At(
							functions.InverseOnRight.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, v, w)))
			}))
		indicesV := a.Have(
			"v sends an index below n to a place, which v⁻¹ sends back to it",
			"∀i:num. i ∈ {j:num | j < n} ⇒ v(i) ∈ nf_arch(K) ∧ inverse_on({j:num | j < n}, v, v(i)) = i",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				iIn := b.Assume()
				listed := b.Have(
					"v(i) is listed by v",
					"v(i) ∈ image(v, {j:num | j < n})",
					BySets(iIn))
				b.Show(
					"so it is a place, and v is one to one",
					By(
						listed,
						iIn,
						listsV,
						At(
							functions.InverseOnLeft.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[place]()), indices, v, i)))
			}))
		undoesForward := a.Have(
			"σ = v⁻¹ ∘ u keeps the indices below n, and σ⁻ = u⁻¹ ∘ v undoes it",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {j:num | j < n}"},
				Conclusion: "«archChartPerm»(i) ∈ {j:num | j < n} ∧ «archChartPermBack»(«archChartPerm»(i)) = i",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				iIn := b.Assume()
				listedU := b.Have(
					"u(i) is a place that u⁻¹ sends back to i",
					"u(i) ∈ nf_arch(K) ∧ inverse_on({j:num | j < n}, u, u(i)) = i",
					By(iIn, indicesU.At(i)))
				index := b.Have(
					"so σ(i) = v⁻¹(u(i)) lies below n and v sends it to u(i)",
					"«archChartPerm»(i) ∈ {j:num | j < n} ∧ v(«archChartPerm»(i)) = u(i)",
					By(listedU, placesV.At(b.TermAs[place]("u(i)"))))
				b.Show(
					"hence σ⁻(σ(i)) = u⁻¹(u(i)) = i",
					By(listedU, index))
			}))
		undoesBackward := a.Have(
			"σ⁻ keeps the indices below n, and σ undoes it",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {j:num | j < n}"},
				Conclusion: "«archChartPermBack»(i) ∈ {j:num | j < n} ∧ " +
					"«archChartPerm»(«archChartPermBack»(i)) = i",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				iIn := b.Assume()
				listedV := b.Have(
					"v(i) is a place that v⁻¹ sends back to i",
					"v(i) ∈ nf_arch(K) ∧ inverse_on({j:num | j < n}, v, v(i)) = i",
					By(iIn, indicesV.At(i)))
				index := b.Have(
					"so σ⁻(i) = u⁻¹(v(i)) lies below n and u sends it to v(i)",
					"«archChartPermBack»(i) ∈ {j:num | j < n} ∧ u(«archChartPermBack»(i)) = v(i)",
					By(listedV, placesU.At(b.TermAs[place]("v(i)"))))
				b.Show(
					"hence σ(σ⁻(i)) = v⁻¹(v(i)) = i",
					By(listedV, index))
			}))
		permutation := a.Have(
			"so σ is a permutation of the indices below n",
			"injective_on({j:num | j < n}, «archChartPerm») ∧ "+
				"image(«archChartPerm», {j:num | j < n}) = {j:num | j < n}",
			By(
				undoesForward,
				undoesBackward,
				At(
					functions.TwoSidedInverseBijection.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
					indices,
					indices,
					forward,
					backward)))
		inverse := a.Have(
			"whose inverse is σ⁻",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {j:num | j < n}"},
				Conclusion: "inverse_on({j:num | j < n}, «archChartPerm», i) = «archChartPermBack»(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				iIn := b.Assume()
				reached := b.Have(
					"i is σ of some index below n",
					"i ∈ image(«archChartPerm», {j:num | j < n})",
					By(iIn, permutation))
				b.Show(
					"and σ⁻ undoes σ, so σ⁻(i) is the index σ sends to i",
					By(
						undoesForward,
						reached,
						At(
							functions.InverseOnUnique.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
							indices,
							forward,
							backward,
							i)))
			}))
		composite := a.Have(
			"σ⁻ after v⁻¹ is u⁻¹ on the places",
			Statement{
				Binders:    "∀w:(complex → complex).",
				Hypotheses: []string{"w ∈ nf_arch(K)"},
				Conclusion: "«archChartPermBack»(inverse_on({j:num | j < n}, v, w)) = " +
					"inverse_on({j:num | j < n}, u, w)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[place]("w")
				wIn := b.Assume()
				b.Show(
					"v sends v⁻¹(w) back to w",
					By(wIn, placesV.At(w)))
			}))
		a.Show(
			"σ is a permutation with inverse σ⁻, and u⁻¹ is σ⁻ after v⁻¹",
			By(permutation, inverse, composite))
	}),
})}

// ArchChartPositive — an archimedean chart lists at least one place, and the
// sum of the weights of the places it lists is positive: the places are
// finitely many and not none, and each weight is 1 or 2.
var ArchChartPositive = archChartPositiveThm{family.Add(registry.ProofEntry{
	Name: "ArchChartPositive",
	Key:  "prop_2288f81996d8fc8a",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex).",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)"},
		Conclusion: "0 < n ∧ &0 < Σ_{j<n} &nf_mult(u(j))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		host, chart Fact,
	) {
		type place = Fun[Complex, Complex]
		places := a.Have(
			"the archimedean places are finitely many and not none",
			"finite(nf_arch(K)) ∧ nf_arch(K) ≠ ∅",
			By(host, number_field_lattice.ArchPlacesFiniteNonempty.At(K)))
		count := a.Have(
			"the chart lists n of them",
			"n = card(nf_arch(K))",
			By(chart, unit_theorem.NfArchChartDef.At(K, n, u)))
		nonzero := a.Have(
			"so their number is not zero",
			"card(nf_arch(K)) ≠ 0",
			By(Normalized, places, cardinality.CardEqZero.At(a.TermAs[Set[place]]("nf_arch(K)"))))
		positive := a.Have(
			"so n is positive",
			"0 < n",
			ByArith(nonzero, count))
		nonempty := a.Have(
			"so there is an index below n",
			"{i:num | i < n} ≠ ∅",
			Derive(func(b *Argument) {
				zeroIn := b.Have(
					"0 is one",
					"0 ∈ {i:num | i < n}",
					BySets(positive))
				b.Show(
					"a set with a member is not empty",
					BySets(zeroIn))
			}))
		weights := a.Have(
			"each weight is 1 or 2, so positive",
			"∀i:num. i ∈ {i:num | i < n} ⇒ &0 < &nf_mult(u(i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				b.Show(
					"the weight is at least 1",
					ByArith(number_field_lattice.NfMultBounds.At(b.TermAs[place]("u(i)"))))
			}))
		a.Show(
			"so n is positive and the sum of the weights is positive",
			By(
				positive,
				nonempty,
				weights,
				num_segment.FiniteBelowStrict.At(n),
				real_sum.PositiveAll.At(
					a.TermAs[Set[Nat]]("{i:num | i < n}"), a.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(u(i))"))))
	}),
})}

// UnitStripReflection — the reflection −B of a unit strip B is again a unit
// strip for the same chart. It is the preimage of B under x ↦ −x, so Borel; x
// moves into −B by the unit whose shift moves −x into B, as the negative of a
// unit shift is the shift of the inverse unit; two unit shifts of one point
// into −B agree, as their reflections do in B; and −B inherits the width bound
// and the radial invariance of B through the reflection.
var UnitStripReflection = unitStripReflectionThm{family.Add(registry.ProofEntry{
	Name: "UnitStripReflection",
	Key:  "prop_4d4b7f9371a3d72e",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀B:set(num → real).",
		Hypotheses: []string{"nf_host(K)", "nf_unit_strip(K, n, u, nf_units(K), B)"},
		Conclusion: "nf_unit_strip(K, n, u, nf_units(K), «reflected»)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "negativeVector", Text: "λx:(num → real). λi:num. -x(i)"},
			{Name: "reflected", Text: "{x:num → real | x ∈ «space» ∧ «negativeVector»(x) ∈ B}"},
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		B *Expr[Set[Fun[Nat, Real]]],
		host, strip Fact,
	) {
		type point = Fun[Nat, Real]
		stripDef := At(unit_theorem.NfUnitStripDef, K, n, u, a.TermAs[Set[Complex]]("nf_units(K)"), B)
		parts := a.Have(
			"B is a Borel set for the chart u",
			"nf_arch_chart(K, n, u) ∧ B ∈ borel_sets(euclidean_topology(n))",
			By(strip, stripDef))
		negationPadded := a.Have(
			"negation keeps ℝⁿ",
			"∀x:(num → real). x ∈ «space» ⇒ «negativeVector»(x) ∈ «space»",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				xIn := b.Assume()
				paddedX := b.Have(
					"x is padded",
					"vec⟨n⟩(&0, x)",
					BySets(xIn))
				paddedNegation := b.Have(
					"so is −x",
					"vec⟨n⟩(&0, vec_neg(real_neg, x))",
					By(paddedX, At(vec_space.VecNeg.Read(real_ring.CommRing), n, x)))
				negation := b.Have(
					"−x is the vector of the negated coordinates",
					"vec_neg(real_neg, x) = «negativeVector»(x)",
					Funext(),
					b.ForEach(func(i *Expr[Nat]) Action { return By(vec_space.VecNegDef) }))
				negated := b.Have(
					"so the negated coordinates form a padded vector",
					"vec⟨n⟩(&0, «negativeVector»(x))",
					By(Normalized, negation, paddedX, paddedNegation))
				b.Show(
					"a point of ℝⁿ",
					BySets(Normalized, negated))
			}))
		negatedShifts := a.Have(
			"a unit shift is padded, and its negative is again a unit shift",
			"∀d:(num → real). d ∈ «unitShiftRange» ⇒ vec⟨n⟩(&0, d) ∧ «negativeVector»(d) ∈ «unitShiftRange»",
			By(host, parts, At(UnitLogShiftNegative, K, n, u)))
		negationMap := a.Have(
			"negation is the affine map x ↦ (−1)·x + 0",
			"(λx:(num → real). λi:num. -&1 * x(i) + &0) = «negativeVector»",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.FixAs[Nat]("i")
				b.Show(
					"(−1)·x(i) + 0 = −x(i)",
					ByArith())
			}))
		zeroPadded := a.Have(
			"the zero vector is padded",
			"vec⟨n⟩(&0, λi:num. &0)",
			By(vec_space.VecDef))
		negatedPreimage := a.Have(
			"so B pulls back along negation to a Borel set",
			"preimage_on(«space», λx:(num → real). λi:num. -&1 * x(i) + &0, B) ∈ "+
				"borel_sets(euclidean_topology(n))",
			By(
				parts,
				zeroPadded,
				At(AffinePreimageBorel, n, a.TermAs[Real]("-&1"), a.TermAs[point]("λi:num. &0"), B)))
		reflectedBorel := a.Have(
			"which is the reflected set",
			"«reflected» ∈ borel_sets(euclidean_topology(n))",
			By(
				negationMap,
				negatedPreimage,
				At(
					functions.PreimageOnDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
					a.TermAs[Set[point]]("«space»"),
					a.TermAs[Fun2[point, Nat, Real]]("«negativeVector»"),
					B)))
		representatives := a.Have(
			"a unit shifts each x into the reflected set",
			"∀x:(num → real). ∃a:complex. "+
				"    a ∈ nf_units(K) ∧ (λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0)) ∈ «reflected»",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				cut := b.Have(
					"x cut off at n is a point of ℝⁿ",
					"(λi:num. COND(i < n, x(i), &0)) ∈ «space»",
					BySets(Normalized, vec_space.VecDef, nat_order.NotLessThan))
				negatedCut := b.Have(
					"and so is its negative",
					"(λi:num. -COND(i < n, x(i), &0)) ∈ «space»",
					By(negationPadded, cut))
				_, shift := b.Obtain(
					"a unit shift d moves the negated cut into B",
					"∃d:(num → real). d ∈ «unitShiftRange» ∧ «plusShift»(d, λi:num. -COND(i < n, x(i), &0)) ∈ B",
					By(
						host,
						strip,
						negatedCut,
						At(UnitStripOrbitRepresentative, K, n, u, B, b.TermAs[point]("λi:num. -COND(i < n, x(i), &0)"))))
				unit, inverseShift := b.Obtain(
					"−d is the shift of a unit a",
					"∃a:complex. a ∈ nf_units(K) ∧ (λj:num. COND(j < n, log(|u(j, a)|), &0)) = «negativeVector»(d)",
					BySets(Normalized, negatedShifts, shift))
				b.Take(unit)
				coordinates := b.Have(
					"coordinate by coordinate, x shifted by a is the negative of the negated cut shifted by d",
					"(λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0)) = "+
						"«negativeVector»(«plusShift»(d, λi:num. -COND(i < n, x(i), &0)))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.Term("i < n"))
						c.When(
							"below n, log|u(i, a)| is −d(i)",
							func(e *Argument, below Fact) {
								logarithm := e.Have(
									"the shift of a is −d at i",
									"log(|u(i, a)|) = «negativeVector»(d, i)",
									By(below, inverseShift))
								e.Show(
									"so both sides are x(i) + log|u(i, a)|",
									ByArith(Normalized, below, logarithm, vec_space.VecAddDef))
							})
						c.Otherwise(
							"from n on d vanishes and both sides are 0",
							func(e *Argument, beyond Fact) {
								paddedD := e.Have(
									"d is padded",
									"vec⟨n⟩(&0, d)",
									By(negatedShifts, shift))
								vanishes := e.Have(
									"so d(i) = 0",
									"d(i) = &0",
									By(beyond, paddedD, vec_space.VecDef, nat_order.NotLessThan))
								e.Show(
									"and both sides are 0",
									ByArith(Normalized, beyond, vanishes, vec_space.VecAddDef))
							})
					}))
				padded := b.Have(
					"x shifted by a and cut off at n is padded",
					"vec⟨n⟩(&0, λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0))",
					By(vec_space.VecDef, nat_order.NotLessThan))
				negated := b.Have(
					"its negative is the negated cut shifted by d",
					"(λi:num. -COND(i < n, x(i) + log(|u(i, a)|), &0)) = "+
						"«plusShift»(d, λi:num. -COND(i < n, x(i), &0))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						coordinate := c.Have(
							"at j, by the coordinates above",
							"(λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0))(j) = "+
								"«negativeVector»(«plusShift»(d, λi:num. -COND(i < n, x(i), &0)), j)",
							By(coordinates))
						c.Show(
							"negating both sides",
							ByArith(Normalized, coordinate))
					}))
				reflection := b.Have(
					"so it lies in B",
					"(λi:num. -COND(i < n, x(i) + log(|u(i, a)|), &0)) ∈ B",
					By(negated, shift))
				inSpace := b.Have(
					"and the shifted x is a point of ℝⁿ",
					"(λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0)) ∈ «space»",
					BySets(padded))
				b.Show(
					"so a is a unit moving x into the reflected set",
					BySets(Normalized, reflection, inSpace, inverseShift))
			}))
		stripUnique := a.Have(
			"two unit shifts of one point into B coincide",
			Statement{
				Binders: "∀x y:(num → real). ∀a:complex.",
				Hypotheses: []string{
					"x ∈ B",
					"y ∈ B",
					"a ∈ nf_units(K)",
					"∀i:num. i < n ⇒ x(i) = y(i) + log(|u(i, a)|)",
				},
				Conclusion: "x = y",
			},
			By(strip, stripDef))
		reflectedUnique := a.Have(
			"and so do two unit shifts of one point into the reflected set",
			Statement{
				Binders: "∀x y:(num → real). ∀a:complex.",
				Hypotheses: []string{
					"x ∈ «reflected»",
					"y ∈ «reflected»",
					"a ∈ nf_units(K)",
					"∀i:num. i < n ⇒ x(i) = y(i) + log(|u(i, a)|)",
				},
				Conclusion: "x = y",
			},
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.FixAs[point]("y")
				b.FixAs[Complex]("a")
				given := b.Assume()
				reflections := b.Have(
					"−x and −y lie in B",
					"«negativeVector»(x) ∈ B ∧ «negativeVector»(y) ∈ B",
					BySets(given))
				shiftOfA := b.Have(
					"the shift of a is a unit shift",
					"(λj:num. COND(j < n, log(|u(j, a)|), &0)) ∈ «unitShiftRange»",
					BySets(given))
				negatedShift := b.Have(
					"and so is its negative",
					"(λi:num. -COND(i < n, log(|u(i, a)|), &0)) ∈ «unitShiftRange»",
					By(negatedShifts, shiftOfA))
				_, inverseUnit := b.Obtain(
					"the negative is the shift of a unit b",
					"∃b:complex. "+
						"    b ∈ nf_units(K) ∧ "+
						"    (λj:num. COND(j < n, log(|u(j, b)|), &0)) = λi:num. -COND(i < n, log(|u(i, a)|), &0)",
					BySets(Normalized, negatedShift))
				negatedRelation := b.Have(
					"−x is −y shifted by the unit b",
					"∀i:num. i < n ⇒ «negativeVector»(x, i) = «negativeVector»(y, i) + log(|u(i, b)|)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						logarithm := c.Have(
							"log|u(i, b)| is −log|u(i, a)|",
							"log(|u(i, b)|) = -log(|u(i, a)|)",
							By(below, inverseUnit))
						c.Show(
							"negating x(i) = y(i) + log|u(i, a)|",
							ByArith(Normalized, below, logarithm, given))
					}))
				reflectedEqual := b.Have(
					"so −x = −y, by uniqueness in B",
					"«negativeVector»(x) = «negativeVector»(y)",
					By(stripUnique, negatedRelation, inverseUnit, reflections))
				b.Do(Funext())
				b.FixAs[Nat]("i")
				coordinate := b.Have(
					"at each coordinate −x(i) = −y(i)",
					"«negativeVector»(x, i) = «negativeVector»(y, i)",
					By(Normalized, reflectedEqual))
				b.Show(
					"so x(i) = y(i)",
					ByArith(Normalized, coordinate))
			}))
		radius, bounded := a.Obtain(
			"B has width at most some R",
			"∃R:real. ∀x:(num → real). ∀i j:num. x ∈ B ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			By(strip, stripDef))
		reflectedBounded := a.Have(
			"the reflected set has the same width bound",
			"∀x:(num → real). ∀i j:num. x ∈ «reflected» ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				reflection := b.Have(
					"−x lies in B",
					"«negativeVector»(x) ∈ B",
					BySets(given))
				negated := b.Have(
					"so the coordinates of −x differ by at most R",
					"|«negativeVector»(x, i) - «negativeVector»(x, j)| ≤ R",
					By(reflection, given, bounded.At(b.TermAs[point]("«negativeVector»(x)"), i, j)))
				b.Show(
					"and |−x(i) + x(j)| = |x(i) − x(j)|",
					ByArith(Normalized, negated, real_sgn_abs.AbsEven))
			}))
		width := a.Have(
			"so the reflected set has bounded width",
			"∃R:real. ∀x:(num → real). ∀i j:num. x ∈ «reflected» ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			Derive(func(b *Argument) {
				b.Take(radius)
				b.Show(
					"R bounds it",
					By(reflectedBounded))
			}))
		radialB := a.Have(
			"B is invariant under a common radial shift",
			"∀x:(num → real). ∀r:real. x ∈ B ⇒ (λi:num. COND(i < n, x(i) + r, &0)) ∈ B",
			By(strip, stripDef))
		radial := a.Have(
			"and so is the reflected set",
			"∀x:(num → real). ∀r:real. x ∈ «reflected» ⇒ (λi:num. COND(i < n, x(i) + r, &0)) ∈ «reflected»",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.FixAs[Real]("r")
				xIn := b.Assume()
				reflection := b.Have(
					"−x lies in B",
					"«negativeVector»(x) ∈ B",
					BySets(xIn))
				shifted := b.Have(
					"so does −x shifted by −r",
					"(λi:num. COND(i < n, «negativeVector»(x, i) + -r, &0)) ∈ B",
					By(reflection, radialB.At(b.TermAs[point]("«negativeVector»(x)"), b.TermAs[Real]("-r"))))
				negation := b.Have(
					"which is the negative of x shifted by r",
					"(λi:num. -COND(i < n, x(i) + r, &0)) = λi:num. COND(i < n, «negativeVector»(x, i) + -r, &0)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.Term("i < n"))
						c.When(
							"below n, −(x(i) + r) = −x(i) − r",
							func(d *Argument, below Fact) {
								d.Show(
									"negating the sum",
									ByArith(Normalized, below))
							})
						c.Otherwise(
							"from n on both sides are 0",
							func(d *Argument, beyond Fact) {
								d.Show(
									"both cut off",
									ByArith(Normalized, beyond))
							})
					}))
				padded := b.Have(
					"x shifted by r and cut off at n is padded",
					"vec⟨n⟩(&0, λi:num. COND(i < n, x(i) + r, &0))",
					By(vec_space.VecDef, nat_order.NotLessThan))
				reflected := b.Have(
					"its negative lies in B",
					"(λi:num. -COND(i < n, x(i) + r, &0)) ∈ B",
					By(negation, shifted))
				inSpace := b.Have(
					"and it is a point of ℝⁿ",
					"(λi:num. COND(i < n, x(i) + r, &0)) ∈ «space»",
					BySets(padded))
				b.Show(
					"so it lies in the reflected set",
					BySets(reflected, inSpace))
			}))
		a.Show(
			"so the reflected set meets every clause of a unit strip for the chart u",
			Simp(Fwd(unit_theorem.NfUnitStripDef)),
			By(parts, reflectedBorel, representatives, reflectedUnique, width, radial))
	}),
})}

// UnitLogShiftsCountable — the logarithmic shifts of the units, the vectors
// log|u(j, a)| read through an archimedean chart, are countably many: each is
// an integer combination of the logarithms of a basis of the units, and the
// integer coefficient vectors are countable.
var UnitLogShiftsCountable = unitLogShiftsCountableThm{family.Add(registry.ProofEntry{
	Name: "UnitLogShiftsCountable",
	Key:  "prop_51fd418c7f94c36a",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex).",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)"},
		Conclusion: "countable(«unitShiftRange»)",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
			{Name: "coefficients", Text: "λm:num. " +
				"    indexed_functions({j:num | j < m - 1}, λj:num. int_of_num(0), λj:num. 𝕌⟨A:int⟩)"},
			{Name: "combination", Text: "λm:num. λε:(num → complex). λk:(num → int). λj:num. " +
				"    COND(j < n, Σ_{i<m - 1} real_of_int(k(i)) * log(|u(j, ε(i))|), &0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		host, chart Fact,
	) {
		m, v, ε, basis := a.Obtain3As[Nat, Fun2[Nat, Complex, Complex], Fun[Nat, Complex]](
			"choose a basis ε of the unit logarithms, read through a chart v of the m places",
			"∃m:num. ∃v:(num → complex → complex). ∃ε:(num → complex). nf_unit_basis(K, m, v, ε)",
			By(host, unit_theorem.UnitLogBasis),
			Named("m", "v", "ε"))
		uPlaces := a.Have(
			"u enumerates the archimedean places",
			"image(u, {i:num | i < n}) = nf_arch(K)",
			By(chart, unit_theorem.NfArchChartDef))
		vPlaces := a.Have(
			"so does v",
			"image(v, {i:num | i < m}) = nf_arch(K)",
			By(basis, unit_theorem.NfUnitBasisDef, unit_theorem.NfArchChartDef))
		combinations := a.TermAs[Fun2[Fun[Nat, Int], Nat, Real]](
			"λk:(num → int). λj:num. «combination»(m, ε, k, j)")
		lattice := a.Have(
			"the integer combinations of the basis logarithms are countably many",
			"countable(image(λk:(num → int). λj:num. «combination»(m, ε, k, j), «coefficients»(m)))",
			By(
				At(product_coordinates.LatticeCountable, a.TermAs[Nat]("m - 1")),
				At(
					cardinal.CountableImage.Inst(TypeBinder.BindA[Fun[Nat, Int]](), TypeBinder.BindB[Fun[Nat, Real]]()),
					combinations,
					a.TermAs[Set[Fun[Nat, Int]]]("«coefficients»(m)"))))
		eachUnit := a.Have(
			"each unit's shift is an integer combination of the basis logarithms",
			Statement{
				Binders:    "∀a:complex.",
				Hypotheses: []string{"a ∈ nf_units(K)"},
				Conclusion: "∃k:(num → int). " +
					"    k ∈ «coefficients»(m) ∧ " +
					"    (λj:num. «unitShift»(a, j)) = (λk:(num → int). λj:num. «combination»(m, ε, k, j))(k)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("a")
				unit := b.Assume()
				_, combination := b.ObtainAs[Fun[Nat, Int]](
					"at each of v's places the unit's logarithm is an integer combination k of the basis logarithms",
					"∃k:(num → int). ∀i:num. "+
						"    i < m ⇒ log(|v(i, a)|) = Σ_{j<m - 1} real_of_int(k(j)) * log(|v(i, ε(j))|)",
					By(unit, basis, At(unit_theorem.NfUnitBasisDef, K, m, v, ε)),
					Named("k"))
				padded := b.TermAs[Fun[Nat, Int]]("λi:num. COND(i < m - 1, k(i), 0)")
				inLattice := b.Have(
					"k padded with zeros from m − 1 on is an integer coefficient vector",
					"(λi:num. COND(i < m - 1, k(i), 0)) ∈ «coefficients»(m)",
					Derive(func(c *Argument) {
						vanish := c.Have(
							"the padding vanishes from m − 1 on",
							"∀j:num. m - 1 ≤ j ⇒ COND(j < m - 1, k(j), 0) = 0",
							ByArith())
						c.Show(
							"and the coefficients below m − 1 are integers",
							BySets(
								vanish,
								At(
									indexed_functions.IndexedFunctionsDef.Inst(TypeBinder.BindA[Int](), TypeBinder.BindI[Nat]()),
									c.TermAs[Set[Nat]]("{j:num | j < m - 1}"),
									c.TermAs[Fun[Nat, Int]]("λj:num. 0"),
									c.TermAs[Fun2[Nat, Int, Bool]]("λj:num. 𝕌"))))
					}))
				shift := b.Have(
					"and the combination with these coefficients is the unit's shift",
					"(λj:num. «unitShift»(a, j)) = "+
						"(λk:(num → int). λj:num. «combination»(m, ε, k, j))(λi:num. COND(i < m - 1, k(i), 0))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j < n"))
						c.When(
							"at a place index j < n, u(j) is v at some index l",
							func(d *Argument, below Fact) {
								inPlaces := d.Have(
									"u(j) is an archimedean place",
									"u(j) ∈ nf_arch(K)",
									BySets(below, uPlaces))
								l, atL := d.ObtainAs[Nat](
									"so u(j) is v(l) for some l < m",
									"∃l:num. l < m ∧ v(l) = u(j)",
									BySets(inPlaces, vPlaces),
									Named("l"))
								atPlace := d.Have(
									"so the unit's logarithm at u(j) is the combination with coefficients k",
									"log(|u(j, a)|) = Σ_{i<m - 1} real_of_int(k(i)) * log(|u(j, ε(i))|)",
									By(combination.At(l), atL))
								termwise := d.Have(
									"below m − 1 padding leaves each coefficient as it is",
									Statement{
										Binders:    "∀i:num.",
										Hypotheses: []string{"i ∈ {i:num | i < m - 1}"},
										Conclusion: "real_of_int(k(i)) * log(|u(j, ε(i))|) = " +
											"real_of_int(COND(i < m - 1, k(i), 0)) * log(|u(j, ε(i))|)",
									},
									BySets())
								samePadded := d.Have(
									"so padding does not change the combination",
									"Σ_{i<m - 1} real_of_int(k(i)) * log(|u(j, ε(i))|) = "+
										"Σ_{i<m - 1} real_of_int(COND(i < m - 1, k(i), 0)) * log(|u(j, ε(i))|)",
									By(
										termwise,
										At(
											real_sum.Congruence.Inst[Nat](),
											d.TermAs[Set[Nat]]("{i:num | i < m - 1}"),
											d.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i)) * log(|u(j, ε(i))|)"),
											d.TermAs[Fun[Nat, Real]](
												"λi:num. real_of_int(COND(i < m - 1, k(i), 0)) * log(|u(j, ε(i))|)"))))
								d.Show(
									"so the shift at j is the padded combination",
									By(below, atPlace, samePadded))
							})
						c.Otherwise(
							"beyond n both vanish",
							func(d *Argument, beyond Fact) {
								d.Show(
									"both are zero there",
									By(beyond))
							})
					}))
				b.Take(padded)
				b.Show(
					"so the padded k serves",
					By(inLattice, shift))
			}))
		inImage := a.Have(
			"so every unit shift is one of those combinations",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ «unitShiftRange»"},
				Conclusion: "y ∈ image(λk:(num → int). λj:num. «combination»(m, ε, k, j), «coefficients»(m))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				yIn := b.Assume()
				_, shiftOf := b.ObtainAs[Complex](
					"y is the shift of a unit a",
					"∃a:complex. a ∈ nf_units(K) ∧ y = λj:num. «unitShift»(a, j)",
					BySets(yIn),
					Named("a"))
				_, combination := b.ObtainAs[Fun[Nat, Int]](
					"which is an integer combination with coefficients k",
					"∃k:(num → int). "+
						"    k ∈ «coefficients»(m) ∧ "+
						"    (λj:num. «unitShift»(a, j)) = (λk:(num → int). λj:num. «combination»(m, ε, k, j))(k)",
					By(shiftOf, eachUnit),
					Named("k"))
				equal := b.Have(
					"so y is that combination",
					"y = (λk:(num → int). λj:num. «combination»(m, ε, k, j))(k)",
					By(shiftOf, combination))
				b.Show(
					"and lies in the image",
					BySets(equal, combination))
			}))
		contained := a.Have(
			"so the unit shifts lie among those combinations",
			"«unitShiftRange» ⊆ image(λk:(num → int). λj:num. «combination»(m, ε, k, j), «coefficients»(m))",
			BySets(inImage))
		a.Show(
			"a subset of a countable set is countable",
			By(lattice, contained, cardinal.CountableSubset))
	}),
})}

// UnitLogShiftQuotient — for units a and b, a·b⁻¹ is a unit whose logarithmic
// shift is the shift of a minus that of b: at an archimedean place the
// logarithm of a product is the sum of the logarithms, and that of an inverse
// unit is the negative.
var UnitLogShiftQuotient = unitLogShiftQuotientThm{family.Add(registry.ProofEntry{
	Name: "UnitLogShiftQuotient",
	Key:  "prop_3d5ad460cab822cf",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀a b:complex.",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)", "a ∈ nf_units(K)", "b ∈ nf_units(K)"},
		Conclusion: "a * K.inv(b) ∈ nf_units(K) ∧ " +
			"(λj:num. «unitShift»(a * K.inv(b), j)) = " +
			"vec_sub(real_sub, λj:num. «unitShift»(a, j), λj:num. «unitShift»(b, j))",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		a, b *Expr[Complex],
		host, chart, aUnit, bUnit Fact,
	) {
		inverse := arg.TermAs[Complex]("K.inv(b)")
		shiftA := arg.TermAs[Fun[Nat, Real]]("λj:num. «unitShift»(a, j)")
		shiftB := arg.TermAs[Fun[Nat, Real]]("λj:num. «unitShift»(b, j)")
		aNonzero := arg.Have(
			"a is a nonzero element of K, and the inverse of b is a unit",
			"a ∈ K.carrier ∧ a ≠ complex_of_real(&0) ∧ K.inv(b) ∈ nf_units(K)",
			By(host, aUnit, bUnit, At(unit_theorem.UnitInverseIn, K, a), At(unit_theorem.UnitInverseIn, K, b)))
		inverseNonzero := arg.Have(
			"the inverse of b is a nonzero element of K",
			"K.inv(b) ∈ K.carrier ∧ K.inv(b) ≠ complex_of_real(&0)",
			By(host, aNonzero, At(unit_theorem.UnitInverseIn, K, inverse)))
		quotientUnit := arg.Have(
			"a·b⁻¹ is a unit",
			"a * K.inv(b) ∈ nf_units(K)",
			By(host, aUnit, aNonzero, At(unit_theorem.UnitProduct, K, a, inverse)))
		places := arg.Have(
			"u enumerates the archimedean places",
			"image(u, {j:num | j < n}) = nf_arch(K)",
			By(chart, unit_theorem.NfArchChartDef))
		shift := arg.Have(
			"its shift is the shift of a minus that of b",
			"(λj:num. «unitShift»(a * K.inv(b), j)) = "+
				"vec_sub(real_sub, λj:num. «unitShift»(a, j), λj:num. «unitShift»(b, j))",
			Funext(),
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Cases(c.TermAs[Bool]("i < n"))
				c.When(
					"at a place index i < n the logarithm turns the quotient into a difference",
					func(d *Argument, below Fact) {
						embedding := d.Have(
							"u(i) is an archimedean embedding",
							"u(i) ∈ nf_embeddings(K)",
							BySets(below, places, At(number_field_lattice.ArchPlaces, K)))
						product := d.Have(
							"the logarithm of |u(i, a·b⁻¹)| is the sum of those of a and b⁻¹",
							"log(|u(i, a * K.inv(b))|) = log(|u(i, a)|) + log(|u(i, K.inv(b))|)",
							By(
								host,
								aNonzero,
								inverseNonzero,
								embedding,
								At(unit_theorem.PlaceLogMul, K, d.TermAs[Fun[Complex, Complex]]("u(i)"), a, inverse)))
						inverted := d.Have(
							"and that of b⁻¹ is the negative of that of b",
							"log(|u(i, K.inv(b))|) = -log(|u(i, b)|)",
							By(
								host,
								bUnit,
								embedding,
								At(unit_theorem.UnitLogInverse, K, d.TermAs[Fun[Complex, Complex]]("u(i)"), b)))
						d.Show(
							"so the shift at i is the difference",
							ByArith(
								below,
								product,
								inverted,
								At(vec_space.VecSubDef.Inst[Real](), d.TermAs[Op[Real]]("real_sub"), shiftA, shiftB, i)))
					})
				c.Otherwise(
					"beyond n all three shifts vanish",
					func(d *Argument, beyond Fact) {
						d.Show(
							"so the shift is zero, as is the difference",
							ByArith(
								beyond,
								At(vec_space.VecSubDef.Inst[Real](), d.TermAs[Op[Real]]("real_sub"), shiftA, shiftB, i)))
					})
			}))
		arg.Show(
			"so a·b⁻¹ is a unit with that shift",
			By(quotientUnit, shift))
	}),
})}

// UnitLogShiftNegative — a logarithmic unit shift vanishes from n on, and its
// negative is the shift of the inverse unit.
var UnitLogShiftNegative = unitLogShiftNegativeThm{family.Add(registry.ProofEntry{
	Name: "UnitLogShiftNegative",
	Key:  "prop_7ec6ed0d2f610312",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀d:(num → real).",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)", "d ∈ «unitShiftRange»"},
		Conclusion: "vec⟨n⟩(&0, d) ∧ (λi:num. -d(i)) ∈ «unitShiftRange»",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		d *Arrow[Nat, Real],
		host, chart, dIn Fact,
	) {
		unit, shiftOf := a.ObtainAs[Complex](
			"d is the shift of a unit a",
			"∃a:complex. a ∈ nf_units(K) ∧ d = λj:num. «unitShift»(a, j)",
			BySets(dIn),
			Named("a"))
		padded := a.Have(
			"a unit shift vanishes from n on",
			"vec⟨n⟩(&0, λj:num. «unitShift»(a, j))",
			ByArith(vec_space.VecDef))
		inverseUnit := a.Have(
			"the inverse of a is a unit",
			"K.inv(a) ∈ nf_units(K)",
			By(host, shiftOf, At(unit_theorem.UnitInverseIn, K, unit)))
		places := a.Have(
			"u enumerates the archimedean places",
			"image(u, {i:num | i < n}) = nf_arch(K)",
			By(chart, unit_theorem.NfArchChartDef))
		negated := a.Have(
			"the shift of the inverse of a is the negative of the shift of a",
			"(λj:num. «unitShift»(K.inv(a), j)) = λi:num. -«unitShift»(a, i)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < n"))
				b.When(
					"at a place index j < n the logarithm of an inverse unit is the negative",
					func(c *Argument, below Fact) {
						embedding := c.Have(
							"u(j) is an archimedean embedding",
							"u(j) ∈ nf_embeddings(K)",
							BySets(below, places, At(number_field_lattice.ArchPlaces, K)))
						c.Show(
							"so the shifts at j are negatives",
							By(
								host,
								shiftOf,
								embedding,
								below,
								At(unit_theorem.UnitLogInverse, K, c.TermAs[Fun[Complex, Complex]]("u(j)"), unit)))
					})
				b.Otherwise(
					"beyond n both vanish",
					func(c *Argument, beyond Fact) {
						c.Show(
							"both are zero there",
							ByArith(beyond))
					})
			}))
		negatedD := a.Have(
			"so −d is the shift of the inverse of a",
			"(λi:num. -d(i)) = λj:num. «unitShift»(K.inv(a), j)",
			By(negated, shiftOf))
		negatedIn := a.Have(
			"so −d is a unit shift",
			"(λi:num. -d(i)) ∈ «unitShiftRange»",
			BySets(negatedD, inverseUnit))
		a.Show(
			"and d, a unit shift, is padded",
			By(shiftOf, padded, negatedIn))
	}),
})}

// UnitStripOrbitRepresentative — a unit strip B meets the orbit of each point
// of ℝⁿ under the logarithmic unit shifts exactly once: some unit shifts x
// into B, and two shifts of x into B differ by the shift of a unit, which the
// strip's uniqueness clause rules out unless they agree.
var UnitStripOrbitRepresentative = unitStripOrbitRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "UnitStripOrbitRepresentative",
	Key:  "prop_a1a832cb17714c6b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀n:num. " +
			"∀u:(num → complex → complex). " +
			"∀B:set(num → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_unit_strip(K, n, u, nf_units(K), B)",
			"x ∈ {x:num → real | vec⟨n⟩(real_of_num(0), x)}",
		},
		Conclusion: "∃d:(num → real). " +
			"    d ∈ «unitShiftRange» ∧ " +
			"    (∀e:(num → real). e ∈ «unitShiftRange» ⇒ (vec_add(real_add, x, e) ∈ B ⇔ e = d))",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		B *Expr[Set[Fun[Nat, Real]]],
		x *Arrow[Nat, Real],
		host, strip, xIn Fact,
	) {
		type point = Fun[Nat, Real]
		units := a.TermAs[Set[Complex]]("nf_units(K)")
		stripLaws := At(unit_theorem.NfUnitStripDef, K, n, u, units, B)
		unit, intoB := a.ObtainAs[Complex](
			"some unit a shifts x into B",
			"∃a:complex. a ∈ nf_units(K) ∧ (λj:num. COND(j < n, x(j) + log(|u(j, a)|), &0)) ∈ B",
			By(strip, stripLaws),
			Named("a"))
		shiftA := a.TermAs[point]("λj:num. «unitShift»(a, j)")
		paddedX := a.Have(
			"x is padded",
			"vec⟨n⟩(&0, x)",
			BySets(xIn))
		aShift := a.Have(
			"the shift of a is a unit shift",
			"(λj:num. «unitShift»(a, j)) ∈ «unitShiftRange»",
			BySets(intoB))
		translate := a.Have(
			"x translated by the shift of a is that point of B",
			"vec_add(real_add, x, λj:num. «unitShift»(a, j)) = λj:num. COND(j < n, x(j) + log(|u(j, a)|), &0)",
			Funext(),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				translateAt := At(vec_space.VecAddDef.Inst[Real](), b.TermAs[Op[Real]]("real_add"), x, shiftA, i)
				b.Cases(b.TermAs[Bool]("i < n"))
				b.When(
					"below n the coordinates add",
					func(c *Argument, below Fact) {
						c.Show(
							"so the coordinate at i is x(i) + log|u(i, a)|",
							ByArith(below, translateAt))
					})
				b.Otherwise(
					"from n on both vanish",
					func(c *Argument, beyond Fact) {
						c.Show(
							"since x vanishes there",
							ByArith(
								beyond,
								paddedX,
								translateAt,
								At(vec_space.VecDef.Inst[Real](), c.TermAs[Real]("&0"), n, x)))
					})
			}))
		translateIn := a.Have(
			"so x translated by the shift of a lies in B",
			"vec_add(real_add, x, λj:num. «unitShift»(a, j)) ∈ B",
			By(translate, intoB))
		onlyShift := a.Have(
			"and no other unit shift translates x into B",
			Statement{
				Binders:    "∀e:(num → real).",
				Hypotheses: []string{"e ∈ «unitShiftRange»"},
				Conclusion: "vec_add(real_add, x, e) ∈ B ⇔ e = λj:num. «unitShift»(a, j)",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[point]("e")
				eIn := b.Assume()
				b.Iff()
				b.Forward(
					"a unit shift e translating x into B is the shift of a",
					func(c *Argument, eIntoB Fact) {
						other, shiftOf := c.ObtainAs[Complex](
							"e is the shift of a unit b",
							"∃b:complex. b ∈ nf_units(K) ∧ e = λj:num. «unitShift»(b, j)",
							BySets(eIn),
							Named("b"))
						chart := c.Have(
							"u is an archimedean chart",
							"nf_arch_chart(K, n, u)",
							By(strip, unit_theorem.NfUnitStripDef))
						quotient := c.Have(
							"b·a⁻¹ is a unit whose shift is e minus the shift of a",
							"b * K.inv(a) ∈ nf_units(K) ∧ "+
								"(λj:num. «unitShift»(b * K.inv(a), j)) = vec_sub(real_sub, e, λj:num. «unitShift»(a, j))",
							By(host, chart, intoB, shiftOf, At(UnitLogShiftQuotient, K, n, u, other, unit)))
						quotientAt := c.Have(
							"so at each index the shift of b·a⁻¹ is e minus the shift of a",
							"∀j:num. «unitShift»(b * K.inv(a), j) = vec_sub(real_sub, e, λj:num. «unitShift»(a, j), j)",
							By(quotient))
						differ := c.Have(
							"so below n the two translates of x differ by the logarithms of b·a⁻¹",
							Statement{
								Binders:    "∀j:num.",
								Hypotheses: []string{"j < n"},
								Conclusion: "vec_add(real_add, x, e, j) = " +
									"vec_add(real_add, x, λj:num. «unitShift»(a, j), j) + log(|u(j, b * K.inv(a))|)",
							},
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								below := d.Assume()
								d.Show(
									"adding coordinatewise",
									ByArith(
										below,
										quotientAt.At(j),
										At(vec_space.VecSubDef.Inst[Real](), d.TermAs[Op[Real]]("real_sub"), e, shiftA, j),
										At(vec_space.VecAddDef.Inst[Real](), d.TermAs[Op[Real]]("real_add"), x, e, j),
										At(vec_space.VecAddDef.Inst[Real](), d.TermAs[Op[Real]]("real_add"), x, shiftA, j)))
							}))
						same := c.Have(
							"so the strip, meeting each orbit once, holds them as one point",
							"vec_add(real_add, x, e) = vec_add(real_add, x, λj:num. «unitShift»(a, j))",
							By(differ, eIntoB, translateIn, strip, quotient, stripLaws))
						pointwise := c.Have(
							"so the two translates agree at every index",
							"∀j:num. vec_add(real_add, x, e, j) = vec_add(real_add, x, λj:num. «unitShift»(a, j), j)",
							By(same))
						c.Show(
							"so e is the shift of a",
							Funext(),
							c.ForEach(func(j *Expr[Nat]) Action {
								return ByArith(
									pointwise.At(j),
									At(vec_space.VecAddDef.Inst[Real](), c.TermAs[Op[Real]]("real_add"), x, e, j),
									At(vec_space.VecAddDef.Inst[Real](), c.TermAs[Op[Real]]("real_add"), x, shiftA, j))
							}))
					})
				b.Backward(
					"the shift of a translates x into B",
					func(c *Argument, eIsShift Fact) {
						c.Show(
							"as found",
							By(eIsShift, translateIn))
					})
			}))
		a.Take(shiftA)
		a.Show(
			"so the shift of a is the one unit shift of x into B",
			By(aShift, onlyShift))
	}),
})}
