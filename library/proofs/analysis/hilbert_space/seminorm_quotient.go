// seminorm_quotient.go — the quotient of a module by the kernel of a
// seminorm: the seminorm descends to a norm on it, and completeness in the
// seminorm makes the quotient a Banach space.

package hilbert_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// SeminormQuotientNormed — a seminorm descends to a norm on the quotient
// by its kernel. Translating by a kernel vector preserves the seminorm
// by the triangle inequality in both directions.
var SeminormQuotientNormed = seminormQuotientNormedThm{family.Add(registry.ProofEntry{
	Name: "SeminormQuotientNormed",
	Key:  "prop_b6ebe66c54f4bf4c",
	Build: family.Theorem(SeminormDef.Statement(Statement{
		Conclusion: "submodule(complex_ring, M, seminorm_kernel(M, v)) ∧ " +
			"complex_normed_space(«Q», quotient_norm(v)) ∧ " +
			"(∀x:A. x ∈ M.carrier ⇒ quotient_norm(v, left_coset(M.add, x, seminorm_kernel(M, v))) = v(x))",
	}), func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], seminorm Fact) {
		laws := a.Conjuncts(
			a.Unfolded(seminorm, SeminormDef),
			"the underlying complex module",
			"the seminorm vanishes at zero",
			"the seminorm is nonnegative",
			"the triangle inequality",
			"absolute homogeneity")
		moduleOn, vanishesAtZero, nonnegative, triangle, homogeneous :=
			laws[0], laws[1], laws[2], laws[3], laws[4]
		additive := module.AddGroupOn.Read(moduleOn)
		kernel := a.TermAs[Set[A]]("seminorm_kernel(M, v)")
		zero := a.TermAs[A]("M.zero")
		inKernel := a.Have(
			"the kernel consists of the vectors where the seminorm vanishes",
			"∀u:A. u ∈ seminorm_kernel(M, v) ⇔ u ∈ M.carrier ∧ v(u) = &0",
			Simp(Fwd(SeminormKernelDef)),
			BySets())
		within := a.Have(
			"the kernel lies in the carrier",
			"seminorm_kernel(M, v) ⊆ M.carrier",
			Simp(Fwd(set_basic.SubsetDef)),
			By(inKernel))
		zeroM := a.Have(
			"zero is a vector of M",
			"M.zero ∈ M.carrier",
			By(group.OneIn.Read(additive)))
		zeroK := a.Have(
			"zero belongs to the kernel",
			"M.zero ∈ seminorm_kernel(M, v)",
			By(zeroM, vanishesAtZero, inKernel.At(zero)))
		sums := a.Have(
			"the sum of vectors in the kernel lies in the kernel",
			"∀u w:A. u ∈ seminorm_kernel(M, v) ∧ w ∈ seminorm_kernel(M, v) ⇒ u + w ∈ seminorm_kernel(M, v)",
			Derive(func(b *Argument) {
				u, w := b.FixAs[A]("u"), b.FixAs[A]("w")
				points := b.Conjuncts(
					b.Assume(),
					"u is in the kernel",
					"w is in the kernel")
				uK := b.Conjuncts(
					b.Unfolded(points[0], SeminormKernelDef),
					"u lies in M",
					"v vanishes at u")
				wK := b.Conjuncts(
					b.Unfolded(points[1], SeminormKernelDef),
					"w lies in M",
					"v vanishes at w")
				sum := b.TermAs[A]("u + w")
				sumM := b.Have(
					"the sum lies in M",
					"u + w ∈ M.carrier",
					By(uK[0], wK[0], group.MulIn.Read(additive).AsFact().At(u, w)))
				sumZero := b.Have(
					"the triangle inequality bounds the seminorm of the sum by zero",
					"v(u + w) = &0",
					ByArith(uK[0], wK[0], sumM, uK[1], wK[1], nonnegative.At(sum), triangle.At(u, w)))
				b.Show(
					"the sum belongs to the kernel",
					By(sumM, sumZero, inKernel.At(sum)))
			}))
		scaled := a.Have(
			"the kernel is closed under scalar multiplication",
			Statement{
				Binders:    "∀c:complex. ∀u:A.",
				Hypotheses: []string{"c ∈ complex_ring.carrier", "u ∈ seminorm_kernel(M, v)"},
				Conclusion: "c • u ∈ seminorm_kernel(M, v)",
			},
			Derive(func(b *Argument) {
				c, u := b.FixAs[Complex]("c"), b.FixAs[A]("u")
				given := b.Conjuncts(
					b.Assume(),
					"c is a scalar",
					"u lies in the kernel")
				uK := b.Conjuncts(
					b.Unfolded(given[1], SeminormKernelDef),
					"u lies in M",
					"v vanishes at u")
				scaledM := b.Have(
					"the scaled vector lies in M",
					"c • u ∈ M.carrier",
					By(given[0], uK[0], module.SmulIn.Read(moduleOn).AsFact().At(c, u)))
				scaledZero := b.Have(
					"absolute homogeneity gives seminorm zero",
					"v(c • u) = &0",
					ByArith(uK[0], uK[1], homogeneous.At(c, u)))
				b.Show(
					"the scaled vector belongs to the kernel",
					By(scaledM, scaledZero, inKernel.At(b.TermAs[A]("c • u"))))
			}))
		sub := a.Have(
			"the kernel contains zero and is closed under sums and scaling",
			"submodule(complex_ring, M, seminorm_kernel(M, v))",
			By(within, zeroK, sums, scaled, submodule.SubmoduleCriterion.Read(moduleOn).At(kernel)))
		subgroup := a.Have(
			"the kernel is a subgroup of the vector addition",
			"subgroup(module_additive_group(M), seminorm_kernel(M, v))",
			By(submodule.SubmoduleSubgroup.Read(sub)))

		constant := a.Have(
			"the seminorm is constant on the coset of each vector of M",
			"∀x y:A. x ∈ M.carrier ∧ y ∈ left_coset(M.add, x, seminorm_kernel(M, v)) ⇒ v(y) = v(x)",
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				points := b.Conjuncts(
					b.Assume(),
					"x is a vector of M",
					"y lies in the coset of x")
				xM, yCoset := points[0], points[1]
				yM := b.Have(
					"the coset lies in M",
					"y ∈ M.carrier",
					BySets(xM, yCoset, within, group.LeftCosetIn.Read(additive).AsFact().At(x, kernel)))
				k, difference := b.LetAs[A]("k", "-x + y")
				neg := b.TermAs[A]("-k")
				kK := b.Have(
					"the difference belongs to the kernel",
					"k ∈ seminorm_kernel(M, v)",
					By(
						difference,
						within,
						xM,
						yM,
						yCoset,
						group.InLeftCosetOn.Read(additive).AsFact().At(x, y, kernel)))
				negK := b.Have(
					"the negative difference belongs to the kernel",
					"-k ∈ seminorm_kernel(M, v)",
					By(kK, submodule.SubmoduleNeg.Read(sub).AsFact().At(k)))
				kParts := b.Conjuncts(
					b.Unfolded(kK, SeminormKernelDef),
					"k is a vector of M",
					"v vanishes at k")
				negParts := b.Conjuncts(
					b.Unfolded(negK, SeminormKernelDef),
					"-k is a vector of M",
					"v vanishes at -k")
				addBack := b.Have(
					"adding k to x recovers y",
					"x + k = y",
					By(Normalized, xM, yM, difference, group.MulInvCancelLeftOn.Read(additive).AsFact().At(x, y)))
				subtractBack := b.Have(
					"subtracting k from y recovers x",
					"y + -k = x",
					By(Normalized, xM, kParts[0], addBack, group.MulInvCancelRightOn.Read(additive).AsFact().At(k, x)))
				upper := b.Have(
					"y is x plus a null vector, so the triangle inequality bounds v(y) by v(x)",
					"v(y) ≤ v(x)",
					ByArith(xM, kParts[0], addBack, kParts[1], triangle.At(x, k)))
				lower := b.Have(
					"x is y minus a null vector, so the triangle inequality bounds v(x) by v(y)",
					"v(x) ≤ v(y)",
					ByArith(yM, negParts[0], subtractBack, negParts[1], triangle.At(y, neg)))
				b.Show(
					"the two bounds give equality",
					ByArith(upper, lower))
			}))
		evaluate := a.Have(
			"the quotient norm reads the seminorm at any representative",
			"∀x:A. x ∈ M.carrier ⇒ quotient_norm(v, left_coset(M.add, x, seminorm_kernel(M, v))) = v(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xM := b.Assume()
				self := b.Have(
					"x belongs to its own coset",
					"x ∈ left_coset(M.add, x, seminorm_kernel(M, v))",
					By(xM, subgroup, group.InOwnLeftCosetOn.Read(additive).AsFact().At(x, kernel)))
				point, chosen := b.ObtainChosen(
					"the coset contains x, so its chosen point is a member",
					"∃z:A. z ∈ left_coset(M.add, x, seminorm_kernel(M, v))",
					self)
				b.Show(
					"the chosen representative has the same seminorm as x",
					Simp(Fwd(QuotientNormDef), Fwd(equivalence.InducedMapDef)),
					By(xM, chosen, constant.At(x, point)))
			}))

		representative := a.Have(
			"each quotient vector is the coset of a vector of M",
			Statement{
				Binders:    "∀T:set(A).",
				Hypotheses: []string{"T ∈ «Q».carrier"},
				Conclusion: "∃x:A. T = left_coset(M.add, x, seminorm_kernel(M, v)) ∧ x ∈ M.carrier",
			},
			By(within, submodule.QuotientCarrierCoset.Read(moduleOn).AsFact().At(kernel)))
		quotientModule := a.Have(
			"the quotient by the kernel is a complex module",
			"module_on(complex_ring, «Q»)",
			By(sub, submodule.QuotientModuleOn.Read(moduleOn).At(kernel)))
		quotientZero := a.Have(
			"the zero of the quotient is the kernel",
			"«Q».zero = seminorm_kernel(M, v)",
			Simp(Fwd(submodule.QuotientModuleDef)),
			Basic())
		separation := a.Have(
			"the quotient norm is nonnegative and vanishes only at the zero coset",
			"∀T:set(A). T ∈ «Q».carrier ⇒ &0 ≤ quotient_norm(v, T) ∧ (quotient_norm(v, T) = &0 ⇔ T = «Q».zero)",
			Derive(func(b *Argument) {
				T := b.FixAs[Set[A]]("T")
				TQ := b.Assume()
				x, rep := b.UnpackAs[A](GroupPremises(TQ, representative.At(T)), "x")
				normT := b.Have(
					"the norm of T is the seminorm of x",
					"quotient_norm(v, T) = v(x)",
					By(Normalized, rep, evaluate.At(x)))
				zeroCoset := b.Have(
					"T equals the kernel exactly when x belongs to the kernel",
					"T = seminorm_kernel(M, v) ⇔ x ∈ seminorm_kernel(M, v)",
					By(
						Normalized,
						rep,
						subgroup,
						quotient_group.LeftCosetIsSubgroupIffIn.Read(additive).AsFact().At(x, kernel)))
				b.Show(
					"use nonnegativity on x and the kernel criterion for equality to zero",
					ByArith(rep, normT, zeroCoset, quotientZero, nonnegative.At(x), inKernel.At(x)))
			}))
		quotientTriangle := a.Have(
			"the quotient norm inherits the triangle inequality",
			Statement{
				Binders:    "∀T W:set(A).",
				Hypotheses: []string{"T ∈ «Q».carrier", "W ∈ «Q».carrier"},
				Conclusion: "quotient_norm(v, «Q».add(T, W)) ≤ quotient_norm(v, T) + quotient_norm(v, W)",
			},
			Derive(func(b *Argument) {
				T, W := b.FixAs[Set[A]]("T"), b.FixAs[Set[A]]("W")
				cosets := b.Conjuncts(
					b.Assume(),
					"T lies in the quotient",
					"W lies in the quotient")
				x, repT := b.UnpackAs[A](GroupPremises(cosets[0], representative.At(T)), "x")
				y, repW := b.UnpackAs[A](GroupPremises(cosets[1], representative.At(W)), "y")
				normT := b.Have(
					"the norm of T is the seminorm of x",
					"quotient_norm(v, T) = v(x)",
					By(Normalized, repT, evaluate.At(x)))
				normW := b.Have(
					"the norm of W is the seminorm of y",
					"quotient_norm(v, W) = v(y)",
					By(Normalized, repW, evaluate.At(y)))
				sumM := b.Have(
					"the sum of representatives lies in M",
					"x + y ∈ M.carrier",
					By(repT, repW, group.MulIn.Read(additive).AsFact().At(x, y)))
				sumCoset := b.Have(
					"the sum of the cosets is represented by the sum of the representatives",
					"«Q».add(T, W) = left_coset(M.add, x + y, seminorm_kernel(M, v))",
					By(repT, repW, sub, submodule.QuotientAddCoset.Read(moduleOn).AsFact().At(kernel, x, y)))
				b.Show(
					"apply the ambient triangle inequality to the representatives",
					ByArith(
						repT,
						repW,
						sumM,
						normT,
						normW,
						sumCoset,
						evaluate.At(b.TermAs[A]("x + y")),
						triangle.At(x, y)))
			}))
		quotientHomogeneous := a.Have(
			"the quotient norm inherits absolute homogeneity",
			Statement{
				Binders:    "∀c:complex. ∀T:set(A).",
				Hypotheses: []string{"T ∈ «Q».carrier"},
				Conclusion: "quotient_norm(v, «Q».smul(c, T)) = |c| * quotient_norm(v, T)",
			},
			Derive(func(b *Argument) {
				c, T := b.FixAs[Complex]("c"), b.FixAs[Set[A]]("T")
				TQ := b.Assume()
				x, rep := b.UnpackAs[A](GroupPremises(TQ, representative.At(T)), "x")
				normT := b.Have(
					"the norm of T is the seminorm of x",
					"quotient_norm(v, T) = v(x)",
					By(Normalized, rep, evaluate.At(x)))
				cR := b.Have(
					"every complex number is a scalar of the complex ring",
					"c ∈ complex_ring.carrier",
					By(complexScalar(c)))
				scaledM := b.Have(
					"scaling the representative gives a vector of M",
					"c • x ∈ M.carrier",
					By(cR, rep, module.SmulIn.Read(moduleOn).AsFact().At(c, x)))
				scaledCoset := b.Have(
					"scaling a coset scales its representative",
					"«Q».smul(c, T) = left_coset(M.add, c • x, seminorm_kernel(M, v))",
					Simp(Fwd(submodule.QuotientModuleDef)),
					By(rep, cR, sub, submodule.QuotientSmulCoset.Read(moduleOn).AsFact().At(kernel, c, x)))
				b.Show(
					"apply ambient homogeneity to the representative",
					ByArith(rep, scaledM, normT, scaledCoset, evaluate.At(b.TermAs[A]("c • x")), homogeneous.At(c, x)))
			}))
		normed := a.Have(
			"the quotient seminorm satisfies the norm laws",
			"complex_normed_space(«Q», quotient_norm(v))",
			Simp(Fwd(NormedSpace)),
			By(quotientModule, separation, quotientTriangle, quotientHomogeneous))
		a.Show(
			"the kernel is a submodule and the quotient norm agrees with the seminorm on representatives",
			By(sub, normed, evaluate))
	}),
})}

// SeminormQuotientComplete — completeness in the seminorm gives a Banach
// quotient. A Cauchy sequence of cosets lifts to a Cauchy sequence of
// representatives, whose limit projects to a limit of the cosets.
var SeminormQuotientComplete = seminormQuotientCompleteThm{family.Add(registry.ProofEntry{
	Name: "SeminormQuotientComplete",
	Reading: "The predicate metric_cauchy is a condition on a carrier and distance " +
		"function and does not itself require separation. It therefore expresses the " +
		"intended Cauchy condition for a seminorm before passage to its quotient.",
	Key: "prop_c5bc2e2e6dc84185",
	Build: family.Theorem(SeminormDef.Statement(Statement{
		Hypotheses: []string{
			"∀f:(num → A). " +
				"    metric_cauchy(M.carrier, norm_distance(M, v), f) ⇒ " +
				"    ∃x:A. x ∈ M.carrier ∧ real_converges_to(λn:num. v(M.add(f(n), M.neg(x))), &0)",
		},
		Conclusion: "complex_banach_space(«Q», quotient_norm(v))",
		Abbrev: Abbrev{
			{Name: "D", Text: "norm_distance(«Q», quotient_norm(v))"},
		},
	}), func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], seminorm, limits Fact) {
		quotient := a.Conjuncts(
			SeminormQuotientNormed.Read(seminorm),
			"the seminorm kernel is a submodule",
			"the quotient has a norm",
			"the norm of a coset is the seminorm of its representative")
		sub, normed, evaluate := quotient[0], quotient[1], quotient[2]
		moduleOn := a.Have(
			"M is a complex module",
			"module_on(complex_ring, M)",
			By(seminorm, SeminormDef.At(M, v)))
		additive := module.AddGroupOn.Read(moduleOn)
		kernel := a.TermAs[Set[A]]("seminorm_kernel(M, v)")
		within := a.Have(
			"the kernel lies in M",
			"seminorm_kernel(M, v) ⊆ M.carrier",
			By(submodule.SubmoduleSubset.Read(sub)))
		cosetDistance := a.Have(
			"the distance between cosets is the seminorm distance between representatives",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
				Conclusion: "«D»(left_coset(M.add, x, seminorm_kernel(M, v)), " +
					"    left_coset(M.add, y, seminorm_kernel(M, v))) = " +
					"norm_distance(M, v, x, y)",
			},
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				points := b.Conjuncts(
					b.Assume(),
					"x is a vector of M",
					"y is a vector of M")
				neg := b.TermAs[A]("-y")
				difference := b.TermAs[A]("x + -y")
				negM := b.Have(
					"the negative of y lies in M",
					"-y ∈ M.carrier",
					By(points[1], group.InvIn.Read(additive).AsFact().At(y)))
				differenceM := b.Have(
					"the difference lies in M",
					"x + -y ∈ M.carrier",
					By(points[0], negM, group.MulIn.Read(additive).AsFact().At(x, neg)))
				differenceCoset := b.Have(
					"the difference of the two cosets is the coset of x minus y",
					"«Q».add(left_coset(M.add, x, seminorm_kernel(M, v)), "+
						"    «Q».neg(left_coset(M.add, y, seminorm_kernel(M, v)))) = "+
						"left_coset(M.add, x + -y, seminorm_kernel(M, v))",
					By(
						sub,
						points[0],
						points[1],
						negM,
						submodule.QuotientNegCoset.Read(moduleOn).AsFact().At(kernel, y),
						submodule.QuotientAddCoset.Read(moduleOn).AsFact().At(kernel, x, neg)))
				b.Show(
					"both distances are the seminorm of the difference",
					Simp(Fwd(NormDistanceDef)),
					By(differenceM, differenceCoset, evaluate.At(difference)))
			}))
		representatives := a.Have(
			"every element of the quotient has a representative in M",
			Statement{
				Binders:    "∀T:set(A).",
				Hypotheses: []string{"T ∈ «Q».carrier"},
				Conclusion: "∃x:A. T = left_coset(M.add, x, seminorm_kernel(M, v)) ∧ x ∈ M.carrier",
			},
			By(within, submodule.QuotientCarrierCoset.Read(moduleOn).AsFact().At(kernel)))
		a.Show(
			"the quotient is normed and complete",
			Simp(Fwd(BanachSpace)),
			SplitConj(
				Case(
					"the quotient has the descended norm",
					By(normed)),
				Case(
					"every Cauchy sequence of cosets converges",
					Simp(Fwd(complete_metric.MetricCompleteDef)),
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Set[A]]]("g")
						cauchy := b.Assume()
						quotientCauchy := b.Conjuncts(
							b.Unfolded(cauchy, complete_metric.MetricCauchyDef),
							"every term of g lies in the quotient",
							"past some index the quotient distances are smaller than each positive radius")
						chooseAt := b.Have(
							"each term of g has a representative in M",
							"∀n:num. n ∈ 𝕌 ⇒ ∃x:A. g(n) = left_coset(M.add, x, seminorm_kernel(M, v)) ∧ x ∈ M.carrier",
							Derive(func(c *Argument) {
								n := c.FixAs[Nat]("n")
								c.Assume()
								point := c.TermAs[Set[A]]("g(n)")
								termIn := c.Have(
									"the nth term lies in the quotient",
									"g(n) ∈ «Q».carrier",
									By(quotientCauchy[0].At(n)))
								c.Show(
									"choose a representative of the nth term",
									By(termIn, representatives.At(point)))
							}))
						picks := b.TermAs[Fun2[Nat, A, Bool]](
							"λn:num. λx:A. g(n) = left_coset(M.add, x, seminorm_kernel(M, v)) ∧ x ∈ M.carrier")
						f, chosen := b.ObtainAs[Fun[Nat, A]](
							"choose one function f assigning a representative to each term of g",
							"∃f:(num → A). ∀n:num. "+
								"    n ∈ 𝕌 ⇒ g(n) = left_coset(M.add, f(n), seminorm_kernel(M, v)) ∧ f(n) ∈ M.carrier",
							By(chooseAt, functions.ChooseOn.At(picks, b.TermAs[Set[Nat]]("𝕌⟨A:num⟩"))))
						terms := b.Have(
							"the terms of f belong to M",
							"∀n:num. f(n) ∈ M.carrier",
							Derive(func(c *Argument) {
								n := c.FixAs[Nat]("n")
								c.Show(
									"read the carrier of the chosen representative",
									By(chosen.At(n), set_basic.InUniv.At(n)))
							}))
						cosets := b.Have(
							"g consists of the cosets of the chosen representatives",
							"∀n:num. g(n) = left_coset(M.add, f(n), seminorm_kernel(M, v))",
							Derive(func(c *Argument) {
								n := c.FixAs[Nat]("n")
								c.Show(
									"read the coset of the chosen representative",
									By(chosen.At(n), set_basic.InUniv.At(n)))
							}))
						liftedDistance := b.Have(
							"distances from g can be measured from the chosen representatives",
							Statement{
								Binders:    "∀n:num. ∀y:A.",
								Hypotheses: []string{"y ∈ M.carrier"},
								Conclusion: "«D»(g(n), left_coset(M.add, y, seminorm_kernel(M, v))) = norm_distance(M, v, f(n), y)",
							},
							Derive(func(c *Argument) {
								n, y := c.FixAs[Nat]("n"), c.FixAs[A]("y")
								yM := c.Assume()
								c.Show(
									"replace the nth term by the coset of f(n)",
									By(yM, terms.At(n), cosets.At(n), cosetDistance.At(c.TermAs[A]("f(n)"), y)))
							}))
						liftedCauchy := b.Have(
							"the representatives form a Cauchy sequence in the seminorm distance",
							"metric_cauchy(M.carrier, norm_distance(M, v), f)",
							Simp(Fwd(complete_metric.MetricCauchyDef)),
							SplitConj(
								Case(
									"each representative lies in M",
									By(terms)),
								Case(
									"the same tail works for the seminorm distance",
									Derive(func(c *Argument) {
										e := c.FixAs[Real]("e")
										positive := c.Assume()
										N, tail := c.ObtainAs[Nat](
											"past N the quotient distances are below e",
											"∃N:num. ∀m n:num. N ≤ m ∧ N ≤ n ⇒ «D»(g(m), g(n)) < e",
											By(positive, quotientCauchy[1].At(e)))
										c.Take(N)
										m, n := c.FixAs[Nat]("m"), c.FixAs[Nat]("n")
										after := c.Assume()
										distance := c.Have(
											"the quotient distance equals the seminorm distance of the representatives",
											"«D»(g(m), g(n)) = norm_distance(M, v, f(m), f(n))",
											By(terms.At(n), cosets.At(n), liftedDistance.At(m, c.TermAs[A]("f(n)"))))
										c.Show(
											"apply the quotient tail bound",
											ByArith(after, tail.At(m, n), distance))
									}))))
						x, limit := b.ObtainAs[A](
							"the hypothesis gives a limit x for the chosen representatives",
							"∃x:A. x ∈ M.carrier ∧ real_converges_to(λn:num. v(f(n) + -x), &0)",
							By(liftedCauchy, limits.At(f)))
						limitData := b.Conjuncts(
							limit,
							"x lies in M",
							"the seminorm distances to x tend to zero")
						near := b.Unfolded(limitData[1], real_sequences.RealConvergesToDef)
						b.Take(b.TermAs[Set[A]]("left_coset(M.add, x, seminorm_kernel(M, v))"))
						b.Show(
							"the coset of x is the limit of the original sequence",
							Simp(Fwd(complete_metric.MetricConvergesToDef)),
							SplitConjAll(
								Case(
									"the coset of x belongs to the quotient",
									By(
										within,
										limitData[0],
										quotient_group.LeftCosetInLeftCosets.Read(additive).AsFact().At(kernel, x))),
								Case(
									"every term of g belongs to the quotient",
									By(quotientCauchy[0])),
								Case(
									"the distances from g to the coset of x tend to zero",
									Derive(func(c *Argument) {
										e := c.FixAs[Real]("e")
										positive := c.Assume()
										N, tail := c.ObtainAs[Nat](
											"past N the real distances to zero are below e",
											"∃N:num. ∀n:num. N ≤ n ⇒ |v(f(n) + -x) - &0| < e",
											By(positive, near.At(e)))
										c.Take(N)
										n := c.FixAs[Nat]("n")
										after := c.Assume()
										distance := c.Have(
											"the distance to the coset of x is the seminorm of the corresponding difference",
											"«D»(g(n), left_coset(M.add, x, seminorm_kernel(M, v))) = v(f(n) + -x)",
											By(limitData[0], liftedDistance.At(n, x), NormDistanceDef.At(M, v, c.TermAs[A]("f(n)"), x)))
										c.Show(
											"bound the quotient distance by the absolute value of the real distance",
											ByArith(after, tail.At(n), distance, real_sgn_abs.AbsDominates.At(c.TermAs[Real]("v(f(n) + -x)"))))
									}))))
					}))))
	}),
})}
