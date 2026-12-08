package hilbert_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/registry"
)

func midpointEstimate(ctx *Script) *GoalStackNode {
	return ctx.Lemma(SemiInnerDef.Statement(Statement{
		Binders: "∀S:set(A). ∀x u v:A. ∀level:real.",
		Hypotheses: []string{
			"submodule(complex_ring, M, S)", "x ∈ M.carrier", "u ∈ S", "v ∈ S",
			"∀y:A. y ∈ S ⇒ level ≤ «distance»(x, y) ^ 2",
		},
		Conclusion: "«distance»(u, v) ^ 2 ≤ " +
			"&2 * («distance»(x, u) ^ 2 - level) + &2 * («distance»(x, v) ^ 2 - level)",
		Abbrev: Abbrev{
			{Name: "residualU", Text: "x + -u"},
			{Name: "residualV", Text: "x + -v"},
			{Name: "residualMid", Text: "x + -m"},
			{Name: "doubleUnit", Text: "complex_ring.one + complex_ring.one"},
		},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		S *Expr[Set[A]],
		x, u, v *Expr[A],
		level *Expr[Real],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"S is a submodule",
			"x belongs to the carrier",
			"u belongs to S",
			"v belongs to S",
			"the level bounds all squared distances from below")
		semi, sub, xIn, uIn, vIn, lower := h[0], h[1], h[2], h[3], h[4], h[5]
		laws := readSemiInner(a, semi)
		scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		half := a.TermAs[Complex]("complex_of_real(&1 / &2)")
		m, midpoint := a.LetAs[A]("m", "complex_of_real(&1 / &2) • (u + v)")
		sum := a.TermAs[A]("u + v")
		sumIn := a.Have(
			"the subspace contains the sum",
			"u + v ∈ S",
			By(sub, uIn, vIn, submodule.SubmoduleAdd.At(scalars, M, S, u, v)))
		halfIn := a.Have(
			"the real half is a complex scalar",
			"complex_of_real(&1 / &2) ∈ complex_ring.carrier",
			By(complexScalar(half)))
		mIn := a.Have(
			"the midpoint belongs to the subspace",
			"m ∈ S",
			By(Normalized, sub, midpoint, sumIn, halfIn, submodule.SubmoduleSmul.At(scalars, M, S, half, sum)))
		subset := a.Have(
			"subspace vectors belong to the ambient carrier",
			"S ⊆ M.carrier",
			By(sub, submodule.SubmoduleSubset.At(scalars, M, S)))
		inclusion := a.Unfolded(subset, set_basic.SubsetDef)
		uAmbient := a.Have(
			"u is an ambient vector",
			"u ∈ M.carrier",
			By(uIn, inclusion.At(u)))
		vAmbient := a.Have(
			"v is an ambient vector",
			"v ∈ M.carrier",
			By(vIn, inclusion.At(v)))
		mAmbient := a.Have(
			"the midpoint is an ambient vector",
			"m ∈ M.carrier",
			By(mIn, inclusion.At(m)))
		halfEq := a.Have(
			"two halves make one in the scalar ring",
			"complex_of_real(&1 / &2) + complex_of_real(&1 / &2) = complex_ring.one",
			Derive(func(b *Argument) {
				halves := b.Have(
					"two real halves make one",
					"(&1 / &2) + (&1 / &2) = &1",
					ByArith())
				realHalf := b.TermAs[Real]("&1 / &2")
				b.Show(
					"embed the real identity",
					By(
						halves,
						complex_field.OfRealAdd.At(realHalf, realHalf),
						complex_field.ComplexRingDef,
						module_record.RingOneDef))
			}))
		sumResiduals := a.Have(
			"the endpoint residuals sum to twice the midpoint residual",
			"«residualV» + «residualU» = «doubleUnit» • «residualMid»",
			ByChase(
				Depth(1),
				laws.moduleOn,
				xIn,
				uAmbient,
				vAmbient,
				mAmbient,
				midpoint,
				halfIn,
				halfEq,
				complex_field.ComplexRingDef))
		diffResiduals := a.Have(
			"subtracting the residuals gives the difference of the endpoints",
			"«residualV» + -«residualU» = u + -v",
			ByChase(Depth(1), laws.moduleOn, xIn, uAmbient, vAmbient, mAmbient))
		residualVIn := a.Have(
			"the residual at v belongs to the ambient carrier",
			"«residualV» ∈ M.carrier",
			ByChase(Depth(1), laws.moduleOn, xIn, vAmbient))
		residualUIn := a.Have(
			"the residual at u belongs to the ambient carrier",
			"«residualU» ∈ M.carrier",
			ByChase(Depth(1), laws.moduleOn, xIn, uAmbient))
		residualMidIn := a.Have(
			"the midpoint residual belongs to the ambient carrier",
			"«residualMid» ∈ M.carrier",
			ByChase(Depth(1), laws.moduleOn, xIn, mAmbient))
		vnorm := a.TermAs[Fun[A, Real]]("hilbert_norm(p)")
		seminorm := a.Have(
			"the diagonal induces a seminorm",
			"complex_seminorm(M, hilbert_norm(p))",
			By(semi, SemiInnerSeminorm.At(M, p)))
		homogeneous := a.Have(
			"the seminorm is absolutely homogeneous",
			"∀c:complex. ∀w:A. w ∈ M.carrier ⇒ hilbert_norm(p, c • w) = |c| * hilbert_norm(p, w)",
			By(a.Unfolded(seminorm, SeminormDef)))
		two := a.TermAs[Complex]("«doubleUnit»")
		twoAbs := a.Have(
			"two has modulus two",
			"|«doubleUnit»| = &2",
			ByArith(
				complex_field.ComplexRingDef,
				module_record.RingOneDef,
				complex_field.OfRealAdd.At(a.TermAs[Real]("&1"), a.TermAs[Real]("&1")),
				complex_abs.AbsOfNonnegReal.At(a.TermAs[Real]("&2"))))
		twiceMid := a.Have(
			"the norm of the summed residuals is twice the distance to the midpoint",
			"hilbert_norm(p, «residualV» + «residualU») = &2 * «distance»(x, m)",
			By(
				sumResiduals,
				twoAbs,
				residualMidIn,
				homogeneous.At(two, a.TermAs[A]("«residualMid»")),
				NormDistanceDef.At(M, vnorm, x, m)))
		parallelogram := a.Have(
			"the parallelogram identity for the two residuals",
			"«distance»(u, v) ^ 2 + &4 * «distance»(x, m) ^ 2 = "+
				"&2 * («distance»(x, u) ^ 2 + «distance»(x, v) ^ 2)",
			ByArith(
				semi,
				residualVIn,
				residualUIn,
				twiceMid,
				diffResiduals,
				SemiInnerParallelogram.At(M, p, a.TermAs[A]("«residualV»"), a.TermAs[A]("«residualU»")),
				NormDistanceDef.At(M, vnorm, x, u),
				NormDistanceDef.At(M, vnorm, x, v),
				NormDistanceDef.At(M, vnorm, u, v)))
		a.Show(
			"apply the lower bound at the midpoint",
			ByArith(parallelogram, mIn, lower.At(m)))
	})
}

func approximateSquaredDistances(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(A). ∀d:(A → A → real). ∀x:A.",
		Hypotheses: []string{"S ≠ ∅"},
		Conclusion: "∃level:real. ∃f:(num → A). " +
			"    (∀y:A. y ∈ S ⇒ level ≤ d(x, y) ^ 2) ∧ " +
			"    (∀n:num. f(n) ∈ S ∧ d(x, f(n)) ^ 2 < level + real_inv(&n + &1))",
		Abbrev: Abbrev{{Name: "objectiveValues", Text: "image(λy:A. d(x, y) ^ 2, S)"}},
	}, func(a *Argument, S *Expr[Set[A]], d *Arrow2[A, A, Real], x *Expr[A], nonempty Fact) {
		objectives := a.TermAs[Set[Real]]("«objectiveValues»")
		objective := a.TermAs[Fun[A, Real]]("λy:A. d(x, y) ^ 2")
		_, anchor := a.ObtainAs[A](
			"choose a point of the nonempty set",
			"∃u:A. u ∈ S",
			By(nonempty, set_basic.MemberNotEmpty.At(S)))
		val := a.TermAs[Real]("d(x, u) ^ 2")
		valueIn := a.Have(
			"the squared distance to that point belongs to the image",
			"d(x, u) ^ 2 ∈ «objectiveValues»",
			By(anchor, set_basic.InImage.At(objective, S, val)))
		inhabited := a.Have(
			"the image has a member",
			"∃r:real. r ∈ «objectiveValues»",
			Witness(val),
			By(valueIn))
		imageNonempty := a.Have(
			"the squared distances form a nonempty set",
			"«objectiveValues» ≠ ∅",
			By(inhabited, set_basic.MemberNotEmpty.At(objectives)))
		bounded := a.Have(
			"zero is a lower bound for the squared distances",
			"∃b:real. ∀r:real. r ∈ «objectiveValues» ⇒ b ≤ r",
			Witness(a.TermAs[Real]("&0")),
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				rIn := b.Assume()
				_, source := b.ObtainAs[A](
					"an image value comes from a point of the set",
					"∃y:A. r = d(x, y) ^ 2 ∧ y ∈ S",
					By(rIn, set_basic.InImage.At(objective, S, r)))
				b.Show(
					"a real square is nonnegative",
					By(Normalized, source, real_pow.PowTwoNonneg.At(b.TermAs[Real]("d(x, y)"))))
			}))
		level, infimum := a.ObtainAs[Real](
			"take the infimum of the squared distances",
			"∃level:real. real_has_inf(«objectiveValues», level)",
			By(imageNonempty, bounded, real_sup_inf.HasInfExists.At(objectives)))
		lower := a.Have(
			"the infimum bounds every squared distance from below",
			"∀y:A. y ∈ S ⇒ level ≤ d(x, y) ^ 2",
			Derive(func(b *Argument) {
				b.FixAs[A]("y")
				yIn := b.Assume()
				value := b.TermAs[Real]("d(x, y) ^ 2")
				b.Show(
					"apply the lower bound to the image value",
					By(
						yIn,
						infimum,
						set_basic.InImage.At(objective, S, value),
						real_sup_inf.HasInfLowerBound.At(objectives, level, value)))
			}))
		near := a.Have(
			"approach the infimum at each reciprocal tolerance",
			"∀n:num. ∃y:A. y ∈ S ∧ d(x, y) ^ 2 < level + real_inv(&n + &1)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				den := b.TermAs[Real]("&n + &1")
				denPositive := b.Have(
					"the natural denominator is positive",
					"&0 < &n + &1",
					ByArith(real_construction.OfNumLessEq.At(b.TermAs[Nat]("0"), n)))
				gap := b.Have(
					"its reciprocal is positive",
					"&0 < real_inv(&n + &1)",
					By(denPositive, real_order_field.InvPos.At(den)))
				above := b.Have(
					"the cutoff lies above the infimum",
					"level < level + real_inv(&n + &1)",
					ByArith(gap))
				r, nearVal := b.ObtainAs[Real](
					"there is an image value below the cutoff",
					"∃r:real. r ∈ «objectiveValues» ∧ r < level + real_inv(&n + &1)",
					By(
						infimum,
						above,
						real_sup_inf.HasInfApproach.At(objectives, level, b.TermAs[Real]("level + real_inv(&n + &1)"))))
				valueFacts := b.Conjuncts(
					nearVal,
					"r is in the image",
					"r is below the cutoff")
				y, source := b.ObtainAs[A](
					"choose a point giving that value",
					"∃y:A. r = d(x, y) ^ 2 ∧ y ∈ S",
					By(valueFacts[0], set_basic.InImage.At(objective, S, r)))
				b.Show(
					"the chosen point meets the tolerance",
					Witness(y),
					By(source, valueFacts[1]))
			}))
		predicate := a.TermAs[Fun2[Nat, A, Bool]](
			"λn:num. λy:A. y ∈ S ∧ d(x, y) ^ 2 < level + real_inv(&n + &1)")
		f, estimate := a.ObtainAs[Fun[Nat, A]](
			"choose an approximating point at each index",
			"∃f:(num → A). ∀n:num. f(n) ∈ S ∧ d(x, f(n)) ^ 2 < level + real_inv(&n + &1)",
			By(near, functions.ChooseOn.At(predicate, a.TermAs[Set[Nat]]("𝕌")), set_basic.InUniv))
		a.Show(
			"the infimum and sequence have the required bounds",
			Witness(level),
			Witness(f),
			By(lower, estimate))
	})
}

func cauchyFromSquaredErrors(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:set(A). ∀d:(A → A → real). ∀f:(num → A). ∀g:(num → real).",
		Hypotheses: []string{
			"∀n:num. f(n) ∈ S",
			"∀m n:num. d(f(m), f(n)) ^ 2 ≤ &2 * (g(m) + g(n))",
			"real_converges_to(g, &0)",
		},
		Conclusion: "metric_cauchy(S, d, f)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		d *Arrow2[A, A, Real],
		f *Arrow[Nat, A],
		g *Arrow[Nat, Real],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the sequence lies in S",
			"the errors bound the squared distance",
			"the errors converge to zero")
		errors := a.Unfolded(h[2], real_sequences.RealConvergesToDef)
		a.Show(
			"the squared-distance bounds give the Cauchy property",
			Unfold(complete_metric.MetricCauchyDef),
			SplitConj(
				Case(
					"the sequence stays in its carrier",
					By(h[0])),
				Case(
					"pairs of sufficiently late points are close",
					Derive(func(b *Argument) {
						epsilon := b.FixAs[Real]("ε")
						positive := b.Assume()
						tol := b.TermAs[Real]("ε ^ 2 / &4")
						tolPositive := b.Have(
							"the squared tolerance is positive",
							"&0 < ε ^ 2 / &4",
							ByArith(positive, real_order_ring.MulPos.At(epsilon, epsilon)))
						N, tail := b.ObtainAs[Nat](
							"both errors are eventually below the squared tolerance",
							"∃N:num. ∀n:num. N ≤ n ⇒ |g(n) - &0| < ε ^ 2 / &4",
							By(tolPositive, errors.At(tol)))
						b.Take(N)
						m, n := b.FixAs[Nat]("m"), b.FixAs[Nat]("n")
						late := b.Assume()
						square := b.Have(
							"the two errors bound the squared distance below the squared tolerance",
							"d(f(m), f(n)) ^ 2 < ε ^ 2",
							ByArith(late, tail.At(m), tail.At(n), h[1].At(m, n)))
						b.Show(
							"compare absolute values using the squared distance",
							ByArith(
								square,
								positive,
								real_pow.AbsLessEqIffPowTwoLessEq.At(epsilon, b.TermAs[Real]("d(f(m), f(n))"))))
					}))))
	})
}

func squaredDistancesAtLimit(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M S:set(A). ∀d:(A → A → real). ∀x u:A. ∀f:(num → A).",
		Hypotheses: []string{
			"metric_space(M, d)", "S ⊆ M", "x ∈ M", "metric_converges_to(S, d, f, u)",
		},
		Conclusion: "real_converges_to(λn:num. d(x, f(n)) ^ 2, d(x, u) ^ 2)",
	}, func(
		a *Argument,
		M, S *Expr[Set[A]],
		d *Arrow2[A, A, Real],
		x, u *Expr[A],
		f *Arrow[Nat, A],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the ambient metric",
			"the inclusion of S",
			"the center lies in M",
			"the sequence converges to u in S")
		convergence := a.Conjuncts(
			a.Unfolded(h[3], complete_metric.MetricConvergesToDef),
			"the limit lies in S",
			"the sequence stays in S",
			"distances to the limit tend to zero")
		inclusion := a.Unfolded(h[1], set_basic.SubsetDef)
		uIn := a.Have(
			"the limit is in the ambient carrier",
			"u ∈ M",
			By(convergence[0], inclusion.At(u)))
		distance := a.Have(
			"distances from x converge to the distance from x to the limit",
			"real_converges_to(λn:num. d(x, f(n)), d(x, u))",
			Unfold(real_sequences.RealConvergesToDef),
			Derive(func(b *Argument) {
				epsilon := b.FixAs[Real]("ε")
				positive := b.Assume()
				N, tail := b.ObtainAs[Nat](
					"the sequence is eventually within ε of the limit",
					"∃N:num. ∀n:num. N ≤ n ⇒ d(f(n), u) < ε",
					By(positive, convergence[2].At(epsilon)))
				b.Take(N)
				n := b.FixAs[Nat]("n")
				late := b.Assume()
				fn := b.TermAs[A]("f(n)")
				ambient := b.Have(
					"the sequence term is ambient",
					"f(n) ∈ M",
					By(convergence[1].At(n), inclusion.At(fn)))
				diff := b.Have(
					"bound the change of the distance from x using both triangle inequalities",
					"|d(x, f(n)) - d(x, u)| ≤ d(f(n), u)",
					ByArith(
						ambient,
						uIn,
						h[2],
						metric_space.DistTriangle.Read(h[0]).AsFact().At(x, u, fn),
						metric_space.DistTriangle.Read(h[0]).AsFact().At(x, fn, u),
						metric_space.DistSym.Read(h[0]).AsFact().At(u, fn)))
				b.Show(
					"the distance difference is eventually below ε",
					ByArith(diff, late, tail.At(n)))
			}))
		seq := a.TermAs[Fun[Nat, Real]]("λn:num. d(x, f(n))")
		lim := a.TermAs[Real]("d(x, u)")
		a.Show(
			"take the product of the two distance limits",
			Simp(Fwd(real_pow.PowTwo)),
			By(distance, real_sequences.LimitMul.At(seq, seq, lim, lim)))
	})
}

// ClosedSubspaceNearestPoint — the squared distance from an ambient vector
// attains its infimum on a closed submodule of a Hilbert space.
var ClosedSubspaceNearestPoint = closedSubspaceNearestPointThm{family.Add(registry.ProofEntry{
	Name: "ClosedSubspaceNearestPoint",
	Key:  "prop_b08824aaa27ea62b",
	Build: family.Sections(HilbertSpace.Statement(Statement{
		Binders: "∀S:set(A). ∀x:A.",
		Hypotheses: []string{
			"submodule(complex_ring, M, S)",
			"closed_in(norm_topology(M, hilbert_norm(p)), S)",
			"x ∈ M.carrier",
		},
		Conclusion: "∃u:A. u ∈ S ∧ (∀v:A. v ∈ S ⇒ «distance»(x, u) ^ 2 ≤ «distance»(x, v) ^ 2)",
		Abbrev: Abbrev{
			{Name: "distance", Text: "norm_distance(M, hilbert_norm(p))"},
			{Name: "values", Text: "λn:num. «distance»(x, f(n)) ^ 2"},
			{Name: "errors", Text: "λn:num. «distance»(x, f(n)) ^ 2 - level"},
		},
	}), func(ctx *Script, headline string) *GoalStackNode {
		midpoint := midpointEstimate(ctx)
		approximate := approximateSquaredDistances(ctx)
		errorBound := cauchyFromSquaredErrors(ctx)
		squaredLimit := squaredDistancesAtLimit(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			S *Expr[Set[A]],
			x *Expr[A],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"the ambient Hilbert space",
				"S is a submodule",
				"S is closed",
				"x is an ambient vector")
			hilbert, sub, closed, xIn := h[0], h[1], h[2], h[3]
			ambient := a.Conjuncts(
				a.Unfolded(hilbert, HilbertSpace),
				"the ambient inner product",
				"the ambient metric is complete")
			inner, complete := ambient[0], ambient[1]
			scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			carrier := a.TermAs[Set[A]]("M.carrier")
			norm := a.TermAs[Fun[A, Real]]("hilbert_norm(p)")
			distance := a.TermAs[Fun2[A, A, Real]]("«distance»")
			subset := a.Have(
				"S lies in the ambient carrier",
				"S ⊆ M.carrier",
				By(sub, submodule.SubmoduleSubset.At(scalars, M, S)))
			zeroIn := a.Have(
				"S contains the module zero",
				"M.zero ∈ S",
				By(sub, submodule.SubmoduleZero.At(scalars, M, S)))
			nonempty := a.Have(
				"S is nonempty",
				"S ≠ ∅",
				By(Normalized, zeroIn, set_basic.MemberNotEmpty.At(S)))
			semi := a.Have(
				"the inner product satisfies the semidefinite laws",
				"complex_semi_inner(M, p)",
				By(inner, InnerSpaceSemiInner.At(M, p)))
			normed := a.Have(
				"the diagonal induces a norm",
				"complex_normed_space(M, hilbert_norm(p))",
				By(inner, InnerProductNorm.At(M, p)))
			metric := a.Have(
				"the norm induces the ambient metric",
				"metric_space(M.carrier, «distance»)",
				By(normed, NormMetric.At(M, norm)))
			closedMetric := a.Unfolded(closed, NormTopologyDef)
			subComplete := a.Have(
				"the closed subspace is complete in the ambient distance",
				"metric_complete(S, «distance»)",
				By(metric, complete, closedMetric, complete_metric.ClosedComplete.At(carrier, distance, S)))
			level, f, approximations := a.Obtain2As[Real, Fun[Nat, A]](
				"choose the infimum and a minimizing sequence",
				"∃level:real. ∃f:(num → A). "+
					"    (∀y:A. y ∈ S ⇒ level ≤ «distance»(x, y) ^ 2) ∧ "+
					"    (∀n:num. f(n) ∈ S ∧ «distance»(x, f(n)) ^ 2 < level + real_inv(&n + &1))",
				By(nonempty, At(approximate, S, distance, x)))
			estimates := a.Conjuncts(
				approximations,
				"the infimum is a lower bound",
				"the sequence approaches the infimum")
			lower, near := estimates[0], estimates[1]
			member := a.Have(
				"the approximating points lie in S",
				"∀n:num. f(n) ∈ S",
				By(near))
			within := a.Have(
				"the squared distances are within a reciprocal of the lower bound",
				"∀n:num. |«distance»(x, f(n)) ^ 2 - level| < real_inv(&n + &1)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					fn := b.TermAs[A]("f(n)")
					b.Show(
						"use the upper and lower bounds at the index",
						ByArith(member.At(n), lower.At(fn), near.At(n)))
				}))
			values := a.TermAs[Fun[Nat, Real]]("«values»")
			errors := a.TermAs[Fun[Nat, Real]]("«errors»")
			valueLimit := a.Have(
				"the squared distances converge to the infimum",
				"real_converges_to(«values», level)",
				By(within, real_sequences.WithinReciprocalConverges.At(values, level)))
			zeroDifference := a.Have(
				"the limiting error is zero",
				"level - level = &0",
				ByArith())
			errorLimit := a.Have(
				"the errors converge to zero",
				"real_converges_to(«errors», &0)",
				By(
					valueLimit,
					zeroDifference,
					real_sequences.LimitConst.At(level),
					real_sequences.LimitSub.At(values, a.TermAs[Fun[Nat, Real]]("λn:num. level"), level, level)))
			pairs := a.Have(
				"each squared distance is bounded by twice the sum of the two errors",
				"∀m n:num. "+
					"    «distance»(f(m), f(n)) ^ 2 ≤ "+
					"    &2 * ((«distance»(x, f(m)) ^ 2 - level) + («distance»(x, f(n)) ^ 2 - level))",
				Derive(func(b *Argument) {
					m, n := b.FixAs[Nat]("m"), b.FixAs[Nat]("n")
					b.Show(
						"apply the midpoint estimate at the two sequence terms",
						ByArith(
							semi,
							sub,
							xIn,
							member.At(m),
							member.At(n),
							lower,
							At(
								midpoint,
								M,
								p,
								S,
								x,
								b.TermAs[A]("f(m)"),
								b.TermAs[A]("f(n)"),
								level)))
				}))
			cauchy := a.Have(
				"the minimizing sequence is Cauchy",
				"metric_cauchy(S, «distance», f)",
				By(member, pairs, errorLimit, At(errorBound, S, distance, f, errors)))
			completeLaw := a.Unfolded(subComplete, complete_metric.MetricCompleteDef)
			u, converges := a.ObtainAs[A](
				"the sequence converges in the closed subspace",
				"∃u:A. metric_converges_to(S, «distance», f, u)",
				By(cauchy, completeLaw.At(f)))
			uIn := a.Have(
				"the limit belongs to the subspace",
				"u ∈ S",
				By(converges, complete_metric.MetricConvergesToDef.At(S, distance, f, u)))
			squaredAtU := a.TermAs[Real]("«distance»(x, u) ^ 2")
			limitDistance := a.Have(
				"the squared distances also converge to the squared distance of the limit",
				"real_converges_to(«values», «distance»(x, u) ^ 2)",
				By(metric, subset, xIn, converges, At(squaredLimit, carrier, S, distance, x, u, f)))
			attains := a.Have(
				"the limit attains the infimum",
				"«distance»(x, u) ^ 2 = level",
				By(valueLimit, limitDistance, real_sequences.LimitUnique.At(values, squaredAtU, level)))
			a.Show(
				"the limit minimizes the squared distance",
				Witness(u),
				By(Normalized, uIn, attains, lower))
		})
	}),
})}

func minimizingResidualOrthogonal(ctx *Script) *GoalStackNode {
	return ctx.Lemma(SemiInnerDef.Statement(Statement{
		Binders: "∀S:set(A). ∀x u:A.",
		Hypotheses: []string{
			"submodule(complex_ring, M, S)", "x ∈ M.carrier", "u ∈ S",
			"∀v:A. v ∈ S ⇒ «distance»(x, u) ^ 2 ≤ «distance»(x, v) ^ 2",
		},
		Conclusion: "x + -u ∈ hilbert_complement(M, p, S)",
		Abbrev: Abbrev{
			{Name: "mixedSquare", Text: "|p(r, y)| ^ 2"},
			{Name: "coefficient", Text: "complex_of_real(t) * p(r, y)"},
			{Name: "trialPoint", Text: "M.add(u, M.neg(M.smul(«coefficient», y)))"},
			{Name: "trialResidual", Text: "M.add(r, M.smul(«coefficient», y))"},
		},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		S *Expr[Set[A]],
		x, u *Expr[A],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"S is a submodule",
			"x is ambient",
			"u belongs to S",
			"u minimizes the squared distance")
		semi, sub, xIn, uIn, minimum := h[0], h[1], h[2], h[3], h[4]
		laws := readSemiInner(a, semi)
		scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		subset := a.Have(
			"the subspace lies in the ambient carrier",
			"S ⊆ M.carrier",
			By(sub, submodule.SubmoduleSubset.At(scalars, M, S)))
		inclusion := a.Unfolded(subset, set_basic.SubsetDef)
		ambientU := a.Have(
			"the minimizing vector is ambient",
			"u ∈ M.carrier",
			By(uIn, inclusion.At(u)))
		r, residual := a.LetAs[A]("r", "x + -u")
		rIn := a.Have(
			"the residual is an ambient vector",
			"r ∈ M.carrier",
			ByChase(Depth(1), laws.moduleOn, ambientU, xIn, residual))
		annihilates := a.Have(
			"the minimizing residual is orthogonal to every direction in S",
			"∀y:A. y ∈ S ⇒ p(r, y) = &0",
			Derive(func(b *Argument) {
				y := b.FixAs[A]("y")
				yIn := b.Assume()
				ambientY := b.Have(
					"the direction belongs to the ambient carrier",
					"y ∈ M.carrier",
					By(yIn, inclusion.At(y)))
				norm := b.TermAs[Fun[A, Real]]("hilbert_norm(p)")
				noShorter := b.Have(
					"moving the minimizer along y by any real multiple of p(r, y) leaves the residual no shorter",
					"∀t:real. &0 ≤ &0 + &2 * «mixedSquare» * t + «mixedSquare» * re(p(y, y)) * t * t",
					Derive(func(q *Argument) {
						t := q.FixAs[Real]("t")
						c := q.TermAs[Complex]("«coefficient»")
						cIn := q.Have(
							"the coefficient is a complex scalar",
							"«coefficient» ∈ complex_ring.carrier",
							By(complexScalar(c)))
						cy := q.TermAs[A]("«coefficient» • y")
						cyIn := q.Have(
							"the scaled direction belongs to the subspace",
							"«coefficient» • y ∈ S",
							By(sub, cIn, yIn, submodule.SubmoduleSmul.At(scalars, M, S, c, y)))
						trialPoint := q.TermAs[A]("«trialPoint»")
						trialResidual := q.TermAs[A]("«trialResidual»")
						pointIn := q.Have(
							"shift the minimizer inside the subspace",
							"«trialPoint» ∈ S",
							By(sub, uIn, cyIn, submodule.SubmoduleSub.At(scalars, M, S, u, cy)))
						trial := q.Have(
							"the new residual is the old residual plus the scaled direction",
							"x + -«trialPoint» = «trialResidual»",
							ByChase(Depth(1), laws.moduleOn, xIn, ambientU, ambientY, rIn, residual, cIn))
						trialIn := q.Have(
							"the shifted residual belongs to the ambient carrier",
							"«trialResidual» ∈ M.carrier",
							ByChase(Depth(1), laws.moduleOn, rIn, ambientY, cIn))
						noDecrease := q.Have(
							"minimality compares the two diagonals",
							"re(p(r, r)) ≤ re(p(«trialResidual», «trialResidual»))",
							By(
								semi,
								pointIn,
								residual,
								trial,
								rIn,
								trialIn,
								minimum.At(trialPoint),
								NormDistanceDef.At(M, norm, x, u),
								NormDistanceDef.At(M, norm, x, trialPoint),
								SemiInnerNormSquare.At(M, p, r),
								SemiInnerNormSquare.At(M, p, trialResidual)))
						q.Show(
							"expand the shifted diagonal and subtract the minimizing value",
							ByArith(semi, rIn, ambientY, noDecrease, SemiInnerDiagonalQuadratic.At(M, p, r, y, t)))
					}))
				mixed := b.TermAs[Complex]("p(r, y)")
				mixedSquare := b.TermAs[Real]("«mixedSquare»")
				discriminant := b.Have(
					"a real quadratic with no constant term and no negative value has no linear term",
					"«mixedSquare» * «mixedSquare» ≤ &0 * («mixedSquare» * re(p(y, y)))",
					By(
						noShorter,
						real_order_field.NonnegQuadraticDiscriminant.At(
							b.TermAs[Real]("&0"), mixedSquare, b.TermAs[Real]("«mixedSquare» * re(p(y, y))"))))
				b.Show(
					"a pairing whose squared modulus squares to at most zero vanishes",
					ByArith(discriminant, complex_abs.AbsNonneg.At(mixed)))
			}))
		a.Show(
			"the ambient residual lies in the perpendicular complement",
			Unfold(OrthogonalComplementDef),
			By(rIn, annihilates))
	})
}

// OrthogonalDecomposition — the projection chosen for a vector in a Hilbert
// space belongs to the closed subspace, and its residual is perpendicular to it.
// The nearest point of the subspace is a decomposition: moving it along a
// direction y of the subspace by every real multiple of the pairing of the
// residual with y never shortens the residual, and the discriminant of that
// quadratic, which has no constant term, makes the pairing vanish.
var OrthogonalDecomposition = orthogonalDecompositionThm{family.Add(registry.ProofEntry{
	Name: "OrthogonalDecomposition",
	Key:  "prop_1bbcc1ebf6fdb9e1",
	Build: family.Sections(HilbertSpace.Statement(Statement{
		Binders: "∀S:set(A). ∀x:A.",
		Hypotheses: []string{
			"submodule(complex_ring, M, S)",
			"closed_in(norm_topology(M, hilbert_norm(p)), S)",
			"x ∈ M.carrier",
		},
		Conclusion: "hilbert_projection(M, p, S, x) ∈ S ∧ " +
			"x + -hilbert_projection(M, p, S, x) ∈ hilbert_complement(M, p, S)",
		Abbrev: Abbrev{
			{Name: "distance", Text: "norm_distance(M, hilbert_norm(p))"},
		},
	}), func(ctx *Script, headline string) *GoalStackNode {
		perpendicular := minimizingResidualOrthogonal(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			S *Expr[Set[A]],
			x *Expr[A],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"the ambient Hilbert space",
				"S is a submodule",
				"S is closed",
				"x is ambient")
			hilbert, sub, closed, xIn := h[0], h[1], h[2], h[3]
			u, nearest := a.ObtainAs[A](
				"choose a nearest point in the closed subspace",
				"∃u:A. u ∈ S ∧ (∀v:A. v ∈ S ⇒ «distance»(x, u) ^ 2 ≤ «distance»(x, v) ^ 2)",
				By(hilbert, sub, closed, xIn, ClosedSubspaceNearestPoint.At(M, p, S, x)))
			minimizer := a.Conjuncts(
				nearest,
				"u belongs to the subspace",
				"u minimizes the squared distance")
			semi := a.Have(
				"the ambient inner product satisfies the semidefinite laws",
				"complex_semi_inner(M, p)",
				By(hilbert, HilbertSpace.At(M, p), InnerSpaceSemiInner.At(M, p)))
			perpendicularWitness := a.Have(
				"the minimizer gives a perpendicular decomposition",
				"∃y:A. y ∈ S ∧ x + -y ∈ hilbert_complement(M, p, S)",
				Witness(u),
				By(semi, sub, xIn, minimizer[0], minimizer[1], At(perpendicular, M, p, S, x, u)))
			a.Show(
				"the defined projection selects a perpendicular witness",
				By(HilbertDenoted, xIn, perpendicularWitness, OrthogonalProjectionDef.At(M, p, S, x)))
		})
	}),
})}

// OrthogonalDecompositionUnique — a perpendicular decomposition determines
// its subspace component uniquely.
var OrthogonalDecompositionUnique = orthogonalDecompositionUniqueThm{family.Add(registry.ProofEntry{
	Name: "OrthogonalDecompositionUnique",
	Key:  "prop_fd1fcadab687456",
	Build: family.Theorem(InnerProductSpace.Statement(Statement{
		Binders: "∀S:set(A). ∀x y z:A.",
		Hypotheses: []string{
			"submodule(complex_ring, M, S)",
			"x ∈ M.carrier",
			"y ∈ S",
			"z ∈ S",
			"«residualY» ∈ hilbert_complement(M, p, S)",
			"«residualZ» ∈ hilbert_complement(M, p, S)",
		},
		Conclusion: "y = z",
		Abbrev: Abbrev{
			{Name: "residualY", Text: "x + -y"},
			{Name: "residualZ", Text: "x + -z"},
		},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		S *Expr[Set[A]],
		x, y, z *Expr[A],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the ambient inner product",
			"S is a submodule",
			"x is ambient",
			"y belongs to S",
			"z belongs to S",
			"the residual at y is perpendicular",
			"the residual at z is perpendicular")
		inner, sub, xIn, yIn, zIn, yPerp, zPerp := h[0], h[1], h[2], h[3], h[4], h[5], h[6]
		laws := readInnerProduct(a, inner)
		scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		perpendicular := a.TermAs[Set[A]]("hilbert_complement(M, p, S)")
		subset := a.Have(
			"the subspace lies in the ambient carrier",
			"S ⊆ M.carrier",
			By(sub, submodule.SubmoduleSubset.At(scalars, M, S)))
		inclusion := a.Unfolded(subset, set_basic.SubsetDef)
		orthogonalSubmodule := a.Have(
			"the perpendicular complement is a submodule",
			"submodule(complex_ring, M, hilbert_complement(M, p, S))",
			By(inner, subset, InnerSpaceSemiInner.At(M, p), OrthogonalComplementSubmodule.At(M, p, S)))
		yAmbient := a.Have(
			"y is an ambient vector",
			"y ∈ M.carrier",
			By(yIn, inclusion.At(y)))
		zAmbient := a.Have(
			"z is an ambient vector",
			"z ∈ M.carrier",
			By(zIn, inclusion.At(z)))
		w, difference := a.LetAs[A]("w", "z + -y")
		residualDifference := a.Have(
			"subtracting the residuals gives the difference of the subspace components",
			"«residualY» + -«residualZ» = w",
			ByChase(Depth(1), laws.moduleOn, xIn, yAmbient, zAmbient, difference))
		inSubspace := a.Have(
			"the difference lies in the subspace",
			"w ∈ S",
			By(Normalized, sub, difference, yIn, zIn, submodule.SubmoduleSub.At(scalars, M, S, z, y)))
		inComplement := a.Have(
			"the difference also lies in the perpendicular complement",
			"w ∈ hilbert_complement(M, p, S)",
			By(
				Normalized,
				orthogonalSubmodule,
				yPerp,
				zPerp,
				residualDifference,
				submodule.SubmoduleSub.At(
					scalars, M, perpendicular, a.TermAs[A]("«residualY»"), a.TermAs[A]("«residualZ»"))))
		annihilates := a.Unfolded(inComplement, OrthogonalComplementDef)
		ambient := a.Have(
			"the difference is ambient",
			"w ∈ M.carrier",
			By(inSubspace, inclusion.At(w)))
		selfZero := a.Have(
			"perpendicularity makes the self inner product vanish",
			"p(w, w) = &0",
			By(inSubspace, annihilates))
		zero := a.Have(
			"positive definiteness makes the difference vanish",
			"w = M.zero",
			By(ambient, selfZero, laws.definite.At(w)))
		a.Show(
			"the subspace components are equal",
			ByChase(Depth(1), laws.moduleOn, yAmbient, zAmbient, difference, zero))
	}),
})}
