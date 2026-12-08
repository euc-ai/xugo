// base_change.go — base change of a standard étale extension and of a tower
// of them along a ring map of the field into itself, over a larger base.

package etale_algebra

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// StandardEtaleBaseChange — a standard étale extension, and a tower of them,
// moves along a ring map τ of the field into itself and over a larger base:
// for a subring S' holding the image of S, the subring S' and the image of a
// standard étale extension B of S generate a standard étale extension of S',
// and the same holds for a standard étale tower B over S. The extension
// carries its root, polynomial and denominator along τ; the tower moves step
// by step, by induction along it.
var StandardEtaleBaseChange = standardEtaleBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "StandardEtaleBaseChange",
	Key:  "prop_fd0dc9319ce83878",
	Build: family.Sections(Statement{
		Binders: "∀F:field_on(A). ∀S S' B:set(A). ∀τ:(A → A).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(F), field_ring(F), τ)",
			"subring(field_ring(F), S')",
			"image(τ, S) ⊆ S'",
		},
		Conclusion: "(standard_etale_extension(F, S, B) ⇒ " +
			"    standard_etale_extension(F, S', generated_subring(field_ring(F), S', image(τ, B)))) ∧ " +
			"(standard_etale_tower(F, S, B) ⇒ " +
			"    standard_etale_tower(F, S', generated_subring(field_ring(F), S', image(τ, B))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		localization := baseChangeLocalization(ctx)
		extension := baseChangeExtension(ctx, localization)
		return ctx.Theorem(headline, func(
			a *Argument,
			F field.FieldFact[on.F],
			S, _, B *Expr[Set[A]],
			τ *Arrow[A, A],
			hom, target, baseImage Fact,
		) {
			Sprime := a.TermAs[Set[A]]("S'")
			fieldTerm := a.TermAs[FieldOps[A]]("F")
			a.Do(SplitConj(
				Case(
					"transport a single extension",
					Derive(func(b *Argument) {
						step := b.Assume()
						b.Show(
							"the transported step is standard étale",
							By(F, hom, target, baseImage, step, At(extension, fieldTerm, S, Sprime, B, τ)))
					})),
				Case(
					"transport the tower step by step",
					Derive(func(b *Argument) {
						tower := b.Assume()
						b.Show(
							"by induction along the tower",
							ByInduction(At(StandardEtaleTowerInduction, fieldTerm), tower,
								Case(
									"at S: S' holds the image of S, so the two generate S', a tower over itself",
									Derive(func(c *Argument) {
										same := c.Have(
											"S' and the image of S generate S'",
											"generated_subring(field_ring(F), S', image(τ, S)) = S'",
											BySets(
												target,
												baseImage,
												algebraic_element.GeneratedSubringDef.At(
													c.TermAs[RingOps[A]]("field_ring(F)"),
													Sprime,
													c.TermAs[Set[A]]("image(τ, S)"))))
										c.Show(
											"a subring is a tower over itself",
											By(Normalized, same, target, StandardEtaleTowerCompose.Read(F).At(Sprime, Sprime, Sprime)))
									})),
								Case(
									"a step from X to Y moves to a step out of the ring S' and the image of X generate",
									Derive(func(c *Argument) {
										baseChangeTowerStep(c, F, Sprime, τ, hom, target, extension)
									}))))
					})),
			))
		})
	}),
})}

func baseChangeLocalization(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀S T:set(A). ∀τ:(A → A). ∀θ b:A.",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(F), field_ring(F), τ)",
			"subring(field_ring(F), S)",
			"subring(field_ring(F), T)",
			"image(τ, S) ⊆ T",
			"θ ∈ F.carrier",
			"b ∈ polynomial_image(field_ring(F), S, θ)",
			"b ≠ F.zero",
		},
		Conclusion: "τ(b) ∈ polynomial_image(field_ring(F), T, τ(θ)) ∧ " +
			"τ(b) ≠ F.zero ∧ " +
			"subring(field_ring(F), ring_away(field_ring(F), polynomial_image(field_ring(F), S, θ), b)) ∧ " +
			"generated_subring(field_ring(F), " +
			"    T, " +
			"    image(τ, ring_away(field_ring(F), polynomial_image(field_ring(F), S, θ), b))) = " +
			"ring_away(field_ring(F), polynomial_image(field_ring(F), T, τ(θ)), τ(b))",
	}, func(a *Argument, F field.FieldFact[on.F], S, T *Expr[Set[A]], τ *Arrow[A, A], θ, b *Expr[A],
		hom, sSub, tSub, sImage, thetaIn, bIn, bNonzero Fact,
	) {
		R, fieldTerm := a.TermAs[RingOps[A]]("field_ring(F)"), a.TermAs[FieldOps[A]]("F")
		ring := field.RingOn.Read(F)
		thetaImage, bImage := a.TermAs[A]("τ(θ)"), a.TermAs[A]("τ(b)")
		P, pDef := a.LetAs[Set[A]]("P", "polynomial_image(field_ring(F), S, θ)")
		Q, qDef := a.LetAs[Set[A]]("Q", "polynomial_image(field_ring(F), T, τ(θ))")
		_, bDef := a.LetAs[Set[A]]("B", "ring_away(field_ring(F), P, b)")
		L, lDef := a.LetAs[Set[A]]("L", "ring_away(field_ring(F), Q, τ(b))")
		G, gDef := a.LetAs[Set[A]]("G", "generated_subring(field_ring(F), T, image(τ, B))")
		p := a.Conjuncts(
			a.Have(
				"P is the subring obtained by adjoining θ",
				"subring(field_ring(F), P) ∧ S ⊆ P ∧ θ ∈ P",
				By(
					Normalized,
					pDef,
					sSub,
					thetaIn,
					algebraic_element.PolynomialImageSubring.Read(F).AsFact().At(S, θ))),
			"P is a subring",
			"P contains S",
			"P contains θ")
		thInF := a.Have(
			"τ of θ lies in F",
			"τ(θ) ∈ F.carrier",
			By(thetaIn, At(ring_homomorphism.MapIn.Read(hom), θ)))
		q := a.Conjuncts(
			a.Have(
				"Q is the subring obtained by adjoining τ of θ",
				"subring(field_ring(F), Q) ∧ T ⊆ Q ∧ τ(θ) ∈ Q",
				By(
					Normalized,
					qDef,
					tSub,
					thInF,
					algebraic_element.PolynomialImageSubring.Read(F).AsFact().At(T, thetaImage))),
			"Q is a subring",
			"Q contains T",
			"Q contains τ of θ")
		sInF := a.Have(
			"S lies in F",
			"S ⊆ F.carrier",
			By(sSub, comm_ring.SubringSubset.At(R, S)))
		pInF := a.Have(
			"P lies in F",
			"P ⊆ F.carrier",
			By(p[0], comm_ring.SubringSubset.At(R, P)))
		bInF := a.Have(
			"the denominator lies in F",
			"b ∈ F.carrier",
			BySets(pInF, bIn))
		bImageInF := a.Have(
			"its image lies in F",
			"τ(b) ∈ F.carrier",
			By(bInF, At(ring_homomorphism.MapIn.Read(hom), b)))
		sourceInto := a.Have(
			"the image of S lies in Q",
			"image(τ, S) ⊆ Q",
			BySets(sImage, q[1]))
		polyInto := a.Have(
			"polynomial values in P map into Q",
			"image(τ, P) ⊆ Q",
			By(
				Normalized,
				F,
				hom,
				pDef,
				sInF,
				q[0],
				sourceInto,
				thetaIn,
				q[2],
				algebraic_element.PolynomialImageMapLeast.At(fieldTerm, R, τ, S, Q, θ)))
		bInto := a.Have(
			"the image of b belongs to Q",
			"τ(b) ∈ Q",
			BySets(bIn, polyInto))
		injective := a.Have(
			"the field map is injective",
			"injective_on(F.carrier, τ)",
			By(F, hom, At(ring_homomorphism.FieldHomomorphismInjective, fieldTerm, fieldTerm, τ)))
		bImageNonzero := a.Have(
			"the image denominator is nonzero",
			"τ(b) ≠ F.zero",
			By(injective, bInF, bNonzero, At(ring_homomorphism.ZeroIffImageZero.Read(hom), b)))
		away := a.Conjuncts(
			a.Have(
				"localization preserves the source subring",
				"P ⊆ B ∧ subring(field_ring(F), B)",
				By(Normalized, bDef, ring, p[0], bIn, ring_away.RingAwaySubring.At(R, P, b))),
			"B contains P",
			"B is a subring")
		imageAway := a.Conjuncts(
			a.Have(
				"localization preserves the target subring",
				"Q ⊆ L ∧ subring(field_ring(F), L)",
				By(Normalized, lDef, ring, q[0], bInto, ring_away.RingAwaySubring.At(R, Q, bImage))),
			"L contains Q",
			"L is a subring")
		invInF := a.Have(
			"the inverse of b lies in F",
			"F.inv(b) ∈ F.carrier",
			By(bInF, At(field.InvIn.Read(F), b)))
		invB := a.Have(
			"the inverse of b is in the source localization",
			"F.inv(b) ∈ B",
			By(
				bDef,
				ring,
				p[0],
				bIn,
				bInF,
				bNonzero,
				invInF,
				At(field.MulRightInverseOn.Read(F), b),
				ring_away.RingAwaySubring.At(R, P, b)))
		invImageInF := a.Have(
			"the inverse of τ of b lies in F",
			"F.inv(τ(b)) ∈ F.carrier",
			By(bImageInF, At(field.InvIn.Read(F), bImage)))
		invL := a.Have(
			"the inverse of the image is in the target localization",
			"F.inv(τ(b)) ∈ L",
			By(
				lDef,
				ring,
				q[0],
				bInto,
				bImageInF,
				bImageNonzero,
				invImageInF,
				At(field.MulRightInverseOn.Read(F), bImage),
				ring_away.RingAwaySubring.At(R, Q, bImage)))
		mapInv := a.Have(
			"the field map preserves the inverse",
			"τ(F.inv(b)) = F.inv(τ(b))",
			By(F, hom, bInF, At(ring_homomorphism.FieldHomomorphismMapInv, fieldTerm, fieldTerm, τ, b)))
		W, wDef := a.LetAs[Set[A]]("W", "preimage_on(F.carrier, τ, L)")
		preimageSub := a.Have(
			"the preimage of L is a subring",
			"subring(field_ring(F), W)",
			By(Normalized, wDef, hom, imageAway[1], ring_homomorphism.RingMapPreimageSubring.At(R, R, τ, L)))
		pInPreimage := a.Have(
			"the preimage of L contains P",
			"P ⊆ W",
			BySets(wDef, pInF, polyInto, imageAway[0]))
		invInPreimage := a.Have(
			"the preimage of L contains the inverse of b",
			"F.inv(b) ∈ W",
			BySets(wDef, invInF, mapInv, invL))
		bInPreimage := a.Have(
			"the preimage therefore contains B",
			"B ⊆ W",
			By(
				Normalized,
				bDef,
				preimageSub,
				pInPreimage,
				bInF,
				bNonzero,
				invInPreimage,
				ring_away.RingAwayLeast.Read(F).AsFact().At(P, W, b)))
		imageInL := a.Have(
			"the image of B lies in L",
			"image(τ, B) ⊆ L",
			BySets(wDef, bInPreimage))
		gensInL := a.Have(
			"L contains all generators of G",
			"T ∪ image(τ, B) ⊆ L",
			BySets(q[1], imageAway[0], imageInL))
		lInF := a.Have(
			"L lies in F",
			"L ⊆ F.carrier",
			By(imageAway[1], comm_ring.SubringSubset.At(R, L)))
		imageInF := a.Have(
			"the image of B lies in F",
			"image(τ, B) ⊆ F.carrier",
			BySets(imageInL, lInF))
		gens := a.Conjuncts(
			a.Have(
				"G is the least subring containing T and the image of B",
				"subring(field_ring(F), G) ∧ "+
					"T ∪ image(τ, B) ⊆ G ∧ "+
					"(∀U:set(A). subring(field_ring(F), U) ∧ T ∪ image(τ, B) ⊆ U ⇒ G ⊆ U)",
				By(
					Normalized,
					gDef,
					tSub,
					imageInF,
					algebraic_element.GeneratedSubringStructure.Read(F).At(T, a.TermAs[Set[A]]("image(τ, B)")))),
			"G is a subring",
			"G contains the generators",
			"G is least")
		gInL := a.Have(
			"minimality places G in L",
			"G ⊆ L",
			By(gensInL, imageAway[1], gens[2].At(L)))
		tInG := a.Have(
			"T lies in G",
			"T ⊆ G",
			BySets(gens[1]))
		thInG := a.Have(
			"the image of θ lies in G",
			"τ(θ) ∈ G",
			BySets(p[2], away[0], gens[1]))
		invInG := a.Have(
			"the image of the inverse of b lies in G",
			"F.inv(τ(b)) ∈ G",
			BySets(invB, mapInv, gens[1]))
		gRing := a.Have(
			"G carries the restricted ring structure",
			"comm_ring_on(restrict_ring(field_ring(F), G))",
			By(gens[0], comm_ring.SubringRingOn.Read(ring).At(G)))
		qInG := a.Have(
			"G contains all polynomial values of Q",
			"Q ⊆ G",
			By(
				Normalized,
				qDef,
				gRing,
				tInG,
				thInG,
				algebraic_element.PolynomialImageLeast.Read(F).At(T, G, thetaImage)))
		lInG := a.Have(
			"G contains the localization of Q",
			"L ⊆ G",
			By(
				Normalized,
				lDef,
				qInG,
				gens[0],
				bImageInF,
				bImageNonzero,
				invInG,
				ring_away.RingAwayLeast.Read(F).AsFact().At(Q, G, bImage)))
		same := a.Have(
			"the generated subring is the target localization",
			"G = L",
			BySets(gInL, lInG))
		a.Show(
			"the image denominator and the two localization rings have the asserted properties",
			By(bInto, bImageNonzero, away[1], same))
	})
}

func baseChangeExtension(ctx *Script, localization *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀S T B:set(A). ∀τ:(A → A).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(F), field_ring(F), τ)",
			"subring(field_ring(F), T)",
			"image(τ, S) ⊆ T",
			"standard_etale_extension(F, S, B)",
		},
		Conclusion: "standard_etale_extension(F, T, generated_subring(field_ring(F), T, image(τ, B)))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		S, T, B *Expr[Set[A]],
		τ *Arrow[A, A],
		hom, tSub, sImage, step Fact,
	) {
		R, fieldTerm := a.TermAs[RingOps[A]]("field_ring(F)"), a.TermAs[FieldOps[A]]("F")
		ring := field.RingOn.Read(F)
		zero := a.TermAs[A]("F.zero")
		base := a.Conjuncts(
			a.Unfolded(step, StandardEtaleExtensionDef),
			"S is a subring",
			"the extension data")
		θ, p, b, data := a.Unpack3As[A, Fun[Nat, A], A](base[1], "θ", "p", "b")
		props := a.Conjuncts(
			data,
			"θ lies in F",
			"p is over S",
			"p is monic",
			"p vanishes at θ",
			"b belongs to S adjoined θ",
			"b is nonzero",
			"B is the localization",
			"the derivative is a unit in B")
		G, genDef := a.LetAs[Set[A]]("G", "generated_subring(field_ring(F), T, image(τ, B))")
		q, qDef := a.LetAs[Fun[Nat, A]]("q", "λi:num. τ(p(i))")
		thetaImage, bImage := a.TermAs[A]("τ(θ)"), a.TermAs[A]("τ(b)")
		sInF := a.Have(
			"S lies in F",
			"S ⊆ F.carrier",
			By(base[0], comm_ring.SubringSubset.At(R, S)))
		pOver := a.Have(
			"p is a polynomial over F",
			"polynomial_over(F.carrier, p)",
			By(props[1], sInF, polynomial.PolynomialOverMono.At(zero, S, a.TermAs[Set[A]]("F.carrier"), p)))
		mapZero := ring_homomorphism.MapZero.Read(hom)
		thetaIn := a.Have(
			"the image of θ lies in F",
			"τ(θ) ∈ F.carrier",
			By(props[0], At(ring_homomorphism.MapIn.Read(hom), θ)))
		transported := a.Have(
			"q is a monic polynomial over the image of S, so over T",
			"polynomial_over(T, q) ∧ polynomial_monic(q)",
			By(
				Normalized,
				qDef,
				F,
				hom,
				sInF,
				props[1],
				props[2],
				sImage,
				algebraic_element.FieldEmbeddingMonic.At(fieldTerm, fieldTerm, τ, S, p),
				polynomial.PolynomialOverMono.At(zero, a.TermAs[Set[A]]("image(τ, S)"), T, q)))
		root := a.Have(
			"q vanishes at the image of θ",
			"polynomial_eval(q, τ(θ)) = F.zero",
			By(
				qDef,
				props[0],
				props[3],
				hom,
				pOver,
				mapZero,
				polynomial_evaluation.EvalAlongHomomorphism.At(R, R, τ, p, θ)))
		local := a.Conjuncts(
			a.Have(
				"the transported localization is G",
				"τ(b) ∈ polynomial_image(field_ring(F), T, τ(θ)) ∧ "+
					"τ(b) ≠ F.zero ∧ "+
					"subring(field_ring(F), B) ∧ "+
					"G = ring_away(field_ring(F), polynomial_image(field_ring(F), T, τ(θ)), τ(b))",
				By(
					Normalized,
					F,
					hom,
					tSub,
					sImage,
					base[0],
					props[0],
					props[4],
					props[5],
					props[6],
					genDef,
					At(localization, fieldTerm, S, T, τ, θ, b))),
			"the image denominator lies in the polynomial image",
			"the image denominator is nonzero",
			"B is a subring",
			"G is the desired localization")
		bInF := a.Have(
			"B lies in F",
			"B ⊆ F.carrier",
			By(local[2], comm_ring.SubringSubset.At(R, B)))
		intoF := a.Have(
			"τ maps B into F",
			"∀x:A. x ∈ B ⇒ τ(x) ∈ F.carrier",
			BySets(bInF, ring_homomorphism.MapIn.Read(hom)))
		imageInF := a.Have(
			"the image of B is a subset of F",
			"image(τ, B) ⊆ F.carrier",
			BySets(intoF))
		gens := a.Conjuncts(
			a.Have(
				"G is a subring containing the image of B",
				"subring(field_ring(F), G) ∧ T ∪ image(τ, B) ⊆ G",
				By(
					Normalized,
					genDef,
					tSub,
					imageInF,
					algebraic_element.GeneratedSubringStructure.Read(F).At(T, a.TermAs[Set[A]]("image(τ, B)")))),
			"G is a subring",
			"G contains the generators")
		intoG := a.Have(
			"τ maps B into G",
			"∀x:A. x ∈ B ⇒ τ(x) ∈ G",
			BySets(gens[1]))
		src := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), B)")
		dst := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), G)")
		restrict := a.Have(
			"τ restricts to B",
			"ring_homomorphism(restrict_ring(field_ring(F), B), field_ring(F), τ)",
			By(hom, local[2], ring_homomorphism.RingHomRestrictSource.At(R, R, τ, B)))
		corestrict := a.Have(
			"the restriction takes values in G",
			"ring_homomorphism(restrict_ring(field_ring(F), B), restrict_ring(field_ring(F), G), τ)",
			By(restrict, gens[0], intoG, ring_homomorphism.RingHomCorestrict.At(src, R, τ, G)))
		dp := a.TermAs[Fun[Nat, A]]("polynomial_derivative(p)")
		dpOver := a.Have(
			"the derivative of p is over F",
			"polynomial_over(F.carrier, polynomial_derivative(p))",
			By(pOver, polynomial.DerivativeOverCarrier.Read(ring).At(p)))
		commute := a.Have(
			"mapping coefficients commutes with differentiation",
			"(λi:num. τ(polynomial_derivative(p, i))) = polynomial_derivative(q)",
			By(hom, pOver, qDef, polynomial_evaluation.CoefficientMapDerivative.At(R, R, τ, p)))
		derivative := a.Have(
			"the derivative value of q is the image of that of p",
			"τ(polynomial_eval(polynomial_derivative(p), θ)) = polynomial_eval(polynomial_derivative(q), τ(θ))",
			By(hom, props[0], dpOver, commute, polynomial_evaluation.EvalAlongHomomorphism.At(R, R, τ, dp, θ)))
		unit := a.Have(
			"the image of the derivative value is a unit in G",
			"ring_unit(restrict_ring(field_ring(F), G), τ(polynomial_eval(polynomial_derivative(p), θ)))",
			By(
				corestrict,
				props[7],
				ring_homomorphism.MapUnit.At(src, dst, τ,
					a.TermAs[A]("polynomial_eval(polynomial_derivative(p), θ)"))))
		a.Do(Simp(Fwd(StandardEtaleExtensionDef)), SplitConj(
			Case(
				"the target base is a subring",
				By(tSub)),
			Case(
				"the witnesses are the images of the original root, polynomial, and denominator",
				Derive(func(c *Argument) {
					c.Take(thetaImage)
					c.Take(q)
					c.Take(bImage)
					c.Do(SplitConjAll(
						Case(
							"the root is in F",
							By(thetaIn)),
						Case(
							"q has coefficients in T",
							By(transported)),
						Case(
							"q is monic",
							By(transported)),
						Case(
							"q vanishes at the root",
							By(root)),
						Case(
							"the image denominator is in the polynomial image",
							By(local[0])),
						Case(
							"the image denominator is nonzero",
							By(local[1])),
						Case(
							"G is the indicated localization",
							By(local[3])),
						Case(
							"the derivative is a unit",
							By(derivative, unit)),
					))
				})),
		))
	})
}

// baseChangeTowerStep moves one step of the tower, X to Y: the subring M that
// S' and the image of X generate is a tower over S', the step moves to a
// standard étale extension of M, and its top, generated by M and the image of
// Y, is what S' and the image of Y generate, the image of X lying in that of Y.
func baseChangeTowerStep(
	a *Argument,
	F field.FieldFact[on.F],
	Sprime *Expr[Set[A]],
	τ *Arrow[A, A],
	hom, target Fact,
	extension *GoalStackNode,
) {
	R, fieldTerm := a.TermAs[RingOps[A]]("field_ring(F)"), a.TermAs[FieldOps[A]]("F")
	X, Y := a.FixAs[Set[A]]("X"), a.FixAs[Set[A]]("Y")
	given := a.Conjuncts(
		a.Assume(),
		"Y is a standard étale extension of X",
		"S' and the image of X generate a tower over S'")
	imageX, imageY := a.TermAs[Set[A]]("image(τ, X)"), a.TermAs[Set[A]]("image(τ, Y)")
	M, mDef := a.LetAs[Set[A]]("M", "generated_subring(field_ring(F), S', image(τ, X))")
	top := a.TermAs[Set[A]]("generated_subring(field_ring(F), S', image(τ, Y))")
	rings := a.Have(
		"Y is a subring of F holding X",
		"subring(field_ring(F), Y) ∧ X ⊆ Y",
		By(given[0], StandardEtaleExtensionSubring.Read(F).At(X, Y)))
	images := a.Have(
		"so τ carries X into the image of Y, and both images lie in F",
		"image(τ, X) ⊆ image(τ, Y) ∧ image(τ, X) ⊆ F.carrier ∧ image(τ, Y) ⊆ F.carrier",
		BySets(rings, comm_ring.SubringSubset.At(R, Y), ring_homomorphism.MapIn.Read(hom)))
	generators := a.Have(
		"M is a subring holding the image of X",
		"subring(field_ring(F), M) ∧ image(τ, X) ⊆ M",
		BySets(
			mDef,
			target,
			images,
			algebraic_element.GeneratedSubringStructure.Read(F).At(Sprime, imageX)))
	moved := a.Have(
		"the step from X to Y moves to a standard étale step out of M",
		"standard_etale_extension(F, M, generated_subring(field_ring(F), M, image(τ, Y)))",
		By(F, hom, generators, given[0], At(extension, fieldTerm, X, M, Y, τ)))
	same := a.Have(
		"M and the image of Y generate what S' and the image of Y do",
		"generated_subring(field_ring(F), M, image(τ, Y)) = "+
			"generated_subring(field_ring(F), S', image(τ, Y))",
		By(
			Normalized,
			mDef,
			images,
			algebraic_element.GeneratedSubringNested.At(R, Sprime, imageX, imageY),
			set_order.SubsetUnionAbsorption.At(imageX, imageY)))
	a.Show(
		"so the tower over S' grows by that step",
		By(
			given[1],
			moved,
			same,
			StandardEtaleTowerCompose.Read(F).At(M, top, top),
			StandardEtaleTowerCompose.Read(F).At(Sprime, M, top)))
}
