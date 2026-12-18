// residue_automorphisms.go — automorphisms of a residue field lifted to a
// group of ring automorphisms: the polynomial of a finite set of conjugates,
// whose coefficients the group fixes, and its reduction, which forces the
// lift.

package decomposition_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ResidueAutomorphismLift — let a finite group G act on an integral domain R
// by ring automorphisms, permuting a finite set S of maximal ideals, and let B
// be the elements of R that G fixes. Every automorphism u of the residue ring
// at W ∈ S that fixes the image k of B is induced by an element g of G
// stabilizing W. Take a nonzero generator z of the residue field over k and
// lift it to y in R lying in every other member of S. The polynomial of the
// orbit Gy has coefficients in B, which u fixes after reduction; it vanishes
// at y, so its reduction vanishes at u(z), and u(z) is the residue of some
// conjugate g(y). As u(z) ≠ 0, g(y) lies outside W, so g⁻¹(W), which would
// otherwise hold y, is W. The automorphism g induces on the residue field
// agrees with u on k and at z, so on k(z), which is all of it.
var ResidueAutomorphismLift = residueAutomorphismLiftThm{family.Add(registry.ProofEntry{
	Name: "ResidueAutomorphismLift",
	Key:  "prop_af131c5fc4ef97d0",
	Build: family.Sections(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀G:group_ops(permutation(A)). " +
			"∀S:set(set(A)). " +
			"∀W B M K:set(A). " +
			"∀k:set(set(A)). " +
			"∀u:(set(A) → set(A)).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"finite(S)",
			"W ∈ S",
			"∀V:set(A). V ∈ S ⇒ maximal_ideal(R, V)",
			"group_action(G, R.carrier, permutation_map)",
			"∀g:permutation(A). " +
				"    g ∈ G.carrier ⇒ " +
				"    ring_isomorphism(R, R, permutation_map(g)) ∧ " +
				"    image(permutation_map(permutation_inverse(g)), W) ∈ S",
			"R.carrier ⊆ M",
			"K = fixed_field(M, G.carrier)",
			"B = R.carrier ∩ K",
			"field_on(ideal_quotient_field(R, W))",
			"finite(ideal_quotient_field(R, W).carrier)",
			"subfield(ideal_quotient_field(R, W), k)",
			"k = image(ideal_quotient_projection(R, W), B)",
			"ring_isomorphism(ideal_quotient_ring(R, W), ideal_quotient_ring(R, W), u)",
			"∀x:A. x ∈ B ⇒ u(ideal_quotient_projection(R, W, x)) = ideal_quotient_projection(R, W, x)",
		},
		Conclusion: "∃g:permutation(A). " +
			"    g ∈ G.carrier ∧ " +
			"    image(permutation_map(g), W) = W ∧ " +
			"    (∀y:A. " +
			"        y ∈ R.carrier ⇒ " +
			"        u(ideal_quotient_projection(R, W, y)) = " +
			"        ideal_quotient_projection(R, W, permutation_map(g, y)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A polynomial over R with a root y whose residue u carries to that of
		// t, u fixing the reduced coefficients, vanishes at t modulo W; when it
		// splits into the factors t − z over S, the prime W holds one of them.
		rootsMeet := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀W S:set(A). ∀q:(num → A). ∀y t:A. ∀u:(set(A) → set(A)).",
			Hypotheses: []string{
				"prime_ideal(R, W)",
				"finite(S)",
				"S ⊆ R.carrier",
				"polynomial_over(R.carrier, q)",
				"y ∈ R.carrier",
				"t ∈ R.carrier",
				"polynomial_eval(q, y) = R.zero",
				"polynomial_eval(q, t) = module_sum(R.mul, R.one, S, λz:A. t - z)",
				"ring_homomorphism(ideal_quotient_ring(R, W), ideal_quotient_ring(R, W), u)",
				"∀i:num. u(ideal_quotient_projection(R, W, q(i))) = ideal_quotient_projection(R, W, q(i))",
				"u(ideal_quotient_projection(R, W, y)) = ideal_quotient_projection(R, W, t)",
			},
			Conclusion: "∃z:A. z ∈ S ∧ ideal_quotient_projection(R, W, z) = ideal_quotient_projection(R, W, t)",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			W, S *Expr[Set[A]],
			q *Arrow[Nat, A],
			y, t *Expr[A],
			u *Arrow[Set[A], Set[A]],
			prime, finite, inR, over, yIn, tIn, root, splits, uHom, uFixes, uy Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			residues := a.TermAs[RingOps[Set[A]]]("ideal_quotient_ring(R, W)")
			projection := a.TermAs[Fun[A, Set[A]]]("ideal_quotient_projection(R, W)")
			value := a.TermAs[A]("polynomial_eval(q, t)")
			ideal := a.Have(
				"W is an ideal",
				"ring_ideal(R, W)",
				By(prime, ring_ideal.PrimeIdealIdeal.At(r, W)))
			reduction := a.Have(
				"reduction modulo W is a ring homomorphism",
				"ring_homomorphism(R, ideal_quotient_ring(R, W), ideal_quotient_projection(R, W))",
				By(ideal, quotient_ring.IdealQuotientProjection.Read(R).At(W)))
			reducedThenU := a.Have(
				"so is reduction followed by u",
				"ring_homomorphism(R, ideal_quotient_ring(R, W), λa:A. u(ideal_quotient_projection(R, W, a)))",
				By(reduction, uHom, ring_homomorphism.RingHomCompose.At(r, residues, residues, projection, u)))
			zeros := a.Have(
				"both maps keep zero",
				"ideal_quotient_projection(R, W, R.zero) = ideal_quotient_ring(R, W).zero ∧ "+
					"u(ideal_quotient_ring(R, W).zero) = ideal_quotient_ring(R, W).zero",
				By(ring_homomorphism.MapZero.Read(reduction), ring_homomorphism.MapZero.Read(uHom)))
			fixedCoefficients := a.Have(
				"u fixes the reduced coefficients of q",
				"(λi:num. u(ideal_quotient_projection(R, W, q(i)))) = "+
					"λi:num. ideal_quotient_projection(R, W, q(i))",
				By(uFixes))
			atY := a.Have(
				"reducing and applying u commutes with evaluation at y",
				"u(ideal_quotient_projection(R, W, polynomial_eval(q, y))) = "+
					"polynomial_eval(ideal_quotient_ring(R, W).add, "+
					"    ideal_quotient_ring(R, W).zero, "+
					"    ideal_quotient_ring(R, W).mul, "+
					"    ideal_quotient_ring(R, W).one, "+
					"    λi:num. u(ideal_quotient_projection(R, W, q(i))), "+
					"    u(ideal_quotient_projection(R, W, y)))",
				By(
					reducedThenU,
					over,
					yIn,
					polynomial_evaluation.EvalAlongHomomorphism.At(
						r, residues, a.TermAs[Fun[A, Set[A]]]("λa:A. u(ideal_quotient_projection(R, W, a))"), q, y)))
			atT := a.Have(
				"reduction commutes with evaluation at t",
				"ideal_quotient_projection(R, W, polynomial_eval(q, t)) = "+
					"polynomial_eval(ideal_quotient_ring(R, W).add, "+
					"    ideal_quotient_ring(R, W).zero, "+
					"    ideal_quotient_ring(R, W).mul, "+
					"    ideal_quotient_ring(R, W).one, "+
					"    λi:num. ideal_quotient_projection(R, W, q(i)), "+
					"    ideal_quotient_projection(R, W, t))",
				By(
					reduction,
					over,
					tIn,
					polynomial_evaluation.EvalAlongHomomorphism.At(r, residues, projection, q, t)))
			vanishes := a.Have(
				"so q(t) reduces to u of the reduction of q(y) = 0, which is zero",
				"ideal_quotient_projection(R, W, polynomial_eval(q, t)) = ideal_quotient_ring(R, W).zero",
				By(root, uy, atY, atT, fixedCoefficients, zeros))
			tm := a.MemberOf[on.R](t, tIn)
			differences := a.Have(
				"every difference t − z with z in S lies in R",
				"∀z:A. z ∈ S ⇒ t - z ∈ R.carrier",
				Derive(func(b *Argument) {
					z := b.FixAs[A]("z")
					zIn := b.Have(
						"z lies in R",
						"z ∈ R.carrier",
						BySets(b.Assume(), inR))
					b.Show(
						"R is closed under subtraction",
						By(comm_ring.SubIn.Read(R).At(tm, b.MemberOf[on.R](z, zIn))))
				}))
			product := a.Have(
				"so does their product, which is q(t)",
				"polynomial_eval(q, t) ∈ R.carrier",
				By(
					splits,
					finite,
					differences,
					finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R)).At(
						S, a.TermAs[Fun[A, A]]("λz:A. t - z"))))
			zeroResidue := a.Have(
				"the zero residue is W",
				"ideal_quotient_ring(R, W).zero = W",
				Simp(Fwd(quotient_ring.IdealQuotientRingDef), Fwd(module_record.RingZeroDef)),
				Basic())
			valueM := a.MemberOf[on.R](value, product)
			inW := a.Have(
				"q(t) reduces to zero, so W holds it",
				"polynomial_eval(q, t) ∈ W",
				By(
					ideal,
					zeroResidue,
					vanishes,
					quotient_ring.CosetEqIdealIff.Read(R).At(W, valueM),
					quotient_ring.IdealQuotientProjectionDef.At(r, W, value)))
			z, zFacts := a.ObtainAs[A](
				"the prime W holds a factor t − z of the product q(t)",
				"∃z:A. z ∈ S ∧ t - z ∈ W",
				By(
					prime,
					finite,
					splits,
					inW,
					differences,
					ring_ideal.PrimeContainsProduct.Read(R).At(W, S, a.TermAs[Fun[A, A]]("λz:A. t - z"))))
			zIn := a.Have(
				"z lies in R",
				"z ∈ R.carrier",
				BySets(zFacts, inR))
			a.Take(z)
			a.Show(
				"z and t have one residue, their difference lying in W",
				By(
					Normalized,
					ideal,
					zFacts,
					quotient_ring.CosetEqIff.Read(R).At(W, tm, a.MemberOf[on.R](z, zIn)),
					quotient_ring.IdealQuotientProjectionDef.At(r, W, t),
					quotient_ring.IdealQuotientProjectionDef.At(r, W, z)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			G *Expr[group.GroupOps[Permutation[A]]],
			S *Expr[Set[Set[A]]],
			W, B, M, K *Expr[Set[A]],
			k *Expr[Set[Set[A]]],
			u *Arrow[Set[A], Set[A]],
			finiteG, finiteS, chosen, maximals, action, automorphisms, inM, fixedK, fixedB,
			residueField, finiteResidues, sub, residuesOfB, uIso, uFixes Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			ring := integral_domain.Ring.Read(R)
			residues := a.TermAs[RingOps[Set[A]]]("ideal_quotient_ring(R, W)")
			residueOps := a.TermAs[field.FieldOps[Set[A]]]("ideal_quotient_field(R, W)")
			residueCarrier := a.TermAs[Set[Set[A]]]("ideal_quotient_ring(R, W).carrier")
			fieldCarrier := a.TermAs[Set[Set[A]]]("ideal_quotient_field(R, W).carrier")
			projection := a.TermAs[Fun[A, Set[A]]]("ideal_quotient_projection(R, W)")
			evaluate := a.TermAs[Fun2[Permutation[A], A, A]]("permutation_map")
			carrier := a.TermAs[Set[A]]("R.carrier")
			maximal := a.Have(
				"W is maximal",
				"maximal_ideal(R, W)",
				By(chosen, maximals.At(W)))
			ideal := a.Have(
				"W is an ideal",
				"ring_ideal(R, W)",
				By(maximal, ring_ideal.MaximalIdealIdeal.At(r, W)))
			reductionParts := a.Conjuncts(
				GroupPremises(ideal, quotient_ring.IdealQuotientProjection.Read(ring).At(W)),
				"reduction modulo W is a ring homomorphism",
				"every residue is the reduction of an element of R",
				"the kernel of reduction is W")
			reduction, onto := reductionParts[0], reductionParts[1]
			fieldRing := a.Have(
				"the residue field has the residue ring as its ring",
				"field_ring(ideal_quotient_field(R, W)) = ideal_quotient_ring(R, W)",
				By(quotient_ring.IdealQuotientFieldRing.At(r, W)))
			shared := a.Have(
				"the residue field and ring share carrier and zero",
				"ideal_quotient_field(R, W).carrier = ideal_quotient_ring(R, W).carrier ∧ "+
					"ideal_quotient_field(R, W).zero = ideal_quotient_ring(R, W).zero",
				By(
					fieldRing,
					field.FieldRingDef.At(residueOps),
					module_record.RingCarrierDef,
					module_record.RingZeroDef))
			uParts := a.Conjuncts(
				a.Unfolded(uIso, ring_homomorphism.RingIsomorphismDef),
				"u is a ring homomorphism of the residue ring",
				"u is one to one",
				"u is onto")
			uHom, uInjective := uParts[0], uParts[1]
			z, zFacts := a.ObtainAs[Set[A]](
				"a nonzero generator z of the residue field over k",
				"∃z:set(A). "+
					"    z ∈ ideal_quotient_field(R, W).carrier ∧ "+
					"    z ≠ ideal_quotient_field(R, W).zero ∧ "+
					"    field_adjoin(ideal_quotient_field(R, W), k, {z}) = ideal_quotient_field(R, W).carrier",
				By(sub, finiteResidues, finite_field.FiniteFieldNonzeroGenerator.Read(residueField).At(k)))
			zParts := a.Conjuncts(
				zFacts,
				"z lies in the residue field",
				"z is not zero",
				"z generates the residue field over k")
			quotientRing := a.Have(
				"the residue ring is a commutative ring",
				"comm_ring_on(ideal_quotient_ring(R, W))",
				By(ideal, quotient_ring.QuotientRingOn.Read(ring).At(W)))
			zeroIn := a.Have(
				"zero is a residue",
				"ideal_quotient_ring(R, W).zero ∈ ideal_quotient_ring(R, W).carrier",
				By(quotientRing, comm_ring.ZeroIn.At(residues)))
			uz := a.Have(
				"u(z) is a nonzero residue: u is one to one and keeps zero",
				"u(z) ∈ ideal_quotient_ring(R, W).carrier ∧ u(z) ≠ ideal_quotient_ring(R, W).zero",
				By(
					zParts[0],
					zParts[1],
					shared,
					uInjective,
					zeroIn,
					ring_homomorphism.MapZero.Read(uHom),
					ring_homomorphism.MapIn.Read(uHom).AsFact().At(z),
					functions.InjectiveOnDef.At(residueCarrier, u)))
			zResidue := a.Have(
				"z is a residue",
				"z ∈ ideal_quotient_ring(R, W).carrier",
				By(zParts[0], shared))
			y, yFacts := a.ObtainAs[A](
				"a lift y of z lying in every other member of S",
				"∃y:A. y ∈ R.carrier ∧ ideal_quotient_projection(R, W, y) = z ∧ (∀V:set(A). V ∈ S ∧ V ≠ W ⇒ y ∈ V)",
				By(finiteS, chosen, maximals, zResidue, quotient_ring.IsolatedResidueLift.Read(ring).At(S, W, z)))
			yParts := a.Conjuncts(
				yFacts,
				"y lies in R",
				"y reduces to z",
				"y lies in every other member of S")
			t, tFacts := a.ObtainAs[A](
				"a representative t of u(z)",
				"∃t:A. t ∈ R.carrier ∧ ideal_quotient_projection(R, W, t) = u(z)",
				BySets(uz, onto))
			tParts := a.Conjuncts(
				tFacts,
				"t lies in R",
				"t reduces to u(z)")
			C, CDef := a.LetAs[Set[A]]("C", "group_orbit(G, permutation_map, y)")
			orbitIsImage := group_action.GroupOrbitDef.At(G, evaluate, y)
			orbitAction := a.Have(
				"G acts on the orbit C of y",
				"group_action(G, C, permutation_map)",
				By(Normalized, CDef, action, yParts[0], group_action.OrbitAction.At(G, carrier, evaluate, y)))
			finiteC := a.Have(
				"C is finite, the image of the finite group under g ↦ g(y)",
				"finite(C)",
				By(
					Normalized,
					CDef,
					finiteG,
					orbitIsImage,
					finite_set.FiniteImage.At(
						a.TermAs[Fun[Permutation[A], A]]("λg:permutation(A). permutation_map(g, y)"),
						a.TermAs[Set[Permutation[A]]]("G.carrier"))))
			insideR := a.Have(
				"C lies in R",
				"C ⊆ R.carrier",
				By(Normalized, CDef, action, yParts[0], group_action.OrbitSubset.At(G, carrier, evaluate, y)))
			yInC := a.Have(
				"C holds y",
				"y ∈ C",
				By(Normalized, CDef, action, yParts[0], group_action.InOwnOrbit.At(G, carrier, evaluate, y)))
			permutesC := a.Have(
				"each g in G is a ring endomorphism of R permuting C",
				Statement{
					Binders:    "∀g:permutation(A).",
					Hypotheses: []string{"g ∈ G.carrier"},
					Conclusion: "ring_homomorphism(R, R, permutation_map(g)) ∧ image(permutation_map(g), C) = C",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[Permutation[A]]("g")
					gIn := b.Assume()
					b.Show(
						"g is an automorphism of R, and the action on C permutes it",
						By(
							gIn,
							automorphisms.At(g),
							orbitAction,
							ring_homomorphism.RingIsomorphismDef.At(r, r, b.TermAs[Fun[A, A]]("permutation_map(g)")),
							group_action.ActPermutes.At(G, C, evaluate, g)))
				}))
			q, qFacts := a.ObtainAs[Fun[Nat, A]](
				"the polynomial q of the conjugates in C, its coefficients in R and fixed by G",
				"∃q:(num → A). "+
					"    polynomial_over(R.carrier, q) ∧ "+
					"    (∀i:num. q(i) ∈ R.carrier ∩ K) ∧ "+
					"    (∀x:A. x ∈ C ⇒ polynomial_eval(q, x) = R.zero) ∧ "+
					"    (∀s:A. s ∈ R.carrier ⇒ polynomial_eval(q, s) = module_sum(R.mul, R.one, C, λw:A. s - w))",
				By(
					finiteC,
					insideR,
					inM,
					fixedK,
					permutesC,
					field_automorphism.ConjugatePolynomial.Read(R).At(
						M, K, C, a.TermAs[Set[Permutation[A]]]("G.carrier"))))
			qParts := a.Conjuncts(
				qFacts,
				"q has its coefficients in R",
				"its coefficients lie in R and are fixed by G",
				"q vanishes on C",
				"q takes the value Π (s − w) at s")
			coefficientsFixed := a.Have(
				"u fixes the reduced coefficients of q, which lie in B",
				"∀i:num. u(ideal_quotient_projection(R, W, q(i))) = ideal_quotient_projection(R, W, q(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inB := b.Have(
						"q(i) lies in B",
						"q(i) ∈ B",
						By(Normalized, fixedB, qParts[1].At(i)))
					b.Show(
						"u fixes the residue of an element of B",
						By(inB, uFixes.At(b.TermAs[A]("q(i)"))))
				}))
			uy := a.Have(
				"u sends the residue of y to that of t",
				"u(ideal_quotient_projection(R, W, y)) = ideal_quotient_projection(R, W, t)",
				By(Normalized, yParts[1], tParts[1]))
			_, wFacts := a.ObtainAs[A](
				"the reduction of q vanishes at u(z), so a conjugate w in C has the residue of t",
				"∃w:A. w ∈ C ∧ ideal_quotient_projection(R, W, w) = ideal_quotient_projection(R, W, t)",
				By(
					ring,
					finiteC,
					insideR,
					yInC,
					yParts[0],
					tParts[0],
					qParts[0],
					qParts[2].At(y),
					qParts[3].At(t),
					uHom,
					coefficientsFixed,
					uy,
					GroupPremises(maximal, ring_ideal.MaximalIsPrime.Read(ring).At(W)),
					At(rootsMeet, r, W, C, q, y, t, u)))
			g, gFacts := a.ObtainAs[Permutation[A]](
				"w is g(y) for some g in G",
				"∃g:permutation(A). g ∈ G.carrier ∧ permutation_map(g, y) = w",
				BySets(wFacts, CDef, orbitIsImage))
			gParts := a.Conjuncts(
				gFacts,
				"g lies in G",
				"g(y) is w")
			gAuto := a.Have(
				"g is a ring automorphism of R moving W within S",
				"ring_isomorphism(R, R, permutation_map(g)) ∧ "+
					"image(permutation_map(permutation_inverse(g)), W) ∈ S",
				By(gParts[0], automorphisms.At(g)))
			gy := a.TermAs[A]("permutation_map(g, y)")
			gyResidue := a.Have(
				"g(y) has the residue u(z), which is not zero",
				"ideal_quotient_projection(R, W, permutation_map(g, y)) = u(z) ∧ "+
					"ideal_quotient_projection(R, W, permutation_map(g, y)) ≠ ideal_quotient_ring(R, W).zero",
				By(Normalized, wFacts, gParts[1], tParts[1], uz))
			stabilizes := a.Have(
				"g fixes W: else g⁻¹(W), another member of S, would hold y, and W would hold g(y)",
				"image(permutation_map(g), W) = W",
				Derive(func(b *Argument) {
					moved := b.SupposeNot()
					inverse := b.TermAs[Permutation[A]]("permutation_inverse(g)")
					pulled := b.TermAs[Set[A]]("image(permutation_map(permutation_inverse(g)), W)")
					other := b.Have(
						"g⁻¹(W) is not W",
						"image(permutation_map(permutation_inverse(g)), W) ≠ W",
						By(Normalized, moved, symmetric_group.PermutationImageInverse.At(g, W)))
					yInPulled := b.Have(
						"so g⁻¹(W) holds y",
						"y ∈ image(permutation_map(permutation_inverse(g)), W)",
						By(gAuto, other, yParts[2].At(pulled)))
					gyInW := b.Have(
						"and W holds g(y)",
						"permutation_map(g, y) ∈ W",
						By(
							Normalized,
							yInPulled,
							symmetric_group.PermutationImageMember.At(inverse, W, y),
							symmetric_group.PermutationInverseInverse.At(g)))
					gyIn := b.Have(
						"g(y) lies in R",
						"permutation_map(g, y) ∈ R.carrier",
						By(gParts[0], yParts[0], action, group_action.ActIn.At(G, carrier, evaluate, g, y)))
					zeroResidue := b.Have(
						"the zero residue is W",
						"ideal_quotient_ring(R, W).zero = W",
						Simp(Fwd(quotient_ring.IdealQuotientRingDef), Fwd(module_record.RingZeroDef)),
						Basic())
					b.Show(
						"then g(y) would reduce to zero",
						By(
							Normalized,
							ideal,
							gyInW,
							zeroResidue,
							gyResidue,
							quotient_ring.CosetEqIdealIff.Read(ring).At(W, b.MemberOf[on.R](gy, gyIn)),
							quotient_ring.IdealQuotientProjectionDef.At(r, W, gy)))
				}))
			v, vDef := a.LetAs[Fun[Set[A], Set[A]]](
				"v", "induced_map(λx:A. ideal_quotient_projection(R, W, permutation_map(g, x)))")
			induced := a.Conjuncts(
				a.Have(
					"g, stabilizing W, induces an automorphism v of the residue ring",
					"ring_isomorphism(ideal_quotient_ring(R, W), ideal_quotient_ring(R, W), v) ∧ "+
						"(∀x:A. "+
						"    x ∈ R.carrier ⇒ "+
						"    v(ideal_quotient_projection(R, W, x)) = "+
						"    ideal_quotient_projection(R, W, permutation_map(g, x)))",
					By(
						Normalized,
						gAuto,
						ideal,
						stabilizes,
						vDef,
						quotient_ring.QuotientAutoIso.At(r, a.TermAs[Fun[A, A]]("permutation_map(g)"), W, W))),
				"v is an automorphism of the residue ring",
				"v sends the residue of x to that of g(x)")
			vIso, vOnResidues := induced[0], induced[1]
			atZ := a.Have(
				"u and v agree at z, the residue of y",
				"u(z) = v(z)",
				By(Normalized, yParts[0], yParts[1], gyResidue, vOnResidues.At(y)))
			gFixesB := a.Have(
				"g fixes B, which lies in the fixed field K",
				"∀x:A. x ∈ B ⇒ permutation_map(g, x) = x",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					b.Show(
						"an element of B lies in K, which G fixes",
						BySets(
							b.Assume(),
							fixedB,
							fixedK,
							gParts[0],
							field_automorphism.FixedFieldDef.At(M, b.TermAs[Set[Permutation[A]]]("G.carrier"))))
				}))
			agreeOnB := a.Have(
				"u and v agree on the residues of B",
				"∀x:A. x ∈ B ⇒ u(ideal_quotient_projection(R, W, x)) = v(ideal_quotient_projection(R, W, x))",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					xInB := b.Assume()
					xIn := b.Have(
						"x lies in R",
						"x ∈ R.carrier",
						BySets(xInB, fixedB))
					b.Show(
						"u fixes the residue of x, and v sends it to that of g(x) = x",
						By(Normalized, xInB, xIn, uFixes.At(x), vOnResidues.At(x), gFixesB.At(x)))
				}))
			agreeOnK := a.Have(
				"so u and v agree on k",
				"∀c:set(A). c ∈ k ⇒ u(c) = v(c)",
				By(
					residuesOfB,
					agreeOnB,
					set_image.ForallInImage.At(projection, B, a.TermAs[Set[Set[A]]]("λc:set(A). u(c) = v(c)"))))
			wholeRing := a.Have(
				"restricting the residue ring to its own carrier changes nothing",
				"restrict_ring(ideal_quotient_ring(R, W), ideal_quotient_ring(R, W).carrier) = "+
					"ideal_quotient_ring(R, W)",
				Simp(
					Fwd(module_record.RingOpsData.Ext),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingZeroDef)),
				Basic())
			homomorphisms := a.Have(
				"u and v are ring homomorphisms of the residue field into itself",
				"ring_homomorphism( "+
					"    restrict_ring(field_ring(ideal_quotient_field(R, W)), ideal_quotient_field(R, W).carrier), "+
					"    field_ring(ideal_quotient_field(R, W)), "+
					"    u) ∧ "+
					"ring_homomorphism( "+
					"    restrict_ring(field_ring(ideal_quotient_field(R, W)), ideal_quotient_field(R, W).carrier), "+
					"    field_ring(ideal_quotient_field(R, W)), "+
					"    v)",
				By(
					fieldRing,
					shared,
					wholeRing,
					uHom,
					vIso,
					ring_homomorphism.RingIsomorphismDef.At(residues, residues, v)))
			agreeOnField := a.Have(
				"so u and v agree on k(z), which is the whole residue field",
				"∀c:set(A). c ∈ ideal_quotient_field(R, W).carrier ⇒ u(c) = v(c)",
				Derive(func(b *Argument) {
					c := b.FixAs[Set[A]]("c")
					cIn := b.Assume()
					ambient := b.Have(
						"the residue field is a subfield of itself holding k",
						"subfield(ideal_quotient_field(R, W), ideal_quotient_field(R, W).carrier) ∧ "+
							"k ⊆ ideal_quotient_field(R, W).carrier",
						By(residueField, sub, field.CarrierSubfield.At(residueOps), field.SubfieldSubset.At(residueOps, k)))
					atGenerator := b.Have(
						"{z} lies in the residue field, and u and v agree on it",
						"{z} ⊆ ideal_quotient_field(R, W).carrier ∧ (∀x:set(A). x ∈ {z} ⇒ u(x) = v(x))",
						BySets(zParts[0], atZ))
					inAdjoin := b.Have(
						"c lies in k(z)",
						"c ∈ field_adjoin(ideal_quotient_field(R, W), k, {z})",
						By(zParts[2], cIn))
					b.Show(
						"two homomorphisms agreeing on k and at z agree on k(z)",
						By(
							residueField,
							ambient,
							atGenerator,
							inAdjoin,
							agreeOnK,
							homomorphisms,
							algebraic_element.SubfieldMapsAgreeOnAdjoin.At(
								residueOps,
								residueOps,
								fieldCarrier,
								k,
								b.TermAs[Set[Set[A]]]("{z}"),
								u,
								v,
								c)))
				}))
			residuesInField := a.Have(
				"every reduction lies in the residue field",
				"∀x:A. x ∈ R.carrier ⇒ ideal_quotient_projection(R, W, x) ∈ ideal_quotient_field(R, W).carrier",
				By(shared, ring_homomorphism.MapIn.Read(reduction)))
			a.Take(g)
			a.Show(
				"g lies in G, fixes W and induces u",
				By(gParts[0], stabilizes, vOnResidues, agreeOnField, residuesInField))
		})
	}),
})}
