// coefficient_map.go — moving the coefficients of a polynomial along a ring
// homomorphism is a homomorphism of polynomial rings. A polynomial over the
// image is the image of one over the source, a monic one the image of a monic
// one of the same degree. The map carries a scalar multiple c • p to f(c)
// times the image of p, the derivative of p to the derivative of the image,
// and a division identity c • p = g q + r to the same identity between the
// images; evaluating at a point of the target after it is a homomorphism out
// of the polynomials over the source.

package polynomial_evaluation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CoefficientMapHomomorphism — a ring homomorphism f from R to S moves
// polynomials over R to polynomials over S coefficient by coefficient, and that
// map is a homomorphism of polynomial rings: sums and the unit polynomial are
// read at each coefficient, and f passes through the finite convolution sum that
// spells a coefficient of a product.
var CoefficientMapHomomorphism = coefficientMapHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "CoefficientMapHomomorphism",
	Key:  "prop_9fcc81d9fe0ffb7",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(A). ∀S:ring_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"ring_homomorphism(R, S, f)"},
		Conclusion: "ring_homomorphism(polynomial_ring(R), " +
			"    polynomial_ring(S), " +
			"    λp:(num → A). λi:num. f(p(i)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		product := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀S:comm_ring_on(B). ∀f:(A → B). ∀p q:(num → A).",
			Hypotheses: []string{
				"ring_homomorphism(R, S, f)",
				"polynomial_over(R.carrier, p)",
				"polynomial_over(R.carrier, q)",
			},
			Conclusion: "(λn:num. f(polynomial_mul(p, q, n))) = " +
				"polynomial_mul(λi:num. f(p(i)), λi:num. f(q(i)))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S comm_ring.CommRingFact[on.S],
			f *Arrow[A, B],
			p, q *Arrow[Nat, A],
			hom, pOver, qOver Fact,
		) {
			a.Do(Funext())
			n := a.FixAs[Nat]("n")
			a.Do(Simp(Fwd(polynomial.PolynomialMulDef)))
			additive := a.Have(
				"zero and carrier sums are preserved",
				"f(R.zero) = S.zero ∧ (∀u v:A. u ∈ R.carrier ∧ v ∈ R.carrier ⇒ f(R.add(u, v)) = S.add(f(u), f(v)))",
				By(
					hom,
					ring_homomorphism.MapZero.Read(hom),
					ring_homomorphism.RingHomomorphism.At(a.TermAs[RingOps[A]]("R"), a.TermAs[RingOps[B]]("S"), f)))
			coefficients := a.Have(
				"each convolution term belongs to the carrier and its product is preserved",
				"∀i:num. "+
					"    p(i) ∈ R.carrier ∧ "+
					"    q(n - i) ∈ R.carrier ∧ "+
					"    R.mul(p(i), q(n - i)) ∈ R.carrier ∧ "+
					"    f(R.mul(p(i), q(n - i))) = S.mul(f(p(i)), f(q(n - i)))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"apply multiplicativity to the two coefficients",
						By(
							pOver,
							qOver,
							polynomial.PolynomialOverDef.At(b.TermAs[A]("R.zero"), b.TermAs[Set[A]]("R.carrier"), p),
							polynomial.PolynomialOverDef.At(b.TermAs[A]("R.zero"), b.TermAs[Set[A]]("R.carrier"), q),
							comm_ring.MulIn.Read(R).AsFact().At(p.Apply(i), q.Apply(b.TermAs[Nat]("n - i"))),
							ring_homomorphism.MapMul.Read(hom).AsFact().At(p.Apply(i), q.Apply(b.TermAs[Nat]("n - i")))))
				}))
			addS, zeroS := a.TermAs[Fun[B, Fun[B, B]]]("S.add"), a.TermAs[B]("S.zero")
			upToN := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
			terms := a.TermAs[Fun[Nat, A]]("λi:num. R.mul(p(i), q(n - i))")
			mappedTerms := a.TermAs[Fun[Nat, B]]("λi:num. f(R.mul(p(i), q(n - i)))")
			productTerms := a.TermAs[Fun[Nat, B]]("λi:num. S.mul(f(p(i)), f(q(n - i)))")
			mappedSum := a.Have(
				"the homomorphism passes through the finite convolution sum",
				"f(module_sum(R.add, R.zero, {i:num | i ≤ n}, λi:num. R.mul(p(i), q(n - i)))) = "+
					"module_sum(S.add, S.zero, {i:num | i ≤ n}, λi:num. f(R.mul(p(i), q(n - i))))",
				By(
					coefficients,
					additive,
					num_segment.FiniteBelow.At(n),
					finite_sum.ModuleSumMonoidHomomorphism.Read(comm_ring.AddMonoidOn.Read(R)).At(
						addS, zeroS, f, upToN, terms)))
			a.Show(
				"the image convolution is the target product",
				By(
					mappedSum,
					coefficients,
					finite_sum.ModuleSumCongruence.At(addS, zeroS, upToN, mappedTerms, productTerms)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			S *Expr[RingOps[B]],
			f *Arrow[A, B],
			hom Fact,
		) {
			zero, zeroS := a.TermAs[A]("R.zero"), a.TermAs[B]("S.zero")
			carrier, carrierS := a.TermAs[Set[A]]("R.carrier"), a.TermAs[Set[B]]("S.carrier")
			C, CDef := a.LetAs[Fun[Fun[Nat, A], Fun[Nat, B]]]("C", "λp:(num → A). λi:num. f(p(i))")
			keepsUnits := a.Have(
				"f keeps zero and one",
				"f(R.zero) = S.zero ∧ f(R.one) = S.one",
				By(ring_homomorphism.MapOne.Read(hom), ring_homomorphism.MapZero.Read(hom)))
			mapPolynomials := a.Have(
				"coefficient transport sends polynomials over R to polynomials over S",
				"∀p:(num → A). polynomial_over(R.carrier, p) ⇒ polynomial_over(S.carrier, C(p))",
				Derive(func(b *Argument) {
					p := b.FixAs[Fun[Nat, A]]("p")
					pOver := b.Assume()
					b.Show(
						"each coefficient f(p(i)) lies in S, and f keeps zero",
						By(
							Normalized,
							CDef,
							pOver,
							keepsUnits,
							ring_homomorphism.MapIn.Read(hom),
							polynomial.PolynomialOverMap.At(f, zero, zeroS, carrier, carrierS, p)))
				}))
			mapSums := a.Have(
				"coefficient transport preserves polynomial addition",
				Statement{
					Binders: "∀p r:(num → A).",
					Hypotheses: []string{
						"polynomial_over(R.carrier, p)",
						"polynomial_over(R.carrier, r)",
					},
					Conclusion: "C(vec_add(p, r)) = vec_add(C(p), C(r))",
				},
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(CDef), Fwd(vec_space.VecAddDef)))
					p := b.FixAs[Fun[Nat, A]]("p")
					r := b.FixAs[Fun[Nat, A]]("r")
					over := b.Assume()
					b.Do(Funext())
					b.FixAs[Nat]("i")
					b.Do(By(
						over,
						polynomial.PolynomialOverDef.At(zero, carrier, p),
						polynomial.PolynomialOverDef.At(zero, carrier, r),
						At(ring_homomorphism.MapAdd.Read(hom), b.TermAs[A]("p(i)"), b.TermAs[A]("r(i)"))))
				}))
			mapProducts := a.Have(
				"coefficient transport preserves polynomial multiplication",
				Statement{
					Binders: "∀p r:(num → A).",
					Hypotheses: []string{
						"polynomial_over(R.carrier, p)",
						"polynomial_over(R.carrier, r)",
					},
					Conclusion: "C(polynomial_mul(p, r)) = polynomial_mul(C(p), C(r))",
				},
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(CDef)))
					p := b.FixAs[Fun[Nat, A]]("p")
					r := b.FixAs[Fun[Nat, A]]("r")
					over := b.Assume()
					b.Show(
						"the coefficients of a product are moved by the convolution lemma",
						By(
							over,
							hom,
							ring_homomorphism.Source.Read(hom),
							ring_homomorphism.Target.Read(hom),
							At(product, R, S, f, p, r)))
				}))
			mapUnitPolynomial := a.Have(
				"coefficient transport preserves the unit polynomial",
				"C(basis_vector(R.zero, R.one, 0)) = basis_vector(S.zero, S.one, 0)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(CDef), Fwd(vec_space.BasisVectorDef)))
					b.Do(By(keepsUnits))
				}))
			a.Show(
				"C keeps polynomials and preserves sums, products and one",
				By(
					mapSums,
					mapProducts,
					mapPolynomials,
					mapUnitPolynomial,
					polynomial.PolynomialRingOn.Read(ring_homomorphism.Source.Read(hom)),
					polynomial.PolynomialRingOn.Read(ring_homomorphism.Target.Read(hom)),
					ring_homomorphism.RingHomomorphism.At(
						a.TermAs[RingOps[Fun[Nat, A]]]("polynomial_ring(R)"),
						a.TermAs[RingOps[Fun[Nat, B]]]("polynomial_ring(S)"),
						C)))
		})
	}),
})}

// CoefficientMapScalar — moving coefficients along a ring homomorphism f
// carries a scalar multiple c • p to f(c) times the image of p: at each index
// f is multiplicative at c and the coefficient of p.
var CoefficientMapScalar = coefficientMapScalarThm{family.Add(registry.ProofEntry{
	Name: "CoefficientMapScalar",
	Key:  "prop_c62b61f9f58b6a91",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(B). ∀f:(A → B). ∀c:A. ∀p:(num → A).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, f)",
			"c ∈ R.carrier",
			"polynomial_over(R.carrier, p)",
		},
		Conclusion: "(λi:num. f((c • p)(i))) = f(c) • (λi:num. f(p(i)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[B]],
		f *Arrow[A, B],
		c *Expr[A],
		p *Arrow[Nat, A],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		cIn, pOver Fact,
	) {
		a.Do(Funext())
		i := a.FixAs[Nat]("i")
		a.Show(
			"at each index, f of a product is the product of the images",
			Simp(Fwd(vec_space.VecScalarMulDef)),
			By(
				cIn,
				pOver,
				polynomial.PolynomialOverDef,
				ring_homomorphism.MapMul.Read(hom).AsFact().At(c, p.Apply(i))))
	}),
})}

// CoefficientMapDerivative — moving coefficients along a ring homomorphism f
// commutes with the formal derivative: the j-th coefficient of the derivative
// is the numeral j + 1 times p(j + 1), and f keeps the numeral and the
// product.
var CoefficientMapDerivative = coefficientMapDerivativeThm{family.Add(registry.ProofEntry{
	Name: "CoefficientMapDerivative",
	Key:  "prop_5d7b8d5ec59e84b3",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀S:ring_ops(B). ∀f:(A → B). ∀p:(num → A).",
		Hypotheses: []string{"ring_homomorphism(R, S, f)", "polynomial_over(R.carrier, p)"},
		Conclusion: "(λi:num. f(polynomial_derivative(p, i))) = polynomial_derivative(λi:num. f(p(i)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[B]],
		f *Arrow[A, B],
		p *Arrow[Nat, A],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		over Fact,
	) {
		source := ring_homomorphism.Source.Read(hom)
		target := ring_homomorphism.Target.Read(hom)
		a.Do(Funext())
		a.FixAs[Nat]("j")
		a.Show(
			"the numeral j + 1 and the coefficient p(j + 1) are both preserved",
			Simp(Fwd(polynomial.PolynomialDerivativeDef)),
			By(
				Normalized,
				source,
				target,
				over,
				hom,
				comm_ring.OneIn.Read(source),
				polynomial.PolynomialOverDef.At(a.TermAs[A]("R.zero"), a.TermAs[Set[A]]("R.carrier"), p),
				comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(source)).AsFact().At(
					a.TermAs[A]("R.one"), a.TermAs[Nat]("suc(j)")),
				ring_homomorphism.MapMul.Read(hom).AsFact().At(
					a.TermAs[A]("monoid_pow(R.add, R.zero, R.one, suc(j))"), p.Apply(a.TermAs[Nat]("suc(j)"))),
				ring_homomorphism.RingMapNumeral.Read(hom).At(a.TermAs[Nat]("suc(j)"))))
	}),
})}

// CoefficientMapDivision — moving coefficients along a ring homomorphism f
// carries a division c • p = g q + r to f(c) • fp = (fg)(fq) + fr, where fp
// is p with f applied to every coefficient: the coefficient map is a
// homomorphism of polynomial rings (CoefficientMapHomomorphism) and carries
// c • p to f(c) • fp (CoefficientMapScalar).
var CoefficientMapDivision = coefficientMapDivisionThm{family.Add(registry.ProofEntry{
	Name: "CoefficientMapDivision",
	Key:  "prop_33f75e003dd1e44a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(B). ∀f:(A → B). ∀c:A. ∀p g q r:(num → A).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, f)",
			"c ∈ R.carrier",
			"polynomial_over(R.carrier, p)",
			"polynomial_over(R.carrier, g)",
			"polynomial_over(R.carrier, q)",
			"polynomial_over(R.carrier, r)",
			"c • p = polynomial_mul(g, q) + r",
		},
		Conclusion: "f(c) • (λi:num. f(p(i))) = " +
			"polynomial_mul(λi:num. f(g(i)), λi:num. f(q(i))) + (λi:num. f(r(i)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[B]],
		f *Arrow[A, B],
		c *Expr[A],
		p, g, q, r *Arrow[Nat, A],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		cIn, pOver, gOver, qOver, rOver, divided Fact,
	) {
		mapped := CoefficientMapHomomorphism.Read(hom)
		a.Show(
			"the image of c • p is f(c) • fp, and the image of g q + r is (fg)(fq) + fr",
			By(
				hom,
				pOver,
				gOver,
				qOver,
				rOver,
				divided,
				CoefficientMapScalar.Read(hom).At(a.MemberOf[on.R](c, cIn), p),
				ring_homomorphism.MapAdd.Read(mapped).AsFact().At(a.TermAs[Fun[Nat, A]]("polynomial_mul(g, q)"), r),
				ring_homomorphism.MapMul.Read(mapped).AsFact().At(g, q),
				polynomial.PolynomialMulOver.Read(ring_homomorphism.Source.Read(hom)).At(g, q)))
	}),
})}

// TransportedEvaluationHomomorphism — moving coefficients along a ring
// homomorphism f from R to S and evaluating at a point w of S is a homomorphism
// from the polynomials over R to S, the composite of two homomorphisms.
var TransportedEvaluationHomomorphism = transportedEvaluationHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "TransportedEvaluationHomomorphism",
	Key:  "prop_445b8b96f2cd2be6",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀S:ring_ops(B). ∀f:(A → B). ∀w:B.",
		Hypotheses: []string{"ring_homomorphism(R, S, f)", "w ∈ S.carrier"},
		Conclusion: "ring_homomorphism(polynomial_ring(R), " +
			"    S, " +
			"    λp:(num → A). polynomial_eval(λi:num. f(p(i)), w))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[B]],
		f *Arrow[A, B],
		w *Expr[B],
		hom, wIn Fact,
	) {
		target := ring_homomorphism.Target.Read(hom)
		transport := a.Have(
			"moving coefficients is a homomorphism of polynomial rings",
			"ring_homomorphism(polynomial_ring(R), polynomial_ring(S), λp:(num → A). λi:num. f(p(i)))",
			By(hom, At(CoefficientMapHomomorphism, R, S, f)))
		evaluation := a.Have(
			"evaluation at w is a homomorphism",
			"ring_homomorphism(polynomial_ring(S), S, λq:(num → B). polynomial_eval(q, w))",
			By(wIn, EvalHomomorphism.Read(target).At(a.MemberOf[on.Any](w, wIn))))
		a.Show(
			"the composite of the two",
			By(
				Normalized,
				transport,
				evaluation,
				ring_homomorphism.RingHomCompose.At(
					a.TermAs[RingOps[Fun[Nat, A]]]("polynomial_ring(R)"),
					a.TermAs[RingOps[Fun[Nat, B]]]("polynomial_ring(S)"),
					S,
					a.TermAs[Fun[Fun[Nat, A], Fun[Nat, B]]]("λp:(num → A). λi:num. f(p(i))"),
					a.TermAs[Fun[Fun[Nat, B], B]]("λq:(num → B). polynomial_eval(q, w)"))))
	}),
})}

// PolynomialLiftAlongHom — a polynomial whose coefficients are images under a
// ring homomorphism f is the image of a polynomial over the source: each
// coefficient has a preimage, taken to be zero where the coefficient is zero,
// so the chosen sequence vanishes wherever the given one does.
var PolynomialLiftAlongHom = polynomialLiftAlongHomThm{family.Add(registry.ProofEntry{
	Name: "PolynomialLiftAlongHom",
	Key:  "prop_d787ba129197d581",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:ring_ops(B). ∀f:(A → B). ∀p:(num → B).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"polynomial_over(image(f, R.carrier), p)",
		},
		Conclusion: "∃q:(num → A). polynomial_over(R.carrier, q) ∧ (λi:num. f(q(i))) = p",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[RingOps[B]],
		f *Arrow[A, B],
		p *Expr[Fun[Nat, B]],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"f is a ring homomorphism",
			"p is a polynomial over the image of f")
		hom, over := parts[0], parts[1]
		opened := a.Conjuncts(
			a.Unfolded(over, polynomial.PolynomialOverDef),
			"p vanishes from some index on",
			"the coefficients of p are images")
		n, vanishes := a.UnpackAs[Nat](opened[0], "n")
		preimages := a.Have(
			"each coefficient has a preimage, zero where the coefficient is zero",
			"∀i:num. ∃c:A. c ∈ R.carrier ∧ f(c) = p(i) ∧ (p(i) = T.zero ⇒ c = R.zero)",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(
					opened[1].At(i),
					hom,
					ring_homomorphism.MapZero,
					comm_ring.ZeroIn.Read(R),
					set_basic.InImage)
			}))
		q, chosen := a.ObtainAs[Fun[Nat, A]](
			"choose one at every index",
			"∃q:(num → A). ∀i:num. q(i) ∈ R.carrier ∧ f(q(i)) = p(i) ∧ (p(i) = T.zero ⇒ q(i) = R.zero)",
			By(preimages))
		short := a.Have(
			"q vanishes where p does",
			"vec⟨n⟩(R.zero, q)",
			By(
				chosen,
				vanishes,
				At(vec_space.VecDef, a.TermAs[B]("T.zero"), n, p),
				At(vec_space.VecDef, a.TermAs[A]("R.zero"), n, q)))
		a.Take(q)
		a.Show(
			"so q is a polynomial over R, and f carries it to p",
			By(
				Normalized,
				chosen,
				short,
				polynomial.PolynomialOverDef.At(a.TermAs[A]("R.zero"), a.TermAs[Set[A]]("R.carrier"), q)))
	}),
})}

// MonicLiftAlongHom — a monic polynomial p whose coefficients are images under
// a ring homomorphism f, into a ring where one is not zero, is the image of a
// monic polynomial over the source of the same degree. Each coefficient has a
// preimage, taken to be zero where the coefficient is zero and one where it is
// one. The chosen sequence vanishes past the degree n of p and is one at n,
// and that one is not zero, since f carries one and zero to the one and the
// zero of the target, which differ.
var MonicLiftAlongHom = monicLiftAlongHomThm{family.Add(registry.ProofEntry{
	Name: "MonicLiftAlongHom",
	Key:  "prop_94f0667005258719",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:ring_ops(B). ∀f:(A → B). ∀p:(num → B).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"T.one ≠ T.zero",
			"polynomial_over(image(f, R.carrier), p)",
			"polynomial_monic(p)",
		},
		Conclusion: "∃q:(num → A). " +
			"    polynomial_over(R.carrier, q) ∧ " +
			"    polynomial_monic(q) ∧ " +
			"    polynomial_degree(q) = polynomial_degree(p) ∧ " +
			"    (λi:num. f(q(i))) = p",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[RingOps[B]],
		f *Arrow[A, B],
		p *Expr[Fun[Nat, B]],
		hom, nontrivial, over, monic Fact,
	) {
		zeroT := a.TermAs[B]("T.zero")
		zeroR := a.TermAs[A]("R.zero")
		n := a.TermAs[Nat]("polynomial_degree(p)")
		preimages := a.Have(
			"each coefficient has a preimage, zero where the coefficient is zero and one where it is one",
			"∀i:num. ∃c:A. "+
				"    c ∈ R.carrier ∧ f(c) = p(i) ∧ (p(i) = T.zero ⇒ c = R.zero) ∧ (p(i) = T.one ⇒ c = R.one)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				image := b.Have(
					"p(i) is the image of an element of R",
					"∃x:A. x ∈ R.carrier ∧ f(x) = p(i)",
					By(
						over,
						polynomial.CoefficientIn.At(zeroT, b.TermAs[Set[B]]("image(f, R.carrier)"), p, i),
						set_basic.InImage))
				b.Show(
					"f carries zero to zero and one to one, and the two differ",
					By(
						nontrivial,
						image,
						ring_homomorphism.MapZero.Read(hom),
						ring_homomorphism.MapOne.Read(hom),
						comm_ring.ZeroIn.Read(R),
						comm_ring.OneIn.Read(R)))
			}))
		q, chosen := a.ObtainAs[Fun[Nat, A]](
			"choose one at every index",
			"∃q:(num → A). ∀i:num. "+
				"    q(i) ∈ R.carrier ∧ "+
				"    f(q(i)) = p(i) ∧ "+
				"    (p(i) = T.zero ⇒ q(i) = R.zero) ∧ "+
				"    (p(i) = T.one ⇒ q(i) = R.one)",
			By(preimages))
		vanishesP := a.Have(
			"p vanishes past its degree n",
			"vec⟨suc(polynomial_degree(p))⟩(p)",
			By(over, polynomial.DegreeVec.At(zeroT, a.TermAs[Set[B]]("image(f, R.carrier)"), p)))
		leadP := a.Unfolded(monic, polynomial.PolynomialMonicDef)
		beyond := a.Unfolded(vanishesP, vec_space.VecDef)
		vanishesQ := a.Have(
			"so q vanishes past n",
			"vec⟨suc(polynomial_degree(p))⟩(q)",
			Unfold(vec_space.VecDef),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"past n the coefficient of p is zero, so the chosen preimage is",
					By(past, beyond.At(i), chosen.At(i)))
			}))
		leadQ := a.Have(
			"and q is one at n",
			"q(polynomial_degree(p)) = R.one",
			By(chosen.At(n), leadP))
		overQ := a.Have(
			"q is a polynomial over R",
			"polynomial_over(R.carrier, q)",
			By(
				Normalized,
				chosen,
				vanishesQ,
				polynomial.PolynomialOverDef.At(zeroR, a.TermAs[Set[A]]("R.carrier"), q)))
		degree := a.Have(
			"q has degree n: its coefficient at n is one, which is not zero",
			"polynomial_degree(q) = polynomial_degree(p)",
			By(
				nontrivial,
				vanishesQ,
				leadQ,
				overQ,
				polynomial.DegreeExact.At(zeroR, a.TermAs[Set[A]]("R.carrier"), q, n),
				ring_homomorphism.MapZero.Read(hom),
				ring_homomorphism.MapOne.Read(hom)))
		a.Take(q)
		a.Show(
			"q is monic of degree n, and f carries it to p coefficient by coefficient",
			By(chosen, degree, leadQ, overQ, polynomial.PolynomialMonicDef.At(zeroR, a.TermAs[A]("R.one"), q)))
	}),
})}

// CoefficientMapOverImage — moving the coefficients of a polynomial along a
// ring homomorphism f gives a polynomial over the image of f: each moved
// coefficient is an image, and f keeps the zero, so the moved sequence
// vanishes wherever the given one does.
var CoefficientMapOverImage = coefficientMapOverImageThm{family.Add(registry.ProofEntry{
	Name: "CoefficientMapOverImage",
	Key:  "prop_b9e95b160f012a4",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:ring_ops(B). ∀f:(A → B). ∀q:(num → A).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"polynomial_over(R.carrier, q)",
		},
		Conclusion: "polynomial_over(image(f, R.carrier), λi:num. f(q(i)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[RingOps[B]],
		f *Arrow[A, B],
		q *Expr[Fun[Nat, A]],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"f is a ring homomorphism",
			"q is a polynomial over R")
		hom, over := parts[0], parts[1]
		opened := a.Conjuncts(
			a.Unfolded(over, polynomial.PolynomialOverDef),
			"q vanishes from some index on",
			"the coefficients of q lie in R")
		n, vanishes := a.UnpackAs[Nat](opened[0], "n")
		moved := a.TermAs[Fun[Nat, B]]("λi:num. f(q(i))")
		short := a.Have(
			"f keeps the zero, so the moved sequence vanishes from n on",
			"vec⟨n⟩(T.zero, λi:num. f(q(i)))",
			By(
				vanishes,
				hom,
				ring_homomorphism.MapZero,
				At(vec_space.VecDef, a.TermAs[A]("R.zero"), n, q),
				At(vec_space.VecDef, a.TermAs[B]("T.zero"), n, moved)))
		images := a.Have(
			"every moved coefficient is an image",
			"∀i:num. f(q(i)) ∈ image(f, R.carrier)",
			By(opened[1], set_image.FunInImage))
		a.Show(
			"so the moved sequence is a polynomial over the image",
			By(
				short,
				images,
				polynomial.PolynomialOverDef.At(
					a.TermAs[B]("T.zero"), a.TermAs[Set[B]]("image(f, R.carrier)"), moved)))
	}),
})}
