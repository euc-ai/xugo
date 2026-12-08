package hilbert_space

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// semiInnerLaws are the conjuncts of complex_semi_inner, read by name.
type semiInnerLaws struct {
	moduleOn, symmetric, add, scale, nonnegative Fact
}

// readSemiInner opens a semidefinite inner product into its laws.
func readSemiInner(a *Argument, semiInner any) semiInnerLaws {
	laws := a.Conjuncts(
		a.Unfolded(semiInner, SemiInnerDef),
		"the underlying complex module",
		"conjugate symmetry",
		"additivity in the first argument",
		"homogeneity in the first argument",
		"the nonnegative diagonal")
	return semiInnerLaws{
		moduleOn:    laws[0],
		symmetric:   laws[1],
		add:         laws[2],
		scale:       laws[3],
		nonnegative: laws[4],
	}
}

// innerProductLaws are the conjuncts of complex_inner_space, read by the
// names of the semidefinite laws.
type innerProductLaws struct {
	moduleOn, symmetric, add, scale, definite Fact
}

// readInnerProduct opens an inner product into its laws.
func readInnerProduct(a *Argument, inner any) innerProductLaws {
	laws := a.Conjuncts(
		a.Unfolded(inner, InnerProductSpace),
		"the underlying complex module",
		"conjugate symmetry",
		"additivity in the first argument",
		"homogeneity in the first argument",
		"positive definiteness")
	return innerProductLaws{
		moduleOn:  laws[0],
		symmetric: laws[1],
		add:       laws[2],
		scale:     laws[3],
		definite:  laws[4],
	}
}

// complexScalar is the evidence that a complex number is a scalar of
// complex_ring, whose carrier holds every complex number.
func complexScalar(c *Expr[Complex]) Fact {
	return GroupPremises(
		complex_field.ComplexRingDef, module_record.RingCarrierDef, set_basic.InUniv.At(c))
}

// SemiInnerAddRight — a semidefinite inner product is additive in its second argument by conjugate symmetry.
var SemiInnerAddRight = semiInnerAddRightThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerAddRight",
	Key:  "prop_d8880b61788836fc",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x y z:A.",
		Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier", "z ∈ M.carrier"},
		Conclusion: "p(x, y + z) = p(x, y) + p(x, z)",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x, y, z *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier",
			"y is in the carrier",
			"z is in the carrier")
		laws := readSemiInner(a, in[0])
		sum := a.TermAs[A]("y + z")
		sumIn := a.Have(
			"the carrier contains the sum",
			"y + z ∈ M.carrier",
			By(in[2], in[3], group.MulIn.Read(module.AddGroupOn.Read(laws.moduleOn)).AsFact().At(y, z)))
		a.Show(
			"exchange the arguments and conjugate the sum",
			By(
				Normalized,
				in[1],
				in[2],
				in[3],
				sumIn,
				laws.add.At(y, z, x),
				laws.symmetric.At(x, sum),
				laws.symmetric.At(x, y),
				laws.symmetric.At(x, z),
				complex_field.ConjAdd.At(a.TermAs[Complex]("p(y, x)"), a.TermAs[Complex]("p(z, x)"))))
	}),
})}

// SemiInnerSmulRight — a scalar in the second argument factors out as its conjugate.
var SemiInnerSmulRight = semiInnerSmulRightThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerSmulRight",
	Key:  "prop_6e958c9bb4c709b2",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀c:complex. ∀x y:A.",
		Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
		Conclusion: "p(x, c • y) = conj(c) * p(x, y)",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		c *Expr[Complex],
		x, y *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier",
			"y is in the carrier")
		laws := readSemiInner(a, in[0])
		scaled := a.TermAs[A]("c • y")
		scaledIn := a.Have(
			"the carrier contains the scalar multiple",
			"c • y ∈ M.carrier",
			By(in[2], complexScalar(c), module.SmulIn.Read(laws.moduleOn).AsFact().At(c, y)))
		a.Show(
			"exchange the arguments and conjugate the product",
			By(
				Normalized,
				in[1],
				in[2],
				scaledIn,
				laws.symmetric.At(x, scaled),
				laws.symmetric.At(x, y),
				laws.scale.At(c, y, x),
				complex_field.ConjMul.At(c, a.TermAs[Complex]("p(y, x)"))))
	}),
})}

// SemiInnerDiagonal — conjugate symmetry makes the diagonal real.
var SemiInnerDiagonal = semiInnerDiagonalThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerDiagonal",
	Key:  "prop_9f5a696eb7dfe25c",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x:A.",
		Hypotheses: []string{"x ∈ M.carrier"},
		Conclusion: "p(x, x) = &re(p(x, x))",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier")
		laws := readSemiInner(a, in[0])
		imaginaryZero := a.Have(
			"conjugation fixes the diagonal, so its imaginary part vanishes",
			"im(p(x, x)) = &0",
			ByArith(in[1], laws.symmetric.At(x, x), complex_field.PartsConj.At(a.TermAs[Complex]("p(x, x)"))))
		a.Show(
			"the diagonal equals its embedded real part",
			By(
				imaginaryZero,
				At(complex_field.ComplexData.Ext, a.TermAs[Complex]("p(x, x)"), a.TermAs[Complex]("&re(p(x, x))")),
				complex_field.PartsOfReal.At(a.TermAs[Real]("re(p(x, x))"))))
	}),
})}

// SemiInnerDiagonalSmul — scaling a vector by c multiplies its diagonal by |c|²: c comes out of
// the first argument, its conjugate out of the second, and c·conj(c) is the squared modulus.
var SemiInnerDiagonalSmul = semiInnerDiagonalSmulThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerDiagonalSmul",
	Key:  "prop_c1147353d64646dd",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀c:complex. ∀x:A.",
		Hypotheses: []string{"x ∈ M.carrier"},
		Conclusion: "p(c • x, c • x) = complex_of_real(|c| ^ 2 * re(p(x, x)))",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		c *Expr[Complex],
		x *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier")
		laws := readSemiInner(a, in[0])
		scaled := a.TermAs[A]("c • x")
		scaledIn := a.Have(
			"the carrier contains the scalar multiple",
			"c • x ∈ M.carrier",
			By(in[1], complexScalar(c), module.SmulIn.Read(laws.moduleOn).AsFact().At(c, x)))
		a.Show(
			"the scalar and its conjugate multiply the diagonal",
			ByArith(
				in[0],
				in[1],
				scaledIn,
				laws.scale.At(c, x, x),
				SemiInnerSmulRight.At(M, p, c, scaled, x),
				SemiInnerDiagonal.At(M, p, x),
				complex_abs.MulConjAbs.At(c),
				complex_field.OfRealMul.At(a.TermAs[Real]("|c| ^ 2"), a.TermAs[Real]("re(p(x, x))"))))
	}),
})}

// SemiInnerDiagonalAddSmul — the diagonal along a complex line expands into a constant term,
// two conjugate mixed terms and a term proportional to the squared modulus of the scalar.
var SemiInnerDiagonalAddSmul = semiInnerDiagonalAddSmulThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerDiagonalAddSmul",
	Key:  "prop_b774609f03ff63dc",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x y:A. ∀c:complex.",
		Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
		Conclusion: "re(p(«shifted», «shifted»)) = " +
			"re(p(x, x)) + &2 * re(c * p(y, x)) + |c| ^ 2 * re(p(y, y))",
		Abbrev: Abbrev{{Name: "shifted", Text: "M.add(x, M.smul(c, y))"}},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x, y *Expr[A],
		c *Expr[Complex],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier",
			"y is in the carrier")
		laws := readSemiInner(a, in[0])
		scaled, shifted := a.TermAs[A]("c • y"), a.TermAs[A]("«shifted»")
		scaledIn := a.Have(
			"the carrier contains the scalar multiple",
			"c • y ∈ M.carrier",
			By(in[2], complexScalar(c), module.SmulIn.Read(laws.moduleOn).AsFact().At(c, y)))
		shiftedIn := a.Have(
			"the carrier contains the shifted vector",
			"«shifted» ∈ M.carrier",
			By(in[1], scaledIn, group.MulIn.Read(module.AddGroupOn.Read(laws.moduleOn)).AsFact().At(x, scaled)))
		expanded := a.Have(
			"expand the shifted diagonal in both arguments",
			"p(«shifted», «shifted») = p(x, x) + p(c • y, x) + (p(x, c • y) + p(c • y, c • y))",
			By(
				in[0],
				in[1],
				scaledIn,
				shiftedIn,
				laws.add.At(x, scaled, x),
				laws.add.At(x, scaled, scaled),
				SemiInnerAddRight.At(M, p, shifted, x, scaled)))
		mixed := a.Have(
			"the mixed terms have the same real part",
			"re(p(c • y, x)) + re(p(x, c • y)) = &2 * re(c * p(y, x))",
			ByArith(
				in[1],
				in[2],
				scaledIn,
				laws.symmetric.At(x, scaled),
				laws.scale.At(c, y, x),
				complex_field.PartsConj.At(a.TermAs[Complex]("p(c • y, x)"))))
		a.Show(
			"take real parts of the expansion",
			ByArith(
				expanded,
				mixed,
				in[0],
				in[2],
				SemiInnerDiagonalSmul.At(M, p, c, y),
				complex_field.PartsAdd.At(
					a.TermAs[Complex]("p(x, x) + p(c • y, x)"),
					a.TermAs[Complex]("p(x, c • y) + p(c • y, c • y)")),
				complex_field.PartsAdd.At(a.TermAs[Complex]("p(x, x)"), a.TermAs[Complex]("p(c • y, x)")),
				complex_field.PartsAdd.At(a.TermAs[Complex]("p(x, c • y)"), a.TermAs[Complex]("p(c • y, c • y)")),
				complex_field.PartsOfReal.At(a.TermAs[Real]("|c| ^ 2 * re(p(y, y))"))))
	}),
})}

// SemiInnerDiagonalAdd — the diagonal of a sum is the sum of the diagonals plus twice the real
// part of the mixed term: the expansion along the line at the scalar one.
var SemiInnerDiagonalAdd = semiInnerDiagonalAddThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerDiagonalAdd",
	Key:  "prop_b55dac6e87d89041",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x y:A.",
		Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
		Conclusion: "re(p(x + y, x + y)) = re(p(x, x)) + &2 * re(p(y, x)) + re(p(y, y))",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x, y *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier",
			"y is in the carrier")
		laws := readSemiInner(a, in[0])
		scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		one, realOne := a.TermAs[Complex]("complex_of_real(&1)"), a.TermAs[Real]("&1")
		a.Show(
			"read the expansion along y at the scalar one",
			ByArith(
				in[0],
				in[1],
				in[2],
				laws.moduleOn,
				module.SmulOne.At(scalars, M, y),
				complex_field.ComplexRingDef,
				module_record.RingOneDef,
				SemiInnerDiagonalAddSmul.At(M, p, x, y, one),
				complex_field.PartsMul.At(one, a.TermAs[Complex]("p(y, x)")),
				complex_field.PartsOfReal.At(realOne),
				complex_abs.AbsOfNonnegReal.At(realOne)))
	}),
})}

// SemiInnerDiagonalQuadratic — moving x along y by the real multiple s of p(x, y) changes the
// diagonal by a real quadratic in s: the scalar makes the mixed term s·|p(x, y)|², a real number,
// and contributes s²·|p(x, y)|² to the squared modulus.
var SemiInnerDiagonalQuadratic = semiInnerDiagonalQuadraticThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerDiagonalQuadratic",
	Key:  "prop_ec22601271a3a7e3",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x y:A. ∀s:real.",
		Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
		Conclusion: "re(p(«shifted», «shifted»)) = " +
			"re(p(x, x)) + &2 * |p(x, y)| ^ 2 * s + |p(x, y)| ^ 2 * re(p(y, y)) * s * s",
		Abbrev: Abbrev{{Name: "shifted", Text: "M.add(x, M.smul(complex_of_real(s) * p(x, y), y))"}},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x, y *Expr[A],
		s *Expr[Real],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier",
			"y is in the carrier")
		laws := readSemiInner(a, in[0])
		pairing := a.TermAs[Complex]("p(x, y)")
		mixed := a.Have(
			"the chosen scalar makes the mixed product real",
			"complex_of_real(s) * p(x, y) * p(y, x) = complex_of_real(s * |p(x, y)| ^ 2)",
			ByArith(
				in[1],
				in[2],
				laws.symmetric.At(y, x),
				complex_abs.MulConjAbs.At(pairing),
				complex_field.OfRealMul.At(s, a.TermAs[Real]("|p(x, y)| ^ 2"))))
		modulus := a.Have(
			"the chosen scalar contributes the square of the real parameter",
			"|complex_of_real(s) * p(x, y)| ^ 2 = s ^ 2 * |p(x, y)| ^ 2",
			By(
				complex_abs.AbsMul.At(a.TermAs[Complex]("complex_of_real(s)"), pairing),
				complex_abs.AbsOfReal.At(s),
				real_pow.MulPowDistrib.At(a.TermAs[Real]("|s|"), a.TermAs[Real]("|p(x, y)|"), a.TermAs[Nat]("2")),
				real_pow.SquareOfAbs.At(s)))
		a.Show(
			"expand along the line and read the real mixed term",
			ByArith(
				in[0],
				in[1],
				in[2],
				mixed,
				modulus,
				SemiInnerDiagonalAddSmul.At(M, p, x, y, a.TermAs[Complex]("complex_of_real(s) * p(x, y)")),
				complex_field.PartsOfReal.At(a.TermAs[Real]("s * |p(x, y)| ^ 2"))))
	}),
})}

// CauchySchwarz — a semidefinite inner product is bounded by the product of its diagonal norms.
// Moving x along y by every real multiple of p(x, y) leaves a nonnegative diagonal, a real
// quadratic with no negative value, and its discriminant bounds |p(x, y)|⁴ by
// |p(x, y)|²·re p(x, x)·re p(y, y).
var CauchySchwarz = cauchySchwarzThm{family.Add(registry.ProofEntry{
	Name: "CauchySchwarz",
	Key:  "prop_f930f6e2ac37e79",
	Reading: "Only the semidefinite laws are assumed, so the inequality also holds " +
		"for a form with null vectors, which it then makes orthogonal to everything.",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x y:A.",
		Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
		Conclusion: "|p(x, y)| ≤ hilbert_norm(p, x) * hilbert_norm(p, y)",
		Abbrev: Abbrev{
			{Name: "coefficient", Text: "complex_of_real(s) * p(x, y)"},
			{Name: "scaled", Text: "M.smul(«coefficient», y)"},
			{Name: "shifted", Text: "M.add(x, «scaled»)"},
		},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x, y *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier",
			"y is in the carrier")
		laws := readSemiInner(a, in[0])
		quadratic := a.Have(
			"moving x along y by any real multiple of p(x, y) leaves a nonnegative diagonal",
			"∀s:real. &0 ≤ re(p(x, x)) + &2 * |p(x, y)| ^ 2 * s + |p(x, y)| ^ 2 * re(p(y, y)) * s * s",
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				c := b.TermAs[Complex]("«coefficient»")
				scaled, shifted := b.TermAs[A]("«scaled»"), b.TermAs[A]("«shifted»")
				scaledIn := b.Have(
					"the carrier contains the scalar multiple",
					"«scaled» ∈ M.carrier",
					By(in[2], complexScalar(c), module.SmulIn.Read(laws.moduleOn).AsFact().At(c, y)))
				shiftedIn := b.Have(
					"the carrier contains the moved vector",
					"«shifted» ∈ M.carrier",
					By(in[1], scaledIn, group.MulIn.Read(module.AddGroupOn.Read(laws.moduleOn)).AsFact().At(x, scaled)))
				b.Show(
					"the diagonal of the moved vector is nonnegative",
					ByArith(
						in[0],
						in[1],
						in[2],
						shiftedIn,
						laws.nonnegative.At(shifted),
						SemiInnerDiagonalQuadratic.At(M, p, x, y, s)))
			}))
		modulusSquared := a.TermAs[Real]("|p(x, y)| ^ 2")
		xx, yy := a.TermAs[Real]("re(p(x, x))"), a.TermAs[Real]("re(p(y, y))")
		discriminant := a.Have(
			"a real quadratic with no negative value has a nonpositive discriminant",
			"|p(x, y)| ^ 2 * |p(x, y)| ^ 2 ≤ re(p(x, x)) * (|p(x, y)| ^ 2 * re(p(y, y)))",
			By(
				quadratic,
				real_order_field.NonnegQuadraticDiscriminant.At(
					xx, modulusSquared, a.TermAs[Real]("|p(x, y)| ^ 2 * re(p(y, y))"))))
		squared := a.Have(
			"the squared modulus is at most the product of the diagonals",
			"|p(x, y)| ^ 2 ≤ re(p(x, x)) * re(p(y, y))",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("&0 < |p(x, y)| ^ 2"))
				b.When(
					"a positive squared modulus cancels from the discriminant",
					func(c *Argument, positive Fact) {
						c.Show(
							"cancel the positive factor",
							ByArith(discriminant, positive))
					})
				b.Otherwise(
					"a vanishing squared modulus is below the product of two nonnegative diagonals",
					func(c *Argument, vanishing Fact) {
						c.Show(
							"the diagonals are nonnegative",
							ByArith(vanishing, in[1], in[2], laws.nonnegative.At(x), laws.nonnegative.At(y)))
					})
			}))
		a.Show(
			"take the square root and read the diagonal norms",
			By(
				squared,
				real_sqrt.SqrtLowerBound.At(
					a.TermAs[Real]("|p(x, y)|"), a.TermAs[Real]("re(p(x, x)) * re(p(y, y))")),
				real_sqrt.SqrtMul.At(xx, yy),
				HilbertNormDef.At(p, x),
				HilbertNormDef.At(p, y)))
	}),
})}

// InnerSpaceSemiInner — an inner product satisfies the semidefinite inner-product laws.
var InnerSpaceSemiInner = innerSpaceSemiInnerThm{family.Add(registry.ProofEntry{
	Name: "InnerSpaceSemiInner",
	Key:  "prop_848bc74eff53d9f8",
	Build: family.Theorem(
		InnerProductSpace.Statement("complex_semi_inner(M, p)"),
		func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			inner InnerProductSpaceFact[on.M],
		) {
			laws := readInnerProduct(a, inner)
			a.Show(
				"keep every law of the inner product but separation",
				Unfold(SemiInnerDef),
				By(laws.moduleOn, laws.symmetric, laws.add, laws.scale, laws.definite))
		}),
})}

// SemiInnerNormSquare — the squared seminorm equals the real part of the diagonal.
var SemiInnerNormSquare = semiInnerNormSquareThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerNormSquare",
	Key:  "prop_eb23d1723a4e458b",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x:A.",
		Hypotheses: []string{"x ∈ M.carrier"},
		Conclusion: "hilbert_norm(p, x) ^ 2 = re(p(x, x))",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier")
		laws := readSemiInner(a, in[0])
		a.Show(
			"square the root of the nonnegative diagonal",
			By(
				Normalized,
				in[1],
				laws.nonnegative.At(x),
				HilbertNormDef.At(p, x),
				real_sqrt.SqrtPowTwo.At(a.TermAs[Real]("re(p(x, x))"))))
	}),
})}

// SemiInnerNormNonneg — the diagonal norm of a semidefinite form is nonnegative: it is the root
// of the nonnegative real part of the diagonal.
var SemiInnerNormNonneg = semiInnerNormNonnegThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerNormNonneg",
	Key:  "prop_f183048db247807",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀x:A.",
		Hypotheses: []string{"x ∈ M.carrier"},
		Conclusion: "&0 ≤ hilbert_norm(p, x)",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		x *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"x is in the carrier")
		laws := readSemiInner(a, in[0])
		a.Show(
			"the root of the nonnegative diagonal is nonnegative",
			By(
				Normalized,
				in[1],
				laws.nonnegative.At(x),
				HilbertNormDef.At(p, x),
				real_sqrt.SqrtNonneg.At(a.TermAs[Real]("re(p(x, x))"))))
	}),
})}

// SemiInnerSeminorm — the diagonal of a semidefinite inner product induces a seminorm.
var SemiInnerSeminorm = semiInnerSeminormThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerSeminorm",
	Key:  "prop_c2fdf828f86b0658",
	Build: family.Sections(SemiInnerDef.Statement(Statement{
		Conclusion: "complex_seminorm(M, hilbert_norm(p))",
	}), func(ctx *Script, headline string) *GoalStackNode {
		zero := ctx.Lemma(SemiInnerDef.Statement("hilbert_norm(p, M.zero) = &0"),
			func(
				a *Argument,
				M *Expr[ModuleOps[Complex, A]],
				p *Arrow2[A, A, Complex],
				semi SemiInnerDefFact[on.M],
			) {
				laws := readSemiInner(a, semi.AsFact())
				scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
				moduleZero := a.TermAs[A]("M.zero")
				zeroIn := a.Have(
					"the module contains its zero",
					"M.zero ∈ M.carrier",
					By(group.OneIn.Read(module.AddGroupOn.Read(laws.moduleOn))))
				zeroDiagonal := a.Have(
					"scaling by zero makes the diagonal vanish at zero",
					"p(M.zero, M.zero) = &0",
					ByArith(
						laws.moduleOn,
						zeroIn,
						laws.scale.At(a.TermAs[Complex]("complex_of_real(&0)"), moduleZero, moduleZero),
						module.ZeroSmul.At(scalars, M, moduleZero),
						complex_field.ComplexRingDef,
						module_record.RingZeroDef))
				a.Show(
					"the square root of zero vanishes",
					By(
						zeroDiagonal,
						HilbertNormDef.At(p, moduleZero),
						complex_field.PartsOfReal.At(a.TermAs[Real]("&0")),
						real_sqrt.SqrtZero))
			})

		triangle := ctx.Lemma(SemiInnerDef.Statement(Statement{
			Binders:    "∀x y:A.",
			Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
			Conclusion: "hilbert_norm(p, x + y) ≤ «normSum»",
			Abbrev:     Abbrev{{Name: "normSum", Text: "hilbert_norm(p, x) + hilbert_norm(p, y)"}},
		}), func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			x, y *Expr[A],
			given Fact,
		) {
			in := a.Conjuncts(
				given,
				"the semidefinite inner product",
				"x is in the carrier",
				"y is in the carrier")
			laws := readSemiInner(a, in[0])
			sum := a.TermAs[A]("x + y")
			sumIn := a.Have(
				"the carrier contains the vector sum",
				"x + y ∈ M.carrier",
				By(in[1], in[2], group.MulIn.Read(module.AddGroupOn.Read(laws.moduleOn)).AsFact().At(x, y)))
			yx := a.TermAs[Complex]("p(y, x)")
			mixedBound := a.Have(
				"Cauchy–Schwarz controls the mixed real part",
				"re(p(y, x)) ≤ hilbert_norm(p, y) * hilbert_norm(p, x)",
				ByArith(in[0], in[1], in[2], complex_abs.ReLessEqAbs.At(yx), CauchySchwarz.At(M, p, y, x)))
			diagonalBound := a.Have(
				"bound the sum diagonal by the square of the norm sum",
				"re(p(x + y, x + y)) ≤ «normSum» ^ 2",
				ByArith(
					mixedBound,
					in[0],
					in[1],
					in[2],
					SemiInnerDiagonalAdd.At(M, p, x, y),
					SemiInnerNormSquare.At(M, p, x),
					SemiInnerNormSquare.At(M, p, y)))
			squaredBound := a.Have(
				"the sum diagonal is itself a squared norm",
				"hilbert_norm(p, x + y) ^ 2 ≤ «normSum» ^ 2",
				By(diagonalBound, in[0], sumIn, SemiInnerNormSquare.At(M, p, sum)))
			sumNonnegative := a.Have(
				"the sum of the two norms is nonnegative",
				"&0 ≤ «normSum»",
				ByArith(in[0], in[1], in[2], SemiInnerNormNonneg.At(M, p, x), SemiInnerNormNonneg.At(M, p, y)))
			normSum, normSumSquared := a.TermAs[Real]("«normSum»"), a.TermAs[Real]("«normSum» ^ 2")
			a.Show(
				"take the nonnegative square root",
				By(
					squaredBound,
					sumNonnegative,
					real_sqrt.SqrtLowerBound.At(a.TermAs[Real]("hilbert_norm(p, x + y)"), normSumSquared),
					real_sqrt.SqrtUnique.At(normSumSquared, normSum)))
		})

		homogeneity := ctx.Lemma(SemiInnerDef.Statement(Statement{
			Binders:    "∀c:complex. ∀x:A.",
			Hypotheses: []string{"x ∈ M.carrier"},
			Conclusion: "hilbert_norm(p, c • x) = |c| * hilbert_norm(p, x)",
		}), func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			c *Expr[Complex],
			x *Expr[A],
			given Fact,
		) {
			in := a.Conjuncts(
				given,
				"the semidefinite inner product",
				"x is in the carrier")
			modulusSquared := a.TermAs[Real]("|c| ^ 2")
			modulusRoot := a.Have(
				"the nonnegative root of the squared modulus is the modulus",
				"real_sqrt(|c| ^ 2) = |c|",
				By(complex_abs.AbsNonneg.At(c), real_sqrt.SqrtUnique.At(modulusSquared, a.TermAs[Real]("|c|"))))
			a.Show(
				"take square roots of the scaled diagonal",
				By(
					in[0],
					in[1],
					SemiInnerDiagonalSmul.At(M, p, c, x),
					modulusRoot,
					complex_field.PartsOfReal.At(a.TermAs[Real]("|c| ^ 2 * re(p(x, x))")),
					real_sqrt.SqrtMul.At(modulusSquared, a.TermAs[Real]("re(p(x, x))")),
					HilbertNormDef.At(p, a.TermAs[A]("c • x")),
					HilbertNormDef.At(p, x)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			semi SemiInnerDefFact[on.M],
		) {
			laws := readSemiInner(a, semi.AsFact())
			a.Show(
				"assemble the seminorm laws",
				Unfold(SeminormDef),
				By(
					semi,
					laws.moduleOn,
					At(zero, M, p),
					At(SemiInnerNormNonneg, M, p),
					At(triangle, M, p),
					At(homogeneity, M, p)))
		})
	}),
})}

// SemiInnerOrthogonalLimit — orthogonality to a fixed vector passes to limits: when every term of
// a sequence converging in the diagonal seminorm pairs to zero with y, so does its limit.
// Cauchy–Schwarz bounds the pairing of the limit by its distance to a late term times the norm of
// y, and those bounds are arbitrarily small.
var SemiInnerOrthogonalLimit = semiInnerOrthogonalLimitThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerOrthogonalLimit",
	Key:  "prop_b87b214b3ae1d296",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders: "∀f:(num → A). ∀l y:A.",
		Hypotheses: []string{
			"metric_converges_to(M.carrier, «d», f, l)",
			"y ∈ M.carrier",
			"∀n:num. p(f(n), y) = &0",
		},
		Conclusion: "p(l, y) = &0",
		Abbrev:     Abbrev{{Name: "d", Text: "norm_distance(M, hilbert_norm(p))"}},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		f *Arrow[Nat, A],
		l, y *Expr[A],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"the sequence converges to l",
			"y is in the carrier",
			"every term pairs to zero with y")
		semi, yIn, orthogonal := in[0], in[2], in[3]
		laws := readSemiInner(a, semi)
		convergence := a.Conjuncts(
			a.Unfolded(in[1], complete_metric.MetricConvergesToDef),
			"the limit is in the carrier",
			"the terms are in the carrier",
			"every positive radius about the limit holds a tail of the sequence")
		norm, normY := a.TermAs[Fun[A, Real]]("hilbert_norm(p)"), a.TermAs[Real]("hilbert_norm(p, y)")
		smallBounds := a.Have(
			"the modulus of the pairing of the limit with y is at most every small multiple of the norm of y",
			"∀e:real. &0 < e ∧ e ≤ &1 ⇒ |p(l, y)| ≤ hilbert_norm(p, y) * e",
			Derive(func(b *Argument) {
				e := b.FixAs[Real]("e")
				radius := b.Assume()
				N, tail := b.ObtainAs[Nat](
					"past N the terms are within e of the limit",
					"∃N:num. ∀n:num. N ≤ n ⇒ «d»(f(n), l) < e",
					By(radius, convergence[2].At(e)))
				pointIn := b.Have(
					"the Nth term is in the carrier",
					"f(N) ∈ M.carrier",
					By(convergence[1].At(N)))
				difference := b.TermAs[A]("f(N) + -l")
				differenceIn := b.Have(
					"the difference of the Nth term and the limit is in the carrier",
					"f(N) + -l ∈ M.carrier",
					ByChase(Depth(1), laws.moduleOn, pointIn, convergence[0]))
				back := b.Have(
					"adding the limit back to the difference returns the Nth term",
					"f(N) + -l + l = f(N)",
					ByChase(Depth(1), laws.moduleOn, pointIn, convergence[0]))
				negated := b.Have(
					"the difference pairs with y as the negative of the limit",
					"p(f(N) + -l, y) = -p(l, y)",
					ByArith(back, differenceIn, convergence[0], yIn, laws.add.At(difference, l, y), orthogonal.At(N)))
				bound := b.Have(
					"Cauchy–Schwarz bounds the pairing by the distance to the limit times the norm of y",
					"|p(l, y)| ≤ «d»(f(N), l) * hilbert_norm(p, y)",
					By(
						negated,
						differenceIn,
						yIn,
						semi,
						NormDistanceDef.At(M, norm, f.Apply(N), l),
						CauchySchwarz.At(M, p, difference, y),
						complex_abs.AbsNeg.At(b.TermAs[Complex]("p(l, y)"))))
				b.Show(
					"the distance is below e and the norm of y is nonnegative",
					ByArith(
						bound,
						tail.At(N),
						nat_order.LessEqRefl.At(N),
						semi,
						yIn,
						SemiInnerNormNonneg.At(M, p, y),
						real_order_ring.LessEqMulRight.At(b.TermAs[Real]("«d»(f(N), l)"), e, normY)))
			}))
		pairing := a.TermAs[Complex]("p(l, y)")
		upper := a.Have(
			"arbitrarily small bounds force the modulus to be at most zero",
			"|p(l, y)| ≤ &0",
			By(
				smallBounds,
				real_order_ring.ZeroLessThanOne,
				real_order_field.NonposOfSmallMultiples.At(
					a.TermAs[Real]("|p(l, y)|"), normY, a.TermAs[Real]("&1"))))
		a.Show(
			"a pairing of modulus zero vanishes",
			ByArith(upper, complex_abs.AbsNonneg.At(pairing)))
	}),
})}

// InnerProductNorm — the diagonal seminorm of an inner product separates the zero vector.
var InnerProductNorm = innerProductNormThm{family.Add(registry.ProofEntry{
	Name: "InnerProductNorm",
	Key:  "prop_1135bb003995f661",
	Build: family.Theorem(
		InnerProductSpace.Statement("complex_normed_space(M, hilbert_norm(p))"),
		func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			inner InnerProductSpaceFact[on.M],
		) {
			laws := readInnerProduct(a, inner)
			semi := a.Have(
				"the inner product satisfies the semidefinite laws",
				"complex_semi_inner(M, p)",
				By(inner, InnerSpaceSemiInner.At(M, p)))
			seminorm := a.Have(
				"the diagonal norm obeys the seminorm laws",
				"complex_seminorm(M, hilbert_norm(p))",
				By(semi, SemiInnerSeminorm.At(M, p)))
			seminormLaws := a.Conjuncts(
				a.Unfolded(seminorm, SeminormDef),
				"the underlying complex module",
				"the seminorm vanishes at zero",
				"the seminorm is nonnegative",
				"the triangle inequality",
				"absolute homogeneity")
			separates := a.Have(
				"the diagonal norm is nonnegative and detects the zero vector",
				"∀x:A. x ∈ M.carrier ⇒ &0 ≤ hilbert_norm(p, x) ∧ (hilbert_norm(p, x) = &0 ⇔ x = M.zero)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					xIn := b.Assume()
					realDiagonal := b.Have(
						"the real diagonal vanishes exactly at the zero vector",
						"re(p(x, x)) = &0 ⇔ x = M.zero",
						By(
							Normalized,
							semi,
							xIn,
							laws.definite.At(x),
							SemiInnerDiagonal.At(M, p, x),
							complex_field.OfRealInjective.At(b.TermAs[Real]("re(p(x, x))"), b.TermAs[Real]("&0"))))
					normZero := b.Have(
						"the norm and its square vanish together",
						"hilbert_norm(p, x) = &0 ⇔ re(p(x, x)) = &0",
						ByArith(semi, xIn, SemiInnerNormSquare.At(M, p, x)))
					b.Show(
						"combine nonnegativity with the diagonal separation law",
						By(Normalized, xIn, realDiagonal, normZero, seminormLaws[2].At(x)))
				}))
			a.Show(
				"assemble the norm laws",
				Unfold(NormedSpace),
				By(seminormLaws[0], separates, seminormLaws[3], seminormLaws[4]))
		}),
})}

// SemiInnerParallelogram — the squared seminorms of a sum and difference
// add to twice the sum of the squared seminorms.
var SemiInnerParallelogram = semiInnerParallelogramThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerParallelogram",
	Key:  "prop_665e35968686282d",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Binders:    "∀u v:A.",
		Hypotheses: []string{"u ∈ M.carrier", "v ∈ M.carrier"},
		Conclusion: "hilbert_norm(p, u + v) ^ 2 + hilbert_norm(p, u + -v) ^ 2 = " +
			"&2 * (hilbert_norm(p, u) ^ 2 + hilbert_norm(p, v) ^ 2)",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		u, v *Expr[A],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the semidefinite inner product",
			"u belongs to the carrier",
			"v belongs to the carrier")
		laws := readSemiInner(a, h[0])
		additive := module.AddGroupOn.Read(laws.moduleOn)
		vNeg := a.TermAs[A]("-v")
		vNegIn := a.Have(
			"the carrier contains the negative of v",
			"-v ∈ M.carrier",
			By(h[2], group.InvIn.Read(additive).AsFact().At(v)))
		combIn := a.Have(
			"the carrier contains the sum and the difference",
			"u + v ∈ M.carrier ∧ u + -v ∈ M.carrier",
			By(
				h[1],
				h[2],
				vNegIn,
				group.MulIn.Read(additive).AsFact().At(u, v),
				group.MulIn.Read(additive).AsFact().At(u, vNeg)))
		scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		one, negOne := a.TermAs[Complex]("complex_of_real(&1)"), a.TermAs[Complex]("-complex_of_real(&1)")
		realOne := a.TermAs[Real]("&1")
		vu := a.TermAs[Complex]("p(v, u)")
		difference := a.Have(
			"the difference diagonal has the opposite mixed term",
			"re(p(u + -v, u + -v)) = re(p(u, u)) - &2 * re(p(v, u)) + re(p(v, v))",
			ByArith(
				h[0],
				h[1],
				h[2],
				laws.moduleOn,
				module.NegOneSmul.At(scalars, M, v),
				complex_field.ComplexRingDef,
				module_record.RingOneDef,
				SemiInnerDiagonalAddSmul.At(M, p, u, v, negOne),
				complex_field.PartsMul.At(negOne, vu),
				complex_field.PartsOfReal.At(realOne),
				complex_abs.AbsOfNonnegReal.At(realOne),
				complex_field.PartsNeg.At(one),
				complex_abs.AbsNeg.At(one)))
		a.Show(
			"the mixed terms cancel in the sum of the diagonals",
			ByArith(
				SemiInnerDiagonalAdd.At(M, p, u, v),
				difference,
				h[0],
				h[1],
				h[2],
				combIn,
				SemiInnerNormSquare.At(M, p, u),
				SemiInnerNormSquare.At(M, p, v),
				SemiInnerNormSquare.At(M, p, a.TermAs[A]("u + v")),
				SemiInnerNormSquare.At(M, p, a.TermAs[A]("u + -v"))))
	}),
})}
