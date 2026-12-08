package hilbert_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ProjectionCharacterization — the projection of x onto a closed subspace is the one vector of
// the subspace whose residual is perpendicular to it: the projection gives such a decomposition,
// and two of them have the same subspace component.
var ProjectionCharacterization = projectionCharacterizationThm{family.Add(registry.ProofEntry{
	Name: "ProjectionCharacterization",
	Key:  "prop_1e5f78d91fe59575",
	Build: family.Theorem(HilbertSpace.Statement(Statement{
		Binders: "∀S:set(A). ∀x y:A.",
		Hypotheses: []string{
			"submodule(complex_ring, M, S)",
			"closed_in(norm_topology(M, hilbert_norm(p)), S)",
			"x ∈ M.carrier",
			"y ∈ S",
			"x + -y ∈ hilbert_complement(M, p, S)",
		},
		Conclusion: "hilbert_projection(M, p, S, x) = y",
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		S *Expr[Set[A]],
		x, y *Expr[A],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the ambient Hilbert space",
			"S is a submodule",
			"S is closed",
			"x is ambient",
			"y belongs to S",
			"the residual at y is perpendicular")
		hilbert, sub, closed, xIn, yIn, perpendicular := h[0], h[1], h[2], h[3], h[4], h[5]
		decomposes := a.Have(
			"the projection gives a decomposition of x",
			"hilbert_projection(M, p, S, x) ∈ S ∧ "+
				"x + -hilbert_projection(M, p, S, x) ∈ hilbert_complement(M, p, S)",
			By(hilbert, sub, closed, xIn, OrthogonalDecomposition.At(M, p, S, x)))
		a.Show(
			"the two decompositions of x have the same subspace component",
			By(
				hilbert,
				HilbertSpace.At(M, p),
				sub,
				xIn,
				yIn,
				perpendicular,
				decomposes,
				OrthogonalDecompositionUnique.At(M, p, S, x, a.TermAs[A]("hilbert_projection(M, p, S, x)"), y)))
	}),
})}

// ProjectionLinearContraction — orthogonal projection onto a closed submodule
// is complex linear and decreases the norm on the ambient carrier.
var ProjectionLinearContraction = projectionLinearContractionThm{family.Add(registry.ProofEntry{
	Name: "ProjectionLinearContraction",
	Key:  "prop_74f2cad567afc5cc",
	Build: family.Theorem(HilbertSpace.Statement(Statement{
		Binders: "∀S:set(A).",
		Hypotheses: []string{
			"submodule(complex_ring, M, S)",
			"closed_in(norm_topology(M, hilbert_norm(p)), S)",
		},
		Conclusion: "module_homomorphism(complex_ring, M, M, hilbert_projection(M, p, S)) ∧ " +
			"(∀x:A. x ∈ M.carrier ⇒ hilbert_norm(p, hilbert_projection(M, p, S, x)) ≤ hilbert_norm(p, x))",
		Abbrev: Abbrev{
			{Name: "projectX", Text: "hilbert_projection(M, p, S, x)"},
			{Name: "projectY", Text: "hilbert_projection(M, p, S, y)"},
			{Name: "residualX", Text: "x + -«projectX»"},
			{Name: "residualY", Text: "y + -«projectY»"},
			{Name: "sumComponents", Text: "«projectX» + «projectY»"},
			{Name: "sumResidual", Text: "x + y + -«sumComponents»"},
			{Name: "scaledComponent", Text: "c • «projectX»"},
			{Name: "scaledResidual", Text: "c • x + -«scaledComponent»"},
		},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		p *Arrow2[A, A, Complex],
		S *Expr[Set[A]],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the ambient Hilbert space",
			"S is a submodule",
			"S is closed")
		hilbert, sub, closed := h[0], h[1], h[2]
		semi := a.Have(
			"the inner product of a Hilbert space satisfies the semidefinite laws",
			"complex_semi_inner(M, p)",
			By(hilbert, HilbertSpace.At(M, p), InnerSpaceSemiInner.At(M, p)))
		laws := readSemiInner(a, semi)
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
			By(semi, subset, OrthogonalComplementSubmodule.At(M, p, S)))
		decomposes := a.Have(
			"projection gives a subspace component and a perpendicular residual",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ M.carrier"},
				Conclusion: "hilbert_projection(M, p, S, x) ∈ S ∧ " +
					"x + -hilbert_projection(M, p, S, x) ∈ hilbert_complement(M, p, S)",
			},
			By(hilbert, sub, closed, OrthogonalDecomposition.Inst[A]().At(M, p, S)))
		projectedIn := a.Have(
			"projection maps the ambient carrier into itself",
			"∀x:A. x ∈ M.carrier ⇒ hilbert_projection(M, p, S, x) ∈ M.carrier",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"the projected component lies in the subspace",
					By(xIn, decomposes.At(x), inclusion.At(b.TermAs[A]("«projectX»"))))
			}))
		additive := a.Have(
			"projection preserves addition",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
				Conclusion: "hilbert_projection(M, p, S, x + y) = " +
					"hilbert_projection(M, p, S, x) + hilbert_projection(M, p, S, y)",
			},
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				in := b.Conjuncts(
					b.Assume(),
					"x is ambient",
					"y is ambient")
				sum := b.TermAs[A]("x + y")
				sumIn := b.Have(
					"the carrier contains the sum",
					"x + y ∈ M.carrier",
					ByChase(Depth(1), laws.moduleOn, in[0], in[1]))
				qx, qy := b.TermAs[A]("«projectX»"), b.TermAs[A]("«projectY»")
				rx, ry := b.TermAs[A]("«residualX»"), b.TermAs[A]("«residualY»")
				component := b.Have(
					"the sum of the two subspace components belongs to S",
					"«sumComponents» ∈ S",
					By(
						sub,
						in[0],
						in[1],
						decomposes.At(x),
						decomposes.At(y),
						submodule.SubmoduleAdd.At(scalars, M, S, qx, qy)))
				residual := b.Have(
					"the residual of the sum is the sum of the residuals",
					"«sumResidual» = «residualX» + «residualY»",
					ByChase(Depth(1), laws.moduleOn, in[0], in[1], projectedIn.At(x), projectedIn.At(y)))
				orthogonal := b.Have(
					"the summed residual is perpendicular",
					"«sumResidual» ∈ hilbert_complement(M, p, S)",
					By(
						orthogonalSubmodule,
						residual,
						in[0],
						in[1],
						decomposes.At(x),
						decomposes.At(y),
						submodule.SubmoduleAdd.At(scalars, M, perpendicular, rx, ry)))
				b.Show(
					"the characterization identifies the projected sum",
					By(
						hilbert,
						sub,
						closed,
						sumIn,
						component,
						orthogonal,
						ProjectionCharacterization.At(M, p, S, sum, b.TermAs[A]("«sumComponents»"))))
			}))
		homogeneous := a.Have(
			"projection preserves scalar multiplication",
			Statement{
				Binders:    "∀c:complex. ∀x:A.",
				Hypotheses: []string{"c ∈ complex_ring.carrier", "x ∈ M.carrier"},
				Conclusion: "hilbert_projection(M, p, S, c • x) = c • hilbert_projection(M, p, S, x)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				x := b.FixAs[A]("x")
				in := b.Conjuncts(
					b.Assume(),
					"c belongs to the scalar carrier",
					"x is ambient")
				scaled := b.TermAs[A]("c • x")
				scaledIn := b.Have(
					"the carrier contains the scalar multiple",
					"c • x ∈ M.carrier",
					ByChase(Depth(1), laws.moduleOn, in[0], in[1]))
				component := b.Have(
					"the scaled projection belongs to S",
					"«scaledComponent» ∈ S",
					By(
						sub,
						in[0],
						in[1],
						decomposes.At(x),
						submodule.SubmoduleSmul.At(scalars, M, S, c, b.TermAs[A]("«projectX»"))))
				residual := b.Have(
					"the residual of the scalar multiple is the scaled residual",
					"«scaledResidual» = c • «residualX»",
					ByChase(Depth(1), laws.moduleOn, in[0], in[1], projectedIn.At(x)))
				orthogonal := b.Have(
					"the scaled residual is perpendicular",
					"«scaledResidual» ∈ hilbert_complement(M, p, S)",
					By(
						orthogonalSubmodule,
						in[0],
						in[1],
						decomposes.At(x),
						residual,
						submodule.SubmoduleSmul.At(scalars, M, perpendicular, c, b.TermAs[A]("«residualX»"))))
				b.Show(
					"the characterization identifies the projected scalar multiple",
					By(
						hilbert,
						sub,
						closed,
						scaledIn,
						component,
						orthogonal,
						ProjectionCharacterization.At(M, p, S, scaled, b.TermAs[A]("«scaledComponent»"))))
			}))
		contractive := a.Have(
			"the projection decreases the norm",
			"∀x:A. x ∈ M.carrier ⇒ hilbert_norm(p, hilbert_projection(M, p, S, x)) ≤ hilbert_norm(p, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				q, projection := b.LetAs[A]("q", "«projectX»")
				r, residual := b.LetAs[A]("r", "x + -q")
				decomposition := b.Have(
					"q is a subspace component and r is perpendicular",
					"q ∈ S ∧ r ∈ hilbert_complement(M, p, S)",
					By(Normalized, xIn, decomposes.At(x), projection, residual))
				parts := b.Conjuncts(
					decomposition,
					"q belongs to S",
					"r lies in the perpendicular complement")
				qIn := b.Have(
					"the projection is ambient",
					"q ∈ M.carrier",
					By(Normalized, xIn, projection, projectedIn.At(x)))
				rIn := b.Have(
					"the residual is ambient",
					"r ∈ M.carrier",
					ByChase(Depth(1), laws.moduleOn, xIn, qIn, residual))
				perpLaw := b.Unfolded(parts[1], OrthogonalComplementDef)
				pairZero := b.Have(
					"the residual is orthogonal to the projection",
					"p(r, q) = &0",
					By(parts[0], perpLaw))
				sums := b.Have(
					"the residual and projection add to x",
					"r + q = x",
					ByChase(Depth(1), laws.moduleOn, xIn, qIn, residual))
				mixed := b.Have(
					"the mixed inner product equals the projection diagonal",
					"p(x, q) = p(q, q)",
					ByArith(qIn, rIn, sums, pairZero, laws.add.At(r, q, q)))
				sq := b.Have(
					"the squared projection norm is bounded by the product of the two norms",
					"hilbert_norm(p, q) ^ 2 ≤ hilbert_norm(p, x) * hilbert_norm(p, q)",
					Derive(func(c *Argument) {
						realMixed := c.Have(
							"Cauchy–Schwarz bounds the real mixed inner product",
							"re(p(x, q)) ≤ hilbert_norm(p, x) * hilbert_norm(p, q)",
							ByArith(
								semi,
								xIn,
								qIn,
								complex_abs.ReLessEqAbs.At(c.TermAs[Complex]("p(x, q)")),
								CauchySchwarz.At(M, p, x, q)))
						c.Show(
							"the real mixed inner product is the squared projection norm",
							By(Normalized, semi, qIn, mixed, realMixed, SemiInnerNormSquare.At(M, p, q)))
					}))
				b.Cases(b.TermAs[Bool]("&0 < hilbert_norm(p, q)"))
				b.When(
					"the projection norm is positive",
					func(c *Argument, positive Fact) {
						c.Show(
							"cancel the positive norm factor",
							ByArith(sq, positive))
					})
				b.Otherwise(
					"the projection norm vanishes",
					func(c *Argument, nonpositive Fact) {
						c.Show(
							"both norms are nonnegative",
							ByArith(
								nonpositive,
								semi,
								xIn,
								qIn,
								SemiInnerNormNonneg.At(M, p, x),
								SemiInnerNormNonneg.At(M, p, q)))
					})
			}))
		a.Show(
			"the projection is a module homomorphism and a contraction",
			Unfold(module_homomorphism.ModuleHomomorphismDef),
			By(laws.moduleOn, projectedIn, additive, homogeneous, contractive))
	}),
})}
