package linear_change

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ComplexLinearChange — the linear change of variables holds for complex
// integrands: an invertible affine map x ↦ Mx + a pulls an integrable f back
// to an integrable function, and |det M| times the integral of the pull-back
// is the integral of f. The real and the imaginary part of f each change
// variables by the real theorem; the two parts make the pull-back integrable,
// and they assemble its integral.
var ComplexLinearChange = complexLinearChangeThm{family.Add(registry.ProofEntry{
	Name: "ComplexLinearChange",
	Key:  "prop_8b110b8e2c1b7582",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real). ∀f:((num → real) → complex).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"determinant(real_ring, n, M) ≠ &0",
			"vec⟨n⟩(real_of_num(0), a)",
			"complex_integrable(«space», «borel», product_lebesgue(n), f)",
		},
		Conclusion: "complex_integrable(«space», " +
			"    «borel», " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(«moved»(x))) ∧ " +
			"complex_of_real(|determinant(real_ring, n, M)|) * " +
			"complex_measure_integral(«space», " +
			"    «borel», " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(«moved»(x))) = " +
			"complex_measure_integral(«space», «borel», product_lebesgue(n), f)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "moved", Text: "λx:(num → real). " +
				"    vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M *Arrow2[Nat, Nat, Real],
		a *Arrow[Nat, Real],
		f *Arrow[Fun[Nat, Real], Complex],
		matrix, nonsingular, vector, integrable Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.TermAs[Fun[Set[Fun[Nat, Real]], ExtendedNonnegReal]]("product_lebesgue(n)")
		pulled := arg.TermAs[Fun[Fun[Nat, Real], Complex]]("λx:(num → real). f(«moved»(x))")
		absDet := arg.TermAs[Real]("|determinant(real_ring, n, M)|")

		parts := arg.Conjuncts(
			arg.Have(
				"the real and the imaginary part of f are integrable",
				"real_integrable(«space», «borel», product_lebesgue(n), λx:(num → real). re(f(x))) ∧ "+
					"real_integrable(«space», «borel», product_lebesgue(n), λx:(num → real). im(f(x)))",
				By(integrable, complex_measure_integral.ComplexIntegrableParts)),
			"the real part of f is integrable",
			"so is its imaginary part")
		realChange := arg.Conjuncts(
			GroupPremises(
				matrix,
				nonsingular,
				vector,
				parts[0],
				At(LinearChange, n, M, a, arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). re(f(x))"))),
			"the real part of the pull-back is integrable",
			"and |det M| times its integral is the integral of the real part of f")
		imaginaryChange := arg.Conjuncts(
			GroupPremises(
				matrix,
				nonsingular,
				vector,
				parts[1],
				At(LinearChange, n, M, a, arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). im(f(x))"))),
			"the imaginary part of the pull-back is integrable",
			"and |det M| times its integral is the integral of the imaginary part of f")
		pulledIntegrable := arg.Have(
			"so the pull-back is integrable, both its parts being integrable",
			"complex_integrable(«space», «borel», product_lebesgue(n), λx:(num → real). f(«moved»(x)))",
			By(
				realChange[0],
				imaginaryChange[0],
				product_coordinates.ProductLebesgueMeasureOn.At(n),
				complex_measure_integral.ComplexIntegrableOfParts.At(space, borel, lebesgue, pulled)))
		realLifted := arg.Have(
			"the equation of the real parts, read in ℂ",
			"complex_of_real( "+
				"    measure_integral(«space», «borel», product_lebesgue(n), λx:(num → real). re(f(x)))) = "+
				"complex_of_real(|determinant(real_ring, n, M)|) * "+
				"complex_of_real( "+
				"    measure_integral(«space», «borel», product_lebesgue(n), λx:(num → real). re(f(«moved»(x)))))",
			By(
				realChange[1],
				complex_field.OfRealMul.At(
					absDet,
					arg.TermAs[Real]("measure_integral(«space», "+
						"    «borel», "+
						"    product_lebesgue(n), "+
						"    λx:(num → real). re(f(«moved»(x))))"))))
		imaginaryLifted := arg.Have(
			"the equation of the imaginary parts, read in ℂ",
			"complex_of_real( "+
				"    measure_integral(«space», «borel», product_lebesgue(n), λx:(num → real). im(f(x)))) = "+
				"complex_of_real(|determinant(real_ring, n, M)|) * "+
				"complex_of_real( "+
				"    measure_integral(«space», «borel», product_lebesgue(n), λx:(num → real). im(f(«moved»(x)))))",
			By(
				imaginaryChange[1],
				complex_field.OfRealMul.At(
					absDet,
					arg.TermAs[Real]("measure_integral(«space», "+
						"    «borel», "+
						"    product_lebesgue(n), "+
						"    λx:(num → real). im(f(«moved»(x))))"))))
		arg.Show(
			"each complex integral is its real part plus i times "+
				"its imaginary part, so the two equations assemble",
			ByArith(
				pulledIntegrable,
				realLifted,
				Scaled(arg.TermAs[Complex]("complex_i"), imaginaryLifted),
				Scaled(
					arg.TermAs[Complex]("complex_of_real(|determinant(real_ring, n, M)|)"),
					complex_measure_integral.ComplexIntegralDef.At(space, borel, lebesgue, pulled)),
				complex_measure_integral.ComplexIntegralDef.At(space, borel, lebesgue, f)))
	}),
})}

// ComplexTranslate — translation preserves integrals of complex functions on
// ℝⁿ: the identity matrix has determinant 1 and moves no vector of ℝⁿ, so the
// linear change of variables at the identity is the translation x ↦ x + a.
var ComplexTranslate = complexTranslateThm{family.Add(registry.ProofEntry{
	Name: "ComplexTranslate",
	Key:  "prop_bc70a641427e5c5c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀a:(num → real). ∀f:((num → real) → complex).",
		Hypotheses: []string{
			"vec⟨n⟩(real_of_num(0), a)",
			"complex_integrable(«space», «borel», product_lebesgue(n), f)",
		},
		Conclusion: "complex_integrable(«space», «borel», product_lebesgue(n), «shifted») ∧ " +
			"complex_measure_integral(«space», «borel», product_lebesgue(n), «shifted») = " +
			"complex_measure_integral(«space», «borel», product_lebesgue(n), f)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "shifted", Text: "λx:(num → real). f(vec_add(real_add, x, a))"},
			{Name: "pulled", Text: "λx:(num → real). " +
				"    f(vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, matrix_identity(real_ring, n), x), a))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		a *Vec[Real, DimN],
		f *Arrow[Fun[Nat, Real], Complex],
		vector, integrable Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.TermAs[Fun[Set[Fun[Nat, Real]], ExtendedNonnegReal]]("product_lebesgue(n)")
		identity := arg.Have(
			"the identity matrix is a real matrix of determinant 1",
			"matrix_over(real_ring, n, matrix_identity(real_ring, n)) ∧ "+
				"determinant(real_ring, n, matrix_identity(real_ring, n)) = &1",
			By(
				matrix.MatrixIdentityOver.Read(real_ring.CommRingOn).At(n),
				determinant.DeterminantIdentity.Read(real_ring.CommRingOn).At(n)))
		change := arg.Conjuncts(
			GroupPremises(
				identity,
				arg.Have(
					"so its determinant is not 0",
					"determinant(real_ring, n, matrix_identity(real_ring, n)) ≠ &0",
					ByArith(identity)),
				integrable,
				// ComplexLinearChange takes a with its membership in ℝⁿ, an
				// antecedent: the typed cite reads the pair proof.Inhabit
				// checks, and the authoring surface names no pairing of its own.
				ComplexLinearChange.At(
					arg.TermAs[Fun2[Nat, Nat, Real]]("matrix_identity(real_ring, n)"),
					proof.Inhabit(a, vector),
					f)),
			"f pulled back along x ↦ Ix + a is integrable",
			"and |det I| times its integral is the integral of f")
		same := arg.Have(
			"on ℝⁿ the identity moves no vector, so the pull-back is the translate",
			"complex_integrable(«space», «borel», product_lebesgue(n), «shifted») ∧ "+
				"complex_measure_integral(«space», «borel», product_lebesgue(n), «shifted») = "+
				"complex_measure_integral(«space», «borel», product_lebesgue(n), «pulled»)",
			By(
				change[0],
				product_coordinates.ProductLebesgueMeasureOn.At(n),
				arg.Have(
					"at each point of ℝⁿ the pull-back and the translate agree",
					"∀x:num → real. x ∈ «space» ⇒ «pulled»(x) = «shifted»(x)",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("x")
						inSpace := b.Assume()
						fixed := b.Have(
							"the identity fixes x",
							"matrix_act⟨n⟩(real_add, real_mul, matrix_identity(real_ring, n), x) = x",
							By(inSpace, matrix.MatrixActIdentity.Read(real_ring.CommRing)))
						b.Show(
							"so the two arguments of f agree",
							fixed.Rw(),
							Basic())
					})),
				complex_measure_integral.ComplexIntegrableEqOn.At(
					space,
					borel,
					lebesgue,
					arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«pulled»"),
					arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«shifted»"))))
		arg.Show(
			"|det I| is 1",
			ByArith(identity, change[1], same))
	}),
})}
