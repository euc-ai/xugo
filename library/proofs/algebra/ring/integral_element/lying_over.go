// lying_over.go — an element with a positive power in a subring S is
// integral over S, and every maximal ideal of S lies under a maximal ideal of
// S[z] when the minimal polynomial of z has its coefficients in S.

package integral_element

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralFromPower — in a ring where one is not zero, an element z with a
// positive power zⁿ in a subring S is integral over S: it is a root of
// xⁿ − zⁿ, a monic polynomial over S of degree n.
var IntegralFromPower = integralFromPowerThm{family.Add(registry.ProofEntry{
	Name: "IntegralFromPower",
	Key:  "prop_93f383d538681c84",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(A). ∀z:A. ∀n:num.",
		Hypotheses: []string{
			"R.one ≠ R.zero",
			"subring(R, S)",
			"z ∈ R.carrier",
			"0 < n",
			"«zⁿ» ∈ S",
		},
		Conclusion: "integral_over(restrict_ring(R, S), z)",
		Abbrev:     Abbrev{{Name: "zⁿ", Text: "monoid_pow(R.mul, R.one, z, n)"}},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S *Expr[Set[A]],
		z *Expr[A],
		n *Expr[Nat],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"one is not zero",
			"S is a subring of R",
			"z lies in R",
			"n is positive",
			"zⁿ lies in S")
		nontrivial, subring, zIn, positive, powerIn := parts[0], parts[1], parts[2], parts[3], parts[4]
		zm := a.MemberOf[on.R](z, zIn)
		um := comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(R)).At(zm, n)
		ringS := a.Have(
			"S is a ring under R's operations",
			"comm_ring_on(restrict_ring(R, S))",
			By(subring, comm_ring.SubringRingOn.Read(R).At(S)))
		u := a.TermAs[A]("«zⁿ»")
		p, pDef := a.LetAs[Fun[Nat, A]](
			"p", "basis_vector(n) - «zⁿ» • basis_vector(0)")
		leadingTerm := a.TermAs[Fun[Nat, A]]("basis_vector(n)")
		unit := a.TermAs[Fun[Nat, A]]("basis_vector(0)")
		constantTerm := a.TermAs[Fun[Nat, A]]("«zⁿ» • basis_vector(0)")
		zero := a.TermAs[Nat]("0")
		over := a.Have(
			"p has its coefficients in S",
			"polynomial_over(S, p)",
			By(
				Normalized,
				pDef,
				powerIn,
				polynomial.BasisVectorOver.Read(ringS).At(n),
				polynomial.BasisVectorOver.Read(ringS).At(zero),
				At(module.SmulIn.Read(polynomial.PolynomialModuleOn.Read(ringS)), u, unit),
				At(comm_ring.SubIn.Read(polynomial.PolynomialRingOn.Read(ringS)), leadingTerm, constantTerm)))
		coefficients := Simp(
			Fwd(pDef),
			Fwd(vec_space.VecSubDef),
			Fwd(vec_space.VecScalarMulDef),
			Fwd(vec_space.BasisVectorDef))
		leading := a.Have(
			"the coefficient of xⁿ is one, n being positive",
			"p(n) = R.one",
			coefficients,
			ByArith(R, positive, zIn))
		vanishes := a.Have(
			"p vanishes past n",
			"vec⟨suc(n)⟩(p)",
			Unfold(vec_space.VecDef),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"past n both terms have coefficient zero",
					coefficients,
					ByArith(R, past, positive, zIn))
			}))
		root := a.Have(
			"p takes the value zⁿ − zⁿ = 0 at z",
			"polynomial_eval(p, z) = R.zero",
			By(
				pDef,
				zIn,
				um,
				polynomial.BasisVectorOver.Read(R).At(n),
				polynomial.BasisVectorOver.Read(R).At(zero),
				At(module.SmulIn.Read(polynomial.PolynomialModuleOn.Read(R)), u, unit),
				polynomial_evaluation.EvalSub.Read(R).At(leadingTerm, constantTerm, zm),
				polynomial_evaluation.EvalBasisVector.Read(R).At(n, zm),
				polynomial_evaluation.EvalConstant.Read(R).At(um, zm),
				comm_ring.SubEqZeroIffOn.Read(R).At(um, um)))
		ringZero, ringOne := a.TermAs[A]("R.zero"), a.TermAs[A]("R.one")
		degree := a.Have(
			"so p has degree n, its coefficient there being one, not zero",
			"polynomial_degree(p) = n",
			By(over, leading, vanishes, nontrivial, polynomial.DegreeExact.At(ringZero, S, p, n)))
		a.Show(
			"so z is a root of the monic polynomial p over S, of degree n > 0",
			Simp(Fwd(IntegralOverDef)),
			Witness(p),
			By(
				Normalized,
				over,
				leading,
				degree,
				positive,
				root,
				polynomial.PolynomialMonicDef.At(ringZero, ringOne, p)))
	}),
})}

// PolynomialImageLyingOver — lying over for S[z] when the minimal polynomial
// of z over a subfield K holding S has its coefficients in S: every maximal
// ideal m of S is the trace S ∩ n of a maximal ideal n of S[z]. The powers of
// z below the degree are a basis of S[z] over S (MonicSubringPowerBasis),
// one among them; the coordinate at one is an S-linear map of S[z] onto S
// fixing one, so the trace is the lying over along that retraction
// (ring_ideal.LyingOverRetraction).
var PolynomialImageLyingOver = polynomialImageLyingOverThm{family.Add(registry.ProofEntry{
	Name: "PolynomialImageLyingOver",
	Key:  "prop_36f215853e3c8ec7",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S m:set(A). ∀z:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"z ∈ L.carrier",
			"algebraic_over(L, K, z)",
			"S ⊆ K",
			"subring(field_ring(L), S)",
			"polynomial_over(S, minimal_polynomial(L, K, z))",
			"maximal_ideal(restrict_ring(field_ring(L), S), m)",
		},
		Conclusion: "∃n:set(A). maximal_ideal(restrict_ring(field_ring(L), «Sz»), n) ∧ S ∩ n = m",
		Abbrev: Abbrev{
			{Name: "Sz", Text: "polynomial_image(field_ring(L), S, z)"},
			{Name: "scalars", Text: "restrict_ring(field_ring(L), S)"},
			{Name: "module", Text: "restrict_module(regular_module(field_ring(L)), «Sz»)"},
			{Name: "powers", Text: "{monoid_pow(L.mul, L.one, z, i) | " +
				"    i:num | " +
				"    i < polynomial_degree(minimal_polynomial(L, K, z))}"},
			{Name: "coordinate", Text: "λv:A. " +
				"    module_basis_coordinates(«scalars», «module», «powers», v, L.one)"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], K, S, m *Expr[Set[A]], z *Expr[A], h Fact) {
		parts := a.Conjuncts(
			h,
			"K is a subfield of L",
			"z lies in L",
			"z is algebraic over K",
			"S lies in K",
			"S is a subring of L",
			"the minimal polynomial of z has its coefficients in S",
			"m is a maximal ideal of S")
		subK, zIn, algebraic, scalarsInside, subS, overS, maximal :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6]
		zm := a.MemberOf[on.L](z, zIn)
		scalars := a.TermAs[RingOps[A]]("«scalars»")
		vectors := a.TermAs[module_record.ModuleOps[A, A]]("«module»")
		powers := a.TermAs[Set[A]]("«powers»")
		Sz := a.TermAs[Set[A]]("«Sz»")
		one := a.TermAs[A]("L.one")
		basis := a.Conjuncts(
			GroupPremises(
				subK,
				algebraic,
				scalarsInside,
				subS,
				overS,
				MonicSubringPowerBasis.Read(L).At(K, S, zm)),
			"S[z] is a module over S",
			"the powers of z below the degree are a basis of it",
			"there are as many of them as the degree")
		space, basic := basis[0], basis[1]
		finite := a.Have(
			"so they are finitely many",
			"finite(«powers»)",
			By(basis[2], cardinality.HasSizeDef))
		oneIn := a.Have(
			"one, the zeroth power, is among them, the degree being positive",
			"L.one ∈ «powers»",
			BySets(
				comm_monoid.MonoidPowDef,
				GroupPremises(subK, algebraic, algebraic_element.MinimalPolynomialPositive.Read(L).At(K, zm))))
		linear := a.Have(
			"the coordinate at one is an S-linear map of S[z] to S",
			"module_homomorphism(«scalars», «module», regular_module(«scalars»), «coordinate»)",
			By(
				space,
				basic,
				finite,
				oneIn,
				module_dimension.BasisCoordinateLinear.At(scalars, vectors, powers, one)))
		retraction := a.Have(
			"it maps S[z] into S, additively and S-linearly",
			"(∀x:A. x ∈ «Sz» ⇒ «coordinate»(x) ∈ S) ∧ "+
				"(∀x y:A. x ∈ «Sz» ∧ y ∈ «Sz» ⇒ «coordinate»(x + y) = «coordinate»(x) + «coordinate»(y)) ∧ "+
				"(∀s x:A. s ∈ S ∧ x ∈ «Sz» ⇒ «coordinate»(s * x) = s * «coordinate»(x))",
			By(
				module_homomorphism.HomIn.Read(linear),
				module_homomorphism.HomAdd.Read(linear),
				module_homomorphism.HomSmul.Read(linear)))
		fixesOne := a.Have(
			"and fixes one, a member of the basis",
			"«coordinate»(L.one) = L.one",
			By(
				space,
				basic,
				finite,
				oneIn,
				module_dimension.BasisCoordinateDelta.At(scalars, vectors, powers, one)))
		adjoined := a.Conjuncts(
			GroupPremises(subS, algebraic_element.PolynomialImageSubring.Read(L).At(S, zm)),
			"S[z] is a subring of L",
			"S lies in S[z]",
			"z lies in S[z]")
		a.Show(
			"so m lies under a maximal ideal of S[z], by lying over along the retraction",
			By(
				subS,
				adjoined[0],
				adjoined[1],
				retraction,
				fixesOne,
				maximal,
				ring_ideal.LyingOverRetraction.Read(field.RingOn.Read(L)).At(
					S, Sz, m, a.TermAs[Fun[A, A]]("«coordinate»"))))
	}),
})}
