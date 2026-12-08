// tsen_theorem.go — Tsen's theorem: the field k(t) of rational functions over
// an algebraically closed field k is quasi-algebraically closed. The ring k[t]
// has the property first, by undetermined coefficients: substitute for each
// variable a polynomial in t of degree at most c, the bound on the degrees of
// the coefficients, with unknown coefficients in k, and the coefficients in t
// of the result are fewer forms over k than there are unknowns. A form over
// k(t) is a nonzero multiple of one over k[t], with the same zeros.

package quasi_closed_field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialRingFormZero — over an algebraically closed subfield k of M and t
// transcendental over k, a form of positive degree d over k[t] in more than d
// variables has a zero in k[t] with a nonzero coordinate: substituting
// polynomials in t of degree at most c, the bound on the degrees of its
// coefficients, with unknown coefficients in k leaves fewer coefficient forms
// over k than unknowns (FormsCommonZero).
var PolynomialRingFormZero = polynomialRingFormZeroThm{family.Add(registry.ProofEntry{
	Name: "PolynomialRingFormZero",
	Key:  "prop_cb0af39d8347c9c9",
	Reading: "This is the property C₁ for the ring k[t], the values at t of the polynomials over k, " +
		"polynomial_image(field_ring(M), k, t); t transcendental makes it the ring of polynomials in t.",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀t:A. ∀n d:num. ∀P:((num → num) → A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"algebraically_closed_field(restrict_field(M, k))",
			"t ∈ M.carrier",
			"¬algebraic_over(M, k, t)",
			"0 < d",
			"d ≤ n",
			"homogeneous_polynomial(«ktRing», n, d, P)",
		},
		Conclusion: "∃x:(num → A). " +
			"    (∀i:num. i ≤ n ⇒ x(i) ∈ «kt») ∧ " +
			"    (∃i:num. i ≤ n ∧ x(i) ≠ M.zero) ∧ " +
			"    polynomial_value(«ktRing», P, x) = M.zero",
		Abbrev: Abbrev{
			{Name: "kt", Text: "polynomial_image(field_ring(M), k, t)"},
			{Name: "ktRing", Text: "restrict_ring(field_ring(M), «kt»)"},
			{Name: "kRing", Text: "restrict_ring(field_ring(M), k)"},
			{Name: "kX", Text: "polynomial_ring(«kRing»)"},
			{Name: "kVariables", Text: "polynomial_algebra_ring(«kRing», {i:num | i ≤ n})"},
			{Name: "evaluate", Text: "λp:(num → A). " +
				"    polynomial_eval(field_ring(M).add, " +
				"        field_ring(M).zero, " +
				"        field_ring(M).mul, " +
				"        field_ring(M).one, " +
				"        p, " +
				"        t)"},
			{Name: "constant", Text: "λa:A. " +
				"    vec_scalar_mul(field_ring(M).mul, a, basis_vector(field_ring(M).zero, field_ring(M).one, 0))"},
			{Name: "coefficientsP", Text: "λj:num. λm:(num → num). h(P(m), j)"},
			{Name: "power", Text: "λj:num. monoid_pow(field_ring(M).mul, field_ring(M).one, t, j)"},
			{Name: "unknowns", Text: "polynomial_algebra_ring(«ktRing», {u:num | u ≤ N})"},
			{Name: "kUnknowns", Text: "polynomial_algebra_ring(«kRing», {u:num | u ≤ N})"},
			{Name: "linearForm", Text: "λi:num. λp:((num → num) → A). " +
				"    homogeneous_polynomial(«ktRing», N, 1, p) ∧ " +
				"    (∀x:(num → A). " +
				"        (∀u:num. u ≤ N ⇒ x(u) ∈ «ktRing».carrier) ⇒ " +
				"        polynomial_value(«ktRing», p, x) = " +
				"        module_sum(«ktRing».add, " +
				"            «ktRing».zero, " +
				"            {j:num | j < c + 1}, " +
				"            λj:num. «ktRing».mul(x(σ(i, j)), «power»(j))))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		t *Expr[A],
		n, d *Expr[Nat],
		P *Arrow[Fun[Nat, Nat], A],
		subfield, closed, point, transcendental, positive, few, form Fact,
	) {
		type univariate = Fun[Nat, A]
		type monomial = Fun[Nat, Nat]
		fieldM := a.TermAs[FieldOps[A]]("M")
		ambient := a.TermAs[RingOps[A]]("field_ring(M)")
		kt := a.TermAs[Set[A]]("«kt»")
		ktRing := a.TermAs[RingOps[A]]("«ktRing»")
		kRing := a.TermAs[RingOps[A]]("«kRing»")
		kX := a.TermAs[RingOps[univariate]]("«kX»")
		kVariables := a.TermAs[RingOps[Fun[monomial, A]]]("«kVariables»")
		evaluate := a.TermAs[Fun[univariate, A]]("«evaluate»")
		variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")

		// k ⊆ k[t] ⊆ M, and k a field of its own.
		rings := a.Have(
			"M's ring is commutative, with subrings k ⊆ k[t] holding t",
			"comm_ring_on(field_ring(M)) ∧ "+
				"subring(field_ring(M), k) ∧ "+
				"subring(field_ring(M), «kt») ∧ "+
				"k ⊆ «kt» ∧ "+
				"t ∈ «kt»",
			By(
				M,
				subfield,
				point,
				field.RingOn.At(fieldM),
				field.SubfieldSubring.At(fieldM, k),
				algebraic_element.PolynomialImageRing.At(fieldM, k, t)))
		restricted := a.Have(
			"the restrictions of M's ring to k[t] and to k are commutative rings",
			"comm_ring_on(«ktRing») ∧ comm_ring_on(«kRing»)",
			By(rings, comm_ring.SubringRingOn.At(ambient, kt), comm_ring.SubringRingOn.At(ambient, k)))
		records := a.Have(
			"they keep M's zero, and their carriers are k[t] and k",
			"«ktRing».zero = field_ring(M).zero ∧ "+
				"«kRing».zero = field_ring(M).zero ∧ "+
				"field_ring(M).zero = M.zero ∧ "+
				"«ktRing».carrier = «kt» ∧ "+
				"«kRing».carrier = k",
			By(
				Normalized,
				module_record.RestrictRingDef.At(ambient, kt),
				module_record.RestrictRingDef.At(ambient, k),
				field.FieldRingDef.At(fieldM)))
		scalars := a.Have(
			"k is a field under M's operations, its ring the restriction of M's to k",
			"field_on(restrict_field(M, k)) ∧ "+
				"field_ring(restrict_field(M, k)) = «kRing» ∧ "+
				"restrict_field(M, k).carrier = k ∧ "+
				"restrict_field(M, k).zero = M.zero",
			By(
				M,
				subfield,
				field.SubfieldFieldOn.At(fieldM, k),
				field.RestrictFieldDef.At(fieldM, k),
				field.RestrictFieldRing.At(fieldM, k)))
		kModule := a.Have(
			"k[t] is a module over k",
			"module_on(«kRing», restrict_module(regular_module(field_ring(M)), «kt»))",
			By(
				restricted,
				rings,
				module.RegularModuleOn.At(ktRing),
				module.ModuleRestrictScalars.At(
					ktRing,
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«ktRing»)"),
					k),
				module_record.RegularModuleRestrict.At(ambient, kt),
				module_record.RestrictRingTwice.At(ambient, kt, k),
				comm_ring.SubringRestrict.At(ambient, k, kt)))

		// h reads a member of k[t] as a polynomial in t over k.
		iso := a.Have(
			"evaluation at t is an isomorphism of k[X] onto k[t], t being transcendental over k",
			"ring_isomorphism(«kX», «ktRing», «evaluate»)",
			By(
				M,
				subfield,
				point,
				transcendental,
				algebraic_element.PolynomialImageEvaluationIsomorphism.At(fieldM, k, t)))
		h, hDef := a.LetAs[Fun[A, univariate]]("h", "inverse_on(«kX».carrier, «evaluate»)")
		lift := a.Have(
			"so its inverse h is a ring homomorphism of k[t] into k[X], keeping the constants",
			"ring_homomorphism(«ktRing», «kX», h) ∧ (∀a:A. a ∈ k ⇒ h(a) = «constant»(a))",
			By(
				hDef,
				iso,
				rings,
				point,
				field.FieldRingDef.At(fieldM),
				polynomial_evaluation.InverseLineLift.At(ambient, k, kt, t)))
		oneToOne := a.Have(
			"and h is one to one on k[t]",
			"injective_on(«ktRing».carrier, h)",
			By(
				hDef,
				iso,
				ring_homomorphism.IsomorphismInverse.At(kX, ktRing, evaluate),
				ring_homomorphism.RingIsomorphismDef.At(ktRing, kX, h)))
		undoes := a.Have(
			"h undoes evaluation at t on k[X], evaluation being one to one there",
			"∀p:(num → A). p ∈ «kX».carrier ⇒ h(«evaluate»(p)) = p",
			Derive(func(b *Argument) {
				p := b.FixAs[univariate]("p")
				inKX := b.Assume()
				b.Show(
					"the inverse on k[X] of evaluation, at a value of evaluation",
					By(
						hDef,
						iso,
						inKX,
						ring_homomorphism.RingIsomorphismDef.At(kX, ktRing, evaluate),
						functions.InverseOnLeft.At(b.TermAs[Set[univariate]]("«kX».carrier"), evaluate, p)))
			}))
		keepsZero := a.Have(
			"h keeps zero",
			"h(«ktRing».zero) = «kX».zero",
			By(lift, ring_homomorphism.MapZero.At(ktRing, kX, h)))
		coefficientZero := a.Have(
			"so every coefficient of h(0) is k's zero",
			"∀j:num. h(«ktRing».zero, j) = «kRing».zero",
			a.ForEach(func(j *Expr[Nat]) Action {
				return By(
					keepsZero,
					polynomial.PolynomialRingDef.At(kRing),
					vec_space.VecZeroDef.At(a.TermAs[A]("«kRing».zero"), j))
			}))

		// The coefficients of P are polynomials in t of degree at most c.
		polynomialP := a.Have(
			"P is a polynomial over k[t]",
			"P ∈ polynomial_algebra(«ktRing», {i:num | i ≤ n})",
			By(form, homogeneous_polynomial.FormPolynomial.At(ktRing, n, d, P)))
		carried := a.Have(
			"carried along h, P is a form of degree d over k[X]",
			"homogeneous_polynomial(«kX», n, d, λm:(num → num). h(P(m)))",
			By(lift, form, homogeneous_polynomial.CarriedForm.At(ktRing, kX, h, n, d, P)))
		inT := a.Have(
			"read in t, P is a polynomial over the polynomials over k in its variables",
			"«coefficientsP» ∈ polynomial_ring(«kVariables»).carrier",
			By(
				kModule,
				polynomialP,
				rings,
				lift,
				polynomial_encoding.ParameterCoefficientFamily.At(ambient, k, kt, h, variables, P)))
		c, vanishing := a.ObtainAs[Nat](
			"so its coefficients in t vanish from some c on",
			"∃c:num. ∀j:num. c ≤ j ⇒ ∀m:(num → num). h(P(m), j) = «kRing».zero",
			By(
				inT,
				polynomial.PolynomialRingDef.At(kVariables),
				polynomial.DegreeVec.At(
					a.TermAs[Fun[monomial, A]]("«kVariables».zero"),
					a.TermAs[Set[Fun[monomial, A]]]("«kVariables».carrier"),
					a.TermAs[Fun[Nat, Fun[monomial, A]]]("«coefficientsP»")),
				vec_space.VecDef,
				polynomial_algebra.PolynomialAlgebraRingDef.At(kRing, variables),
				function_module.FunZeroDef),
			Named("c"))
		coefficientDegrees := a.Have(
			"so each coefficient h(P(m)) has degree at most c",
			"∀m:(num → num). polynomial_degree(«kRing».zero, h(P(m))) ≤ c",
			Derive(func(b *Argument) {
				b.FixAs[monomial]("m")
				hPm := b.TermAs[univariate]("h(P(m))")
				vanishes := b.Have(
					"h(P(m)) vanishes from c on",
					"vec⟨suc(c)⟩(«kRing».zero, h(P(m)))",
					Simp(Fwd(vec_space.VecDef)),
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						past := e.Assume()
						from := e.Have(
							"j is c or later",
							"c ≤ j",
							ByArith(past))
						e.Show(
							"where the coefficients of P vanish",
							By(vanishing.At(j), from))
					}))
				b.Show(
					"so its degree is at most c",
					By(vanishes, polynomial.DegreeLeast.At(b.TermAs[A]("«kRing».zero"), hPm, c)))
			}))

		// Substitute polynomials in t of degree at most c, the bound on the coefficients of P:
		// their (n + 1)(c + 1) coefficients are the unknowns, the j-th coefficient of the
		// i-th polynomial at the address i·(c + 1) + j, from 0 to N.
		N, NDef := a.LetAs[Nat]("N", "n * (c + 1) + c")
		columns := a.Have(
			"there are c + 1 > 0 columns of unknowns",
			"0 < c + 1",
			ByArith())
		inRange := a.Have(
			"the address i·(c + 1) + j of a row i up to n and a column j up to c is at most N",
			"∀i j:num. i ≤ n ∧ j < c + 1 ⇒ i * (c + 1) + j ≤ N",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				bounds := b.Assume()
				b.Show(
					"i·(c + 1) is at most n·(c + 1), and j at most c",
					ByArith(bounds, NDef))
			}))
		covered := a.Have(
			"every number up to N is the address of a row up to n and a column up to c",
			"∀u:num. u ≤ N ⇒ ∃i j:num. i ≤ n ∧ j < c + 1 ∧ i * (c + 1) + j = u",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				bound := b.Assume()
				q, r, split := b.Obtain2As[Nat, Nat](
					"divide u by c + 1",
					"∃q r:num. u = q * (c + 1) + r ∧ r < c + 1",
					ByArith(nat_div_mod.DivModExist.At(u, b.TermAs[Nat]("c + 1"))),
					Named("q", "r"))
				below := b.Have(
					"q·(c + 1) ≤ u ≤ N is below (n + 1)·(c + 1)",
					"(c + 1) * q < (c + 1) * (n + 1)",
					ByArith(split, bound, NDef))
				b.Show(
					"so q is at most n, and the quotient and the remainder address u",
					Witness(q),
					Witness(r),
					ByArith(below, split))
			}))
		_, numbering := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"number the unknowns by their addresses, σ(i, j) the j-th coefficient of the i-th polynomial",
			"∃σ:(num → num → num). "+
				"    (∀i j:num. i ≤ n ∧ j < c + 1 ⇒ σ(i, j) ≤ N) ∧ "+
				"    (∀u:num. u ≤ N ⇒ ∃i j:num. i ≤ n ∧ j < c + 1 ∧ σ(i, j) = u)",
			Witness(a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λj:num. i * (c + 1) + j")),
			By(inRange, covered),
			Named("σ"))
		slots := a.Conjuncts(
			numbering,
			"σ(i, j) is an unknown",
			"every unknown is some σ(i, j)")
		count := a.Have(
			"there are more unknowns than coefficients up to degree c + d·c: c + d·c + 1 ≤ N, as 0 < d ≤ n",
			"c + d * c + 1 ≤ N",
			ByArith(NDef, positive, few))

		// Substitute for the i-th variable the linear form Σ_{j ≤ c} X_{σ(i, j)}·tʲ.
		powers := a.Have(
			"the powers of t lie in k[t]",
			"∀j:num. «power»(j) ∈ «ktRing».carrier",
			a.ForEach(func(j *Expr[Nat]) Action {
				return By(
					restricted,
					rings,
					records,
					module_record.RestrictRingDef.At(ambient, kt),
					comm_ring.MulMonoidOn.At(ktRing),
					At(
						comm_monoid.PowIn,
						a.TermAs[Set[A]]("«ktRing».carrier"),
						a.TermAs[Op[A]]("«ktRing».mul"),
						a.TermAs[A]("«ktRing».one"),
						t,
						j))
			}))
		linearForms := a.Have(
			"for each i ≤ n, Σ_{j ≤ c} X_{σ(i, j)}·tʲ is a linear form in the unknowns over k[t]",
			"∀i:num. i ∈ {i:num | i ≤ n} ⇒ ∃p:((num → num) → A). «linearForm»(i, p)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				row := b.Assume()
				entries := b.Have(
					"its terms have unknowns up to N and coefficients in k[t]",
					"∀j:num. j ∈ {j:num | j < c + 1} ⇒ σ(i, j) ≤ N ∧ «power»(j) ∈ «ktRing».carrier",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						column := e.Assume()
						e.Show(
							"σ(i, j) is an unknown, tʲ a member of k[t]",
							BySets(slots[0].At(i, j), powers.At(j), row, column))
					}))
				b.Show(
					"a linear form with these terms",
					By(
						entries,
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("c + 1")),
						restricted,
						homogeneous_polynomial.LinearForm.At(
							ktRing,
							N,
							b.TermAs[Set[Nat]]("{j:num | j < c + 1}"),
							b.TermAs[Fun[Nat, Nat]]("σ(i)"),
							b.TermAs[Fun[Nat, A]]("«power»"))))
			}))
		F, chosen := a.ObtainAs[Fun2[Nat, monomial, A]](
			"choose them, F(i) for the i-th variable",
			"∃F:(num → (num → num) → A). ∀i:num. i ∈ {i:num | i ≤ n} ⇒ «linearForm»(i, F(i))",
			By(
				linearForms,
				functions.ChooseOn.At(
					a.TermAs[Fun2[Nat, Fun[monomial, A], Bool]]("«linearForm»"),
					variables)),
			Named("F"))
		linearDegrees := a.Have(
			"each F(i) is a form of degree one in the unknowns",
			"∀i:num. i ≤ n ⇒ homogeneous_polynomial(«ktRing», N, 1, F(i))",
			BySets(Normalized, chosen))
		linearPolynomials := a.Have(
			"so a polynomial in the unknowns",
			"∀i:num. i ≤ n ⇒ F(i) ∈ «unknowns».carrier",
			By(linearDegrees, At(homogeneous_polynomial.FormPolynomial, ktRing, N, a.TermAs[Nat]("1"))))
		G, GDef := a.LetAs[Fun[monomial, A]](
			"G",
			"polynomial_algebra_eval(«ktRing», «unknowns», polynomial_algebra_const(«ktRing»), F, P)")
		composed := a.Have(
			"G, P with each variable replaced by F(i), is a form of degree d in the unknowns",
			"homogeneous_polynomial(«ktRing», N, d, G)",
			By(
				linearDegrees,
				GDef,
				restricted,
				form,
				homogeneous_polynomial.FormComposition.At(ktRing, n, N, d, a.TermAs[Nat]("1"), P, F),
				nat_arith.MulOne,
				nat_arith.MulSym))
		GPolynomial := a.Have(
			"so a polynomial in the unknowns",
			"G ∈ polynomial_algebra(«ktRing», {u:num | u ≤ N})",
			By(composed, homogeneous_polynomial.FormPolynomial.At(ktRing, N, d, G)))

		// The coefficients H(j) of G in t are forms of degree d over k.
		H, HDef := a.LetAs[Fun2[Nat, monomial, A]]("H", "λj:num. λm:(num → num). h(G(m), j)")
		unknownSet := a.TermAs[Set[Nat]]("{u:num | u ≤ N}")
		kUnknowns := a.TermAs[RingOps[Fun[monomial, A]]]("«kUnknowns»")
		coefficients := a.Conjuncts(
			a.Have(
				"read in t, G is a polynomial H over the polynomials over "+
					"k, H(j) at a point of k the coefficient of tʲ in G's value",
				"H ∈ polynomial_ring(«kUnknowns»).carrier ∧ "+
					"(∀x:(num → A). ∀j:num. "+
					"    (∀u:num. u ≤ N ⇒ x(u) ∈ k) ⇒ "+
					"    polynomial_value(«kRing», H(j), x) = h(polynomial_value(«ktRing», G, x), j))",
				HDef.Rw(),
				By(
					kModule,
					GPolynomial,
					rings,
					lift,
					polynomial_encoding.ParameterCoefficientFamily.At(ambient, k, kt, h, unknownSet, G))),
			"G read in t is a polynomial over the polynomials over k",
			"the value of its coefficient H(j) is the coefficient of tʲ in that of G")
		coefficientForms := a.Have(
			"each H(j) is a form of degree d over k, taking the coefficient of tʲ keeping zero",
			"∀j:num. homogeneous_polynomial(«kRing», N, d, H(j))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inK := b.Have(
					"its coefficients lie in k",
					"∀m:(num → num). H(j, m) ∈ «kRing».carrier",
					By(
						coefficients[0],
						polynomial.PolynomialRingDef.At(kUnknowns),
						polynomial.CoefficientIn.At(
							b.TermAs[Fun[monomial, A]]("«kUnknowns».zero"),
							b.TermAs[Set[Fun[monomial, A]]]("«kUnknowns».carrier"),
							H,
							j),
						polynomial_algebra.PolynomialAlgebraRingDef.At(kRing, unknownSet),
						polynomial_algebra.PolynomialAlgebraMember.At(
							kRing, unknownSet, b.TermAs[Fun[monomial, A]]("H(j)"))))
				b.Show(
					"the coefficient of tʲ sends zero to zero",
					By(
						inK,
						HDef,
						coefficientZero.At(j),
						composed,
						homogeneous_polynomial.FormCoefficientMap.At(
							ktRing,
							kRing,
							b.TermAs[Fun[A, A]]("λb:A. h(b, j)"),
							N,
							d,
							G)))
			}))
		degreeD := a.Have(
			"the forms H(j) below c + d·c + 1 have the positive degree d over the field k",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < c + d * c + 1",
				},
				Conclusion: "∃e:num. 0 < e ∧ homogeneous_polynomial(field_ring(restrict_field(M, k)), N, e, H(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Assume()
				b.Take(d)
				b.Show(
					"H(j) is a form of degree d",
					By(Normalized, coefficientForms.At(j), positive, scalars))
			}))
		commonZero := a.Have(
			"by FormsCommonZero over the field k, the c + d·c + 1 forms H(j) "+
				"in the N + 1 unknowns have a common zero with a nonzero coordinate",
			"∃w:(num → A). "+
				"    (∀u:num. u ≤ N ⇒ w(u) ∈ restrict_field(M, k).carrier) ∧ "+
				"    (∃u:num. u ≤ N ∧ w(u) ≠ restrict_field(M, k).zero) ∧ "+
				"    (∀j:num. "+
				"        j < c + d * c + 1 ⇒ "+
				"        polynomial_value(field_ring(restrict_field(M, k)), H(j), w) = restrict_field(M, k).zero)",
			By(
				count,
				degreeD,
				scalars,
				closed,
				FormsCommonZero.At(
					a.TermAs[FieldOps[A]]("restrict_field(M, k)"),
					N,
					a.TermAs[Nat]("c + d * c + 1"),
					H)))
		w, common := a.ObtainAs[Fun[Nat, A]](
			"call it w, a point of k",
			"∃w:(num → A). "+
				"    (∀u:num. u ≤ N ⇒ w(u) ∈ k) ∧ "+
				"    (∃u:num. u ≤ N ∧ w(u) ≠ M.zero) ∧ "+
				"    (∀j:num. j < c + d * c + 1 ⇒ polynomial_value(«kRing», H(j), w) = M.zero)",
			By(Normalized, scalars, commonZero),
			Named("w"))
		zero := a.Conjuncts(
			common,
			"w is a point of k",
			"with a nonzero coordinate",
			"at which the H(j) below c + d·c + 1 vanish")
		wInKt := a.Have(
			"w is a point of k[t]",
			"∀u:num. u ≤ N ⇒ w(u) ∈ «ktRing».carrier",
			BySets(zero[0], rings))

		// The point: Y(i), the value of F(i) at w, is the polynomial Z(i) in t.
		_, ZDef := a.LetAs[Fun2[Nat, Nat, A]](
			"Z",
			"λi:num. λj:num. COND(j < c + 1, w(σ(i, j)), «kRing».zero)")
		Y, YDef := a.LetAs[Fun[Nat, A]]("Y", "λi:num. polynomial_value(«ktRing», F(i), w)")
		entries := a.Have(
			"the coefficients of Z(i) up to c are the w(σ(i, j))",
			"∀i j:num. j < c + 1 ⇒ Z(i, j) = w(σ(i, j))",
			By(ZDef))
		ZVanishes := a.Have(
			"Z(i) vanishes from c + 1 on",
			"∀i:num. vec⟨c + 1⟩(«kRing».zero, Z(i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"its coefficients from c + 1 on are k's zero",
					By(
						ZDef,
						At(
							vec_space.VecDef,
							b.TermAs[A]("«kRing».zero"),
							b.TermAs[Nat]("c + 1"),
							b.TermAs[univariate]("Z(i)")),
						nat_order.NotLessThan))
			}))
		ZPolynomials := a.Have(
			"each Z(i) is a polynomial over k of degree at most c",
			"∀i:num. i ≤ n ⇒ Z(i) ∈ «kX».carrier ∧ polynomial_degree(«kRing».zero, Z(i)) ≤ c",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				row := b.Assume()
				inK := b.Have(
					"its coefficients up to c lie in k",
					"∀j:num. j < c + 1 ⇒ w(σ(i, j)) ∈ «kRing».carrier",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						column := e.Assume()
						e.Show(
							"σ(i, j) is an unknown",
							By(row, column, slots[0].At(i, j), zero[0].At(e.TermAs[Nat]("σ(i, j)")), records))
					}))
				truncated := b.Have(
					"Z(i) cuts the sequence of the w(σ(i, j)) off below c "+
						"+ 1, so it is a polynomial over k of degree below c + 1",
					"polynomial_over(«kRing».zero, «kRing».carrier, Z(i)) ∧ "+
						"polynomial_degree(«kRing».zero, Z(i)) < c + 1",
					By(
						inK,
						ZDef,
						restricted,
						columns,
						comm_ring.ZeroIn.At(kRing),
						polynomial.TruncateBelow.At(
							b.TermAs[A]("«kRing».zero"),
							b.TermAs[Set[A]]("«kRing».carrier"),
							b.TermAs[univariate]("λj:num. w(σ(i, j))"),
							b.TermAs[Nat]("c + 1"))))
				b.Show(
					"a member of k[X] of degree at most c",
					ByArith(truncated, polynomial.PolynomialRingDef.At(kRing)))
			}))
		wInUnknowns := a.Have(
			"w is a point of k[t] at the unknowns",
			"∀u:num. u ∈ {u:num | u ≤ N} ⇒ w(u) ∈ «ktRing».carrier",
			BySets(Normalized, wInKt))
		YInKt := a.Have(
			"each Y(i) lies in k[t]",
			"∀i:num. i ≤ n ⇒ Y(i) ∈ «ktRing».carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				row := b.Assume()
				b.Show(
					"the value of a polynomial over k[t] at a point of k[t]",
					By(
						YDef,
						row,
						wInUnknowns,
						linearPolynomials.At(i),
						restricted,
						polynomial_encoding.PolynomialValueDef.At(ktRing, b.TermAs[Fun[monomial, A]]("F(i)"), w),
						ring_homomorphism.RingHomIdentity.At(ktRing),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalIn.At(
							ktRing,
							ktRing,
							b.TermAs[Fun[A, A]]("λa:A. a"),
							w,
							b.TermAs[Set[Nat]]("{u:num | u ≤ N}"),
							b.TermAs[Fun[monomial, A]]("F(i)"))))
			}))
		YInRows := a.Have(
			"each Y(i) with i a variable lies in k[t]",
			"∀i:num. i ∈ {i:num | i ≤ n} ⇒ Y(i) ∈ «ktRing».carrier",
			BySets(Normalized, YInKt))
		readBack := a.Have(
			"h reads Y(i) back as Z(i): Y(i) is Σ_{j ≤ c} w(σ(i, j))·tʲ, the value of Z(i) at t",
			"∀i:num. i ≤ n ⇒ h(Y(i)) = Z(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				row := b.Assume()
				Zi := b.TermAs[univariate]("Z(i)")
				ZiIn := b.Have(
					"Z(i) is a polynomial over k vanishing from c + 1 on",
					"Z(i) ∈ «kX».carrier ∧ vec⟨c + 1⟩(field_ring(M).zero, Z(i))",
					By(ZPolynomials.At(i), ZVanishes.At(i), row, records))
				ZiOverM := b.Have(
					"so a polynomial over M, and t is a point of M",
					"polynomial_over(field_ring(M).zero, field_ring(M).carrier, Z(i)) ∧ t ∈ field_ring(M).carrier",
					BySets(
						Normalized,
						Broadcast,
						ZiIn,
						rings,
						polynomial.PolynomialOverMono.At(
							b.TermAs[A]("field_ring(M).zero"),
							k,
							b.TermAs[Set[A]]("field_ring(M).carrier"),
							Zi),
						comm_ring.SubringSubset.At(ambient, k),
						comm_ring.SubringSubset.At(ambient, kt)))
				atT := b.Have(
					"the value of Z(i) at t is Σ_{j ≤ c} Z(i, j)·tʲ",
					"«evaluate»(Z(i)) = "+
						"module_sum(field_ring(M).add, "+
						"    field_ring(M).zero, "+
						"    {j:num | j < c + 1}, "+
						"    λj:num. field_ring(M).mul(Z(i, j), «power»(j)))",
					By(
						rings,
						ZiOverM,
						ZiIn,
						At(polynomial_evaluation.EvalBelow, ambient, b.TermAs[Nat]("c + 1"), Zi, t)))
				rowIn := b.Have(
					"i is a variable",
					"i ∈ {i:num | i ≤ n}",
					BySets(Normalized, row))
				value := b.Have(
					"Y(i) is Σ_{j ≤ c} w(σ(i, j))·tʲ, F(i) being that linear form",
					"Y(i) = "+
						"module_sum(«ktRing».add, "+
						"    «ktRing».zero, "+
						"    {j:num | j < c + 1}, "+
						"    λj:num. «ktRing».mul(w(σ(i, j)), «power»(j)))",
					By(YDef, rowIn, wInKt, chosen.At(i)))
				columnEntries := b.Have(
					"in the columns the coefficients of Z(i) are the w(σ(i, j))",
					"∀j:num. j ∈ {j:num | j < c + 1} ⇒ Z(i, j) = w(σ(i, j))",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						column := e.Assume()
						e.Show(
							"a column below c + 1",
							BySets(Normalized, entries.At(i, j), column))
					}))
				same := b.Have(
					"so the two sums agree term by term",
					"module_sum(field_ring(M).add, "+
						"    field_ring(M).zero, "+
						"    {j:num | j < c + 1}, "+
						"    λj:num. field_ring(M).mul(Z(i, j), «power»(j))) = "+
						"module_sum(«ktRing».add, "+
						"    «ktRing».zero, "+
						"    {j:num | j < c + 1}, "+
						"    λj:num. «ktRing».mul(w(σ(i, j)), «power»(j)))",
					By(
						columnEntries,
						module_record.RestrictRingDef.At(ambient, kt),
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("field_ring(M).add"),
							b.TermAs[A]("field_ring(M).zero"),
							b.TermAs[Set[Nat]]("{j:num | j < c + 1}"),
							b.TermAs[Fun[Nat, A]]("λj:num. field_ring(M).mul(Z(i, j), «power»(j))"),
							b.TermAs[Fun[Nat, A]]("λj:num. field_ring(M).mul(w(σ(i, j)), «power»(j))"))))
				b.Show(
					"h undoes evaluation at t",
					By(undoes.At(Zi), value, same, atT, ZiIn))
			}))
		substituted := a.Have(
			"each h(Y(i)) = Z(i) is a polynomial over k of degree at most c",
			"∀i:num. i ≤ n ⇒ h(Y(i)) ∈ «kX».carrier ∧ polynomial_degree(«kRing».zero, h(Y(i))) ≤ c",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				row := b.Assume()
				b.Show(
					"by the bounds on Z(i)",
					By(Normalized, row, readBack.At(i), ZPolynomials.At(i)))
			}))
		substitutedRows := a.Have(
			"each h(Y(i)) with i a variable lies in k[X]",
			"∀i:num. i ∈ {i:num | i ≤ n} ⇒ h(Y(i)) ∈ «kX».carrier",
			BySets(Normalized, substituted))

		// The value V of P at Y.
		V, VDef := a.LetAs[A]("V", "polynomial_value(«ktRing», P, Y)")
		composedValue := a.Have(
			"V is the value of G at w, each Y(i) being the value of F(i) at w",
			"polynomial_value(«ktRing», G, w) = V",
			VDef.Rw(),
			YDef.Rw(),
			GDef.Rw(),
			Simp(Fwd(polynomial_encoding.PolynomialValueDef)),
			BySets(
				restricted,
				linearPolynomials,
				wInKt,
				polynomialP,
				polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution.At(
					ktRing, variables, unknownSet, P, F, w)))
		VInKt := a.Have(
			"V lies in k[t]",
			"V ∈ «ktRing».carrier",
			By(
				YInRows,
				VDef,
				polynomialP,
				restricted,
				polynomial_encoding.PolynomialValueDef.At(ktRing, P, Y),
				polynomial_algebra_evaluation.PolynomialAlgebraEvalIn.At(
					ktRing,
					ktRing,
					a.TermAs[Fun[A, A]]("λa:A. a"),
					Y,
					variables,
					P),
				ring_homomorphism.RingHomIdentity.At(ktRing)))
		asEvaluation := a.Have(
			"V is the evaluation of P at Y with the identity on the coefficients",
			"V = polynomial_algebra_eval(«ktRing», «ktRing», λa:A. a, Y, P)",
			By(VDef, polynomial_encoding.PolynomialValueDef.At(ktRing, P, Y)))
		natural := a.Have(
			"evaluation commutes with h",
			"h(polynomial_algebra_eval(«ktRing», «ktRing», λa:A. a, Y, P)) = "+
				"polynomial_algebra_eval(«ktRing», «kX», h, λi:num. h(Y(i)), P)",
			By(
				YInRows,
				polynomialP,
				restricted,
				lift,
				polynomial_algebra_evaluation.PolynomialAlgebraEvalNatural.At(
					ktRing,
					ktRing,
					kX,
					a.TermAs[Fun[A, A]]("λa:A. a"),
					h,
					h,
					variables,
					Y,
					P),
				ring_homomorphism.RingHomIdentity.At(ktRing)))
		carriedValue := a.Have(
			"so h(V) is the value of the carried form at the h(Y(i))",
			"h(V) = polynomial_value(«kX», λm:(num → num). h(P(m)), λi:num. h(Y(i)))",
			By(
				asEvaluation,
				natural,
				substitutedRows,
				polynomialP,
				lift,
				polynomial_encoding.PolynomialValueDef.At(
					kX,
					a.TermAs[Fun2[monomial, Nat, A]]("λm:(num → num). h(P(m))"),
					a.TermAs[Fun2[Nat, Nat, A]]("λi:num. h(Y(i))")),
				polynomial_algebra_evaluation.PolynomialAlgebraEvalMapCoefficients.At(
					ktRing,
					kX,
					h,
					variables,
					a.TermAs[Fun2[Nat, Nat, A]]("λi:num. h(Y(i))"),
					P)))
		below := a.Have(
			"the coefficients of h(V) below c + d·c + 1 vanish, by the choice of w",
			"∀j:num. j < c + d * c + 1 ⇒ h(V, j) = «kRing».zero",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				low := b.Assume()
				b.Show(
					"the coefficient of tʲ in h(V) is H(j) at w",
					By(Normalized, coefficients[1].At(w, j), zero[2].At(j), zero[0], low, composedValue, records))
			}))
		degree := a.Have(
			"h(V) has degree at most c + d·c, a form of degree d with coefficients "+
				"of degree at most c evaluated at polynomials of degree at most c",
			"polynomial_degree(«kRing».zero, h(V)) ≤ c + d * c",
			By(
				restricted,
				carried,
				coefficientDegrees,
				substituted,
				carriedValue,
				homogeneous_polynomial.FormValueDegree.At(
					kRing,
					n,
					d,
					c,
					c,
					a.TermAs[Fun2[monomial, Nat, A]]("λm:(num → num). h(P(m))"),
					a.TermAs[Fun2[Nat, Nat, A]]("λi:num. h(Y(i))"))))
		above := a.Have(
			"so its coefficients past c + d·c vanish",
			"∀j:num. c + d * c < j ⇒ h(V, j) = «kRing».zero",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				high := b.Assume()
				hV := b.TermAs[univariate]("h(V)")
				inKX := b.Have(
					"h(V) is a polynomial over k",
					"polynomial_over(«kRing».zero, «kRing».carrier, h(V))",
					By(
						VInKt,
						lift,
						polynomial.PolynomialRingDef.At(kRing),
						ring_homomorphism.MapIn.At(ktRing, kX, h, V)))
				past := b.Have(
					"j lies past the degree of h(V)",
					"suc(polynomial_degree(«kRing».zero, h(V))) ≤ j",
					ByArith(degree, high))
				b.Show(
					"a polynomial vanishes past its degree",
					By(
						inKX,
						past,
						polynomial.DegreeVec.At(b.TermAs[A]("«kRing».zero"), b.TermAs[Set[A]]("«kRing».carrier"), hV),
						At(
							vec_space.VecDef,
							b.TermAs[A]("«kRing».zero"),
							b.TermAs[Nat]("suc(polynomial_degree(«kRing».zero, h(V)))"),
							hV)))
			}))
		vanishes := a.Have(
			"so V is zero, h being one to one on k[t]",
			"V = M.zero",
			Derive(func(b *Argument) {
				everywhere := b.Have(
					"every coefficient of h(V) vanishes",
					"h(V) = «kX».zero",
					Derive(func(e *Argument) {
						e.Do(Funext())
						j := e.FixAs[Nat]("j")
						split := e.Have(
							"j is below c + d·c + 1 or past c + d·c",
							"j < c + d * c + 1 ∨ c + d * c < j",
							ByArith())
						e.Show(
							"either way",
							By(split, below.At(j), above.At(j), keepsZero, coefficientZero.At(j)))
					}))
				b.Show(
					"h(V) = 0 forces V = 0",
					By(
						everywhere,
						VInKt,
						records,
						lift,
						oneToOne,
						ring_homomorphism.ZeroIffImageZero.At(ktRing, kX, h, V)))
			}))
		nontrivial := a.Have(
			"some Y(i) is not zero: w(u) ≠ 0 is a coefficient σ(i, j) of Z(i), and h reads Y(i) as Z(i)",
			"∃i:num. i ≤ n ∧ Y(i) ≠ M.zero",
			Derive(func(b *Argument) {
				u, nonzeroAt := b.UnpackAs[Nat](zero[1], "u")
				i, j, pair := b.Obtain2As[Nat, Nat](
					"u is the unknown σ(i, j)",
					"∃i j:num. i ≤ n ∧ j < c + 1 ∧ σ(i, j) = u",
					By(nonzeroAt, slots[1].At(u)),
					Named("i", "j"))
				b.Take(i)
				b.Show(
					"the j-th coefficient of Z(i) is w(u) ≠ 0, so Y(i) ≠ 0",
					By(entries.At(i, j), coefficientZero.At(j), readBack.At(i), nonzeroAt, pair, records))
			}))
		a.Take(Y)
		a.Show(
			"Y is a zero of P in k[t] with a nonzero coordinate",
			By(Normalized, YInKt, nontrivial, vanishes, VDef, records))
	}),
})}

// TsenTheorem — Tsen's theorem: the rational functions in one variable over an
// algebraically closed field are quasi-algebraically closed. A form over k(t)
// times a nonzero common denominator c ∈ k[t] of its coefficients
// (homogeneous_polynomial.FormCommonDenominator) is a form over k[t], whose
// nontrivial zero in k[t] (PolynomialRingFormZero) is a zero of the form, c
// being nonzero (polynomial_encoding.PolynomialMultipleZeros).
var TsenTheorem = tsenTheoremThm{family.Add(registry.ProofEntry{
	Name: "TsenTheorem",
	Key:  "prop_ad9e845e09ba4eec",
	Reading: "The subfield k is algebraically closed as a field of its own, and t is " +
		"transcendental over it; the ambient field M is only where k(t) is taken, as field_adjoin(M, " +
		"k, {t}), and need not be algebraically closed. For t algebraic over k the field is k itself " +
		"and the conclusion holds too, by FormsCommonZero at one form; the route here reads the " +
		"coefficients of a member of k[t] as a polynomial in t, which needs t transcendental.",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(M, k)",
			"algebraically_closed_field(restrict_field(M, k))",
			"t ∈ M.carrier",
			"¬algebraic_over(M, k, t)",
		},
		Conclusion: "quasi_closed_field(restrict_field(M, field_adjoin(M, k, {t})))",
		Abbrev: Abbrev{
			{Name: "kt", Text: "polynomial_image(field_ring(M), k, t)"},
			{Name: "ktRing", Text: "restrict_ring(field_ring(M), «kt»)"},
			{Name: "rationals", Text: "restrict_field(M, field_adjoin(M, k, {t}))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		t *Expr[A],
		subfield, closed, point, transcendental Fact,
	) {
		fieldM := a.TermAs[FieldOps[A]]("M")
		ambient := a.TermAs[RingOps[A]]("field_ring(M)")
		K := a.TermAs[Set[A]]("field_adjoin(M, k, {t})")
		kt := a.TermAs[Set[A]]("«kt»")
		ktRing := a.TermAs[RingOps[A]]("«ktRing»")
		rationals := a.TermAs[FieldOps[A]]("«rationals»")
		adjoined := a.Have(
			"k(t) is a subfield of M, a field under M's operations",
			"subfield(M, field_adjoin(M, k, {t})) ∧ field_on(«rationals»)",
			BySets(
				Normalized,
				Broadcast,
				M,
				point,
				subfield,
				field.SubfieldSubset.At(fieldM, k),
				algebraic_element.AdjoinSubfield.At(fieldM, k, a.TermAs[Set[A]]("{t}")),
				field.SubfieldFieldOn.At(fieldM, K)))
		between := a.Have(
			"k[t] is a subring of M inside k(t)",
			"subring(field_ring(M), «kt») ∧ «kt» ⊆ field_adjoin(M, k, {t})",
			By(M, point, subfield, algebraic_element.PolynomialImageRing.At(fieldM, k, t)))
		rationalRecord := a.Have(
			"k(t) has carrier k(t) and M's zero and product",
			"«rationals».carrier = field_adjoin(M, k, {t}) ∧ "+
				"«rationals».zero = M.zero ∧ "+
				"«rationals».mul = M.mul",
			By(field.RestrictFieldDef.At(fieldM, K)))
		fractionField := a.Have(
			"k(t) is the fraction field of k[t]",
			"fraction_field_carrier(restrict_ring(field_ring(M), field_adjoin(M, k, {t})), «kt»)",
			By(M, subfield, point, integral_element.RationalFunctionsFractionField.At(fieldM, k, t)))
		twice := a.Have(
			"inside k(t) the restriction to k[t] is the ring k[t]",
			"restrict_ring(field_ring(«rationals»), «kt») = «ktRing»",
			By(field.RestrictFieldRing.At(fieldM, K), module_record.RestrictRingTwice.At(ambient, K, kt)))
		a.Show(
			"every form over k(t) in more variables than its degree has a nontrivial zero",
			Simp(Fwd(QuasiClosedFieldDef)),
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				d := b.FixAs[Nat]("d")
				P := b.FixAs[Fun[Fun[Nat, Nat], A]]("P")
				given := b.Assume()
				variables := b.TermAs[Set[Nat]]("{i:num | i ≤ n}")
				parts := b.Conjuncts(
					given,
					"d is positive",
					"and at most n",
					"P is a form of degree d over k(t)")
				overK := b.Have(
					"P is a form over the restriction of M's ring to k(t)",
					"homogeneous_polynomial(restrict_ring(field_ring(M), field_adjoin(M, k, {t})), n, d, P)",
					By(parts[2], field.RestrictFieldRing.At(fieldM, K)))
				c, cleared := b.ObtainAs[A](
					"clear the denominators: a nonzero c ∈ k[t] makes c·P a form over k[t]",
					"∃c:A. c ∈ «kt» ∧ c ≠ M.zero ∧ homogeneous_polynomial(«ktRing», n, d, λm:(num → num). c * P(m))",
					By(
						M,
						adjoined,
						between,
						fractionField,
						overK,
						homogeneous_polynomial.FormCommonDenominator.At(fieldM, K, kt, n, d, P)),
					Named("c"))
				y, solution := b.ObtainAs[Fun[Nat, A]](
					"k[t] has the property: c·P has a zero y in k[t] with a nonzero coordinate",
					"∃y:(num → A). "+
						"    (∀i:num. i ≤ n ⇒ y(i) ∈ «kt») ∧ "+
						"    (∃i:num. i ≤ n ∧ y(i) ≠ M.zero) ∧ "+
						"    polynomial_value(«ktRing», λm:(num → num). c * P(m), y) = M.zero",
					By(
						M,
						subfield,
						closed,
						point,
						transcendental,
						parts[0],
						parts[1],
						cleared,
						PolynomialRingFormZero.At(
							fieldM,
							k,
							t,
							n,
							d,
							b.TermAs[Fun[Fun[Nat, Nat], A]]("λm:(num → num). c * P(m)"))),
					Named("y"))
				b.Take(y)
				inside := b.Have(
					"c and k[t] lie in k(t)",
					"c ∈ «rationals».carrier ∧ «kt» ⊆ «rationals».carrier",
					BySets(between, cleared))
				rationalRing := b.TermAs[RingOps[A]]("field_ring(«rationals»)")
				scaled := b.TermAs[Fun[Fun[Nat, Nat], A]]("λm:(num → num). c * P(m)")
				scaledZero := b.Have(
					"read in k(t), c·P vanishes at y",
					"polynomial_value(field_ring(«rationals»), λm:(num → num). c * P(m), y) = M.zero",
					By(
						solution,
						twice,
						polynomial_encoding.PolynomialValueDef.At(ktRing, scaled, y),
						polynomial_encoding.PolynomialValueDef.At(rationalRing, scaled, y),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalRestrictTarget.At(
							ktRing, rationalRing, kt, b.TermAs[Fun[A, A]]("λa:A. a"), y, scaled),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalRestrictCoefficients.At(
							rationalRing, kt, rationalRing, b.TermAs[Fun[A, A]]("λa:A. a"), y, scaled)))
				value := b.Have(
					"so y is a zero of P, c being nonzero",
					"polynomial_value(field_ring(«rationals»), P, y) = M.zero",
					BySets(
						adjoined,
						inside,
						solution,
						scaledZero,
						parts[2],
						rationalRecord,
						cleared,
						field.FieldRingDef.At(rationals),
						integral_domain.FieldIntegralDomain.At(rationals),
						polynomial_encoding.PolynomialMultipleZeros.At(rationalRing, variables, P, c, y),
						homogeneous_polynomial.FormPolynomial.At(rationalRing, n, d, P)))
				b.Show(
					"y is a nontrivial zero of P in k(t)",
					BySets(value, between, solution))
			}))
	}),
})}
