package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/chart_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	rfc "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula_combinators"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// classPolynomial is a polynomial in the parameters with values in A.
type classPolynomial = Fun[Fun[Nat, Nat], A]

// ParametricClassEqualityDefinable — for regular points N(θ, b) whose chart
// ideals are spanned by polynomial values in the parameters θ and whose
// residues are polynomial in θ, equality of the classes of the products along
// two lists of one length is, for every θ of constants satisfying W, the
// existence of an extension ρ of θ past n satisfying a predicate D that reads
// ρ below some m and is defined over k by a ring formula. The class equality
// asks for coefficients, not all zero, on a finite basis of the sections of a
// bounded pole pair (PolePairSectionBasis) whose combination carries the
// charts of one product into those of the other (ProductClassInBasis); the
// coefficients become the parameters n, …, m − 1 (RelabelIntoSegment); the
// products of the chart ideals are spanned by polynomial values
// (ParametricSpanProduct), and the residue products are polynomial
// (FixedParameterFactors, ParameterFactorProduct) with admissible moduli
// (ProductModulus); and each inclusion, and the nonvanishing of a
// coordinate, is definable (ParametricChartIdealInclusion,
// DefinableNonzeroCoordinate).
var ParametricClassEqualityDefinable = parametricClassEqualityDefinableThm{family.Add(registry.ProofEntry{
	Name: "ParametricClassEqualityDefinable",
	Key:  "prop_bee49a8b5493aa44",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀B₀:set(B). " +
			"∀n x:num. " +
			"∀i j:list(B). " +
			"∀U V:(B → set(A)). " +
			"∀H G:(B → A → (num → num) → A). " +
			"∀N:((num → A) → B → prod(set(A), set(A))). " +
			"∀c d:(B → (num → num) → A). " +
			"∀W:((num → A) → bool).",
		Hypotheses: []string{
			"«wcDatum»",
			"list_length(i) = list_length(j)",
			"∀b:B. list_member(b, list_append(i, j)) ⇒ b ∈ B₀",
			"∀b:B. " +
				"    b ∈ B₀ ⇒ " +
				"    finite(U(b)) ∧ (∀z:A. z ∈ U(b) ⇒ H(b, z) ∈ polynomial_algebra(«wcRing»(A₀), «below»(n)))",
			"∀b:B. " +
				"    b ∈ B₀ ⇒ " +
				"    finite(V(b)) ∧ (∀z:A. z ∈ V(b) ⇒ G(b, z) ∈ polynomial_algebra(«wcRing»(A₁), «below»(n)))",
			"∀b:B. " +
				"    b ∈ B₀ ⇒ " +
				"    c(b) ∈ polynomial_algebra(«wcRing»(k), «below»(n)) ∧ " +
				"    d(b) ∈ polynomial_algebra(«wcRing»(k), «below»(n))",
			"∀θ:(num → A). ∀b:B. «constants»(θ) ∧ W(θ) ∧ b ∈ B₀ ⇒ «labelPoint»(θ, b)",
			"∀ρ τ:(num → A). «constants»(ρ) ∧ «constants»(τ) ∧ (∀a:num. a < n ⇒ ρ(a) = τ(a)) ⇒ (W(ρ) ⇔ W(τ))",
		},
		Conclusion: "∃m:num. ∃D:((num → A) → bool). " +
			"    n ≤ m ∧ " +
			"    (∀η:(num → A). " +
			"        «constants»(η) ∧ W(η) ⇒ " +
			"        (curve_pair_class(field_ring(L), «pointProduct»(η, i)) = " +
			"            curve_pair_class(field_ring(L), «pointProduct»(η, j)) ⇔ " +
			"            ∃ρ:(num → A). «constants»(ρ) ∧ (∀a:num. a < n ⇒ ρ(a) = η(a)) ∧ D(ρ))) ∧ " +
			"    (∀ρ τ:(num → A). " +
			"        «constants»(ρ) ∧ «constants»(τ) ∧ (∀a:num. a < m ⇒ ρ(a) = τ(a)) ⇒ " +
			"        (W(ρ) ∧ D(ρ) ⇔ W(τ) ∧ D(τ))) ∧ " +
			"    ring_definable(restrict_field(L, k), " +
			"        x + m, " +
			"        λρ:(num → A). W(«decoded»(m, ρ)), " +
			"        λρ:(num → A). D(«decoded»(m, ρ)))",
		Abbrev: Abbrev{
			// The variables below m, and a tuple of constants.
			{Name: "below", Text: "λm:num. {l:num | l < m}"},
			{Name: "constants", Text: "λθ:(num → A). ∀l:num. θ(l) ∈ k"},
			// The value at θ of a polynomial over k.
			{Name: "residue", Text: "λθ:(num → A). λp:((num → num) → A). polynomial_value(«wcRing»(k), p, θ)"},
			// N(θ, b) is a regular point with the residues and the chart generators of the label b at θ.
			{Name: "labelPoint", Text: "λθ:(num → A). λb:B. " +
				"    «wdPoint»(N(θ, b)) ∧ " +
				"    «residue»(θ, c(b)) ∈ k ∧ " +
				"    «residue»(θ, d(b)) ∈ k ∧ " +
				"    L.sub(t, «residue»(θ, c(b))) ∈ fst(N(θ, b)) ∧ " +
				"    L.sub(L.inv(t), «residue»(θ, d(b))) ∈ snd(N(θ, b)) ∧ " +
				"    fst(N(θ, b)) = " +
				"    ideal_span(«wcRing»(A₀), image(λz:A. polynomial_value(«wcRing»(A₀), H(b, z), θ), U(b))) ∧ " +
				"    snd(N(θ, b)) = " +
				"    ideal_span(«wcRing»(A₁), image(λz:A. polynomial_value(«wcRing»(A₁), G(b, z), θ), V(b)))"},
			// The product of the points along a list, at θ.
			{Name: "pointProduct", Text: "λθ:(num → A). λw:list(B). " +
				"    list_monoid_product(«wdMul», (A₀, A₁), list_map(N(θ), w))"},
			// The tuple an environment decodes to, of the first m variables from x.
			{Name: "decoded", Text: "λm:num. λρ:(num → A). decode_tuple(«wcRing»(k), m, x, ρ)"},
			// inv(t)² to the length of i, the weight of the sections the class comparison reads.
			{Name: "weight", Text: "monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(i))"},
			// The value at θ of a polynomial over a chart, and the span of the values of a set of them.
			{Name: "value", Text: "λS:set(A). λθ:(num → A). λp:((num → num) → A). " +
				"    polynomial_value(«wcRing»(S), p, θ)"},
			{Name: "span", Text: "λS:set(A). λθ:(num → A). λZ:set((num → num) → A). " +
				"    ideal_span(«wcRing»(S), image(λp:((num → num) → A). polynomial_value(«wcRing»(S), p, θ), Z))"},
			// The inclusion the comparison tests in a chart: u times the span of Y inside v times the span of Z.
			{Name: "chartTest", Text: "λS:set(A). " +
				"λθ:(num → A). " +
				"λu:((num → num) → A). " +
				"λv:((num → num) → A). " +
				"λY:set((num → num) → A). " +
				"λZ:set((num → num) → A). " +
				"    image(L.mul(«value»(S, θ, u)), «span»(S, θ, Y)) ⊆ " +
				"    image(L.mul(«value»(S, θ, v)), «span»(S, θ, Z))"},
			// The residues of the points at θ, and the two products of residue factors along a list.
			{Name: "residuePoint", Text: "λθ:(num → A). λb:B. " +
				"    «wdPoint»(N(θ, b)) ∧ " +
				"    «residue»(θ, c(b)) ∈ k ∧ " +
				"    «residue»(θ, d(b)) ∈ k ∧ " +
				"    L.sub(t, «residue»(θ, c(b))) ∈ fst(N(θ, b)) ∧ " +
				"    L.sub(L.inv(t), «residue»(θ, d(b))) ∈ snd(N(θ, b))"},
			{Name: "residues", Text: "λθ:(num → A). λw:list(B). " +
				"    list_fold(λb:B. λz:A. " +
				"            L.mul(L.mul(L.sub(t, «residue»(θ, c(b))), " +
				"                    L.sub(L.one, L.mul(t, «residue»(θ, d(b))))), " +
				"                z), " +
				"        w, " +
				"        L.one)"},
			{Name: "inverseResidues", Text: "λθ:(num → A). λw:list(B). " +
				"    list_fold(λb:B. λz:A. " +
				"            L.mul(L.mul(L.sub(L.inv(t), «residue»(θ, d(b))), " +
				"                    L.sub(L.one, L.mul(L.inv(t), «residue»(θ, c(b))))), " +
				"                z), " +
				"        w, " +
				"        L.one)"},
			// The test at η of coefficients a on E: not all zero, and the combination carries the charts.
			{Name: "test", Text: "λE:set(A). λη:(num → A). λa:(A → A). " +
				"    (∃e:A. e ∈ E ∧ a(e) ≠ L.zero) ∧ " +
				"    image(L.mul(module_sum(L.add, L.zero, E, λe:A. L.mul(a(e), e))), " +
				"        fst(«pointProduct»(η, i))) ⊆ " +
				"    image(L.mul(«residues»(η, i)), fst(«pointProduct»(η, j))) ∧ " +
				"    image(L.mul(module_sum(L.add, L.zero, E, λe:A. L.mul(a(e), L.mul(«weight», e)))), " +
				"        snd(«pointProduct»(η, i))) ⊆ " +
				"    image(L.mul(«inverseResidues»(η, i)), snd(«pointProduct»(η, j)))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		B0 *Expr[Set[B]],
		n, x *Expr[Nat],
		i, j *Expr[list.List[B]],
		U, V *Expr[Fun[B, Set[A]]],
		H, G *Expr[Fun[B, Fun[A, classPolynomial]]],
		N *Expr[Fun[Fun[Nat, A], Fun[B, _LatticePair]]],
		c, d *Expr[Fun[B, classPolynomial]],
		W *Arrow[Fun[Nat, A], Bool],
		given Fact,
	) {
		type env = Fun[Nat, A]
		type form = Fun[Fun[Nat, Nat], A]
		h := a.Conjuncts(
			given,
			"the curve lies over its line",
			"the two lists have one length",
			"their labels lie in B₀",
			"the generators of the first charts are polynomials",
			"the generators of the second charts are polynomials",
			"the residues are polynomials over k",
			"each label gives a regular point with those residues and generators",
			"W reads its argument below n")
		curve := h[0]
		datum := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		structure := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		ring := field.RingOn.Read(L)
		basics := a.Have(
			"the constants lie in both charts and the charts in L; t is "+
				"a nonzero member of the first chart, inv(t) of the second",
			"subfield(L, k) ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁) ∧ "+
				"subring(field_ring(L), k) ∧ "+
				"k ⊆ A₀ ∧ "+
				"k ⊆ A₁ ∧ "+
				"A₀ ⊆ L.carrier ∧ "+
				"A₁ ⊆ L.carrier ∧ "+
				"k ⊆ L.carrier ∧ "+
				"t ∈ L.carrier ∧ "+
				"t ≠ L.zero ∧ "+
				"L.inv(t) ∈ L.carrier ∧ "+
				"t ∈ A₀ ∧ "+
				"L.inv(t) ∈ A₁",
			BySets(datum, structure, field.SubfieldSubring.Read(L).At(k)))
		rings := a.Have(
			"the charts and the constants are rings with L's operations",
			"comm_ring_on(«wcRing»(A₀)) ∧ "+
				"comm_ring_on(«wcRing»(A₁)) ∧ "+
				"comm_ring_on(«wcRing»(k)) ∧ "+
				"«wcRing»(A₀).carrier = A₀ ∧ "+
				"«wcRing»(A₁).carrier = A₁ ∧ "+
				"«wcRing»(k).carrier = k",
			By(
				basics,
				comm_ring.SubringRingOn.Read(ring).At(A0),
				comm_ring.SubringRingOn.Read(ring).At(A1),
				comm_ring.SubringRingOn.Read(ring).At(k),
				module_record.RestrictRingDef,
				field.FieldRingDef,
				module_record.RingCarrierDef))
		ops := a.Have(
			"their operations, and those of the ring of L, are L's",
			"«wcRing»(A₀).add = L.add ∧ "+
				"«wcRing»(A₀).zero = L.zero ∧ "+
				"«wcRing»(A₀).mul = L.mul ∧ "+
				"«wcRing»(A₀).one = L.one ∧ "+
				"«wcRing»(A₀).sub = L.sub ∧ "+
				"«wcRing»(A₁).add = L.add ∧ "+
				"«wcRing»(A₁).zero = L.zero ∧ "+
				"«wcRing»(A₁).mul = L.mul ∧ "+
				"«wcRing»(A₁).one = L.one ∧ "+
				"«wcRing»(A₁).sub = L.sub ∧ "+
				"«wcRing»(k).zero = L.zero ∧ "+
				"field_ring(L).add = L.add ∧ "+
				"field_ring(L).zero = L.zero ∧ "+
				"field_ring(L).mul = L.mul ∧ "+
				"field_ring(L).one = L.one ∧ "+
				"field_ring(L).sub = L.sub ∧ "+
				"field_ring(L).carrier = L.carrier",
			By(
				module_record.RestrictRingDef,
				field.FieldRingDef,
				module_record.RingCarrierDef,
				module_record.RingAddDef,
				module_record.RingZeroDef,
				module_record.RingMulDef,
				module_record.RingOneDef,
				module_record.RingSubDef))
		C0 := a.TermAs[RingOps[A]]("«wcRing»(A₀)")
		C1 := a.TermAs[RingOps[A]]("«wcRing»(A₁)")
		K := a.TermAs[RingOps[A]]("«wcRing»(k)")
		invT := a.TermAs[A]("L.inv(t)")
		length := a.TermAs[Nat]("list_length(i)")
		monoid := comm_ring.MulMonoidOn.Read(ring)
		weightEq := a.Have(
			"inv(t) to twice the length of i is inv(t)² to the length",
			"monoid_pow(L.mul, L.one, L.inv(t), list_length(i) + list_length(i)) = «weight»",
			By(
				basics,
				At(comm_monoid.MulPowOn.Read(monoid), invT, invT, length),
				At(comm_monoid.PowAddOn.Read(monoid), invT, length, length)))
		E, sections := a.UnpackAs[Set[A]](
			GroupPremises(
				curve,
				At(
					Read(algebraic_curve.PolePairSectionBasis, L),
					k,
					A0,
					A1,
					A01,
					t,
					a.TermAs[Nat]("list_length(i) + list_length(i)"))),
			"E")
		basis := a.Conjuncts(
			sections,
			"E is finite",
			"E lies in A₀",
			"the weight carries E into A₁",
			"the members of A₀ the weight carries into A₁ are the combinations of E",
			"a combination of E is zero only at zero coefficients")
		iota, numbering := a.UnpackAs[Fun[A, Nat]](
			GroupPremises(basis[0], At(num_segment.RelabelIntoSegment, E, n)), "ι")
		relabel := a.Conjuncts(
			numbering,
			"ι numbers E from n on, below n + |E|",
			"a property read on E holds of a family exactly when it holds of one read off the segment")
		belowM := a.TermAs[Set[Nat]]("«below»(n + card(E))")
		belowN := a.TermAs[Set[Nat]]("«below»(n)")
		coefficients := a.Have(
			"ι places E among the first n + |E| variables; E lies in A₀ and the weight carries it into A₁",
			Statement{
				Binders: "∀e:A.",
				Hypotheses: []string{
					"e ∈ E",
				},
				Conclusion: "ι(e) ∈ «below»(n + card(E)) ∧ " +
					"e ∈ «wcRing»(A₀).carrier ∧ " +
					"L.mul(«weight», e) ∈ «wcRing»(A₁).carrier",
			},
			BySets(relabel[0], basis[1], basis[2], weightEq, rings))
		alpha, alphaData := a.ObtainAs[classPolynomial](
			"the combination of E with the coordinates of the segment is a polynomial over A₀",
			"∃P:((num → num) → A). "+
				"    P ∈ polynomial_algebra(«wcRing»(A₀), «below»(n + card(E))) ∧ "+
				"    (∀ρ:(num → A). "+
				"        (∀a:num. a ∈ «below»(n + card(E)) ⇒ ρ(a) ∈ «wcRing»(A₀).carrier) ⇒ "+
				"        polynomial_value(«wcRing»(A₀), P, ρ) = "+
				"        module_sum(«wcRing»(A₀).add, «wcRing»(A₀).zero, E, λe:A. «wcRing»(A₀).mul(ρ(ι(e)), e)))",
			By(
				rings,
				ops,
				basis[0],
				coefficients,
				At(polynomial_encoding.LinearFormPolynomial, C0, belowM, E, iota, a.TermAs[Fun[A, A]]("λe:A. e"))),
			Named("α"))
		beta, betaData := a.ObtainAs[classPolynomial](
			"and its multiple by the weight a polynomial over A₁",
			"∃P:((num → num) → A). "+
				"    P ∈ polynomial_algebra(«wcRing»(A₁), «below»(n + card(E))) ∧ "+
				"    (∀ρ:(num → A). "+
				"        (∀a:num. a ∈ «below»(n + card(E)) ⇒ ρ(a) ∈ «wcRing»(A₁).carrier) ⇒ "+
				"        polynomial_value(«wcRing»(A₁), P, ρ) = "+
				"        module_sum(«wcRing»(A₁).add, "+
				"            «wcRing»(A₁).zero, "+
				"            E, "+
				"            λe:A. «wcRing»(A₁).mul(ρ(ι(e)), L.mul(«weight», e))))",
			By(
				rings,
				ops,
				basis[0],
				coefficients,
				At(
					polynomial_encoding.LinearFormPolynomial,
					C1,
					belowM,
					E,
					iota,
					a.TermAs[Fun[A, A]]("λe:A. L.mul(«weight», e)"))),
			Named("β"))
		residuePolynomials := a.Have(
			"along both lists the residues are polynomials over k, in either chart's reading of k",
			Statement{
				Binders: "∀b:B.",
				Hypotheses: []string{
					"list_member(b, list_append(i, j))",
				},
				Conclusion: "c(b) ∈ polynomial_algebra(«wcRing»(k), «below»(n)) ∧ " +
					"d(b) ∈ polynomial_algebra(«wcRing»(k), «below»(n)) ∧ " +
					"c(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₀), k), «below»(n)) ∧ " +
					"d(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₀), k), «below»(n)) ∧ " +
					"c(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₁), k), «below»(n)) ∧ " +
					"d(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₁), k), «below»(n))",
			},
			By(h[2], h[5], module_record.RestrictRingTwice))
		alongI := a.Have(
			"so along i",
			Statement{
				Binders: "∀b:B.",
				Hypotheses: []string{
					"list_member(b, i)",
				},
				Conclusion: "c(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₀), k), «below»(n)) ∧ " +
					"d(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₀), k), «below»(n)) ∧ " +
					"c(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₁), k), «below»(n)) ∧ " +
					"d(b) ∈ polynomial_algebra(restrict_ring(«wcRing»(A₁), k), «below»(n))",
			},
			By(residuePolynomials, list.MemberAppend))
		f, fData := a.ObtainAs[classPolynomial](
			"the residue product along i is a polynomial over A₀",
			"∃V:((num → num) → A). "+
				"    V ∈ polynomial_algebra(«wcRing»(A₀), «below»(n)) ∧ "+
				"    (∀ρ:(num → A). "+
				"        (∀a:num. a ∈ «below»(n) ⇒ ρ(a) ∈ k) ⇒ "+
				"        polynomial_value(«wcRing»(A₀), V, ρ) = "+
				"        list_fold(λb:B. λv:A. "+
				"                «wcRing»(A₀).mul(«wcRing»(A₀).mul(«wcRing»(A₀).sub(t, "+
				"                            polynomial_value(restrict_ring(«wcRing»(A₀), k), c(b), ρ)), "+
				"                        «wcRing»(A₀).sub(«wcRing»(A₀).one, "+
				"                            «wcRing»(A₀).mul(t, "+
				"                                polynomial_value(restrict_ring(«wcRing»(A₀), k), d(b), ρ)))), "+
				"                    v), "+
				"            i, "+
				"            «wcRing»(A₀).one))",
			By(
				rings,
				ops,
				basics,
				alongI,
				At(polynomial_encoding.FixedParameterFactors, C0, k, belowN, t, c, d, i)),
			Named("f"))
		g, gData := a.ObtainAs[classPolynomial](
			"the inverse residue product along i is a polynomial over A₁",
			"∃V:((num → num) → A). "+
				"    V ∈ polynomial_algebra(«wcRing»(A₁), «below»(n)) ∧ "+
				"    (∀ρ:(num → A). "+
				"        (∀a:num. a ∈ «below»(n) ⇒ ρ(a) ∈ k) ⇒ "+
				"        polynomial_value(«wcRing»(A₁), V, ρ) = "+
				"        list_fold(λb:B. λv:A. "+
				"                «wcRing»(A₁).mul(«wcRing»(A₁).mul(«wcRing»(A₁).sub(L.inv(t), "+
				"                            polynomial_value(restrict_ring(«wcRing»(A₁), k), d(b), ρ)), "+
				"                        «wcRing»(A₁).sub(«wcRing»(A₁).one, "+
				"                            «wcRing»(A₁).mul(L.inv(t), "+
				"                                polynomial_value(restrict_ring(«wcRing»(A₁), k), c(b), ρ)))), "+
				"                    v), "+
				"            i, "+
				"            «wcRing»(A₁).one))",
			By(
				rings,
				ops,
				basics,
				alongI,
				At(polynomial_encoding.FixedParameterFactors, C1, k, belowN, invT, d, c, i)),
			Named("g"))
		inclusionHom := a.Have(
			"k includes into L as a ring map",
			"ring_homomorphism(«wcRing»(k), field_ring(L), λz:A. z)",
			By(basics, At(Read(ring_homomorphism.SubringInclusionHom, ring), k)))
		belowSub := a.Have(
			"a variable below n is below m",
			"∀a:num. a < n ⇒ a < n + card(E)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("a")
				less := b.Assume()
				b.Show(
					"m is n plus the size of E",
					ByArith(less))
			}))
		belowGrow := a.Have(
			"the first n variables are among the first m",
			"«below»(n) ⊆ «below»(n + card(E))",
			BySets(belowSub))
		polysGrow := a.Have(
			"so polynomials in the first n variables are polynomials in the first m",
			"polynomial_algebra(«wcRing»(A₀), «below»(n)) ⊆ "+
				"polynomial_algebra(«wcRing»(A₀), «below»(n + card(E))) ∧ "+
				"polynomial_algebra(«wcRing»(A₁), «below»(n)) ⊆ "+
				"polynomial_algebra(«wcRing»(A₁), «below»(n + card(E))) ∧ "+
				"polynomial_algebra(«wcRing»(k), «below»(n)) ⊆ "+
				"polynomial_algebra(«wcRing»(k), «below»(n + card(E)))",
			By(
				belowGrow,
				At(polynomial_algebra.PolynomialAlgebraSubset, C0, belowN, belowM),
				At(polynomial_algebra.PolynomialAlgebraSubset, C1, belowN, belowM),
				At(polynomial_algebra.PolynomialAlgebraSubset, K, belowN, belowM)))
		residuesInM := a.Have(
			"so along both lists the residues are polynomials over k in the first m variables",
			Statement{
				Binders: "∀b:B.",
				Hypotheses: []string{
					"list_member(b, list_append(i, j))",
				},
				Conclusion: "c(b) ∈ polynomial_algebra(«wcRing»(k), «below»(n + card(E))) ∧ " +
					"d(b) ∈ polynomial_algebra(«wcRing»(k), «below»(n + card(E)))",
			},
			BySets(residuePolynomials, polysGrow))
		q, qData := a.ObtainAs[Fun[Nat, classPolynomial]](
			"the residue product along i then j is the value at t of "+
				"a polynomial over the polynomials in the first m variables",
			"∃Q:(num → (num → num) → A). "+
				"    Q ∈ polynomial_ring(polynomial_algebra_ring(«wcRing»(k), «below»(n + card(E)))).carrier ∧ "+
				"    (∀ρ:(num → A). ∀y:A. "+
				"        (∀a:num. a ∈ «below»(n + card(E)) ⇒ ρ(a) ∈ «wcRing»(k).carrier) ∧ "+
				"        y ∈ field_ring(L).carrier ⇒ "+
				"        polynomial_eval(field_ring(L).add, "+
				"            field_ring(L).zero, "+
				"            field_ring(L).mul, "+
				"            field_ring(L).one, "+
				"            λh:num. polynomial_value(«wcRing»(k), Q(h), ρ), "+
				"            y) = "+
				"        list_fold(λb:B. λv:A. "+
				"                field_ring(L).mul(field_ring(L).mul( "+
				"                        field_ring(L).sub(y, polynomial_value(«wcRing»(k), c(b), ρ)), "+
				"                        field_ring(L).sub(field_ring(L).one, "+
				"                            field_ring(L).mul(y, polynomial_value(«wcRing»(k), d(b), ρ)))), "+
				"                    v), "+
				"            list_append(i, j), "+
				"            field_ring(L).one))",
			By(
				inclusionHom,
				residuesInM,
				At(
					polynomial_encoding.ParameterFactorProduct,
					K,
					a.TermAs[RingOps[A]]("field_ring(L)"),
					belowM,
					c,
					d,
					a.TermAs[list.List[B]]("list_append(i, j)"))),
			Named("Q₀"))
		p, pData := a.ObtainAs[Fun[Nat, classPolynomial]](
			"and the inverse residue product the value at inv(t) of another",
			"∃Q:(num → (num → num) → A). "+
				"    Q ∈ polynomial_ring(polynomial_algebra_ring(«wcRing»(k), «below»(n + card(E)))).carrier ∧ "+
				"    (∀ρ:(num → A). ∀y:A. "+
				"        (∀a:num. a ∈ «below»(n + card(E)) ⇒ ρ(a) ∈ «wcRing»(k).carrier) ∧ "+
				"        y ∈ field_ring(L).carrier ⇒ "+
				"        polynomial_eval(field_ring(L).add, "+
				"            field_ring(L).zero, "+
				"            field_ring(L).mul, "+
				"            field_ring(L).one, "+
				"            λh:num. polynomial_value(«wcRing»(k), Q(h), ρ), "+
				"            y) = "+
				"        list_fold(λb:B. λv:A. "+
				"                field_ring(L).mul(field_ring(L).mul( "+
				"                        field_ring(L).sub(y, polynomial_value(«wcRing»(k), d(b), ρ)), "+
				"                        field_ring(L).sub(field_ring(L).one, "+
				"                            field_ring(L).mul(y, polynomial_value(«wcRing»(k), c(b), ρ)))), "+
				"                    v), "+
				"            list_append(i, j), "+
				"            field_ring(L).one))",
			By(
				inclusionHom,
				residuesInM,
				At(
					polynomial_encoding.ParameterFactorProduct,
					K,
					a.TermAs[RingOps[A]]("field_ring(L)"),
					belowM,
					d,
					c,
					a.TermAs[list.List[B]]("list_append(i, j)"))),
			Named("Q₁"))
		admissibleSet := a.TermAs[Set[Fun[Nat, A]]]("{θ:num → A | «constants»(θ) ∧ W(θ)}")
		parametersIn := a.Have(
			"admissible parameters take values in both charts",
			"(∀θ:(num → A). ∀a:num. θ ∈ {θ:num → A | «constants»(θ) ∧ W(θ)} ∧ a ∈ «below»(n) ⇒ θ(a) ∈ A₀) ∧ "+
				"(∀θ:(num → A). ∀a:num. θ ∈ {θ:num → A | «constants»(θ) ∧ W(θ)} ∧ a ∈ «below»(n) ⇒ θ(a) ∈ A₁)",
			BySets(basics))
		labels := a.Have(
			"the labels of i and of j lie in B₀",
			"(∀b:B. list_member(b, i) ⇒ b ∈ B₀) ∧ (∀b:B. list_member(b, j) ⇒ b ∈ B₀)",
			By(h[2], list.MemberAppend))
		generators := a.Have(
			"along i and j the chart generators are finitely many polynomials",
			"(∀b:B. "+
				"    list_member(b, i) ⇒ "+
				"    finite(U(b)) ∧ (∀z:A. z ∈ U(b) ⇒ H(b, z) ∈ polynomial_algebra(«wcRing»(A₀), «below»(n)))) ∧ "+
				"(∀b:B. "+
				"    list_member(b, j) ⇒ "+
				"    finite(U(b)) ∧ (∀z:A. z ∈ U(b) ⇒ H(b, z) ∈ polynomial_algebra(«wcRing»(A₀), «below»(n)))) ∧ "+
				"(∀b:B. "+
				"    list_member(b, i) ⇒ "+
				"    finite(V(b)) ∧ (∀z:A. z ∈ V(b) ⇒ G(b, z) ∈ polynomial_algebra(«wcRing»(A₁), «below»(n)))) ∧ "+
				"(∀b:B. "+
				"    list_member(b, j) ⇒ "+
				"    finite(V(b)) ∧ (∀z:A. z ∈ V(b) ⇒ G(b, z) ∈ polynomial_algebra(«wcRing»(A₁), «below»(n))))",
			By(labels, h[3], h[4]))
		spanned := a.Have(
			"and they span the charts of the points at admissible parameters",
			"(∀θ:(num → A). ∀b:B. "+
				"    θ ∈ {θ:num → A | «constants»(θ) ∧ W(θ)} ∧ list_member(b, i) ⇒ "+
				"    fst(N(θ, b)) = "+
				"    ideal_span(«wcRing»(A₀), image(λz:A. polynomial_value(«wcRing»(A₀), H(b, z), θ), U(b)))) ∧ "+
				"(∀θ:(num → A). ∀b:B. "+
				"    θ ∈ {θ:num → A | «constants»(θ) ∧ W(θ)} ∧ list_member(b, j) ⇒ "+
				"    fst(N(θ, b)) = "+
				"    ideal_span(«wcRing»(A₀), image(λz:A. polynomial_value(«wcRing»(A₀), H(b, z), θ), U(b)))) ∧ "+
				"(∀θ:(num → A). ∀b:B. "+
				"    θ ∈ {θ:num → A | «constants»(θ) ∧ W(θ)} ∧ list_member(b, i) ⇒ "+
				"    snd(N(θ, b)) = "+
				"    ideal_span(«wcRing»(A₁), image(λz:A. polynomial_value(«wcRing»(A₁), G(b, z), θ), V(b)))) ∧ "+
				"(∀θ:(num → A). ∀b:B. "+
				"    θ ∈ {θ:num → A | «constants»(θ) ∧ W(θ)} ∧ list_member(b, j) ⇒ "+
				"    snd(N(θ, b)) = "+
				"    ideal_span(«wcRing»(A₁), image(λz:A. polynomial_value(«wcRing»(A₁), G(b, z), θ), V(b))))",
			By(labels, h[6]))
		gen := a.Conjuncts(
			generators,
			"first charts along i",
			"first charts along j",
			"second charts along i",
			"second charts along j")
		span := a.Conjuncts(
			spanned,
			"first charts along i",
			"first charts along j",
			"second charts along i",
			"second charts along j")
		firstCharts := a.TermAs[Fun[Fun[Nat, A], Fun[B, Set[A]]]]("λθ:(num → A). λb:B. fst(N(θ, b))")
		secondCharts := a.TermAs[Fun[Fun[Nat, A], Fun[B, Set[A]]]]("λθ:(num → A). λb:B. snd(N(θ, b))")
		// The products of the charts along i and along j are spanned by the
		// values of finitely many polynomials Z₁, Z₂ (first charts) and Z₃, Z₄
		// (second charts).
		Z1, product1 := a.UnpackAs[Set[classPolynomial]](
			GroupPremises(
				basics,
				parametersIn,
				gen[0],
				span[0],
				At(
					Read(polynomial_encoding.ParametricSpanProduct, L),
					A0,
					belowN,
					admissibleSet,
					U,
					H,
					firstCharts,
					i)),
			"Z₁")
		Z2, product2 := a.UnpackAs[Set[classPolynomial]](
			GroupPremises(
				basics,
				parametersIn,
				gen[1],
				span[1],
				At(
					Read(polynomial_encoding.ParametricSpanProduct, L),
					A0,
					belowN,
					admissibleSet,
					U,
					H,
					firstCharts,
					j)),
			"Z₂")
		Z3, product3 := a.UnpackAs[Set[classPolynomial]](
			GroupPremises(
				basics,
				parametersIn,
				gen[2],
				span[2],
				At(
					Read(polynomial_encoding.ParametricSpanProduct, L),
					A1,
					belowN,
					admissibleSet,
					V,
					G,
					secondCharts,
					i)),
			"Z₃")
		Z4, product4 := a.UnpackAs[Set[classPolynomial]](
			GroupPremises(
				basics,
				parametersIn,
				gen[3],
				span[3],
				At(
					Read(polynomial_encoding.ParametricSpanProduct, L),
					A1,
					belowN,
					admissibleSet,
					V,
					G,
					secondCharts,
					j)),
			"Z₄")
		m := a.TermAs[Nat]("n + card(E)")
		zs1 := a.Conjuncts(
			product1,
			"Z₁ is finite",
			"Z₁ is of polynomials in the first n variables",
			"Z₁ spans the first charts along i")
		zs2 := a.Conjuncts(
			product2,
			"Z₂ is finite",
			"Z₂ is of polynomials in the first n variables",
			"Z₂ spans the first charts along j")
		zs3 := a.Conjuncts(
			product3,
			"Z₃ is finite",
			"Z₃ is of polynomials in the first n variables",
			"Z₃ spans the second charts along i")
		zs4 := a.Conjuncts(
			product4,
			"Z₄ is finite",
			"Z₄ is of polynomials in the first n variables",
			"Z₄ spans the second charts along j")
		alphaRead := a.Conjuncts(
			a.Simplified(alphaData, Fwd(ops)),
			"α is a polynomial in the first m variables",
			"its value is the combination of E with the coordinates")
		betaRead := a.Conjuncts(
			a.Simplified(betaData, Fwd(ops)),
			"β is a polynomial in the first m variables",
			"its value is the weighted combination")
		fRead := a.Conjuncts(
			a.Simplified(fData, Fwd(ops), Fwd(module_record.RestrictRingTwice)),
			"f is a polynomial in the first n variables",
			"its value is the residue product along i")
		gRead := a.Conjuncts(
			a.Simplified(gData, Fwd(ops), Fwd(module_record.RestrictRingTwice)),
			"g is a polynomial in the first n variables",
			"its value is the inverse residue product along i")
		qRead := a.Conjuncts(
			a.Simplified(qData, Fwd(ops)),
			"Q₀ is a polynomial over the polynomials over k in the first m variables",
			"its value at y is the residue product along i then j")
		pRead := a.Conjuncts(
			a.Simplified(pData, Fwd(ops)),
			"so is Q₁",
			"its value at y is the inverse residue product along i then j")
		lessEq := a.Have(
			"n ≤ m",
			"n ≤ n + card(E)",
			ByArith())
		inM := a.Have(
			"the polynomials the tests read are polynomials in the first m variables",
			"(∀p:((num → num) → A). p ∈ Z₁ ⇒ p ∈ polynomial_algebra(«wcRing»(A₀), «below»(n + card(E)))) ∧ "+
				"(∀p:((num → num) → A). p ∈ Z₂ ⇒ p ∈ polynomial_algebra(«wcRing»(A₀), «below»(n + card(E)))) ∧ "+
				"(∀p:((num → num) → A). p ∈ Z₃ ⇒ p ∈ polynomial_algebra(«wcRing»(A₁), «below»(n + card(E)))) ∧ "+
				"(∀p:((num → num) → A). p ∈ Z₄ ⇒ p ∈ polynomial_algebra(«wcRing»(A₁), «below»(n + card(E)))) ∧ "+
				"f ∈ polynomial_algebra(«wcRing»(A₀), «below»(n + card(E))) ∧ "+
				"g ∈ polynomial_algebra(«wcRing»(A₁), «below»(n + card(E)))",
			BySets(polysGrow, zs1[1], zs2[1], zs3[1], zs4[1], fRead[0], gRead[0]))
		polys := a.Conjuncts(
			inM,
			"Z₁ is of polynomials in the first m variables",
			"so is Z₂",
			"so is Z₃",
			"so is Z₄",
			"f is a polynomial in the first m variables",
			"and so is g")
		values := a.Have(
			"the value of a polynomial in the first l variables "+
				"at a tuple of constants reads the tuple below l",
			Statement{
				Binders:    "∀l:num. ∀ρ τ:(num → A). ∀p:((num → num) → A).",
				Hypotheses: []string{"«constants»(ρ)", "«constants»(τ)", "∀a:num. a < l ⇒ ρ(a) = τ(a)"},
				Conclusion: "(p ∈ polynomial_algebra(«wcRing»(A₀), «below»(l)) ⇒ " +
					"    «value»(A₀, ρ, p) = «value»(A₀, τ, p)) ∧ " +
					"(p ∈ polynomial_algebra(«wcRing»(A₁), «below»(l)) ⇒ «value»(A₁, ρ, p) = «value»(A₁, τ, p))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				rho := b.FixAs[env]("ρ")
				tau := b.FixAs[env]("τ")
				poly := b.FixAs[classPolynomial]("p")
				given := b.Assume()
				slots := b.Have(
					"below l, ρ agrees with τ and takes values in both charts",
					"∀a:num. a ∈ «below»(l) ⇒ ρ(a) ∈ «wcRing»(A₀).carrier ∧ ρ(a) = τ(a) ∧ ρ(a) ∈ «wcRing»(A₁).carrier",
					BySets(given, basics))
				belowL := b.TermAs[Set[Nat]]("«below»(l)")
				b.Show(
					"a polynomial reads its values on its variables alone",
					By(
						rings,
						slots,
						At(polynomial_encoding.ParameterEvaluationOnSlots, C0, belowL, poly, rho, tau),
						At(polynomial_encoding.ParameterEvaluationOnSlots, C1, belowL, poly, rho, tau)))
			}))
		spans := a.Have(
			"and so does the span of the values of a set of them",
			Statement{
				Binders:    "∀l:num. ∀ρ τ:(num → A). ∀Z:set((num → num) → A).",
				Hypotheses: []string{"«constants»(ρ)", "«constants»(τ)", "∀a:num. a < l ⇒ ρ(a) = τ(a)"},
				Conclusion: "(Z ⊆ polynomial_algebra(«wcRing»(A₀), «below»(l)) ⇒ " +
					"    «span»(A₀, ρ, Z) = «span»(A₀, τ, Z)) ∧ " +
					"(Z ⊆ polynomial_algebra(«wcRing»(A₁), «below»(l)) ⇒ «span»(A₁, ρ, Z) = «span»(A₁, τ, Z))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				b.FixAs[env]("ρ")
				b.FixAs[env]("τ")
				Z := b.FixAs[Set[classPolynomial]]("Z")
				given := b.Assume()
				pointwise := b.Have(
					"the values agree on Z",
					"(Z ⊆ polynomial_algebra(«wcRing»(A₀), «below»(l)) ⇒ "+
						"    ∀p:((num → num) → A). p ∈ Z ⇒ «value»(A₀, ρ, p) = «value»(A₀, τ, p)) ∧ "+
						"(Z ⊆ polynomial_algebra(«wcRing»(A₁), «below»(l)) ⇒ "+
						"    ∀p:((num → num) → A). p ∈ Z ⇒ «value»(A₁, ρ, p) = «value»(A₁, τ, p))",
					BySets(given, values))
				b.Show(
					"so the images agree, and with them the spans",
					By(
						pointwise,
						At(set_image.ImageCongruence,
							b.TermAs[Fun[classPolynomial, A]]("λp:((num → num) → A). «value»(A₀, ρ, p)"),
							b.TermAs[Fun[classPolynomial, A]]("λp:((num → num) → A). «value»(A₀, τ, p)"),
							Z),
						At(set_image.ImageCongruence,
							b.TermAs[Fun[classPolynomial, A]]("λp:((num → num) → A). «value»(A₁, ρ, p)"),
							b.TermAs[Fun[classPolynomial, A]]("λp:((num → num) → A). «value»(A₁, τ, p)"),
							Z)))
			}))
		readings := a.Have(
			"at admissible parameters the charts and residue products are "+
				"read off Z₁, …, Z₄, f and g, and the points have rational residues",
			Statement{
				Binders:    "∀θ:(num → A).",
				Hypotheses: []string{"«constants»(θ)", "W(θ)"},
				Conclusion: "fst(«pointProduct»(θ, i)) = «span»(A₀, θ, Z₁) ∧ " +
					"fst(«pointProduct»(θ, j)) = «span»(A₀, θ, Z₂) ∧ " +
					"snd(«pointProduct»(θ, i)) = «span»(A₁, θ, Z₃) ∧ " +
					"snd(«pointProduct»(θ, j)) = «span»(A₁, θ, Z₄) ∧ " +
					"«residues»(θ, i) = «value»(A₀, θ, f) ∧ " +
					"«inverseResidues»(θ, i) = «value»(A₁, θ, g) ∧ " +
					"(∀b:B. list_member(b, list_append(i, j)) ⇒ «residuePoint»(θ, b))",
			},
			Derive(func(b *Argument) {
				theta := b.FixAs[env]("θ")
				given := b.Assume()
				admissible := b.Have(
					"θ is admissible",
					"θ ∈ {θ:num → A | «constants»(θ) ∧ W(θ)}",
					BySets(given))
				pointsAt := b.TermAs[Fun[B, _LatticePair]]("N(θ)")
				LR := b.TermAs[RingOps[A]]("field_ring(L)")
				charts := b.Have(
					"the charts of a product of points are the products of their charts",
					"fst(«pointProduct»(θ, i)) = "+
						"list_fold(λb:B. λY:set(A). fractional_mul(field_ring(L), A₀, Y, fst(N(θ, b))), i, A₀) ∧ "+
						"fst(«pointProduct»(θ, j)) = "+
						"list_fold(λb:B. λY:set(A). fractional_mul(field_ring(L), A₀, Y, fst(N(θ, b))), j, A₀) ∧ "+
						"snd(«pointProduct»(θ, i)) = "+
						"list_fold(λb:B. λY:set(A). fractional_mul(field_ring(L), A₁, Y, snd(N(θ, b))), i, A₁) ∧ "+
						"snd(«pointProduct»(θ, j)) = "+
						"list_fold(λb:B. λY:set(A). fractional_mul(field_ring(L), A₁, Y, snd(N(θ, b))), j, A₁)",
					By(At(PairProductCharts, LR, A0, A1, pointsAt, i), At(PairProductCharts, LR, A0, A1, pointsAt, j)))
				constantsBelow := b.Have(
					"below n, θ takes values in k",
					"∀a:num. a ∈ «below»(n) ⇒ θ(a) ∈ k",
					BySets(given))
				residuePoints := b.Have(
					"the points along i then j have rational residues",
					"∀b:B. list_member(b, list_append(i, j)) ⇒ «residuePoint»(θ, b)",
					By(given, h[2], h[6]))
				b.Show(
					"read the spans, the residue products and the points",
					By(
						charts,
						admissible,
						zs1[2].At(theta),
						zs2[2].At(theta),
						zs3[2].At(theta),
						zs4[2].At(theta),
						constantsBelow,
						fRead[1].At(theta),
						gRead[1].At(theta),
						residuePoints))
			}))
		moduli := a.Have(
			"at admissible parameters Q₀ and Q₁ give nonzero moduli "+
				"carrying each chart into the scaled chart of the second product",
			Statement{
				Binders:    "∀θ:(num → A).",
				Hypotheses: []string{"«constants»(θ)", "W(θ)"},
				Conclusion: "(λh:num. «residue»(θ, Q₀(h))) ≠ polynomial_ring(«wcRing»(k)).zero ∧ " +
					"(∀z:A. " +
					"    z ∈ A₀ ⇒ " +
					"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, λh:num. «residue»(θ, Q₀(h)), t), z) ∈ " +
					"    image(L.mul(«value»(A₀, θ, f)), «span»(A₀, θ, Z₂))) ∧ " +
					"(λh:num. «residue»(θ, Q₁(h))) ≠ polynomial_ring(«wcRing»(k)).zero ∧ " +
					"(∀z:A. " +
					"    z ∈ A₁ ⇒ " +
					"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, λh:num. «residue»(θ, Q₁(h)), L.inv(t)), " +
					"        z) ∈ " +
					"    image(L.mul(«value»(A₁, θ, g)), «span»(A₁, θ, Z₄)))",
			},
			Derive(func(b *Argument) {
				theta := b.FixAs[env]("θ")
				given := b.Assume()
				read := b.Conjuncts(
					GroupPremises(given, readings.At(theta)),
					"the first charts along i are spanned by Z₁",
					"the first charts along j by Z₂",
					"the second charts along i by Z₃",
					"the second charts along j by Z₄",
					"the residue product along i is the value of f",
					"the inverse residue product along i is the value of g",
					"the points have rational residues")
				constantsBelow := b.Have(
					"below m, θ takes values in k",
					"∀a:num. a ∈ «below»(n + card(E)) ⇒ θ(a) ∈ «wcRing»(k).carrier",
					BySets(given))
				atT := b.Conjuncts(
					b.Have(
						"Q₀ takes at t the residue product along i then j, and Q₁ at inv(t) the inverse one",
						"polynomial_eval(L.add, L.zero, L.mul, L.one, λh:num. «residue»(θ, Q₀(h)), t) = "+
							"«residues»(θ, list_append(i, j)) ∧ "+
							"polynomial_eval(L.add, L.zero, L.mul, L.one, λh:num. «residue»(θ, Q₁(h)), L.inv(t)) = "+
							"«inverseResidues»(θ, list_append(i, j))",
						By(basics, constantsBelow, qRead[1].At(theta, t), pRead[1].At(theta, invT))),
					"the value of Q₀ at t",
					"the value of Q₁ at inv(t)")
				modulus := b.Conjuncts(
					GroupPremises(
						curve,
						read[6],
						atT[0],
						atT[1],
						At(Read(ProductModulus, L),
							k, A0, A1, A01, t,
							b.TermAs[Fun[B, _LatticePair]]("N(θ)"),
							b.TermAs[Fun[B, A]]("λb:B. «residue»(θ, c(b))"),
							b.TermAs[Fun[B, A]]("λb:B. «residue»(θ, d(b))"),
							i, j,
							b.TermAs[Fun[Nat, A]]("λh:num. «residue»(θ, Q₀(h))"),
							b.TermAs[Fun[Nat, A]]("λh:num. «residue»(θ, Q₁(h))"))),
					"Q₀ gives a nonzero polynomial",
					"whose value at t carries A₀ into the scaled first chart",
					"Q₁ gives a nonzero polynomial",
					"whose value at inv(t) carries A₁ into the scaled second chart")
				b.Show(
					"the scaled charts are spanned by the values of Z₂ and Z₄",
					By(modulus[0], modulus[1], modulus[2], modulus[3], read[1], read[3], read[4], read[5]))
			}))
		sectionsW := a.Have(
			"the sections of the pole pair of weight w are the combinations of E",
			"∀u:A. "+
				"    u ∈ A₀ ∧ L.mul(«weight», u) ∈ A₁ ⇔ "+
				"    ∃a:(A → A). (∀e:A. e ∈ E ⇒ a(e) ∈ k) ∧ u = module_sum(L.add, L.zero, E, λe:A. L.mul(a(e), e))",
			By(basis[3], weightEq))
		D, DDef := a.LetAs[Fun[env, Bool]](
			"D",
			"λρ:(num → A). "+
				"    (∃e:A. e ∈ E ∧ ρ(ι(e)) ≠ L.zero) ∧ "+
				"    «chartTest»(A₀, ρ, α, f, Z₁, Z₂) ∧ "+
				"    «chartTest»(A₁, ρ, β, g, Z₃, Z₄)")
		indices := a.Have(
			"ι places E below m",
			"∀e:A. e ∈ E ⇒ ι(e) < n + card(E)",
			By(relabel[0]))
		add := a.TermAs[Fun[A, Fun[A, A]]]("L.add")
		zero := a.TermAs[A]("L.zero")
		classes := a.Have(
			"at admissible parameters the products have one class exactly "+
				"when an extension of the parameters past n satisfies D",
			Statement{
				Binders:    "∀η:(num → A).",
				Hypotheses: []string{"«constants»(η)", "W(η)"},
				Conclusion: "curve_pair_class(field_ring(L), «pointProduct»(η, i)) = " +
					"curve_pair_class(field_ring(L), «pointProduct»(η, j)) ⇔ " +
					"∃ρ:(num → A). «constants»(ρ) ∧ (∀a:num. a < n ⇒ ρ(a) = η(a)) ∧ D(ρ)",
			},
			Derive(func(b *Argument) {
				eta := b.FixAs[env]("η")
				given := b.Assume()
				admissible := b.Conjuncts(
					given,
					"η is a tuple of constants",
					"W holds at η")
				read := b.Conjuncts(
					GroupPremises(given, readings.At(eta)),
					"the first charts along i are spanned by Z₁",
					"the first charts along j by Z₂",
					"the second charts along i by Z₃",
					"the second charts along j by Z₄",
					"the residue product along i is the value of f",
					"the inverse residue product along i is the value of g",
					"the points have rational residues")
				inBasis := b.Have(
					"the classes agree exactly when some coefficients on E pass the test",
					"curve_pair_class(field_ring(L), «pointProduct»(η, i)) = "+
						"curve_pair_class(field_ring(L), «pointProduct»(η, j)) ⇔ "+
						"∃a:(A → A). (∀e:A. e ∈ E ⇒ a(e) ∈ k) ∧ «test»(E, η, a)",
					By(
						curve,
						h[1],
						read[6],
						basis[0],
						basis[1],
						sectionsW,
						basis[4],
						At(Read(ProductClassInBasis, L),
							k, A0, A1, A01, t,
							b.TermAs[Fun[B, _LatticePair]]("N(η)"),
							b.TermAs[Fun[B, A]]("λb:B. «residue»(η, c(b))"),
							b.TermAs[Fun[B, A]]("λb:B. «residue»(η, d(b))"),
							i, j, E)))
				congruent := b.Have(
					"the test reads coefficients only on E",
					"∀a b:(A → A). (∀e:A. e ∈ E ⇒ a(e) = b(e)) ⇒ («test»(E, η, a) ⇔ «test»(E, η, b))",
					Derive(func(c *Argument) {
						c.FixAs[Fun[A, A]]("a")
						c.FixAs[Fun[A, A]]("b")
						agree := c.Assume()
						sums := c.Have(
							"the combinations, and the weighted ones, agree",
							"module_sum(L.add, L.zero, E, λe:A. L.mul(a(e), e)) = "+
								"module_sum(L.add, L.zero, E, λe:A. L.mul(b(e), e)) ∧ "+
								"module_sum(L.add, L.zero, E, λe:A. L.mul(a(e), L.mul(«weight», e))) = "+
								"module_sum(L.add, L.zero, E, λe:A. L.mul(b(e), L.mul(«weight», e)))",
							By(
								agree,
								At(finite_sum.ModuleSumCongruence, add, zero, E,
									c.TermAs[Fun[A, A]]("λe:A. L.mul(a(e), e)"),
									c.TermAs[Fun[A, A]]("λe:A. L.mul(b(e), e)")),
								At(finite_sum.ModuleSumCongruence, add, zero, E,
									c.TermAs[Fun[A, A]]("λe:A. L.mul(a(e), L.mul(«weight», e))"),
									c.TermAs[Fun[A, A]]("λe:A. L.mul(b(e), L.mul(«weight», e))"))))
						c.Show(
							"so the tests agree",
							By(agree, sums))
					}))
				transfer := b.Have(
					"on an extension ρ of η the test read off the segment is D",
					Statement{
						Binders:    "∀ρ:(num → A).",
						Hypotheses: []string{"«constants»(ρ)", "∀a:num. a < n ⇒ ρ(a) = η(a)"},
						Conclusion: "«test»(E, η, λe:A. ρ(ι(e))) ⇔ D(ρ)",
					},
					Derive(func(c *Argument) {
						rho := c.FixAs[env]("ρ")
						extension := c.Assume()
						parts := c.Conjuncts(
							extension,
							"ρ is a tuple of constants",
							"ρ extends η")
						slots := c.Have(
							"below m, ρ takes values in both charts",
							"(∀a:num. a ∈ «below»(n + card(E)) ⇒ ρ(a) ∈ «wcRing»(A₀).carrier) ∧ "+
								"(∀a:num. a ∈ «below»(n + card(E)) ⇒ ρ(a) ∈ «wcRing»(A₁).carrier)",
							BySets(parts[0], basics))
						sums := c.Have(
							"the values of α and β at ρ are the combination and the weighted combination",
							"«value»(A₀, ρ, α) = module_sum(L.add, L.zero, E, λe:A. L.mul(ρ(ι(e)), e)) ∧ "+
								"«value»(A₁, ρ, β) = module_sum(L.add, L.zero, E, λe:A. L.mul(ρ(ι(e)), L.mul(«weight», e)))",
							By(slots, alphaRead[1].At(rho), betaRead[1].At(rho)))
						near := c.Have(
							"the values and spans read below n are those at η",
							"«value»(A₀, ρ, f) = «value»(A₀, η, f) ∧ "+
								"«value»(A₁, ρ, g) = «value»(A₁, η, g) ∧ "+
								"«span»(A₀, ρ, Z₁) = «span»(A₀, η, Z₁) ∧ "+
								"«span»(A₀, ρ, Z₂) = «span»(A₀, η, Z₂) ∧ "+
								"«span»(A₁, ρ, Z₃) = «span»(A₁, η, Z₃) ∧ "+
								"«span»(A₁, ρ, Z₄) = «span»(A₁, η, Z₄)",
							By(
								parts[0],
								parts[1],
								admissible[0],
								fRead[0],
								gRead[0],
								zs1[1],
								zs2[1],
								zs3[1],
								zs4[1],
								values.At(n, rho, eta, f),
								values.At(n, rho, eta, g),
								spans.At(n, rho, eta, Z1),
								spans.At(n, rho, eta, Z2),
								spans.At(n, rho, eta, Z3),
								spans.At(n, rho, eta, Z4)))
						c.Show(
							"so D at ρ is the test at the coordinates of ρ",
							By(DDef, sums, near, read[0], read[1], read[2], read[3], read[4], read[5]))
					}))
				relabelled := b.Have(
					"the coefficients are read off the segment past n",
					"(∃a:(A → A). (∀e:A. e ∈ E ⇒ a(e) ∈ k) ∧ «test»(E, η, a)) ⇔ "+
						"∃ρ:(num → A). «constants»(ρ) ∧ (∀a:num. a < n ⇒ ρ(a) = η(a)) ∧ «test»(E, η, λe:A. ρ(ι(e)))",
					By(
						admissible[0],
						congruent,
						relabel[1].At(k, eta, b.TermAs[Fun[Fun[A, A], Bool]]("λa:(A → A). «test»(E, η, a)"))))
				transferred := b.Have(
					"and there the test is D",
					"(∃ρ:(num → A). «constants»(ρ) ∧ (∀a:num. a < n ⇒ ρ(a) = η(a)) ∧ «test»(E, η, λe:A. ρ(ι(e)))) ⇔ "+
						"∃ρ:(num → A). «constants»(ρ) ∧ (∀a:num. a < n ⇒ ρ(a) = η(a)) ∧ D(ρ)",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"the same extension passes D",
							func(e *Argument, passes Fact) {
								rho, holds := e.UnpackAs[env](passes, "ρ")
								parts := e.Conjuncts(
									holds,
									"ρ is a tuple of constants",
									"ρ extends η",
									"some coordinate is nonzero",
									"the section carries the first charts",
									"its weighted multiple carries the second charts")
								e.Show(
									"take ρ",
									Witness(rho),
									By(parts[0], parts[1], parts[2], parts[3], parts[4], transfer.At(rho)))
							})
						c.Backward(
							"the same extension passes the test",
							func(e *Argument, passes Fact) {
								rho, holds := e.UnpackAs[env](passes, "ρ")
								parts := e.Conjuncts(
									holds,
									"ρ is a tuple of constants",
									"ρ extends η",
									"D holds")
								e.Show(
									"take ρ",
									Witness(rho),
									By(parts[0], parts[1], parts[2], transfer.At(rho)))
							})
					}))
				b.Show(
					"chain the three equivalences",
					By(inBasis, relabelled, transferred))
			}))
		local := a.Have(
			"W and D read a tuple of constants only below m",
			Statement{
				Binders:    "∀ρ τ:(num → A).",
				Hypotheses: []string{"«constants»(ρ)", "«constants»(τ)", "∀a:num. a < n + card(E) ⇒ ρ(a) = τ(a)"},
				Conclusion: "W(ρ) ∧ D(ρ) ⇔ W(τ) ∧ D(τ)",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[env]("ρ")
				tau := b.FixAs[env]("τ")
				given := b.Assume()
				parts := b.Conjuncts(
					given,
					"ρ is a tuple of constants",
					"τ is a tuple of constants",
					"they agree below m")
				belowN := b.Have(
					"so they agree below n",
					"∀a:num. a < n ⇒ ρ(a) = τ(a)",
					By(parts[2], belowSub))
				near := b.Have(
					"the values and spans in D agree at ρ and τ",
					"«value»(A₀, ρ, α) = «value»(A₀, τ, α) ∧ "+
						"«value»(A₁, ρ, β) = «value»(A₁, τ, β) ∧ "+
						"«value»(A₀, ρ, f) = «value»(A₀, τ, f) ∧ "+
						"«value»(A₁, ρ, g) = «value»(A₁, τ, g) ∧ "+
						"«span»(A₀, ρ, Z₁) = «span»(A₀, τ, Z₁) ∧ "+
						"«span»(A₀, ρ, Z₂) = «span»(A₀, τ, Z₂) ∧ "+
						"«span»(A₁, ρ, Z₃) = «span»(A₁, τ, Z₃) ∧ "+
						"«span»(A₁, ρ, Z₄) = «span»(A₁, τ, Z₄)",
					By(
						parts[0],
						parts[1],
						parts[2],
						belowN,
						alphaRead[0],
						betaRead[0],
						fRead[0],
						gRead[0],
						zs1[1],
						zs2[1],
						zs3[1],
						zs4[1],
						values.At(m, rho, tau, alpha),
						values.At(m, rho, tau, beta),
						values.At(n, rho, tau, f),
						values.At(n, rho, tau, g),
						spans.At(n, rho, tau, Z1),
						spans.At(n, rho, tau, Z2),
						spans.At(n, rho, tau, Z3),
						spans.At(n, rho, tau, Z4)))
				coordinates := b.Have(
					"the coordinates of the section agree",
					"∀e:A. e ∈ E ⇒ ρ(ι(e)) = τ(ι(e))",
					By(parts[2], indices))
				nonzeroAgree := b.Have(
					"a coordinate of the section is nonzero at ρ exactly when it is at τ",
					"(∃e:A. e ∈ E ∧ ρ(ι(e)) ≠ L.zero) ⇔ ∃e:A. e ∈ E ∧ τ(ι(e)) ≠ L.zero",
					By(coordinates))
				chartsAgree := b.Have(
					"the inclusions of the charts hold at ρ exactly when they hold at τ",
					"(«chartTest»(A₀, ρ, α, f, Z₁, Z₂) ⇔ «chartTest»(A₀, τ, α, f, Z₁, Z₂)) ∧ "+
						"(«chartTest»(A₁, ρ, β, g, Z₃, Z₄) ⇔ «chartTest»(A₁, τ, β, g, Z₃, Z₄))",
					By(near))
				agreeD := b.Have(
					"so D agrees at ρ and τ",
					"D(ρ) ⇔ D(τ)",
					Simp(Fwd(DDef)),
					By(nonzeroAgree, chartsAgree))
				b.Show(
					"and W agrees there",
					By(parts[0], parts[1], belowN, h[7].At(rho, tau), agreeD))
			}))
		F0, basis0 := a.ObtainAs[Set[A]](
			"A₀ has a finite basis over k[t]",
			"∃F:set(A). finite(F) ∧ «wcBasisOfChart»(F)",
			By(datum),
			Named("F₀"))
		F1, basis1 := a.ObtainAs[Set[A]](
			"and A₁ over k[inv(t)]",
			"∃F:set(A). finite(F) ∧ «wcBasisOfInverseChart»(F)",
			By(datum),
			Named("F₁"))
		chart0 := a.Have(
			"so A₀ is a chart over k[t], free on F₀",
			"chart_over_line(L, k, t, A₀, F₀)",
			Simp(Fwd(chart_ideal.ChartOverLineDef)),
			By(datum, basis0))
		chart1 := a.Have(
			"and A₁ a chart over k[inv(t)], free on F₁",
			"chart_over_line(L, k, L.inv(t), A₁, F₁)",
			Simp(Fwd(chart_ideal.ChartOverLineDef)),
			By(datum, basics, basis1))
		admissible0 := a.Have(
			"Q₀ is an admissible modulus for the first charts",
			Statement{
				Binders: "∀θ:(num → A).",
				Hypotheses: []string{
					"∀j:num. θ(j) ∈ k",
					"W(θ)",
				},
				Conclusion: "(λh:num. «residue»(θ, Q₀(h))) ≠ polynomial_ring(«wcRing»(k)).zero ∧ " +
					"(∀z:A. " +
					"    z ∈ A₀ ⇒ " +
					"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, λh:num. «residue»(θ, Q₀(h)), t), z) ∈ " +
					"    image(L.mul(«value»(A₀, θ, f)), «span»(A₀, θ, Z₂)))",
			},
			By(moduli))
		admissible1 := a.Have(
			"Q₁ is an admissible modulus for the second charts",
			Statement{
				Binders: "∀θ:(num → A).",
				Hypotheses: []string{
					"∀j:num. θ(j) ∈ k",
					"W(θ)",
				},
				Conclusion: "(λh:num. «residue»(θ, Q₁(h))) ≠ polynomial_ring(«wcRing»(k)).zero ∧ " +
					"(∀z:A. " +
					"    z ∈ A₁ ⇒ " +
					"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, λh:num. «residue»(θ, Q₁(h)), L.inv(t)), " +
					"        z) ∈ " +
					"    image(L.mul(«value»(A₁, θ, g)), «span»(A₁, θ, Z₄)))",
			},
			By(moduli))
		identity := a.TermAs[Fun[classPolynomial, classPolynomial]]("λp:((num → num) → A). p")
		firstChart := a.Have(
			"the inclusion of the first charts is definable over k",
			"ring_definable(restrict_field(L, k), "+
				"    x + (n + card(E)), "+
				"    λρ:(num → A). W(«decoded»(n + card(E), ρ)), "+
				"    λρ:(num → A). «chartTest»(A₀, «decoded»(n + card(E), ρ), α, f, Z₁, Z₂))",
			By(
				chart0,
				zs1[0],
				zs2[0],
				polys[0],
				polys[1],
				alphaRead[0],
				polys[4],
				qRead[0],
				admissible0,
				At(Read(chart_ideal.ParametricChartIdealInclusion, L),
					k, A0, F0, t, Z1, Z2, m, x, identity, identity, alpha, f, q, W)))
		secondChart := a.Have(
			"and so is the inclusion of the second charts",
			"ring_definable(restrict_field(L, k), "+
				"    x + (n + card(E)), "+
				"    λρ:(num → A). W(«decoded»(n + card(E), ρ)), "+
				"    λρ:(num → A). «chartTest»(A₁, «decoded»(n + card(E), ρ), β, g, Z₃, Z₄))",
			By(
				chart1,
				zs3[0],
				zs4[0],
				polys[2],
				polys[3],
				betaRead[0],
				polys[5],
				pRead[0],
				admissible1,
				At(Read(chart_ideal.ParametricChartIdealInclusion, L),
					k, A1, F1, invT, Z3, Z4, m, x, identity, identity, beta, g, p, W)))
		constants := a.TermAs[FieldOps[A]]("restrict_field(L, k)")
		fieldOps := a.Have(
			"k's field has L's zero, and its ring is k's",
			"field_ring(restrict_field(L, k)) = «wcRing»(k) ∧ restrict_field(L, k).zero = L.zero",
			By(
				field.RestrictFieldRing.At(a.TermAs[FieldOps[A]]("L"), k),
				field.RestrictFieldDef.At(a.TermAs[FieldOps[A]]("L"), k),
				field.FieldZeroDef))
		xm := a.TermAs[Nat]("x + (n + card(E))")
		domain := a.TermAs[Fun[env, Bool]]("λρ:(num → A). W(«decoded»(n + card(E), ρ))")
		kField := a.Have(
			"k is a field",
			"field_on(restrict_field(L, k))",
			By(datum))
		nonzero := a.Simplified(
			GroupPremises(
				kField,
				basis[0],
				indices,
				At(rfc.DefinableNonzeroCoordinate, constants, m, x, domain, E, iota)),
			Fwd(fieldOps))
		definable := a.Have(
			"so D, read on the decoded tuple, is definable over k",
			"ring_definable(restrict_field(L, k), "+
				"    x + (n + card(E)), "+
				"    λρ:(num → A). W(«decoded»(n + card(E), ρ)), "+
				"    λρ:(num → A). D(«decoded»(n + card(E), ρ)))",
			Derive(func(b *Argument) {
				coordinate := b.TermAs[Fun[env, Bool]](
					"λρ:(num → A). ∃e:A. e ∈ E ∧ decode_tuple(«wcRing»(k), n + card(E), x, ρ, ι(e)) ≠ L.zero")
				firstTest := b.TermAs[Fun[env, Bool]](
					"λρ:(num → A). «chartTest»(A₀, «decoded»(n + card(E), ρ), α, f, Z₁, Z₂)")
				secondTest := b.TermAs[Fun[env, Bool]](
					"λρ:(num → A). «chartTest»(A₁, «decoded»(n + card(E), ρ), β, g, Z₃, Z₄)")
				first := b.Have(
					"a nonzero coordinate with the inclusion of the first charts is definable",
					"ring_definable(restrict_field(L, k), "+
						"    x + (n + card(E)), "+
						"    λρ:(num → A). W(«decoded»(n + card(E), ρ)), "+
						"    λρ:(num → A). "+
						"        (∃e:A. e ∈ E ∧ decode_tuple(«wcRing»(k), n + card(E), x, ρ, ι(e)) ≠ L.zero) ∧ "+
						"        «chartTest»(A₀, «decoded»(n + card(E), ρ), α, f, Z₁, Z₂))",
					By(nonzero, firstChart, At(rfc.DefinableConjunction, constants, xm, domain, coordinate, firstTest)))
				firstPair := b.TermAs[Fun[env, Bool]](
					"λρ:(num → A). " +
						"    (∃e:A. e ∈ E ∧ decode_tuple(«wcRing»(k), n + card(E), x, ρ, ι(e)) ≠ L.zero) ∧ " +
						"    «chartTest»(A₀, «decoded»(n + card(E), ρ), α, f, Z₁, Z₂)")
				b.Show(
					"with the inclusion of the second charts it is D",
					Simp(Fwd(DDef)),
					By(first, secondChart, At(rfc.DefinableConjunction, constants, xm, domain, firstPair, secondTest)))
			}))
		a.Take(m)
		a.Take(D)
		a.Show(
			"m is n plus the size of E, and D the test",
			By(lessEq, classes, local, definable))
	}),
})}
