package tensor_mean_width

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_scalar_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// TriangleDegeneration — over a field, every spectral point on three distinct sites values the
// diagonal of size m² on them at most the triangle of three wires of size 2m, one on each pair of
// sites. Over an infinite field the diagonal, its labels the pairs (i, j) of indices below m, is the
// value at zero of a polynomial curve whose value at every nonzero parameter t is a restriction of
// the triangle: the wires read i, j and the complement k = 2m − 1 − (i + j) at their two ends, the
// endpoint weights are powers of t, and they multiply to t to the power (i + j + k − (2m − 1))² +
// (2m − 1 − (i + j + k))² beyond a common padding, which vanishes only when the three labels agree;
// PolynomialCurve then compares the values. A finite field is first embedded in an algebraically
// closed one, where every spectral point extends.
var TriangleDegeneration = triangleDegenerationThm{family.Add(registry.ProofEntry{
	Name: "TriangleDegeneration",
	Key:  "prop_da6a679e8581e6f5",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀x y z:B. ∀f:(site_tensor(A, B) → real). ∀m:num.",
		Hypotheses: []string{
			"∃F:field_on(A). R = field_ring(F)",
			"x ≠ y",
			"y ≠ z",
			"z ≠ x",
			"0 < m",
			"asymptotic_spectrum(R, {x, y, z}, f)",
		},
		Conclusion: "f(site_diagonal(R, {x, y, z}, number_labels(m * m))) ≤ " +
			"f(site_product(R, " +
			"        site_diagonal(R, {x, y}, number_labels(2 * m)), " +
			"        site_product(R, " +
			"            site_diagonal(R, {y, z}, number_labels(2 * m)), " +
			"            site_diagonal(R, {z, x}, number_labels(2 * m)))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The square of a number is the square of its complement to L, corrected by 2·L times it.
		complementSquare := ctx.Lemma(Statement{
			Binders:    "∀u v L:num.",
			Hypotheses: []string{"u + v = L"},
			Conclusion: "u ^ 2 + 2 * L * v = L ^ 2 + v ^ 2",
		}, func(arg *Argument, u, v, L *Expr[Nat], sum Fact) {
			arg.Show(
				"expand (u + v)²",
				ByArith(sum))
		})
		// The three endpoint exponents of a word of the triangle add up to twice L² plus the squared
		// deviation of the index sum i + j + k from L, whichever side of L it falls on.
		triangleExponent := ctx.Lemma(Statement{
			Binders: "∀L i j k:num.",
			Hypotheses: []string{
				"i ≤ L",
				"j ≤ L",
				"k ≤ L",
			},
			Conclusion: "(L - i) ^ 2 + 2 * i * j + ((L - j) ^ 2 + 2 * j * k) + ((L - k) ^ 2 + 2 * k * i) = " +
				"2 * L ^ 2 + (i + j + k - L) ^ 2 + (L - (i + j + k)) ^ 2",
		}, func(arg *Argument, L, i, j, k *Expr[Nat], iBelow, jBelow, kBelow Fact) {
			iBack := arg.Have(
				"L − i and i add back to L",
				"L - i + i = L",
				ByArith(iBelow))
			iSquare := arg.Have(
				"so the square of L − i is L² + i² − 2·L·i",
				"(L - i) ^ 2 + 2 * L * i = L ^ 2 + i ^ 2",
				By(iBack, At(complementSquare, arg.TermAs[Nat]("L - i"), i, L)))
			jBack := arg.Have(
				"L − j and j add back to L",
				"L - j + j = L",
				ByArith(jBelow))
			jSquare := arg.Have(
				"so the square of L − j is L² + j² − 2·L·j",
				"(L - j) ^ 2 + 2 * L * j = L ^ 2 + j ^ 2",
				By(jBack, At(complementSquare, arg.TermAs[Nat]("L - j"), j, L)))
			kBack := arg.Have(
				"L − k and k add back to L",
				"L - k + k = L",
				ByArith(kBelow))
			kSquare := arg.Have(
				"so the square of L − k is L² + k² − 2·L·k",
				"(L - k) ^ 2 + 2 * L * k = L ^ 2 + k ^ 2",
				By(kBack, At(complementSquare, arg.TermAs[Nat]("L - k"), k, L)))
			total := arg.Have(
				"adding the three, with the cross terms, gives 3·L² + (i + j + k)² beside 2·L·(i + j + k)",
				"(L - i) ^ 2 + "+
					"2 * i * j + "+
					"((L - j) ^ 2 + 2 * j * k) + "+
					"((L - k) ^ 2 + 2 * k * i) + "+
					"2 * L * (i + j + k) = "+
					"3 * L ^ 2 + (i + j + k) ^ 2",
				ByArith(iSquare, jSquare, kSquare))
			sum := arg.TermAs[Nat]("i + j + k")
			arg.Cases(arg.TermAs[Bool]("i + j + k ≤ L"))
			arg.When(
				"the indices sum to at most L",
				func(b *Argument, atMost Fact) {
					back := b.Have(
						"L − (i + j + k) and i + j + k add back to L",
						"L - (i + j + k) + (i + j + k) = L",
						ByArith(atMost))
					deviation := b.Have(
						"expand the square of the deficit L − (i + j + k)",
						"(L - (i + j + k)) ^ 2 + 2 * L * (i + j + k) = L ^ 2 + (i + j + k) ^ 2",
						By(back, At(complementSquare, b.TermAs[Nat]("L - (i + j + k)"), sum, L)))
					noExcess := b.Have(
						"there is no excess over L",
						"i + j + k - L = 0",
						ByArith(atMost))
					b.Show(
						"cancel 2·L·(i + j + k)",
						ByArith(total, deviation, noExcess))
				})
			arg.Otherwise(
				"the indices sum to more than L",
				func(b *Argument, above Fact) {
					back := b.Have(
						"the excess and L add back to i + j + k",
						"i + j + k - L + L = i + j + k",
						ByArith(above))
					deviation := b.Have(
						"expand the square of the excess i + j + k − L",
						"(i + j + k - L) ^ 2 + 2 * (i + j + k) * L = (i + j + k) ^ 2 + L ^ 2",
						By(back, At(complementSquare, b.TermAs[Nat]("i + j + k - L"), L, sum)))
					noDeficit := b.Have(
						"there is no deficit below L",
						"L - (i + j + k) = 0",
						ByArith(above))
					b.Show(
						"cancel 2·L·(i + j + k)",
						ByArith(total, deviation, noDeficit))
				})
		})
		// Three pairs (a, b), (c, d), (e, f) of sum at most L that chain a = c, d = f and leave the
		// same complement to L at the first and last are equal pairs exactly when c + d + (L − (a + b))
		// is L.
		sumLevelLabels := ctx.Lemma(Statement{
			Binders: "∀L a b c d e f:num.",
			Hypotheses: []string{
				"a + b ≤ L",
				"c + d ≤ L",
				"e + f ≤ L",
			},
			Conclusion: "a = c ∧ d = f ∧ L - (a + b) = L - (e + f) ∧ c + d + (L - (a + b)) = L ⇔ " +
				"a = c ∧ b = d ∧ e = c ∧ f = d",
		}, func(arg *Argument, L, a, b, c, d, e, f *Expr[Nat], first, second, third Fact) {
			arg.Show(
				"linear arithmetic on the six indices",
				ByArith(first, second, third))
		})
		// In a field, t^a / t^d · (t^b · t^c) = t^e for t ≠ 0 when a + b + c = d + e.
		cancelPaddedPower := ctx.Lemma(Statement{
			Binders: "∀F:field_on(A). ∀t:A. ∀a b c d e:num.",
			Hypotheses: []string{
				"t ∈ F.carrier",
				"t ≠ F.zero",
				"a + b + c = d + e",
			},
			Conclusion: "monoid_pow(F.mul, F.one, t, a) / " +
				"monoid_pow(F.mul, F.one, t, d) * " +
				"(monoid_pow(F.mul, F.one, t, b) * monoid_pow(F.mul, F.one, t, c)) = " +
				"monoid_pow(F.mul, F.one, t, e)",
		}, func(
			arg *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			a, b, c, d, e *Expr[Nat],
			inF, nonzero, exponents Fact,
		) {
			ring := field.RingOn.Read(F)
			fieldOps := arg.TermAs[field.FieldOps[A]]("F")
			powers := arg.Have(
				"the powers of F multiply in its multiplicative monoid",
				"comm_monoid_on(F.carrier, F.mul, F.one)",
				By(ring, comm_ring.MulMonoidOn.At(arg.TermAs[RingOps[A]]("field_ring(F)"))))
			powersIn := arg.Have(
				"every power of t lies in F",
				"∀n:num. monoid_pow(F.mul, F.one, t, n) ∈ F.carrier",
				arg.ForEach(func(n *Expr[Nat]) Action { return By(inF, At(comm_monoid.PowIn.Read(powers), t, n)) }))
			splitBC := arg.Have(
				"the powers of t at b and c multiply to the power at b + c",
				"monoid_pow(F.mul, F.one, t, b + c) = "+
					"monoid_pow(F.mul, F.one, t, b) * monoid_pow(F.mul, F.one, t, c)",
				By(inF, At(comm_monoid.PowAddOn.Read(powers), t, b, c)))
			splitABC := arg.Have(
				"and those at a and b + c to the power at a + (b + c)",
				"monoid_pow(F.mul, F.one, t, a + (b + c)) = "+
					"monoid_pow(F.mul, F.one, t, a) * monoid_pow(F.mul, F.one, t, b + c)",
				By(inF, At(comm_monoid.PowAddOn.Read(powers), t, a, arg.TermAs[Nat]("b + c"))))
			splitDE := arg.Have(
				"and those at d and e to the power at d + e",
				"monoid_pow(F.mul, F.one, t, d + e) = "+
					"monoid_pow(F.mul, F.one, t, d) * monoid_pow(F.mul, F.one, t, e)",
				By(inF, At(comm_monoid.PowAddOn.Read(powers), t, d, e)))
			regrouped := arg.Have(
				"regroup the exponents",
				"a + (b + c) = d + e",
				ByArith(exponents))
			threePowers := arg.Have(
				"so the three powers multiply to the padding times the power at e",
				"monoid_pow(F.mul, F.one, t, a) * "+
					"(monoid_pow(F.mul, F.one, t, b) * monoid_pow(F.mul, F.one, t, c)) = "+
					"monoid_pow(F.mul, F.one, t, d) * monoid_pow(F.mul, F.one, t, e)",
				By(regrouped, splitABC, splitBC, splitDE))
			paddingNonzero := arg.Have(
				"the padding t^d is not zero",
				"monoid_pow(F.mul, F.one, t, d) ≠ F.zero",
				By(F, inF, nonzero, field.PowEqZeroOn.At(fieldOps, t, d)))
			paddingInverseIn := arg.Have(
				"its inverse lies in F",
				"F.inv(monoid_pow(F.mul, F.one, t, d)) ∈ F.carrier",
				By(F, powersIn.At(d), field.InvIn.At(fieldOps, arg.TermAs[A]("monoid_pow(F.mul, F.one, t, d)"))))
			productBCIn := arg.Have(
				"t^b · t^c lies in F",
				"monoid_pow(F.mul, F.one, t, b) * monoid_pow(F.mul, F.one, t, c) ∈ F.carrier",
				By(
					powersIn.At(b),
					powersIn.At(c),
					At(comm_monoid.OpIn.Read(powers),
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, b)"),
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, c)"))))
			divisionAsInverse := arg.Have(
				"dividing by t^d multiplies by its inverse",
				"monoid_pow(F.mul, F.one, t, a) / monoid_pow(F.mul, F.one, t, d) = "+
					"F.inv(monoid_pow(F.mul, F.one, t, d)) * monoid_pow(F.mul, F.one, t, a)",
				By(
					F,
					paddingInverseIn,
					powersIn.At(a),
					powersIn.At(d),
					field.DivMulInvOn.At(
						fieldOps,
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, a)"),
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, d)")),
					At(comm_monoid.CommOn.Read(powers),
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, a)"),
						arg.TermAs[A]("F.inv(monoid_pow(F.mul, F.one, t, d))"))))
			inverseFirst := arg.Have(
				"regroup the inverse of the padding in front",
				"monoid_pow(F.mul, F.one, t, a) / "+
					"monoid_pow(F.mul, F.one, t, d) * "+
					"(monoid_pow(F.mul, F.one, t, b) * monoid_pow(F.mul, F.one, t, c)) = "+
					"F.inv(monoid_pow(F.mul, F.one, t, d)) * "+
					"(monoid_pow(F.mul, F.one, t, a) * "+
					"    (monoid_pow(F.mul, F.one, t, b) * monoid_pow(F.mul, F.one, t, c)))",
				By(
					paddingInverseIn,
					productBCIn,
					divisionAsInverse,
					powersIn.At(a),
					At(comm_monoid.AssocOn.Read(powers),
						arg.TermAs[A]("F.inv(monoid_pow(F.mul, F.one, t, d))"),
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, a)"),
						arg.TermAs[A]("F.mul(monoid_pow(F.mul, F.one, t, b), monoid_pow(F.mul, F.one, t, c))"))))
			inverseCancels := arg.Have(
				"the padding times its inverse is one",
				"F.inv(monoid_pow(F.mul, F.one, t, d)) * monoid_pow(F.mul, F.one, t, d) = F.one",
				By(
					F,
					paddingNonzero,
					powersIn.At(d),
					field.MulLeftInverseOn.At(fieldOps, arg.TermAs[A]("monoid_pow(F.mul, F.one, t, d)"))))
			cancelled := arg.Have(
				"so the inverse cancels the padding against t^d · t^e",
				"F.inv(monoid_pow(F.mul, F.one, t, d)) * "+
					"(monoid_pow(F.mul, F.one, t, d) * monoid_pow(F.mul, F.one, t, e)) = "+
					"monoid_pow(F.mul, F.one, t, e)",
				By(
					inverseCancels,
					paddingInverseIn,
					powersIn.At(d),
					powersIn.At(e),
					At(comm_monoid.AssocOn.Read(powers),
						arg.TermAs[A]("F.inv(monoid_pow(F.mul, F.one, t, d))"),
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, d)"),
						arg.TermAs[A]("monoid_pow(F.mul, F.one, t, e)")),
					At(comm_monoid.LeftIdentityOn.Read(powers), arg.TermAs[A]("monoid_pow(F.mul, F.one, t, e)"))))
			arg.Show(
				"chain the three equations",
				By(cancelled, inverseFirst, threePowers))
		})
		// The construction over an infinite field: the square diagonal is the start of a polynomial
		// curve of restrictions of the triangle.
		overInfiniteField := ctx.Lemma(Statement{
			Binders: "∀F:field_on(A). ∀x y z:B. ∀f:(site_tensor(A, B) → real). ∀m:num.",
			Hypotheses: []string{
				"infinite(F.carrier)",
				"x ≠ y",
				"y ≠ z",
				"z ≠ x",
				"0 < m",
				"asymptotic_spectrum(field_ring(F), {x, y, z}, f)",
			},
			Conclusion: "f(site_diagonal(field_ring(F), {x, y, z}, number_labels(m * m))) ≤ " +
				"f(site_product(field_ring(F), " +
				"        site_diagonal(field_ring(F), {x, y}, number_labels(2 * m)), " +
				"        site_product(field_ring(F), " +
				"            site_diagonal(field_ring(F), {y, z}, number_labels(2 * m)), " +
				"            site_diagonal(field_ring(F), {z, x}, number_labels(2 * m)))))",
			Abbrev: Abbrev{
				{Name: "complement", Text: "λu:(num → num). r - (u(0) + u(1))"},
				{Name: "wireAgreement", Text: "λv:(B → num → num). " +
					"    (v(x, 0) = v(y, 0) ∧ v(y, 1) = v(z, 1)) ∧ «complement»(v(z)) = «complement»(v(x))"},
				{Name: "wireIndexSum", Text: "λv:(B → num → num). v(y, 0) + v(y, 1) + «complement»(v(x))"},
				{Name: "deviationExponent", Text: "λv:(B → num → num). " +
					"    («wireIndexSum»(v) - r) ^ 2 + (r - «wireIndexSum»(v)) ^ 2"},
				{Name: "localExponent", Text: "λi j:num. (r - i) ^ 2 + 2 * i * j"},
				{Name: "parameterPower", Text: "λt:A. λe:num. monoid_pow(F.mul, F.one, t, e)"},
			},
		}, func(
			arg *Argument,
			F field.FieldFact[on.F],
			x, y, z *Expr[B],
			f *Arrow[SiteTensor[A, B], Real],
			m *Expr[Nat],
			infiniteField, xy, yz, zx, positive, spectral Fact,
		) {
			type word = Fun2[B, Nat, Nat]
			type label = Fun[Nat, Nat]
			ring := field.RingOn.Read(F)
			fieldRing := arg.TermAs[RingOps[A]]("field_ring(F)")
			padding := arg.TermAs[word]("λs:B. λk:num. 0")
			J, JDef := arg.LetAs[Set[B]]("J", "{x, y, z}")
			L, LDef := arg.LetAs[Set[label]](
				"L", "{label_pair(u, v):num → num | "+
					"    u:num → num, "+
					"    v:num → num | "+
					"    u ∈ number_labels(m) ∧ v ∈ number_labels(m)}")
			r, rDef := arg.LetAs[Nat]("r", "2 * m - 1")
			D, DDef := arg.LetAs[SiteTensor[A, B]]("D", "site_diagonal(field_ring(F), J, L)")
			W1, W1Def := arg.LetAs[SiteTensor[A, B]](
				"W₁", "site_diagonal(field_ring(F), {x, y}, number_labels(2 * m))")
			W2, W2Def := arg.LetAs[SiteTensor[A, B]](
				"W₂", "site_diagonal(field_ring(F), {y, z}, number_labels(2 * m))")
			W3, W3Def := arg.LetAs[SiteTensor[A, B]](
				"W₃", "site_diagonal(field_ring(F), {z, x}, number_labels(2 * m))")
			U, UDef := arg.LetAs[SiteTensor[A, B]](
				"U", "site_product(field_ring(F), W₁, site_product(field_ring(F), W₂, W₃))")
			// The local label maps: each wire reads one index of the square label at its two ends, the
			// third wire the complement to r, and every wire carries the zero label off its ends.
			_, aDef := arg.LetAs[Fun2[B, label, label]](
				"a", "λs:B. λu:(num → num). COND(s ∈ {x, y}, number_label(u(0)), λk:num. 0)")
			_, bDef := arg.LetAs[Fun2[B, label, label]](
				"b", "λs:B. λu:(num → num). COND(s ∈ {y, z}, number_label(u(1)), λk:num. 0)")
			_, cDef := arg.LetAs[Fun2[B, label, label]](
				"c", "λs:B. λu:(num → num). COND(s ∈ {z, x}, number_label(«complement»(u)), λk:num. 0)")
			φ, φDef := arg.LetAs[Fun2[B, label, label]](
				"φ", "λs:B. λu:(num → num). label_pair(a(s, u), label_pair(b(s, u), c(s, u)))")
			// The curve: at a word whose wire indices agree, the monomial of the deviation exponent.
			P, PDef := arg.LetAs[Fun2[word, Nat, A]](
				"P", "λv:(B → num → num). "+
					"    COND(v ∈ indexed_functions(J, λs:B. λk:num. 0, D.labels) ∧ «wireAgreement»(v), "+
					"        basis_vector(field_ring(F).zero, field_ring(F).one, «deviationExponent»(v)), "+
					"        vec_zero(field_ring(F).zero))")
			nonempty := arg.Have(
				"J has a site",
				"J ≠ ∅",
				BySets(JDef))
			finiteLastTwo := arg.Have(
				"{y, z} is finite",
				"finite({y, z})",
				By(finite_set.FiniteSing.At(z), finite_set.FiniteInsert.At(y, arg.TermAs[Set[B]]("{z}"))))
			finiteSites := arg.Have(
				"so is J",
				"finite(J)",
				By(Normalized, JDef, finiteLastTwo, finite_set.FiniteInsert.At(x, arg.TermAs[Set[B]]("{y, z}"))))
			square := arg.Conjuncts(
				arg.Have(
					"the square alphabet is finite, of size m·m, and decoded by its first two coordinates",
					"finite(L) ∧ "+
						"card(L) = m * m ∧ "+
						"(∀u:(num → num). "+
						"    u ∈ L ⇒ u(0) < m ∧ u(1) < m ∧ label_pair(number_label(u(0)), number_label(u(1))) = u)",
					Simp(Fwd(LDef)),
					Cite(NumberLabelPairs, m)),
				"L is finite",
				"L has m·m labels",
				"a label of L is decoded by its first two coordinates, both below m")
			squareFinite, squareSize, decoding := square[0], square[1], square[2]
			wireLabels := arg.TermAs[Set[label]]("number_labels(2 * m)")
			wireAlphabet := site_tensor.NumberLabelsCard.At(arg.TermAs[Nat]("2 * m"))
			firstEdge := arg.Have(
				"the first wire's ends lie in J",
				"{x, y} ⊆ J",
				BySets(JDef))
			secondEdge := arg.Have(
				"the second wire's ends lie in J",
				"{y, z} ⊆ J",
				BySets(JDef))
			thirdEdge := arg.Have(
				"the third wire's ends lie in J",
				"{z, x} ⊆ J",
				BySets(JDef))
			W1On := arg.Have(
				"the first wire lies on J",
				"site_tensor_on(field_ring(F), J, W₁)",
				By(
					Normalized,
					ring,
					finiteSites,
					firstEdge,
					W1Def,
					wireAlphabet,
					site_tensor.DiagonalOn.At(fieldRing, J, arg.TermAs[Set[B]]("{x, y}"), wireLabels)))
			W1Labels := arg.Have(
				"it has the full wire alphabet at its ends and the zero label elsewhere",
				"W₁.labels = λs:B. COND(s ∈ {x, y}, number_labels(2 * m), {λk:num. 0})",
				By(
					Normalized,
					W1Def,
					site_tensor.SiteDiagonalDef.At(fieldRing, arg.TermAs[Set[B]]("{x, y}"), wireLabels),
					site_tensor.SiteLabelsDef))
			W2On := arg.Have(
				"the second wire lies on J",
				"site_tensor_on(field_ring(F), J, W₂)",
				By(
					Normalized,
					ring,
					finiteSites,
					secondEdge,
					W2Def,
					wireAlphabet,
					site_tensor.DiagonalOn.At(fieldRing, J, arg.TermAs[Set[B]]("{y, z}"), wireLabels)))
			W2Labels := arg.Have(
				"with the wire alphabet at y and z",
				"W₂.labels = λs:B. COND(s ∈ {y, z}, number_labels(2 * m), {λk:num. 0})",
				By(
					Normalized,
					W2Def,
					site_tensor.SiteDiagonalDef.At(fieldRing, arg.TermAs[Set[B]]("{y, z}"), wireLabels),
					site_tensor.SiteLabelsDef))
			W3On := arg.Have(
				"the third wire lies on J",
				"site_tensor_on(field_ring(F), J, W₃)",
				By(
					Normalized,
					ring,
					finiteSites,
					thirdEdge,
					W3Def,
					wireAlphabet,
					site_tensor.DiagonalOn.At(fieldRing, J, arg.TermAs[Set[B]]("{z, x}"), wireLabels)))
			W3Labels := arg.Have(
				"with the wire alphabet at z and x",
				"W₃.labels = λs:B. COND(s ∈ {z, x}, number_labels(2 * m), {λk:num. 0})",
				By(
					Normalized,
					W3Def,
					site_tensor.SiteDiagonalDef.At(fieldRing, arg.TermAs[Set[B]]("{z, x}"), wireLabels),
					site_tensor.SiteLabelsDef))
			innerOn := arg.Have(
				"the product of the last two wires lies on J",
				"site_tensor_on(field_ring(F), J, site_product(field_ring(F), W₂, W₃))",
				By(ring, W2On, W3On, site_tensor.ProductOn.At(fieldRing, J, W2, W3)))
			UOn := arg.Have(
				"so does the triangle U",
				"site_tensor_on(field_ring(F), J, U)",
				By(
					Normalized,
					ring,
					W1On,
					innerOn,
					UDef,
					site_tensor.ProductOn.At(
						fieldRing, J, W1, arg.TermAs[SiteTensor[A, B]]("site_product(field_ring(F), W₂, W₃)"))))
			DOn := arg.Have(
				"the square diagonal D lies on J",
				"site_tensor_on(field_ring(F), J, D)",
				By(
					Normalized,
					ring,
					finiteSites,
					squareFinite,
					DDef,
					set_order.SubsetRefl.At(J),
					site_tensor.DiagonalOn.At(fieldRing, J, J, L)))
			DLabels := arg.Have(
				"it has the square alphabet L at every site of J",
				"D.labels = λs:B. COND(s ∈ J, L, {λk:num. 0})",
				By(Normalized, DDef, site_tensor.SiteDiagonalDef.At(fieldRing, J, L), site_tensor.SiteLabelsDef))
			xIn := arg.Have(
				"x is a site of J",
				"x ∈ J",
				BySets(JDef))
			yIn := arg.Have(
				"so is y",
				"y ∈ J",
				BySets(JDef))
			zIn := arg.Have(
				"and z",
				"z ∈ J",
				BySets(JDef))
			// A word of D survives at zero exactly when it repeats one square label on J.
			zeroLevelSupport := arg.Have(
				"a word repeats one square label on J exactly when it is a "+
					"word of D whose wire indices agree and lie on the level r",
				"∀v:(B → num → num). "+
					"    (∃p:(num → num). p ∈ L ∧ v = λs:B. COND(s ∈ J, p, λk:num. 0)) ⇔ "+
					"    v ∈ indexed_functions(J, λs:B. λk:num. 0, D.labels) ∧ "+
					"    (v(x, 0) = v(y, 0) ∧ "+
					"        v(y, 1) = v(z, 1) ∧ "+
					"        r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1))) ∧ "+
					"    (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
					"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2 = "+
					"    0",
				Derive(func(b *Argument) {
					v := b.FixAs[word]("v")
					b.Iff()
					b.Forward(
						"a word repeating a square label p is a word of D whose wire indices agree on the level r",
						func(c *Argument, repeated Fact) {
							p, repetition := c.UnpackAs[label](repeated, "p")
							parts := c.Conjuncts(
								repetition,
								"p is a square label",
								"v reads p on J and zero elsewhere")
							pInSquare, vRepeats := parts[0], parts[1]
							isWord := c.Have(
								"v is a word of D",
								"v ∈ indexed_functions(J, λs:B. λk:num. 0, D.labels)",
								Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
								Simp(Fwd(DLabels), Fwd(vRepeats)),
								BySets(pInSquare))
							atX := c.Have(
								"v reads p at x",
								"v(x) = p",
								By(xIn, vRepeats))
							atY := c.Have(
								"and at y",
								"v(y) = p",
								By(yIn, vRepeats))
							atZ := c.Have(
								"and at z",
								"v(z) = p",
								By(zIn, vRepeats))
							pLevel := c.Have(
								"p's two indices sum to at most r",
								"p(0) + p(1) ≤ r",
								ByArith(rDef, positive, pInSquare, decoding.At(p)))
							agreement := c.Have(
								"so the wire indices agree",
								"v(x, 0) = v(y, 0) ∧ v(y, 1) = v(z, 1) ∧ r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1))",
								By(Normalized, atX, atY, atZ))
							onLevel := c.Have(
								"the indices of p and its complement to r sum to r",
								"v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) = r",
								Simp(Fwd(atX), Fwd(atY), Fwd(atZ)),
								ByArith(pLevel))
							noDeviation := c.Have(
								"so the deviation exponent is zero",
								"(v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"(r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2 = "+
									"0",
								Simp(Fwd(onLevel)),
								Arith(),
								TrivialNormalized())
							c.Show(
								"v survives",
								By(noDeviation, isWord, agreement))
						})
					b.Backward(
						"a word of D whose wire indices agree on the level r repeats its label at y",
						func(c *Argument, survives Fact) {
							parts := c.Conjuncts(
								survives,
								"v is a word of D",
								"the first wire's indices agree",
								"the second wire's indices agree",
								"the third wire's complements agree",
								"the deviation exponent is zero")
							isWord := parts[0]
							vx := c.TermAs[label]("v(x)")
							vy := c.TermAs[label]("v(y)")
							vz := c.TermAs[label]("v(z)")
							coordinate := func(site *Expr[B]) Fact {
								return indexed_functions.IndexedFunctionsCoordinate.At(
									J, padding, c.TermAs[Fun2[B, label, Bool]]("D.labels"), site, v)
							}
							xLabels := c.Have(
								"x carries the square labels",
								"D.labels(x) = L",
								By(DLabels, xIn))
							xSquare := c.Have(
								"v's label at x is a square label",
								"v(x) ∈ L",
								By(Normalized, isWord, xIn, xLabels, coordinate(x)))
							xLevel := c.Have(
								"its indices sum to at most r",
								"v(x, 0) + v(x, 1) ≤ r",
								ByArith(rDef, positive, xSquare, decoding.At(vx)))
							yLabels := c.Have(
								"so does y",
								"D.labels(y) = L",
								By(DLabels, yIn))
							ySquare := c.Have(
								"v's label at y is a square label",
								"v(y) ∈ L",
								By(Normalized, isWord, yIn, yLabels, coordinate(y)))
							yLevel := c.Have(
								"its indices sum to at most r",
								"v(y, 0) + v(y, 1) ≤ r",
								ByArith(rDef, positive, ySquare, decoding.At(vy)))
							zLabels := c.Have(
								"and z",
								"D.labels(z) = L",
								By(DLabels, zIn))
							zSquare := c.Have(
								"v's label at z is a square label",
								"v(z) ∈ L",
								By(Normalized, isWord, zIn, zLabels, coordinate(z)))
							zLevel := c.Have(
								"its indices sum to at most r",
								"v(z, 0) + v(z, 1) ≤ r",
								ByArith(rDef, positive, zSquare, decoding.At(vz)))
							deviation := c.TermAs[Nat]("v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r")
							shortfall := c.TermAs[Nat]("r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))")
							two := c.TermAs[Nat]("2")
							squaresZero := c.Have(
								"both squares in the deviation exponent vanish",
								"(v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 = 0 ∧ "+
									"(r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2 = 0",
								ByArith(parts[4], survives))
							differencesZero := c.Have(
								"so do the two truncated differences",
								"v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r = 0 ∧ "+
									"r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1)))) = 0",
								By(
									squaresZero,
									survives,
									nat_arith.PowEqZero.At(deviation, two),
									nat_arith.PowEqZero.At(shortfall, two)))
							onLevel := c.Have(
								"the wire indices lie on the level r",
								"v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) = r",
								ByArith(differencesZero))
							indicesAgree := c.Have(
								"on the level r the chained wire indices determine both indices at every site",
								"v(x, 0) = v(y, 0) ∧ v(x, 1) = v(y, 1) ∧ v(z, 0) = v(y, 0) ∧ v(z, 1) = v(y, 1)",
								By(
									xLevel,
									yLevel,
									zLevel,
									parts[1],
									parts[2],
									onLevel,
									parts[3],
									At(
										sumLevelLabels,
										r,
										c.TermAs[Nat]("v(x, 0)"),
										c.TermAs[Nat]("v(x, 1)"),
										c.TermAs[Nat]("v(y, 0)"),
										c.TermAs[Nat]("v(y, 1)"),
										c.TermAs[Nat]("v(z, 0)"),
										c.TermAs[Nat]("v(z, 1)"))))
							labelsAgree := c.Have(
								"equal indices decode to equal square labels",
								"v(x) = v(y) ∧ v(z) = v(y)",
								By(indicesAgree, xSquare, ySquare, zSquare, decoding.At(vx), decoding.At(vy), decoding.At(vz)))
							c.Take(vy)
							repeats := c.Have(
								"v repeats its label at y on J",
								"v = λs:B. COND(s ∈ J, v(y), λk:num. 0)",
								Funext(),
								Derive(func(d *Argument) {
									s := d.FixAs[B]("s")
									active := d.Assuming(
										d.TermAs[Bool]("s ∈ J"),
										"off J a word of D reads the zero label",
										Given(func(e *Argument, inactive Fact) {
											e.Show(
												"the zero label",
												By(
													Normalized,
													inactive,
													isWord,
													indexed_functions.IndexedFunctionsInactive.At(
														J, padding, e.TermAs[Fun2[B, label, Bool]]("D.labels"), s, v)))
										}))
									vertex := d.Have(
										"a site of J is one of the three vertices",
										"s = x ∨ s = y ∨ s = z",
										BySets(JDef, active))
									d.Show(
										"and each vertex reads v's label at y",
										By(Normalized, Broadcast, active, labelsAgree, vertex))
								}))
							c.Show(
								"that label is a square label",
								By(repeats, ySquare))
						})
				}))
			// At zero the curve is the square diagonal.
			zeroEvaluation := arg.Have(
				"at zero the curve gives the coefficients of D",
				"∀v:(B → num → num). polynomial_over(F.carrier, P(v)) ∧ polynomial_eval(P(v), F.zero) = D.coeff(v)",
				Derive(func(b *Argument) {
					b.FixAs[word]("v")
					coordinate := b.TermAs[Fun[Nat, A]]("P(v)")
					exponent := b.TermAs[Nat](
						"(v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + " +
							"(r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2")
					coordinatePolynomial := b.Have(
						"P(v) is a polynomial over F",
						"polynomial_over(F.carrier, P(v))",
						Derive(func(c *Argument) {
							compatible := c.Assuming(
								c.TermAs[Bool](
									"v ∈ indexed_functions(J, λs:B. λk:num. 0, D.labels) ∧ "+
										"(v(x, 0) = v(y, 0) ∧ v(y, 1) = v(z, 1) ∧ r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1)))"),
								"at any other word P(v) is the zero polynomial",
								Given(func(d *Argument, incompatible Fact) {
									zeroCoordinate := d.Have(
										"P(v) is zero there",
										"P(v) = vec_zero(field_ring(F).zero)",
										By(incompatible, PDef))
									d.Show(
										"the zero polynomial is over F",
										By(Normalized, ring, zeroCoordinate, polynomial.VecZeroOver.At(fieldRing)))
								}))
							monomial := c.Have(
								"at a word of D with agreeing wire indices P(v) is a monomial",
								"P(v) = "+
									"basis_vector(field_ring(F).zero, "+
									"    field_ring(F).one, "+
									"    (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2)",
								By(PDef, compatible))
							c.Show(
								"a monomial is over F",
								By(ring, monomial, polynomial.BasisVectorOver.At(fieldRing, exponent)))
						}))
					valueAtZero := b.Have(
						"its value at zero is its constant coefficient",
						"polynomial_eval(P(v), F.zero) = P(v, 0)",
						By(ring, coordinatePolynomial, polynomial_evaluation.EvalAtZero.At(fieldRing, coordinate)))
					constantCoefficient := b.Have(
						"which is one exactly at the surviving words of exponent zero",
						"P(v, 0) = "+
							"COND(v ∈ indexed_functions(J, λs:B. λk:num. 0, D.labels) ∧ "+
							"    (v(x, 0) = v(y, 0) ∧ "+
							"        v(y, 1) = v(z, 1) ∧ "+
							"        r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1))) ∧ "+
							"    (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
							"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2 = "+
							"    0, "+
							"    field_ring(F).one, "+
							"    field_ring(F).zero)",
						By(
							PDef,
							vec_space.BasisVectorDef.At(
								b.TermAs[A]("field_ring(F).zero"),
								b.TermAs[A]("field_ring(F).one"),
								exponent,
								b.TermAs[Nat]("0")),
							vec_space.VecZeroDef.At(b.TermAs[A]("field_ring(F).zero"), b.TermAs[Nat]("0"))))
					diagonalCoefficient := b.Have(
						"D's coefficient is one exactly at the words repeating a square label",
						"D.coeff(v) = "+
							"COND(∃p:(num → num). p ∈ L ∧ v = λs:B. COND(s ∈ J, p, λk:num. 0), "+
							"    field_ring(F).one, "+
							"    field_ring(F).zero)",
						Simp(Fwd(DDef), Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
						Basic())
					b.Show(
						"the two conditions are the same",
						Simp(Fwd(valueAtZero), Fwd(constantCoefficient), Fwd(diagonalCoefficient), Fwd(zeroLevelSupport)),
						By(coordinatePolynomial))
				}))
			// The label maps send the square labels into the wire alphabets.
			firstLabelAdmissible := arg.Have(
				"the first label map sends square labels to labels of the first wire",
				"∀s:B. ∀u:(num → num). (s ∈ J ⇒ u ∈ L) ⇒ a(s, u) ∈ W₁.labels(s)",
				Derive(func(b *Argument) {
					b.FixAs[B]("s")
					u := b.FixAs[label]("u")
					square := b.Assume()
					atEnd := b.Assuming(
						b.TermAs[Bool]("s ∈ {x, y}"),
						"off the first wire both read the zero label",
						Given(func(c *Argument, offWire Fact) {
							zeroLabel := c.Have(
								"the map gives the zero label",
								"a(s, u) = λk:num. 0",
								By(offWire, aDef))
							onlyZero := c.Have(
								"the wire has only the zero label there",
								"W₁.labels(s) = {λk:num. 0}",
								By(offWire, W1Labels))
							c.Show(
								"the zero label is the wire's",
								BySets(onlyZero, zeroLabel))
						}))
					inSquare := b.Have(
						"u is a square label",
						"u ∈ L",
						BySets(atEnd, firstEdge, square))
					below := b.Have(
						"its first index is below 2m",
						"u(0) < 2 * m",
						ByArith(rDef, positive, inSquare, decoding.At(u)))
					inAlphabet := b.Have(
						"so its number label is in the wire alphabet",
						"number_label(u(0)) ∈ number_labels(2 * m)",
						BySets(below))
					reads := b.Have(
						"at an end the map reads the first index",
						"a(s, u) = number_label(u(0))",
						By(atEnd, aDef))
					alphabet := b.Have(
						"an end carries the full wire alphabet",
						"W₁.labels(s) = number_labels(2 * m)",
						By(atEnd, W1Labels))
					b.Show(
						"the label is the wire's",
						By(Normalized, alphabet, reads, inAlphabet))
				}))
			secondLabelAdmissible := arg.Have(
				"the second label map sends square labels to labels of the second wire",
				"∀s:B. ∀u:(num → num). (s ∈ J ⇒ u ∈ L) ⇒ b(s, u) ∈ W₂.labels(s)",
				Derive(func(b *Argument) {
					b.FixAs[B]("s")
					u := b.FixAs[label]("u")
					square := b.Assume()
					atEnd := b.Assuming(
						b.TermAs[Bool]("s ∈ {y, z}"),
						"off the second wire both read the zero label",
						Given(func(c *Argument, offWire Fact) {
							zeroLabel := c.Have(
								"the map gives the zero label",
								"b(s, u) = λk:num. 0",
								By(offWire, bDef))
							onlyZero := c.Have(
								"the wire has only the zero label there",
								"W₂.labels(s) = {λk:num. 0}",
								By(offWire, W2Labels))
							c.Show(
								"the zero label is the wire's",
								BySets(onlyZero, zeroLabel))
						}))
					inSquare := b.Have(
						"u is a square label",
						"u ∈ L",
						BySets(atEnd, secondEdge, square))
					below := b.Have(
						"its second index is below 2m",
						"u(1) < 2 * m",
						ByArith(rDef, positive, inSquare, decoding.At(u)))
					inAlphabet := b.Have(
						"so its number label is in the wire alphabet",
						"number_label(u(1)) ∈ number_labels(2 * m)",
						BySets(below))
					reads := b.Have(
						"at an end the map reads the second index",
						"b(s, u) = number_label(u(1))",
						By(atEnd, bDef))
					alphabet := b.Have(
						"an end carries the full wire alphabet",
						"W₂.labels(s) = number_labels(2 * m)",
						By(atEnd, W2Labels))
					b.Show(
						"the label is the wire's",
						By(Normalized, alphabet, reads, inAlphabet))
				}))
			thirdLabelAdmissible := arg.Have(
				"the third label map sends square labels to labels of the third wire",
				"∀s:B. ∀u:(num → num). (s ∈ J ⇒ u ∈ L) ⇒ c(s, u) ∈ W₃.labels(s)",
				Derive(func(b *Argument) {
					b.FixAs[B]("s")
					u := b.FixAs[label]("u")
					square := b.Assume()
					atEnd := b.Assuming(
						b.TermAs[Bool]("s ∈ {z, x}"),
						"off the third wire both read the zero label",
						Given(func(c *Argument, offWire Fact) {
							zeroLabel := c.Have(
								"the map gives the zero label",
								"c(s, u) = λk:num. 0",
								By(offWire, cDef))
							onlyZero := c.Have(
								"the wire has only the zero label there",
								"W₃.labels(s) = {λk:num. 0}",
								By(offWire, W3Labels))
							c.Show(
								"the zero label is the wire's",
								BySets(onlyZero, zeroLabel))
						}))
					inSquare := b.Have(
						"u is a square label",
						"u ∈ L",
						BySets(atEnd, thirdEdge, square))
					below := b.Have(
						"its complement to r is below 2m",
						"r - (u(0) + u(1)) < 2 * m",
						ByArith(rDef, positive, inSquare, decoding.At(u)))
					inAlphabet := b.Have(
						"so its number label is in the wire alphabet",
						"number_label(r - (u(0) + u(1))) ∈ number_labels(2 * m)",
						BySets(below))
					reads := b.Have(
						"at an end the map reads the complement",
						"c(s, u) = number_label(r - (u(0) + u(1)))",
						By(atEnd, cDef))
					alphabet := b.Have(
						"an end carries the full wire alphabet",
						"W₃.labels(s) = number_labels(2 * m)",
						By(atEnd, W3Labels))
					b.Show(
						"the label is the wire's",
						By(Normalized, alphabet, reads, inAlphabet))
				}))
			UAlphabet := arg.Have(
				"a label of the triangle pairs a label of the first wire with one of the other two",
				"∀s:B. "+
					"    U.labels(s) = "+
					"    {label_pair(u, v):num → num | "+
					"        u:num → num, "+
					"        v:num → num | "+
					"        u ∈ W₁.labels(s) ∧ v ∈ site_product(field_ring(F), W₂, W₃).labels(s)}",
				arg.ForEach(func(s *Expr[B]) Action {
					return By(
						Normalized,
						UDef,
						site_tensor.SiteProductDef.At(
							fieldRing,
							W1,
							arg.TermAs[SiteTensor[A, B]]("site_product(field_ring(F), W₂, W₃)")),
						site_tensor.SiteLabelsDef)
				}))
			pairedLabelAdmissible := arg.Have(
				"so φ sends square labels to labels of the triangle",
				"∀s:B. ∀u:(num → num). (s ∈ J ⇒ u ∈ L) ⇒ φ(s, u) ∈ U.labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					u := b.FixAs[label]("u")
					square := b.Assume()
					first := b.Have(
						"a(s, u) is a label of the first wire",
						"a(s, u) ∈ W₁.labels(s)",
						By(square, firstLabelAdmissible.At(s, u)))
					second := b.Have(
						"b(s, u) of the second",
						"b(s, u) ∈ W₂.labels(s)",
						By(square, secondLabelAdmissible.At(s, u)))
					third := b.Have(
						"c(s, u) of the third",
						"c(s, u) ∈ W₃.labels(s)",
						By(square, thirdLabelAdmissible.At(s, u)))
					inner := b.Have(
						"the inner pair is a label of the product of the last two wires",
						"label_pair(b(s, u), c(s, u)) ∈ site_product(field_ring(F), W₂, W₃).labels(s)",
						BySets(second, third))
					b.Show(
						"and the outer pair a label of the triangle",
						BySets(UAlphabet, φDef, first, second, third, inner))
				}))
			// At a word v of D, the triangle's coefficient at the image word under φ is one exactly when
			// the three wire indices agree.
			sourceCoefficient := arg.Have(
				"at a word of D the triangle's coefficient at the "+
					"image under φ tests whether the wire indices agree",
				Statement{
					Binders: "∀v:(B → num → num).",
					Hypotheses: []string{
						"v ∈ indexed_functions(J, λs:B. λk:num. 0, D.labels)",
					},
					Conclusion: "U.coeff(λs:B. COND(s ∈ J, φ(s, v(s)), λk:num. 0)) = " +
						"COND(v(x, 0) = v(y, 0) ∧ v(y, 1) = v(z, 1) ∧ r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1)), " +
						"    field_ring(F).one, " +
						"    field_ring(F).zero)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[word]("v")
					isWord := b.Assume()
					inSquare := b.Have(
						"v reads square labels on J",
						"∀s:B. s ∈ J ⇒ v(s) ∈ L",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							active := c.Assume()
							alphabet := c.Have(
								"s carries the square labels",
								"D.labels(s) = L",
								By(DLabels, active))
							c.Show(
								"a word reads a label of its site",
								By(
									Normalized,
									isWord,
									active,
									alphabet,
									indexed_functions.IndexedFunctionsCoordinate.At(
										J, padding, c.TermAs[Fun2[B, label, Bool]]("D.labels"), s, v)))
						}))
					A1, A1Def := b.LetAs[word]("A₁", "λs:B. a(s, v(s))")
					A1Word := b.Have(
						"A₁ is a word of the first wire",
						"∀s:B. A₁(s) ∈ W₁.labels(s)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							c.Show(
								"the first label map sends the square labels of v into the wire",
								By(A1Def, firstLabelAdmissible.At(s, c.TermAs[label]("v(s)")), inSquare.At(s)))
						}))
					A2, A2Def := b.LetAs[word]("A₂", "λs:B. b(s, v(s))")
					A2Word := b.Have(
						"A₂ is a word of the second wire",
						"∀s:B. A₂(s) ∈ W₂.labels(s)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							c.Show(
								"the second label map sends the square labels of v into the wire",
								By(A2Def, secondLabelAdmissible.At(s, c.TermAs[label]("v(s)")), inSquare.At(s)))
						}))
					A3, A3Def := b.LetAs[word]("A₃", "λs:B. c(s, v(s))")
					A3Word := b.Have(
						"A₃ is a word of the third wire",
						"∀s:B. A₃(s) ∈ W₃.labels(s)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							c.Show(
								"the third label map sends the square labels of v into the wire",
								By(A3Def, thirdLabelAdmissible.At(s, c.TermAs[label]("v(s)")), inSquare.At(s)))
						}))
					innerWord := b.Have(
						"pairing A₂ with A₃ gives a word of the product of the last two wires",
						"∀s:B. label_pair(A₂(s), A₃(s)) ∈ site_product(field_ring(F), W₂, W₃).labels(s)",
						b.ForEach(func(s *Expr[B]) Action { return BySets(A2Word.At(s), A3Word.At(s)) }))
					innerCoefficient := b.Have(
						"its coefficient is the product of the two wire coefficients",
						"site_product(field_ring(F), W₂, W₃).coeff(λs:B. label_pair(A₂(s), A₃(s))) = "+
							"W₂.coeff(A₂) * W₃.coeff(A₃)",
						By(A2Word, A3Word, site_tensor.ProductCoeffPairing.At(fieldRing, W2, W3, A2, A3)))
					imageWord := b.Have(
						"the nested pairs of A₁, A₂, A₃ spell the image of v under φ",
						"(λs:B. label_pair(A₁(s), label_pair(A₂(s), A₃(s)))) = λs:B. COND(s ∈ J, φ(s, v(s)), λk:num. 0)",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[B]("s")
							inactive := c.Unless(
								c.TermAs[Bool]("s ∈ J"),
								"on J the nested pair is φ(s, v(s))",
								Given(func(d *Argument, active Fact) {
									nested := d.Have(
										"φ pairs the three label maps",
										"label_pair(A₁(s), label_pair(A₂(s), A₃(s))) = φ(s, v(s))",
										Simp(Fwd(A1Def), Fwd(A2Def), Fwd(A3Def), Fwd(φDef)),
										Basic())
									d.Show(
										"which is the image word at s",
										By(active, nested))
								}))
							offFirst := c.Have(
								"off J, s is off the first wire",
								"s ∉ {x, y}",
								BySets(inactive, firstEdge))
							firstZero := c.Have(
								"so A₁ reads the zero label",
								"A₁(s) = λk:num. 0",
								By(A1Def, aDef, offFirst))
							offSecond := c.Have(
								"and off the second",
								"s ∉ {y, z}",
								BySets(inactive, secondEdge))
							secondZero := c.Have(
								"so A₂ reads the zero label",
								"A₂(s) = λk:num. 0",
								By(A2Def, bDef, offSecond))
							offThird := c.Have(
								"and off the third",
								"s ∉ {z, x}",
								BySets(inactive, thirdEdge))
							thirdZero := c.Have(
								"so A₃ reads the zero label",
								"A₃(s) = λk:num. 0",
								By(A3Def, cDef, offThird))
							c.Show(
								"pairs of zero labels are the zero label",
								Simp(
									Fwd(firstZero),
									Fwd(secondZero),
									Fwd(thirdZero),
									Fwd(inactive),
									Fwd(site_tensor.LabelPairZero)),
								Basic())
						}))
					threeWires := b.Have(
						"so the triangle's coefficient at the image word is the product of the three wire coefficients",
						"U.coeff(λs:B. COND(s ∈ J, φ(s, v(s)), λk:num. 0)) = W₁.coeff(A₁) * (W₂.coeff(A₂) * W₃.coeff(A₃))",
						Derive(func(c *Argument) {
							outer := c.Have(
								"the outer pairing splits off the first wire",
								"site_product(field_ring(F), W₁, site_product(field_ring(F), W₂, W₃)).coeff( "+
									"    λs:B. label_pair(A₁(s), label_pair(A₂(s), A₃(s)))) = "+
									"F.mul(W₁.coeff(A₁), site_product(field_ring(F), W₂, W₃).coeff(λs:B. label_pair(A₂(s), A₃(s))))",
								By(
									A1Word,
									innerWord,
									site_tensor.ProductCoeffPairing.At(
										fieldRing,
										W1,
										c.TermAs[SiteTensor[A, B]]("site_product(field_ring(F), W₂, W₃)"),
										A1,
										c.TermAs[word]("λs:B. label_pair(A₂(s), A₃(s))"))))
							c.Show(
								"rewrite the image word and the inner coefficient",
								Simp(Fwd(outer), Fwd(innerCoefficient), Rev(imageWord), Fwd(UDef)),
								Basic())
						}))
					xSquare := b.Have(
						"v's label at x is a square label",
						"v(x) ∈ L",
						BySets(JDef, inSquare.At(x)))
					ySquare := b.Have(
						"so is its label at y",
						"v(y) ∈ L",
						BySets(JDef, inSquare.At(y)))
					zSquare := b.Have(
						"and at z",
						"v(z) ∈ L",
						BySets(JDef, inSquare.At(z)))
					vx := b.TermAs[label]("v(x)")
					vy := b.TermAs[label]("v(y)")
					vz := b.TermAs[label]("v(z)")
					zero := b.TermAs[Nat]("0")
					// The first wire tests v(x, 0) = v(y, 0).
					xFirstBelow := b.Have(
						"v(x, 0) is below 2m",
						"v(x, 0) < 2 * m",
						ByArith(rDef, positive, xSquare, decoding.At(vx)))
					xFirstLabel := b.Have(
						"so its number label is a wire label",
						"number_label(v(x, 0)) ∈ number_labels(2 * m)",
						BySets(xFirstBelow))
					A1Ends := b.Have(
						"A₁ reads number labels at x and y and the zero label elsewhere",
						"A₁ = λs:B. COND(s = x, number_label(v(x, 0)), COND(s = y, number_label(v(y, 0)), λk:num. 0))",
						Simp(Fwd(A1Def), Fwd(aDef)),
						Funext(),
						b.ForEach(func(_ *Expr[B]) Action { return BySets() }))
					firstWireLabels := b.Have(
						"the first wire's coefficient at A₁ tests its two labels",
						"W₁.coeff(A₁) = "+
							"COND(number_label(v(x, 0)) = number_label(v(y, 0)), field_ring(F).one, field_ring(F).zero)",
						Simp(Fwd(W1Def), Fwd(A1Def)),
						Derive(func(c *Argument) {
							ends := c.Have(
								"A₁ is the word of its two end labels",
								"(λs:B. a(s, v(s))) = "+
									"λs:B. COND(s = x, number_label(v(x, 0)), COND(s = y, number_label(v(y, 0)), λk:num. 0))",
								By(A1Def, A1Ends))
							c.Show(
								"a two-site diagonal tests whether its two labels agree",
								Simp(Fwd(ends)),
								By(
									xy,
									xFirstLabel,
									At(PairDiagonalCoefficient,
										fieldRing,
										x,
										y,
										wireLabels,
										b.TermAs[label]("number_label(v(x, 0))"),
										b.TermAs[label]("number_label(v(y, 0))"))))
						}))
					firstIndices := b.Have(
						"number labels agree exactly when their indices do",
						"number_label(v(x, 0)) = number_label(v(y, 0)) ⇔ v(x, 0) = v(y, 0)",
						By(
							site_tensor.NumberLabelDef.At(b.TermAs[Nat]("v(x, 0)"), zero),
							site_tensor.NumberLabelDef.At(b.TermAs[Nat]("v(y, 0)"), zero)))
					firstWire := b.Have(
						"so it tests v(x, 0) = v(y, 0)",
						"W₁.coeff(A₁) = COND(v(x, 0) = v(y, 0), field_ring(F).one, field_ring(F).zero)",
						By(firstWireLabels, firstIndices))
					// The second wire tests v(y, 1) = v(z, 1).
					ySecondBelow := b.Have(
						"v(y, 1) is below 2m",
						"v(y, 1) < 2 * m",
						ByArith(rDef, positive, ySquare, decoding.At(vy)))
					ySecondLabel := b.Have(
						"so its number label is a wire label",
						"number_label(v(y, 1)) ∈ number_labels(2 * m)",
						BySets(ySecondBelow))
					A2Ends := b.Have(
						"A₂ reads number labels at y and z and the zero label elsewhere",
						"A₂ = λs:B. COND(s = y, number_label(v(y, 1)), COND(s = z, number_label(v(z, 1)), λk:num. 0))",
						Simp(Fwd(A2Def), Fwd(bDef)),
						Funext(),
						b.ForEach(func(_ *Expr[B]) Action { return BySets() }))
					secondWireLabels := b.Have(
						"the second wire's coefficient at A₂ tests its two labels",
						"W₂.coeff(A₂) = "+
							"COND(number_label(v(y, 1)) = number_label(v(z, 1)), field_ring(F).one, field_ring(F).zero)",
						Simp(Fwd(W2Def), Fwd(A2Def)),
						Derive(func(c *Argument) {
							ends := c.Have(
								"A₂ is the word of its two end labels",
								"(λs:B. b(s, v(s))) = "+
									"λs:B. COND(s = y, number_label(v(y, 1)), COND(s = z, number_label(v(z, 1)), λk:num. 0))",
								By(A2Def, A2Ends))
							c.Show(
								"a two-site diagonal tests whether its two labels agree",
								Simp(Fwd(ends)),
								By(
									yz,
									ySecondLabel,
									At(PairDiagonalCoefficient,
										fieldRing,
										y,
										z,
										wireLabels,
										b.TermAs[label]("number_label(v(y, 1))"),
										b.TermAs[label]("number_label(v(z, 1))"))))
						}))
					secondIndices := b.Have(
						"number labels agree exactly when their indices do",
						"number_label(v(y, 1)) = number_label(v(z, 1)) ⇔ v(y, 1) = v(z, 1)",
						By(
							site_tensor.NumberLabelDef.At(b.TermAs[Nat]("v(y, 1)"), zero),
							site_tensor.NumberLabelDef.At(b.TermAs[Nat]("v(z, 1)"), zero)))
					secondWire := b.Have(
						"so it tests v(y, 1) = v(z, 1)",
						"W₂.coeff(A₂) = COND(v(y, 1) = v(z, 1), field_ring(F).one, field_ring(F).zero)",
						By(secondWireLabels, firstIndices, secondIndices))
					// The third wire tests the complements to r at z and x.
					zComplementBelow := b.Have(
						"the complement at z is below 2m",
						"r - (v(z, 0) + v(z, 1)) < 2 * m",
						ByArith(rDef, positive, zSquare, decoding.At(vz)))
					zComplementLabel := b.Have(
						"so its number label is a wire label",
						"number_label(r - (v(z, 0) + v(z, 1))) ∈ number_labels(2 * m)",
						BySets(zComplementBelow))
					A3Ends := b.Have(
						"A₃ reads number labels at z and x and the zero label elsewhere",
						"A₃ = "+
							"λs:B. "+
							"    COND(s = z, "+
							"        number_label(r - (v(z, 0) + v(z, 1))), "+
							"        COND(s = x, number_label(r - (v(x, 0) + v(x, 1))), λk:num. 0))",
						Simp(Fwd(A3Def), Fwd(cDef)),
						Funext(),
						b.ForEach(func(_ *Expr[B]) Action { return BySets() }))
					thirdWireLabels := b.Have(
						"the third wire's coefficient at A₃ tests its two labels",
						"W₃.coeff(A₃) = "+
							"COND(number_label(r - (v(z, 0) + v(z, 1))) = number_label(r - (v(x, 0) + v(x, 1))), "+
							"    field_ring(F).one, "+
							"    field_ring(F).zero)",
						Simp(Fwd(W3Def), Fwd(A3Def)),
						Derive(func(c *Argument) {
							ends := c.Have(
								"A₃ is the word of its two end labels",
								"(λs:B. c(s, v(s))) = "+
									"λs:B. "+
									"    COND(s = z, "+
									"        number_label(r - (v(z, 0) + v(z, 1))), "+
									"        COND(s = x, number_label(r - (v(x, 0) + v(x, 1))), λk:num. 0))",
								By(A3Def, A3Ends))
							c.Show(
								"a two-site diagonal tests whether its two labels agree",
								Simp(Fwd(ends)),
								By(
									zx,
									zComplementLabel,
									At(PairDiagonalCoefficient,
										fieldRing,
										z,
										x,
										wireLabels,
										b.TermAs[label]("number_label(r - (v(z, 0) + v(z, 1)))"),
										b.TermAs[label]("number_label(r - (v(x, 0) + v(x, 1)))"))))
						}))
					thirdIndices := b.Have(
						"number labels agree exactly when their indices do",
						"number_label(r - (v(z, 0) + v(z, 1))) = number_label(r - (v(x, 0) + v(x, 1))) ⇔ "+
							"r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1))",
						By(
							site_tensor.NumberLabelDef.At(b.TermAs[Nat]("r - (v(z, 0) + v(z, 1))"), zero),
							site_tensor.NumberLabelDef.At(b.TermAs[Nat]("r - (v(x, 0) + v(x, 1))"), zero)))
					thirdWire := b.Have(
						"so it tests the complements",
						"W₃.coeff(A₃) = "+
							"COND(r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1)), field_ring(F).one, field_ring(F).zero)",
						By(thirdWireLabels, firstIndices, secondIndices, thirdIndices))
					oneOne := b.Have(
						"one times one is one",
						"field_ring(F).one * field_ring(F).one = field_ring(F).one",
						ByArith(ring))
					zeroOne := b.Have(
						"zero times one is zero",
						"field_ring(F).zero * field_ring(F).one = field_ring(F).zero",
						ByArith(ring))
					oneZero := b.Have(
						"one times zero is zero",
						"field_ring(F).one * field_ring(F).zero = field_ring(F).zero",
						ByArith(ring))
					zeroZero := b.Have(
						"zero times zero is zero",
						"field_ring(F).zero * field_ring(F).zero = field_ring(F).zero",
						ByArith(ring))
					b.Show(
						"the product of the three tests is the test of all three",
						By(threeWires, firstWire, secondWire, thirdWire, oneOne, oneZero, zeroOne, zeroZero))
				}))
			// Away from zero, the curve is a restriction of the triangle.
			nonzeroRestriction := arg.Have(
				"at every nonzero parameter the curve is a restriction of the triangle",
				Statement{
					Binders: "∀t:A.",
					Hypotheses: []string{
						"t ∈ F.carrier",
						"t ≠ F.zero",
					},
					Conclusion: "site_restriction(field_ring(F), " +
						"    J, " +
						"    site_tensor_of(D.labels, λv:(B → num → num). polynomial_eval(P(v), t)), " +
						"    U)",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					point := b.Conjuncts(
						b.Assume(),
						"t lies in F",
						"t is not zero")
					tIn, tNonzero := point[0], point[1]
					values := b.TermAs[Fun[word, A]]("λv:(B → num → num). polynomial_eval(P(v), t)")
					Dlabels := b.TermAs[Fun2[B, label, Bool]]("D.labels")
					X, XDef := b.LetAs[SiteTensor[A, B]](
						"X", "site_tensor_of(D.labels, λv:(B → num → num). polynomial_eval(P(v), t))")
					// The endpoint weights: powers of t, the one at x divided by the common padding t^(2r²).
					w, wDef := b.LetAs[Fun2[B, label, A]](
						"w", "λs:B. λu:(num → num). "+
							"    COND(s = x, "+
							"        «parameterPower»(t, «localExponent»(«complement»(u), u(0))) / "+
							"        «parameterPower»(t, 2 * r ^ 2), "+
							"        COND(s = y, "+
							"            «parameterPower»(t, «localExponent»(u(0), u(1))), "+
							"            COND(s = z, «parameterPower»(t, «localExponent»(u(1), «complement»(u))), F.one)))")
					XLabels := b.Have(
						"X has D's format",
						"X.labels = D.labels",
						By(Normalized, XDef, site_tensor.SiteLabelsDef.At(Dlabels, values)))
					XCoefficients := b.Have(
						"its coefficients are the coordinates of the curve evaluated at t",
						"∀v:(B → num → num). X.coeff(v) = polynomial_eval(P(v), t)",
						By(Normalized, XDef, site_tensor.SiteCoeffDef.At(Dlabels, values)))
					XCoefficientsIn := b.Have(
						"so they lie in F",
						"∀v:(B → num → num). X.coeff(v) ∈ field_ring(F).carrier",
						Derive(func(c *Argument) {
							v := c.FixAs[word]("v")
							c.Show(
								"a polynomial over F takes values in F",
								By(
									ring,
									tIn,
									zeroEvaluation.At(v),
									XCoefficients.At(v),
									polynomial_evaluation.EvalIn.At(fieldRing, c.TermAs[Fun[Nat, A]]("P(v)"), t)))
						}))
					offFormatZero := b.Have(
						"off its words X vanishes",
						Statement{
							Binders:    "∀v:(B → num → num).",
							Hypotheses: []string{"v ∉ indexed_functions(J, λs:B. λk:num. 0, X.labels)"},
							Conclusion: "X.coeff(v) = field_ring(F).zero",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[word]("v")
							offFormat := c.Assume()
							zeroCoordinate := c.Have(
								"there the curve's coordinate is the zero polynomial",
								"P(v) = vec_zero(field_ring(F).zero)",
								By(PDef, XLabels, offFormat))
							c.Show(
								"which evaluates to zero",
								By(
									Normalized,
									ring,
									tIn,
									zeroCoordinate,
									XCoefficients.At(v),
									polynomial_evaluation.EvalVecZero.At(fieldRing, t)))
						}))
					XOn := b.Have(
						"X lies on J",
						"site_tensor_on(field_ring(F), J, X)",
						By(
							DOn,
							XLabels,
							XCoefficientsIn,
							offFormatZero,
							site_tensor.SiteTensorOnDef.At(fieldRing, J, D),
							site_tensor.SiteTensorOnDef.At(fieldRing, J, X)))
					powers := b.Have(
						"the powers of t multiply in F's multiplicative monoid",
						"comm_monoid_on(F.carrier, F.mul, F.one)",
						By(ring, comm_ring.MulMonoidOn.At(fieldRing)))
					powersIn := b.Have(
						"every power of t lies in F",
						"∀q:num. monoid_pow(F.mul, F.one, t, q) ∈ F.carrier",
						b.ForEach(func(q *Expr[Nat]) Action { return By(tIn, At(comm_monoid.PowIn.Read(powers), t, q)) }))
					weightsIn := b.Have(
						"every weight lies in F",
						"∀s:B. ∀u:(num → num). w(s, u) ∈ field_ring(F).carrier",
						Derive(func(c *Argument) {
							c.FixAs[B]("s")
							c.FixAs[label]("u")
							firstExponent := c.TermAs[Nat]("(r - (r - (u(0) + u(1)))) ^ 2 + 2 * (r - (u(0) + u(1))) * u(0)")
							quotientIn := c.Have(
								"the weight at x is a quotient of two powers of t",
								"monoid_pow(F.mul, F.one, t, (r - (r - (u(0) + u(1)))) ^ 2 + 2 * (r - (u(0) + u(1))) * u(0)) / "+
									"monoid_pow(F.mul, F.one, t, 2 * r ^ 2) ∈ "+
									"F.carrier",
								By(
									F,
									powersIn.At(firstExponent),
									powersIn.At(c.TermAs[Nat]("2 * r ^ 2")),
									field.DivIn.At(
										c.TermAs[field.FieldOps[A]]("F"),
										c.TermAs[A](
											"monoid_pow(F.mul, F.one, t, (r - (r - (u(0) + u(1)))) ^ 2 + 2 * (r - (u(0) + u(1))) * u(0))"),
										c.TermAs[A]("monoid_pow(F.mul, F.one, t, 2 * r ^ 2)"))))
							notX := c.Unless(
								c.TermAs[Bool]("s = x"),
								"at x the weight is that quotient",
								Given(func(d *Argument, atX Fact) {
									d.Show(
										"the quotient lies in F",
										By(atX, wDef, quotientIn))
								}))
							notY := c.Unless(
								c.TermAs[Bool]("s = y"),
								"at y it is a power of t",
								Given(func(d *Argument, atY Fact) {
									d.Show(
										"a power of t lies in F",
										By(notX, atY, wDef, powersIn.At(d.TermAs[Nat]("(r - u(0)) ^ 2 + 2 * u(0) * u(1)"))))
								}))
							c.Cases(c.TermAs[Bool]("s = z"))
							c.When(
								"at z it is a power of t",
								func(d *Argument, atZ Fact) {
									d.Show(
										"a power of t lies in F",
										By(
											notX,
											notY,
											atZ,
											wDef,
											powersIn.At(d.TermAs[Nat]("(r - u(1)) ^ 2 + 2 * u(1) * (r - (u(0) + u(1)))"))))
								})
							c.Otherwise(
								"off the triangle it is one",
								func(d *Argument, offTriangle Fact) {
									d.Show(
										"one lies in F",
										By(notX, notY, offTriangle, wDef, ring, comm_ring.OneIn.At(fieldRing)))
								})
						}))
					labelsMapped := b.Have(
						"φ sends the labels of X to labels of the triangle",
						"∀s:B. ∀u:(num → num). s ∈ J ∧ u ∈ X.labels(s) ⇒ φ(s, u) ∈ U.labels(s)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							u := c.FixAs[label]("u")
							labelOfX := c.Assume()
							inSquare := c.Have(
								"a label of X at a site of J is a square label",
								"u ∈ L",
								By(DLabels, XLabels, labelOfX))
							c.Show(
								"so φ sends it to a label of the triangle",
								By(inSquare, pairedLabelAdmissible.At(s, u)))
						}))
					weightedCoefficients := b.Have(
						"each coefficient of X is the triangle's coefficient at the image word, weighted",
						Statement{
							Binders: "∀v:(B → num → num).",
							Hypotheses: []string{
								"v ∈ indexed_functions(J, λs:B. λk:num. 0, X.labels)",
							},
							Conclusion: "X.coeff(v) = " +
								"module_sum(field_ring(F).mul, field_ring(F).one, J, λs:B. w(s, v(s))) * " +
								"U.coeff(λs:B. COND(s ∈ J, φ(s, v(s)), λk:num. 0))",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[word]("v")
							isWordOfX := c.Assume()
							isWord := c.Have(
								"v is a word of D",
								"v ∈ indexed_functions(J, λs:B. λk:num. 0, D.labels)",
								By(Normalized, XLabels, isWordOfX))
							weightProducts := c.Have(
								"the weights multiply in F's multiplicative monoid",
								"comm_monoid_on(field_ring(F).carrier, field_ring(F).mul, field_ring(F).one)",
								By(ring, comm_ring.MulMonoidOn.At(fieldRing)))
							rowWeights := c.TermAs[Fun[B, A]]("λs:B. w(s, v(s))")
							rowWeightsIn := c.Have(
								"the weights along v lie in F",
								"∀s:B. w(s, v(s)) ∈ field_ring(F).carrier",
								Derive(func(d *Argument) {
									s := d.FixAs[B]("s")
									d.Show(
										"every weight lies in F",
										By(weightsIn.At(s, d.TermAs[label]("v(s)"))))
								}))
							weightsProduct := c.TermAs[A](
								"module_sum(field_ring(F).mul, field_ring(F).one, J, λs:B. w(s, v(s)))")
							weightsProductIn := c.Have(
								"so does their product",
								"module_sum(field_ring(F).mul, field_ring(F).one, J, λs:B. w(s, v(s))) ∈ field_ring(F).carrier",
								By(finiteSites, rowWeightsIn, At(finite_sum.ModuleSumIn.Read(weightProducts), J, rowWeights)))
							agreement := c.Assuming(
								c.TermAs[Bool](
									"v(x, 0) = v(y, 0) ∧ v(y, 1) = v(z, 1) ∧ r - (v(z, 0) + v(z, 1)) = r - (v(x, 0) + v(x, 1))"),
								"where the wire indices disagree both sides vanish",
								Given(func(d *Argument, disagreement Fact) {
									zeroCoordinate := d.Have(
										"the curve's coordinate is the zero polynomial",
										"P(v) = vec_zero(field_ring(F).zero)",
										By(PDef, isWord, disagreement))
									XZero := d.Have(
										"so X's coefficient is zero",
										"X.coeff(v) = field_ring(F).zero",
										By(
											Normalized,
											ring,
											tIn,
											zeroCoordinate,
											XCoefficients.At(v),
											polynomial_evaluation.EvalVecZero.At(fieldRing, t)))
									UZero := d.Have(
										"and so is the triangle's",
										"U.coeff(λs:B. COND(s ∈ J, φ(s, v(s)), λk:num. 0)) = field_ring(F).zero",
										By(disagreement, sourceCoefficient.At(v), isWord))
									d.Show(
										"the weighted zero is zero",
										By(ring, XZero, UZero, weightsProductIn, comm_ring.MulRightZeroOn.At(fieldRing, weightsProduct)))
								}))
							exponent := c.TermAs[Nat](
								"(v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + " +
									"(r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2")
							monomial := c.Have(
								"where they agree the curve's coordinate is the monomial of the deviation exponent",
								"P(v) = "+
									"basis_vector(field_ring(F).zero, "+
									"    field_ring(F).one, "+
									"    (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2)",
								By(PDef, isWord, agreement))
							XPower := c.Have(
								"so X's coefficient is t to the deviation exponent",
								"X.coeff(v) = "+
									"monoid_pow(F.mul, "+
									"    F.one, "+
									"    t, "+
									"    (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2)",
								By(
									ring,
									tIn,
									monomial,
									XCoefficients.At(v),
									polynomial_evaluation.EvalBasisVector.At(fieldRing, exponent, t)))
							UOne := c.Have(
								"and the triangle's coefficient is one",
								"U.coeff(λs:B. COND(s ∈ J, φ(s, v(s)), λk:num. 0)) = field_ring(F).one",
								By(sourceCoefficient.At(v), isWord, agreement))
							threeFactors := c.Have(
								"the product of the weights along v is the product of the three endpoint weights",
								"module_sum(field_ring(F).mul, field_ring(F).one, J, λs:B. w(s, v(s))) = "+
									"w(x, v(x)) * (w(y, v(y)) * w(z, v(z)))",
								By(
									ring,
									JDef,
									xy,
									yz,
									zx,
									rowWeightsIn.At(x),
									rowWeightsIn.At(y),
									rowWeightsIn.At(z),
									At(ProductOverThreePoints, fieldRing, x, y, z, rowWeights)))
							atX := c.Have(
								"the weight at x divides out the padding",
								"w(x, v(x)) = "+
									"monoid_pow(F.mul, "+
									"    F.one, "+
									"    t, "+
									"    (r - (r - (v(x, 0) + v(x, 1)))) ^ 2 + 2 * (r - (v(x, 0) + v(x, 1))) * v(y, 0)) / "+
									"monoid_pow(F.mul, F.one, t, 2 * r ^ 2)",
								By(xy, yz, zx, wDef, agreement))
							atY := c.Have(
								"the weight at y reads the first and second indices",
								"w(y, v(y)) = monoid_pow(F.mul, F.one, t, (r - v(y, 0)) ^ 2 + 2 * v(y, 0) * v(y, 1))",
								By(xy, yz, zx, wDef, agreement))
							atZ := c.Have(
								"the weight at z reads the second index and the complement",
								"w(z, v(z)) = "+
									"monoid_pow(F.mul, F.one, t, (r - v(y, 1)) ^ 2 + 2 * v(y, 1) * (r - (v(x, 0) + v(x, 1))))",
								By(xy, yz, zx, wDef, agreement))
							ySquare := c.Have(
								"v's label at y is a square label",
								"v(y) ∈ L",
								By(
									DLabels,
									isWord,
									yIn,
									indexed_functions.IndexedFunctionsCoordinate.At(J, padding, Dlabels, y, v)))
							indicesBelow := c.Have(
								"the three indices are at most r",
								"v(y, 0) ≤ r ∧ v(y, 1) ≤ r ∧ r - (v(x, 0) + v(x, 1)) ≤ r",
								ByArith(positive, rDef, ySquare, decoding.At(c.TermAs[label]("v(y)"))))
							cyclicSum := c.Have(
								"the three endpoint exponents, read in cyclic order, add to 2r² plus the deviation exponent",
								"(r - v(y, 0)) ^ 2 + "+
									"2 * v(y, 0) * v(y, 1) + "+
									"((r - v(y, 1)) ^ 2 + "+
									"    2 * v(y, 1) * (r - (v(x, 0) + v(x, 1))) + "+
									"    ((r - (r - (v(x, 0) + v(x, 1)))) ^ 2 + 2 * (r - (v(x, 0) + v(x, 1))) * v(y, 0))) = "+
									"2 * r ^ 2 + "+
									"((v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2)",
								ByArith(
									indicesBelow,
									At(
										triangleExponent,
										r,
										c.TermAs[Nat]("v(y, 0)"),
										c.TermAs[Nat]("v(y, 1)"),
										c.TermAs[Nat]("r - (v(x, 0) + v(x, 1))"))))
							exponentSum := c.Have(
								"so the exponents at x, y and z add to 2r² plus the deviation exponent",
								"(r - (r - (v(x, 0) + v(x, 1)))) ^ 2 + "+
									"2 * (r - (v(x, 0) + v(x, 1))) * v(y, 0) + "+
									"((r - v(y, 0)) ^ 2 + 2 * v(y, 0) * v(y, 1)) + "+
									"((r - v(y, 1)) ^ 2 + 2 * v(y, 1) * (r - (v(x, 0) + v(x, 1)))) = "+
									"2 * r ^ 2 + "+
									"((v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2)",
								ByArith(cyclicSum))
							paddingCancels := c.Have(
								"so the three weights multiply to t to the deviation exponent",
								"monoid_pow(F.mul, "+
									"    F.one, "+
									"    t, "+
									"    (r - (r - (v(x, 0) + v(x, 1)))) ^ 2 + 2 * (r - (v(x, 0) + v(x, 1))) * v(y, 0)) / "+
									"monoid_pow(F.mul, F.one, t, 2 * r ^ 2) * "+
									"(monoid_pow(F.mul, F.one, t, (r - v(y, 0)) ^ 2 + 2 * v(y, 0) * v(y, 1)) * "+
									"    monoid_pow(F.mul, F.one, t, (r - v(y, 1)) ^ 2 + 2 * v(y, 1) * (r - (v(x, 0) + v(x, 1))))) = "+
									"monoid_pow(F.mul, "+
									"    F.one, "+
									"    t, "+
									"    (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2)",
								By(
									F,
									tIn,
									tNonzero,
									exponentSum,
									At(
										cancelPaddedPower,
										c.TermAs[field.FieldOps[A]]("F"),
										t,
										c.TermAs[Nat]("(r - (r - (v(x, 0) + v(x, 1)))) ^ 2 + 2 * (r - (v(x, 0) + v(x, 1))) * v(y, 0)"),
										c.TermAs[Nat]("(r - v(y, 0)) ^ 2 + 2 * v(y, 0) * v(y, 1)"),
										c.TermAs[Nat]("(r - v(y, 1)) ^ 2 + 2 * v(y, 1) * (r - (v(x, 0) + v(x, 1)))"),
										c.TermAs[Nat]("2 * r ^ 2"),
										exponent)))
							weightsPower := c.Have(
								"so the product of the weights along v is t to the deviation exponent",
								"module_sum(field_ring(F).mul, field_ring(F).one, J, λs:B. w(s, v(s))) = "+
									"monoid_pow(F.mul, "+
									"    F.one, "+
									"    t, "+
									"    (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))) - r) ^ 2 + "+
									"    (r - (v(y, 0) + v(y, 1) + (r - (v(x, 0) + v(x, 1))))) ^ 2)",
								By(atX, atY, atZ, paddingCancels, threeFactors))
							c.Show(
								"X's coefficient is the weighted coefficient one of the triangle",
								By(
									XPower,
									UOne,
									weightsPower,
									weightsProductIn,
									At(comm_monoid.RightIdentityOn.Read(weightProducts), weightsProduct)))
						}))
					b.Show(
						"the weighted label map φ realizes X from the triangle",
						By(
							ring,
							weightsIn,
							labelsMapped,
							weightedCoefficients,
							XOn,
							UOn,
							At(RestrictionByWeightedLabelMap, fieldRing, J, X, U, φ, w)))
				}))
			fieldOps := arg.TermAs[field.FieldOps[A]]("F")
			degenerates := arg.Have(
				"so f values D at most the triangle",
				"f(D) ≤ f(U)",
				By(
					F,
					infiniteField,
					nonempty,
					nonzeroRestriction,
					zeroEvaluation,
					spectral,
					DOn,
					UOn,
					JDef,
					tensor_scalar_extension.PolynomialCurve.At(fieldOps, J, f, D, U, P)))
			numberedValue := arg.Have(
				"the numbered diagonal of size m² has value m²",
				"f(site_diagonal(field_ring(F), J, number_labels(m * m))) = &(m * m)",
				By(
					ring,
					spectral,
					finiteSites,
					nonempty,
					JDef,
					site_tensor.NumberLabelsCard.At(arg.TermAs[Nat]("m * m")),
					asymptotic_spectrum.SpectralDiagonal.At(
						fieldRing, J, f, arg.TermAs[Set[label]]("number_labels(m * m)"))))
			squareValue := arg.Have(
				"so does the square diagonal, its m·m labels the pairs",
				"f(D) = &(m * m)",
				By(
					Normalized,
					ring,
					spectral,
					finiteSites,
					nonempty,
					squareFinite,
					squareSize,
					DDef,
					JDef,
					asymptotic_spectrum.SpectralDiagonal.At(fieldRing, J, f, L)))
			arg.Show(
				"replace the square labels by m·m numbered ones",
				By(JDef, squareValue, numberedValue, UDef, W1Def, W2Def, W3Def, degenerates))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			R *Expr[RingOps[A]],
			x, y, z *Expr[B],
			f *Arrow[SiteTensor[A, B], Real],
			m *Expr[Nat],
			fieldRing, xy, yz, zx, positive, spectral Fact,
		) {
			type closure = Set[Prod[Nat, Fun[Nat, A]]]
			type label = Fun[Nat, Nat]
			J, JDef := arg.LetAs[Set[B]]("J", "{x, y, z}")
			W1, W1Def := arg.LetAs[SiteTensor[A, B]]("W₁", "site_diagonal(R, {x, y}, number_labels(2 * m))")
			W2, W2Def := arg.LetAs[SiteTensor[A, B]]("W₂", "site_diagonal(R, {y, z}, number_labels(2 * m))")
			W3, W3Def := arg.LetAs[SiteTensor[A, B]]("W₃", "site_diagonal(R, {z, x}, number_labels(2 * m))")
			T, TDef := arg.LetAs[SiteTensor[A, B]]("T", "site_diagonal(R, J, number_labels(m * m))")
			_, UDef := arg.LetAs[SiteTensor[A, B]]("U", "site_product(R, W₁, site_product(R, W₂, W₃))")
			domain := arg.Have(
				"R is an integral domain, the ring of a field",
				"integral_domain_on(R)",
				By(fieldRing, field.FieldIntegralDomain))
			commutative := arg.Have(
				"in particular a commutative ring",
				"comm_ring_on(R)",
				By(domain, integral_domain.Ring.At(R)))
			finiteLastTwo := arg.Have(
				"{y, z} is finite",
				"finite({y, z})",
				By(finite_set.FiniteSing.At(z), finite_set.FiniteInsert.At(y, arg.TermAs[Set[B]]("{z}"))))
			finiteSites := arg.Have(
				"so is J",
				"finite(J)",
				By(Normalized, JDef, finiteLastTwo, finite_set.FiniteInsert.At(x, arg.TermAs[Set[B]]("{y, z}"))))
			yOutside := arg.Have(
				"y is not z",
				"y ∉ {z}",
				BySets(yz))
			xOutside := arg.Have(
				"x is neither y nor z",
				"x ∉ {y, z}",
				BySets(xy, zx))
			pairSize := arg.Have(
				"{y, z} has two sites",
				"card({y, z}) = 2",
				ByArith(
					yOutside,
					finite_set.FiniteSing.At(z),
					cardinality.CardSing.At(z),
					cardinality.InsertCountsOneMore.At(arg.TermAs[Set[B]]("{z}"), y)))
			twoSites := arg.Have(
				"J has at least two sites",
				"2 ≤ card(J)",
				ByArith(
					JDef,
					xOutside,
					finiteLastTwo,
					pairSize,
					cardinality.InsertCountsOneMore.At(arg.TermAs[Set[B]]("{y, z}"), x)))
			wireLabels := arg.TermAs[Set[label]]("number_labels(2 * m)")
			diagonalLabels := arg.TermAs[Set[label]]("number_labels(m * m)")
			wireAlphabet := arg.Have(
				"the wire alphabet has 2m labels",
				"finite(number_labels(2 * m)) ∧ card(number_labels(2 * m)) = 2 * m",
				By(site_tensor.NumberLabelsCard.At(arg.TermAs[Nat]("2 * m"))))
			diagonalAlphabet := arg.Have(
				"the diagonal alphabet has m·m labels",
				"finite(number_labels(m * m)) ∧ card(number_labels(m * m)) = m * m",
				By(site_tensor.NumberLabelsCard.At(arg.TermAs[Nat]("m * m"))))
			firstEdge := arg.Have(
				"the first wire's ends lie in J",
				"{x, y} ⊆ J",
				BySets(JDef))
			secondEdge := arg.Have(
				"the second wire's ends lie in J",
				"{y, z} ⊆ J",
				BySets(JDef))
			thirdEdge := arg.Have(
				"the third wire's ends lie in J",
				"{z, x} ⊆ J",
				BySets(JDef))
			wholeJ := arg.Have(
				"J lies in J",
				"J ⊆ J",
				BySets())
			W1On := arg.Have(
				"the first wire lies on J",
				"site_tensor_on(R, J, W₁)",
				By(
					Normalized,
					commutative,
					W1Def,
					finiteSites,
					firstEdge,
					wireAlphabet,
					site_tensor.DiagonalOn.At(R, J, arg.TermAs[Set[B]]("{x, y}"), wireLabels)))
			W2On := arg.Have(
				"so does the second",
				"site_tensor_on(R, J, W₂)",
				By(
					Normalized,
					commutative,
					W2Def,
					finiteSites,
					secondEdge,
					wireAlphabet,
					site_tensor.DiagonalOn.At(R, J, arg.TermAs[Set[B]]("{y, z}"), wireLabels)))
			W3On := arg.Have(
				"and the third",
				"site_tensor_on(R, J, W₃)",
				By(
					Normalized,
					commutative,
					W3Def,
					finiteSites,
					thirdEdge,
					wireAlphabet,
					site_tensor.DiagonalOn.At(R, J, arg.TermAs[Set[B]]("{z, x}"), wireLabels)))
			TOn := arg.Have(
				"the diagonal lies on J",
				"site_tensor_on(R, J, T)",
				By(
					Normalized,
					commutative,
					TDef,
					finiteSites,
					wholeJ,
					diagonalAlphabet,
					site_tensor.DiagonalOn.At(R, J, J, diagonalLabels)))
			innerOn := arg.Have(
				"the product of the last two wires lies on J",
				"site_tensor_on(R, J, site_product(R, W₂, W₃))",
				By(commutative, W2On, W3On, site_tensor.ProductOn.At(R, J, W2, W3)))
			// Embed the field of R in an algebraically closed field K, where the construction runs.
			F, presentation := arg.UnpackAs[field.FieldOps[A]](fieldRing, "F")
			fieldParts := arg.Conjuncts(
				presentation,
				"F is a field",
				"R is its ring")
			fieldF, ringOfF := fieldParts[0], fieldParts[1]
			ι, ιDef := arg.LetAs[Fun[A, closure]]("ι", "λu:A. {(0, λn:num. u)}")
			K, closedEmbedding := arg.ObtainAs[field.FieldOps[closure]](
				"F embeds by ι in an algebraically closed field K",
				"∃K:algebraically_closed_field_on(prod(num, num → A) → bool). "+
					"    ring_homomorphism(R, field_ring(K), ι)",
				By(Normalized, fieldF, ringOfF, ιDef, algebraic_closure.ClosedFieldEmbedding.At(F)))
			extension := arg.Conjuncts(
				closedEmbedding,
				"K is algebraically closed",
				"ι is a ring homomorphism into K")
			closedK, embedding := extension[0], extension[1]
			injective := arg.Have(
				"ι is injective",
				"injective_on(R.carrier, ι)",
				By(
					Normalized,
					ιDef,
					algebraic_closure.ClosureEmbeddingInjective.At(arg.TermAs[Set[A]]("R.carrier"))))
			g, extended := arg.ObtainAs[Fun[SiteTensor[closure, B], Real]](
				"f extends along ι to a spectral point g over K",
				"∃g:(site_tensor(prod(num, num → A) → bool, B) → real). "+
					"    asymptotic_spectrum(field_ring(K), J, g) ∧ "+
					"    (∀X:site_tensor(A, B). "+
					"        site_tensor_on(R, J, X) ⇒ "+
					"        g(site_tensor_of(X.labels, λv:(B → num → num). ι(X.coeff(v)))) = f(X))",
				By(
					closedK,
					finiteSites,
					fieldRing,
					twoSites,
					injective,
					spectral,
					embedding,
					tensor_scalar_extension.ScalarExtension.At(R, J, K, ι, f)))
			extensionParts := arg.Conjuncts(
				extended,
				"g is a spectral point on J over K",
				"g agrees with f along ι")
			spectralK, agrees := extensionParts[0], extensionParts[1]
			fieldK := arg.Have(
				"K is a field",
				"field_on(K)",
				By(closedK, algebraic_closure.FieldOn.At(K)))
			ringK := arg.Have(
				"with a commutative ring",
				"comm_ring_on(field_ring(K))",
				By(fieldK, field.RingOn.At(K)))
			infiniteK := arg.Have(
				"an algebraically closed field is infinite",
				"infinite(K.carrier)",
				By(
					closedK,
					fieldK,
					algebraic_closure.AlgebraicallyClosedFieldOnIff.At(K),
					finite_field.ClosedFieldInfinite.At(K)))
			ringOfK := arg.TermAs[RingOps[closure]]("field_ring(K)")
			// Carry the wires and the diagonal to K.
			Z1, Z1Def := arg.LetAs[SiteTensor[closure, B]](
				"Z₁", "site_diagonal(field_ring(K), {x, y}, number_labels(2 * m))")
			Z2, Z2Def := arg.LetAs[SiteTensor[closure, B]](
				"Z₂", "site_diagonal(field_ring(K), {y, z}, number_labels(2 * m))")
			Z3, Z3Def := arg.LetAs[SiteTensor[closure, B]](
				"Z₃", "site_diagonal(field_ring(K), {z, x}, number_labels(2 * m))")
			_, DKDef := arg.LetAs[SiteTensor[closure, B]](
				"D", "site_diagonal(field_ring(K), J, number_labels(m * m))")
			Z1Lifts := arg.Have(
				"ι carries the first wire to the first wire over K",
				"site_tensor_of(W₁.labels, λv:(B → num → num). ι(W₁.coeff(v))) = Z₁",
				Simp(Fwd(W1Def), Fwd(Z1Def)),
				By(
					embedding,
					site_tensor.ScalarLiftUnitDiagonal.At(
						R, ringOfK, arg.TermAs[Set[B]]("{x, y}"), ι, wireLabels)))
			Z1Value := arg.Have(
				"so g values it as f values the first wire",
				"g(Z₁) = f(W₁)",
				By(Normalized, W1On, Z1Lifts, agrees.At(W1)))
			Z1On := arg.Have(
				"it lies on J",
				"site_tensor_on(field_ring(K), J, Z₁)",
				By(
					Normalized,
					ringK,
					finiteSites,
					Z1Def,
					firstEdge,
					wireAlphabet,
					site_tensor.DiagonalOn.At(ringOfK, J, arg.TermAs[Set[B]]("{x, y}"), wireLabels)))
			Z2Lifts := arg.Have(
				"ι carries the second wire to the second wire over K",
				"site_tensor_of(W₂.labels, λv:(B → num → num). ι(W₂.coeff(v))) = Z₂",
				Simp(Fwd(W2Def), Fwd(Z2Def)),
				By(
					embedding,
					site_tensor.ScalarLiftUnitDiagonal.At(
						R, ringOfK, arg.TermAs[Set[B]]("{y, z}"), ι, wireLabels)))
			Z2Value := arg.Have(
				"so g values it as f values the second wire",
				"g(Z₂) = f(W₂)",
				By(Normalized, W2On, Z2Lifts, agrees.At(W2)))
			Z2On := arg.Have(
				"it lies on J",
				"site_tensor_on(field_ring(K), J, Z₂)",
				By(
					Normalized,
					ringK,
					finiteSites,
					Z2Def,
					secondEdge,
					wireAlphabet,
					site_tensor.DiagonalOn.At(ringOfK, J, arg.TermAs[Set[B]]("{y, z}"), wireLabels)))
			Z3Lifts := arg.Have(
				"ι carries the third wire to the third wire over K",
				"site_tensor_of(W₃.labels, λv:(B → num → num). ι(W₃.coeff(v))) = Z₃",
				Simp(Fwd(W3Def), Fwd(Z3Def)),
				By(
					embedding,
					site_tensor.ScalarLiftUnitDiagonal.At(
						R, ringOfK, arg.TermAs[Set[B]]("{z, x}"), ι, wireLabels)))
			Z3Value := arg.Have(
				"so g values it as f values the third wire",
				"g(Z₃) = f(W₃)",
				By(Normalized, W3On, Z3Lifts, agrees.At(W3)))
			Z3On := arg.Have(
				"it lies on J",
				"site_tensor_on(field_ring(K), J, Z₃)",
				By(
					Normalized,
					ringK,
					finiteSites,
					Z3Def,
					thirdEdge,
					wireAlphabet,
					site_tensor.DiagonalOn.At(ringOfK, J, arg.TermAs[Set[B]]("{z, x}"), wireLabels)))
			DLifts := arg.Have(
				"ι carries the diagonal to the diagonal over K",
				"site_tensor_of(T.labels, λv:(B → num → num). ι(T.coeff(v))) = D",
				Simp(Fwd(TDef), Fwd(DKDef)),
				By(embedding, site_tensor.ScalarLiftUnitDiagonal.At(R, ringOfK, J, ι, diagonalLabels)))
			DValue := arg.Have(
				"so g values it as f values the diagonal",
				"g(D) = f(T)",
				By(Normalized, TOn, DLifts, agrees.At(T)))
			innerOnK := arg.Have(
				"the product of the last two wires over K lies on J",
				"site_tensor_on(field_ring(K), J, site_product(field_ring(K), Z₂, Z₃))",
				By(ringK, Z2On, Z3On, site_tensor.ProductOn.At(ringOfK, J, Z2, Z3)))
			innerValue := arg.Have(
				"f is multiplicative on the last two wires",
				"f(site_product(R, W₂, W₃)) = f(W₂) * f(W₃)",
				By(spectral, W2On, W3On, asymptotic_spectrum.SpectralProduct.At(R, J, f, W2, W3)))
			triangleValue := arg.Have(
				"and on the first wire and their product",
				"f(site_product(R, W₁, site_product(R, W₂, W₃))) = f(W₁) * f(site_product(R, W₂, W₃))",
				By(
					spectral,
					W1On,
					innerOn,
					asymptotic_spectrum.SpectralProduct.At(
						R, J, f, W1, arg.TermAs[SiteTensor[A, B]]("site_product(R, W₂, W₃)"))))
			innerValueK := arg.Have(
				"so is g over K",
				"g(site_product(field_ring(K), Z₂, Z₃)) = g(Z₂) * g(Z₃)",
				By(spectralK, Z2On, Z3On, asymptotic_spectrum.SpectralProduct.At(ringOfK, J, g, Z2, Z3)))
			triangleValueK := arg.Have(
				"on the triangle over K as well",
				"g(site_product(field_ring(K), Z₁, site_product(field_ring(K), Z₂, Z₃))) = "+
					"g(Z₁) * g(site_product(field_ring(K), Z₂, Z₃))",
				By(
					spectralK,
					Z1On,
					innerOnK,
					asymptotic_spectrum.SpectralProduct.At(
						ringOfK,
						J,
						g,
						Z1,
						arg.TermAs[SiteTensor[closure, B]]("site_product(field_ring(K), Z₂, Z₃)"))))
			sameTriangle := arg.Have(
				"so g values the triangle over K as f values the triangle",
				"g(site_product(field_ring(K), Z₁, site_product(field_ring(K), Z₂, Z₃))) = f(U)",
				By(triangleValue, innerValue, Z1Value, Z2Value, Z3Value, triangleValueK, innerValueK, UDef))
			overK := arg.Have(
				"over the infinite field K, g values the diagonal at most the triangle",
				"g(D) ≤ g(site_product(field_ring(K), Z₁, site_product(field_ring(K), Z₂, Z₃)))",
				By(
					Normalized,
					fieldK,
					infiniteK,
					xy,
					yz,
					zx,
					positive,
					JDef,
					DKDef,
					Z1Def,
					Z2Def,
					Z3Def,
					spectralK,
					At(
						ctx.AtTypeVars(overInfiniteField, TypeBinder.BindA[closure](), TypeBinder.BindB[B]()),
						K,
						x,
						y,
						z,
						g,
						m)))
			arg.Show(
				"carry the comparison back along ι",
				By(DValue, sameTriangle, overK, TDef, UDef, JDef, W1Def, W2Def, W3Def))
		})
	}),
})}
