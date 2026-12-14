package twist_quotient_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	"github.com/euc-ai/xugo/library/proofs/scheme/fixed_twist_models"
	"github.com/euc-ai/xugo/library/proofs/scheme/galois_good_open"
	"github.com/euc-ai/xugo/library/proofs/scheme/twisted_count"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// subgroupAverageBounds — the estimate of InvariantChartPointsNearPower, which
// reads it at a subgroup H of G and the rest of G: gc, h ≥ 1 and rc are |G|, |H|
// and the size of the rest; SG, SH and SR the sums of the twisted counts over G,
// over H and over the rest; n the points of the invariant chart and g the good
// base points, the sums over H and over G being h·n and gc·g; q is Q = card(k)^m,
// b the constant B₁, p = r^m and d = deg a. If each twisted count is at most
// c = q + b·p and q ≤ g + d, then n is at most c, and falls short of q by at
// most gc·d + gc·(b·p).
var subgroupAverageBounds = subgroupAverageBoundsThm{family.Add(registry.ProofEntry{
	Name: "subgroupAverageBounds",
	Key:  "prop_8ee8af7025658e5d",
	Build: family.Theorem(Statement{
		Binders: "∀gc h rc SH SG SR n g q b p d:num.",
		Hypotheses: []string{
			"gc = h + rc",
			"1 ≤ h",
			"SH = h * n",
			"SG = gc * g",
			"SG = SH + SR",
			"SH ≤ h * (q + b * p)",
			"SR ≤ rc * (q + b * p)",
			"q ≤ g + d",
		},
		Conclusion: "n ≤ q + b * p ∧ q ≤ n + gc * d + gc * (b * p)",
	},
		func(
			a *Argument,
			gc, h, rc, SH, SG, SR, n, g, q, b, p, d *Expr[Nat],
			total, large, sumH, sumG, split, boundH, boundRest, lower Fact,
		) {
			scaled := a.Have(
				"q ≤ g + d scales by gc",
				"gc * q ≤ gc * g + gc * d",
				ByArith(lower))
			restOff := a.Have(
				"gc·g is h·n + SR, SR is at most rc·(q + b·p) and gc is h + rc: rc·q comes off both sides",
				"h * q ≤ h * n + rc * (b * p) + gc * d",
				ByArith(scaled, split, sumG, sumH, total, boundRest))
			smaller := a.Have(
				"rc is at most gc, so rc b p is at most gc b p",
				"rc * (b * p) ≤ gc * (b * p)",
				ByArith(total))
			grown := a.Have(
				"the error lies under its multiple by h",
				"gc * d + gc * (b * p) ≤ h * (gc * d + gc * (b * p))",
				ByArith(large))
			factored := a.Have(
				"so h q is at most h times n and the error",
				"h * q ≤ h * (n + gc * d + gc * (b * p))",
				ByArith(restOff, smaller, grown))
			a.Do(SplitConj(
				Case(
					"SH = h·n is at most h·(q + b·p), and h cancels",
					ByArith(sumH, boundH, large)),
				Case(
					"and below",
					ByArith(factored, large))))
		}),
})}

// GoodBaseCountLower — all but at most deg a points of the field of card(k)^m
// elements are good base points, a nonzero polynomial having at most its degree many
// roots.
var GoodBaseCountLower = goodBaseCountLowerThm{family.Add(registry.ProofEntry{
	Name: "GoodBaseCountLower",
	Key:  "prop_e47062ec9e4269f8",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀a:(num → A). ∀m:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, k)",
			"finite(k)",
			"polynomial_over(k, a)",
			"a ≠ vec_zero",
			"0 < m",
		},
		Conclusion: "card(k) ^ m ≤ " +
			"good_base_count(field_ring(M), k, a, card(k) ^ m) + polynomial_degree(a)",
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(M), card(k), m)"},
			{Name: "good", Text: "{x:A | " +
				"    x ∈ M.carrier ∧ " +
				"    monoid_pow(M.mul, M.one, x, card(k) ^ m) = x ∧ " +
				"    polynomial_eval(a, x) ≠ M.zero}"},
		},
	},
		func(
			arg *Argument,
			M field.FieldFact[on.M],
			k *Expr[Set[A]],
			a *Arrow[Nat, A],
			m *Expr[Nat],
			closed, subfieldK, finiteK, over, nonzero, positive Fact,
		) {
			fieldM := arg.TermAs[FieldOps[A]]("M")
			R := arg.TermAs[module_record.RingOps[A]]("field_ring(M)")
			zero := arg.TermAs[A]("M.zero")
			constants := arg.TermAs[Set[A]]("«constants»")
			goodSet := arg.TermAs[Set[A]]("«good»")
			rootSet := arg.TermAs[Set[A]]("polynomial_roots(M.carrier, a)")
			order := arg.TermAs[Nat]("card(k)")
			kInField := arg.Have(
				"k lies in M",
				"k ⊆ M.carrier",
				By(subfieldK, field.SubfieldSubset.At(fieldM, k)))
			overField := arg.Have(
				"a is a polynomial over M",
				"polynomial_over(M.carrier, a)",
				By(kInField, over, polynomial.PolynomialOverMono.At(zero, k, arg.TermAs[Set[A]]("M.carrier"), a)))
			rootBound := arg.Conjuncts(
				arg.Have(
					"a has at most its degree many roots",
					"finite(polynomial_roots(M.carrier, a)) ∧ "+
						"card(polynomial_roots(M.carrier, a)) ≤ polynomial_degree(a)",
					By(overField, nonzero, polynomial_roots.RootBound.Read(field.FieldIntegralDomain.Read(M)).At(a))),
				"the roots are finite",
				"they number at most deg a")
			finiteRoots, rootCount := rootBound[0], rootBound[1]
			size := arg.Conjuncts(
				arg.Have(
					"the field of the power has card(k)^m elements",
					"finite(«constants») ∧ card(«constants») = card(k) ^ m",
					By(
						closed,
						subfieldK,
						finiteK,
						positive,
						finite_field.FiniteConstantsSubfield.Read(M).At(k, m),
						cardinality.HasSizeDef)),
				"it is finite",
				"it has card(k)^m elements")
			finiteConstants, constantsCount := size[0], size[1]
			membership := finite_field.FiniteConstantsDef.At(R, order, m)
			goodInside := arg.Have(
				"the good points lie in it",
				"«good» ⊆ «constants»",
				BySets(membership))
			finiteGood := arg.Have(
				"so they are finite",
				"finite(«good»)",
				By(finiteConstants, goodInside, finite_set.FiniteSubset.At(goodSet, constants)))
			cover := arg.Have(
				"and each of its points is good or a root of a",
				"«constants» ⊆ «good» ∪ polynomial_roots(M.carrier, a)",
				Unfold(polynomial_roots.PolynomialRootsDef),
				BySets(membership))
			finiteUnion := arg.Have(
				"the good points and the roots are finitely many",
				"finite(«good» ∪ polynomial_roots(M.carrier, a))",
				By(finiteGood, finiteRoots, finite_set.FiniteUnion.At(goodSet, rootSet)))
			union := arg.TermAs[Set[A]]("«good» ∪ polynomial_roots(M.carrier, a)")
			covered := arg.Have(
				"so they are at least as many",
				"card(«constants») ≤ card(«good» ∪ polynomial_roots(M.carrier, a))",
				By(finiteUnion, cover, cardinality.CardSubset.At(constants, union)))
			sum := arg.Have(
				"and at most the sum",
				"card(«good» ∪ polynomial_roots(M.carrier, a)) ≤ "+
					"card(«good») + card(polynomial_roots(M.carrier, a))",
				By(finiteGood, finiteRoots, cardinality.CardUnionLe.At(goodSet, rootSet)))
			arg.Show(
				"the good points are counted by good_base_count",
				Unfold(twisted_count.GoodBaseCountDef),
				ByArith(constantsCount, covered, sum, rootCount))
		}),
})}

// InvariantChartPointsNearPower — for a subgroup H over a field of r² elements,
// the number of points of the invariant chart in the field of Q = card(k)^m
// elements is within B r^m of Q, for m past m₀ with |G| dividing m - 1. The
// twisted counts over H sum to |H| times that number, and those over G to |G|
// times the good base points (twisted_count.GoodFibreTwistCounting), which are
// all but deg a of the points of the field (GoodBaseCountLower). Each twisted
// count is at most Q + B₁ r^m (fixed_twist_models.FixedTwistedUpperBound), and a
// sum of such counts at most their number times that, so the sum over H gives
// the number from above, and taking the sum over the rest of G off the sum over
// G gives it from below (subgroupAverageBounds).
var InvariantChartPointsNearPower = invariantChartPointsNearPowerThm{family.Add(registry.ProofEntry{
	Name: "InvariantChartPointsNearPower",
	Key:  "prop_56f8911e1fca28c7",
	Build: family.Theorem(Statement{
		Binders: "∀U:galois_good_open(A). ∀H:set(permutation(A)). ∀r:num.",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"subgroup(galois_group(U.ambient, «base», U.functions), H)",
			"card(U.constants) = r * r",
		},
		Conclusion: "∃B m₀:num. ∀m:num. " +
			"    0 < m ∧ m₀ ≤ m ∧ card(«G») ∣ m - 1 ⇒ " +
			"    dist((«chartCount»(m), card(U.constants) ^ m)) ≤ B * r ^ m",
		Abbrev: Abbrev{
			{Name: "base", Text: "field_adjoin(U.ambient, U.constants, {U.parameter})"},
			{Name: "G", Text: "field_automorphisms(U.ambient, «base», U.functions)"},
			{Name: "chartCount", Text: "λm:num. " +
				"    card(algebra_points(restrict_ring(field_ring(U.ambient), invariant_chart(U.chart, H)), " +
				"            restrict_ring(field_ring(U.ambient), " +
				"                finite_constants(field_ring(U.ambient), card(U.constants), m)), " +
				"            U.constants, " +
				"            λx:A. x))"},
			{Name: "twisted", Text: "λm:num. λs:permutation(A). " +
				"    twisted_evaluation_count(U.ambient, U.constants, U.chart, card(U.constants) ^ m, s)"},
			{Name: "rest", Text: "«G» ∖ H"},
			{Name: "constant", Text: "λB:num. card(«G») * polynomial_degree(U.denominator) + card(«G») * B"},
		},
	},
		func(
			arg *Argument,
			good Fact,
			H *Expr[Set[symmetric_group.Permutation[A]]],
			r *Expr[Nat],
			closed, subgroupH, square Fact,
		) {
			U := galois_good_open.ReadGoodOpen(arg, good)
			G := arg.TermAs[Set[symmetric_group.Permutation[A]]]("«G»")
			rest := arg.TermAs[Set[symmetric_group.Permutation[A]]]("«rest»")
			groupTerm := arg.TermAs[group.GroupOps[symmetric_group.Permutation[A]]](
				"galois_group(U.ambient, «base», U.functions)")
			B1, m1, twistedUpper := arg.Unpack2As[Nat, Nat](
				GroupPremises(
					closed, square, At(Read(fixed_twist_models.FixedTwistedUpperBound, good), r)),
				"B₁",
				"m₁")
			finiteGroup := Read(galois_good_open.GoodOpenGroupFinite, good)
			subfieldK, finiteK :=
				galois_good_open.GoodOpenConstantsSubfield.Read(good),
				galois_good_open.GoodOpenConstantsFinite.Read(good)
			atLeastTwo := arg.Have(
				"k is a finite subfield, so it has at least two elements",
				"2 ≤ card(U.constants)",
				By(subfieldK, finiteK, finite_field.FiniteSubfieldPrimePower.Read(U.Ambient).At(U.Constants)))
			insideG := arg.Have(
				"H lies in G",
				"H ⊆ «G»",
				By(subgroupH, group.SubgroupSubset.At(groupTerm, H)))
			finiteH := arg.Have(
				"so H is finite",
				"finite(H)",
				By(finiteGroup, insideG, finite_set.FiniteSubset.At(H, G)))
			identityIn := arg.Have(
				"H holds the identity",
				"permutation_identity ∈ H",
				By(subgroupH, group.SubgroupOne.At(groupTerm, H)))
			nonempty := arg.Have(
				"so H is not empty",
				"H ≠ ∅",
				BySets(identityIn))
			atLeastOne := arg.Have(
				"so it has at least one element",
				"1 ≤ card(H)",
				ByArith(finiteH, nonempty, cardinality.CardEqZero.At(H)))
			joined := arg.Have(
				"H and the rest make up G",
				"H ∪ «rest» = «G»",
				BySets(insideG))
			disjoint := arg.Have(
				"and do not meet",
				"H ∩ «rest» = ∅",
				BySets())
			cardSplit := arg.Have(
				"so G counts H and the rest",
				"card(«G») = card(H) + card(«rest»)",
				By(finiteGroup, joined, disjoint, cardinality.CardOfDisjointParts.At(H, rest, G)))
			gLarge := arg.Have(
				"so G has at least one element too",
				"1 ≤ card(«G»)",
				ByArith(cardSplit, atLeastOne))
			finiteRest := arg.Have(
				"and the rest is finite",
				"finite(«rest»)",
				By(finiteGroup, finite_set.FiniteDiff.At(G, H)))
			sumBound := arg.Have(
				"a sum of naturals, each at most c, is at most c times their number",
				Statement{
					Binders: "∀S:set(permutation(A)). ∀f:(permutation(A) → num). ∀c:num.",
					Hypotheses: []string{
						"finite(S)",
						"∀s:permutation(A). s ∈ S ⇒ f(s) ≤ c",
					},
					Conclusion: "nat_sum(S, f) ≤ card(S) * c",
				},
				Derive(func(d *Argument) {
					S := d.FixAs[Set[symmetric_group.Permutation[A]]]("S")
					f := d.FixAs[Fun[symmetric_group.Permutation[A], Nat]]("f")
					c := d.FixAs[Nat]("c")
					bounded := d.Assume()
					d.Show(
						"the order passes through the fold to the sum of the constant c, which is card(S) c",
						By(
							bounded,
							nat_sum.NatSumDef,
							nat_sum.MonoidalNatAdd,
							nat_order.LessEqAdd2,
							nat_order.LessEqRefl,
							monoidal.Related.Read(nat_sum.MonoidalNatAdd).At(
								d.TermAs[Fun2[Nat, Nat, Bool]]("λu v:num. u ≤ v"),
								S,
								f,
								d.TermAs[Fun[symmetric_group.Permutation[A], Nat]]("λs:permutation(A). c")),
							nat_sum.SumConst.At(S, c)))
				}))
			arg.Take(arg.TermAs[Nat]("«constant»(B₁)"))
			arg.Take(m1)
			m := arg.FixAs[Nat]("m")
			assumed := arg.Conjuncts(
				arg.Assume(),
				"m is positive",
				"m is past the threshold",
				"|G| divides m - 1")
			positive, past, divides := assumed[0], assumed[1], assumed[2]
			f := arg.TermAs[Fun[symmetric_group.Permutation[A], Nat]]("«twisted»(m)")
			ceiling := arg.TermAs[Nat]("card(U.constants) ^ m + B₁ * r ^ m")
			each := arg.Have(
				"each twisted count is at most Q + B₁ r^m",
				"∀s:permutation(A). s ∈ «G» ⇒ «twisted»(m, s) ≤ card(U.constants) ^ m + B₁ * r ^ m",
				Derive(func(d *Argument) {
					s := d.FixAs[symmetric_group.Permutation[A]]("s")
					inG := d.Assume()
					d.Show(
						"at each member of G",
						By(inG, positive, past, divides, twistedUpper.At(s, m)))
				}))
			restricted := arg.Conjuncts(
				arg.Have(
					"in particular over H and over the rest, both inside G",
					"(∀s:permutation(A). s ∈ H ⇒ «twisted»(m, s) ≤ card(U.constants) ^ m + B₁ * r ^ m) ∧ "+
						"(∀s:permutation(A). s ∈ «rest» ⇒ «twisted»(m, s) ≤ card(U.constants) ^ m + B₁ * r ^ m)",
					BySets(each, insideG)),
				"over H",
				"over the rest")
			onH, onRest := restricted[0], restricted[1]
			counts := arg.Conjuncts(
				GroupPremises(
					closed,
					subgroupH,
					positive,
					At(Read(twisted_count.GoodFibreTwistCounting, good), H, m)),
				"the sum over G is |G| times the good base points",
				"the sum over H is |H| times the points of the invariant chart")
			sumOverG, sumOverH := counts[0], counts[1]
			boundH := arg.Have(
				"the sum over H is at most |H| times the bound",
				"nat_sum(H, «twisted»(m)) ≤ card(H) * (card(U.constants) ^ m + B₁ * r ^ m)",
				By(finiteH, onH, sumBound.At(H, f, ceiling)))
			boundRest := arg.Have(
				"the sum over the rest at most its size times the bound",
				"nat_sum(«rest», «twisted»(m)) ≤ card(«rest») * (card(U.constants) ^ m + B₁ * r ^ m)",
				By(finiteRest, onRest, sumBound.At(rest, f, ceiling)))
			split := arg.Have(
				"the sum over G splits",
				"nat_sum(H, «twisted»(m)) + nat_sum(«rest», «twisted»(m)) = nat_sum(«G», «twisted»(m))",
				By(finiteGroup, joined, disjoint, nat_sum.UnionEq.At(H, rest, G, f)))
			lower := arg.Have(
				"all but deg a points of the field are good base points",
				"card(U.constants) ^ m ≤ "+
					"good_base_count(field_ring(U.ambient), U.constants, U.denominator, card(U.constants) ^ m) + "+
					"polynomial_degree(U.denominator)",
				By(
					closed,
					subfieldK,
					finiteK,
					galois_good_open.GoodOpenDenominatorOver.Read(good),
					galois_good_open.GoodOpenDenominatorNonzero.Read(good),
					positive,
					GoodBaseCountLower.Read(U.Ambient).At(U.Constants, U.Denominator, m)))
			estimates := arg.Conjuncts(
				arg.Have(
					"so the count is within the two bounds of Q",
					"«chartCount»(m) ≤ card(U.constants) ^ m + B₁ * r ^ m ∧ "+
						"card(U.constants) ^ m ≤ "+
						"«chartCount»(m) + card(«G») * polynomial_degree(U.denominator) + card(«G») * (B₁ * r ^ m)",
					By(
						cardSplit,
						atLeastOne,
						sumOverH,
						sumOverG,
						split,
						boundH,
						boundRest,
						lower,
						subgroupAverageBounds.At(
							arg.TermAs[Nat]("card(«G»)"),
							arg.TermAs[Nat]("card(H)"),
							arg.TermAs[Nat]("card(«rest»)"),
							arg.TermAs[Nat]("nat_sum(H, «twisted»(m))"),
							arg.TermAs[Nat]("nat_sum(«G», «twisted»(m))"),
							arg.TermAs[Nat]("nat_sum(«rest», «twisted»(m))"),
							arg.TermAs[Nat]("«chartCount»(m)"),
							arg.TermAs[Nat](
								"good_base_count(field_ring(U.ambient), U.constants, U.denominator, card(U.constants) ^ m)"),
							arg.TermAs[Nat]("card(U.constants) ^ m"),
							B1,
							arg.TermAs[Nat]("r ^ m"),
							arg.TermAs[Nat]("polynomial_degree(U.denominator)")))),
				"the count is at most the bound",
				"Q is at most the count and the error")
			countAbove, countBelow := estimates[0], estimates[1]
			above := arg.Have(
				"the count exceeds Q by at most the constant times r^m, G having at least one element",
				"«chartCount»(m) ≤ card(U.constants) ^ m + «constant»(B₁) * r ^ m",
				ByArith(countAbove, gLarge))
			powerPositive := arg.Have(
				"r^m is positive, r·r being card(k), which is at least two",
				"0 < r ^ m",
				ByArith(atLeastTwo, square, nat_arith.MulEqZero.At(r, r), nat_order.PowPositive.At(r, m)))
			below := arg.Have(
				"and falls short of Q by at most as much, r^m being at least one",
				"card(U.constants) ^ m ≤ «chartCount»(m) + «constant»(B₁) * r ^ m",
				ByArith(countBelow, powerPositive))
			arg.Show(
				"so the distance is at most the constant times r^m",
				By(
					above,
					below,
					nat_monus.DistLessEqCases.At(
						arg.TermAs[Nat]("«chartCount»(m)"),
						arg.TermAs[Nat]("card(U.constants) ^ m"),
						arg.TermAs[Nat]("«constant»(B₁) * r ^ m"))))
		}),
})}

// QuotientTwoSidedCoarseBound — over a field of r² elements, the fixed field K of a
// subgroup H has N_m within B r^m of Q + 1, for Q = card(k)^m, N_m its count over
// the field of Q elements, and m past a threshold with |G| dividing m - 1. The
// count differs from the number of points of the invariant chart by at most B₀
// (InvariantChartCountAgrees), that number differs from Q by at most B₂ r^m
// (InvariantChartPointsNearPower), and r^m ≥ 1 absorbs B₀ and the 1.
var QuotientTwoSidedCoarseBound = quotientTwoSidedCoarseBoundThm{family.Add(registry.ProofEntry{
	Name: "QuotientTwoSidedCoarseBound",
	Key:  "prop_338fff7754704d37",
	Build: family.Theorem(Statement{
		Binders: "∀U:galois_good_open(A). ∀K A₀ A₁ A₀₁:set(A). ∀H:set(permutation(A)). ∀r:num.",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"curve_over_line(restrict_field(U.ambient, K), U.constants, U.parameter, A₀, A₁, A₀₁)",
			"regular_function_field(U.ambient, U.constants, K)",
			"subgroup( " +
				"    galois_group(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions), H)",
			"K = fixed_field(U.functions, H)",
			"card(U.constants) = r * r",
		},
		Conclusion: "∃B m₀:num. ∀m:num. " +
			"    0 < m ∧ " +
			"    m₀ ≤ m ∧ " +
			"    card(field_automorphisms(U.ambient, " +
			"            field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"            U.functions)) ∣ " +
			"    m - 1 ⇒ " +
			"    dist((curve_extension_count(field_ring(U.ambient), U.constants, A₀, A₁, A₀₁, m), " +
			"            card(U.constants) ^ m + 1)) ≤ " +
			"    B * r ^ m",
		Abbrev: Abbrev{
			{Name: "constants", Text: "λm:num. finite_constants(field_ring(U.ambient), card(U.constants), m)"},
			{Name: "count", Text: "λm:num. " +
				"    curve_rational_point_count(field_ring(U.ambient), U.constants, «constants»(m), A₀, A₁, A₀₁)"},
			{Name: "chartCount", Text: "λm:num. " +
				"    card(algebra_points(restrict_ring(field_ring(U.ambient), invariant_chart(U.chart, H)), " +
				"            restrict_ring(field_ring(U.ambient), «constants»(m)), " +
				"            U.constants, " +
				"            λx:A. x))"},
		},
	},
		func(
			arg *Argument,
			good Fact,
			K, A0, A1, A01 *Expr[Set[A]],
			H *Expr[Set[symmetric_group.Permutation[A]]],
			r *Expr[Nat],
			closed, curve, regular, subgroupH, fixedIs, square Fact,
		) {
			U := galois_good_open.ReadGoodOpen(arg, good)
			gap, comparison := arg.UnpackAs[Nat](
				GroupPremises(
					closed,
					curve,
					regular,
					subgroupH,
					fixedIs,
					At(Read(InvariantChartCountAgrees, good), K, A0, A1, A01, H)),
				"B₀")
			_, m0, chartNear := arg.Unpack2As[Nat, Nat](
				GroupPremises(
					closed, subgroupH, square, At(Read(InvariantChartPointsNearPower, good), H, r)),
				"B₂",
				"m₀")
			subfieldConstants, finiteK :=
				galois_good_open.GoodOpenConstantsSubfield.Read(good),
				galois_good_open.GoodOpenConstantsFinite.Read(good)
			atLeastTwo := arg.Have(
				"k is a finite subfield, so it has at least two elements",
				"2 ≤ card(U.constants)",
				By(
					subfieldConstants,
					finiteK,
					finite_field.FiniteSubfieldPrimePower.Read(U.Ambient).At(U.Constants)))
			arg.Take(arg.TermAs[Nat]("B₀ + 1 + B₂"))
			arg.Take(m0)
			m := arg.FixAs[Nat]("m")
			assumed := arg.Conjuncts(
				arg.Assume(),
				"m is positive",
				"m is past the threshold",
				"|G| divides m - 1")
			positive, past, divides := assumed[0], assumed[1], assumed[2]
			l := arg.TermAs[Set[A]]("«constants»(m)")
			constants := arg.Have(
				"l, the field of card(k)^m elements of M, is a finite subfield",
				"subfield(U.ambient, «constants»(m)) ∧ finite(«constants»(m))",
				By(
					closed,
					subfieldConstants,
					finiteK,
					positive,
					finite_field.FiniteConstantsSubfield.Read(U.Ambient).At(U.Constants, m),
					cardinality.HasSizeDef))
			count := arg.TermAs[Nat]("«count»(m)")
			chartCount := arg.TermAs[Nat]("«chartCount»(m)")
			compared := arg.Conjuncts(
				arg.Have(
					"the count at l is near the points of the invariant chart",
					"«count»(m) ≤ «chartCount»(m) + B₀ ∧ «chartCount»(m) ≤ «count»(m) + B₀",
					By(constants, comparison.At(l), nat_monus.DistLessEqCases.At(count, chartCount, gap))),
				"the count is at most the points and B₀",
				"the points are at most the count and B₀")
			countUnder, pointsUnder := compared[0], compared[1]
			notZero := arg.Have(
				"m is not zero",
				"m ≠ 0",
				ByArith(positive))
			extension := arg.Have(
				"the count at m is the count at l",
				"curve_extension_count(field_ring(U.ambient), U.constants, A₀, A₁, A₀₁, m) = «count»(m)",
				Simp(Fwd(curve_point_count.CurveExtensionCountDef)),
				By(notZero))
			nearAt := arg.Conjuncts(
				arg.Have(
					"which are near Q",
					"«chartCount»(m) ≤ card(U.constants) ^ m + B₂ * r ^ m ∧ "+
						"card(U.constants) ^ m ≤ «chartCount»(m) + B₂ * r ^ m",
					By(
						positive,
						past,
						divides,
						chartNear.At(m),
						nat_monus.DistLessEqCases.At(
							chartCount, arg.TermAs[Nat]("card(U.constants) ^ m"), arg.TermAs[Nat]("B₂ * r ^ m")))),
				"they exceed Q by at most B₂ r^m",
				"and fall short of it by at most B₂ r^m")
			exceedBy, shortBy := nearAt[0], nearAt[1]
			powerPositive := arg.Have(
				"r^m is positive, r·r being card(k), which is at least two",
				"0 < r ^ m",
				ByArith(atLeastTwo, square, nat_arith.MulEqZero.At(r, r), nat_order.PowPositive.At(r, m)))
			above := arg.Have(
				"the count exceeds Q + 1 by at most (B₀ + 1 + B₂) r^m, r^m ≥ 1 absorbing B₀",
				"«count»(m) ≤ card(U.constants) ^ m + 1 + (B₀ + 1 + B₂) * r ^ m",
				ByArith(countUnder, exceedBy, powerPositive))
			below := arg.Have(
				"and falls short of it by at most as much, r^m ≥ 1 absorbing B₀ and the 1",
				"card(U.constants) ^ m + 1 ≤ «count»(m) + (B₀ + 1 + B₂) * r ^ m",
				ByArith(pointsUnder, shortBy, powerPositive))
			arg.Show(
				"so the distance is at most (B₀ + 1 + B₂) r^m",
				extension.Rw(),
				By(
					above,
					below,
					nat_monus.DistLessEqCases.At(
						count, arg.TermAs[Nat]("card(U.constants) ^ m + 1"), arg.TermAs[Nat]("(B₀ + 1 + B₂) * r ^ m"))))
		}),
})}
