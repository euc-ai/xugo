// prescribed_poles.go — functions with a prescribed pole at a regular point.
// A section of L((n+1)P) outside L(nP) has order exactly −(n + 1) at P; a
// function regular at P with a nonzero residue there has order zero; the
// pole spaces hold the constants and the sums and differences of their
// members. Over infinitely many constants these give, for a finite set of
// regular points, a function with a pole of order one more than a multiple
// of l at one of them and of order zero at the others.

package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PoleStepOrder — a section of L((n+1)P) outside L(nP) is not zero and has
// order exactly −(n + 1) at P: L((n+1)P) bounds its order below by −(n + 1),
// and inside it L(nP) holds zero and the sections of order at least −n.
var PoleStepOrder = poleStepOrderThm{family.Add(registry.ProofEntry{
	Name: "PoleStepOrder",
	Key:  "prop_4f5978220928c1fd",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)). ∀n:num. ∀u:A.",
		Hypotheses: []string{
			"«rpCurve»",
			"«rpPoint»(P)",
			"u ∈ «rpPoles»(n + 1).carrier",
			"u ∉ «rpPoles»(n).carrier",
		},
		Conclusion: "u ≠ L.zero ∧ «rpOrder»(u) = -int_of_num(n + 1)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
		P *Expr[_LatticePair],
		point Fact,
		n *Expr[Nat],
		u *Expr[A],
		upper, lower Fact,
	) {
		orders := a.Conjuncts(
			GroupPremises(curve, point, PoleFiltrationAtRegularPoint.Read(L).At(k, A0, A1, A01, t, P)),
			"one step adds at most one dimension",
			"a nonzero section of L(nP) has order at least −n",
			"inside L(mP), L(nP) holds zero and the sections of order at least −n",
			"sections are regular away from P")
		high := a.TermAs[Nat]("n + 1")
		smaller := a.Have(
			"inside L((n+1)P), L(nP) holds zero and the sections of order at least −n",
			"u ∈ «rpPoles»(n).carrier ⇔ u = L.zero ∨ -int_of_num(n) ≤ «rpOrder»(u)",
			ByArith(upper, orders[2].At(u, high, n)))
		nonzero := a.Have(
			"so u, outside L(nP), is not zero",
			"u ≠ L.zero",
			By(lower, smaller))
		bound := a.Have(
			"L((n+1)P) bounds the order of u below",
			"-int_of_num(n + 1) ≤ «rpOrder»(u)",
			By(upper, nonzero, orders[1].At(u, high)))
		exact := a.Have(
			"and the order of u is below −n",
			"«rpOrder»(u) = -int_of_num(n + 1)",
			ByArith(lower, smaller, nonzero, bound, int_embed.OfNumAdd.At(n, a.TermAs[Nat]("1"))))
		a.Show(
			"u is a nonzero section with the pole of order n + 1",
			By(nonzero, exact))
	}),
})}

// OrderZeroAtNonzeroResidue — a nonzero function of the local ring at P whose
// residue at P is not zero has order zero there: lying in the local ring, the
// zeroth power of the maximal ideal, it has order at least 0, and lying
// outside the maximal ideal, the kernel of evaluation, order below 1.
var OrderZeroAtNonzeroResidue = orderZeroAtNonzeroResidueThm{family.Add(registry.ProofEntry{
	Name: "OrderZeroAtNonzeroResidue",
	Key:  "prop_ba878047d5428de9",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)). ∀u:A.",
		Hypotheses: []string{
			"«rpCurve»",
			"«rpPoint»(P)",
			"u ∈ «local»",
			"u ≠ L.zero",
			"«rpEvaluation»(P, u) ≠ L.zero",
		},
		Conclusion: "«rpOrder»(u) = int_of_num(0)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
		P *Expr[_LatticePair],
		point Fact,
		u *Expr[A],
		given Fact,
	) {
		chartData := a.Simplified(GroupPremises(curve, Read(CurveChartData, L).At(k, A0, A1, A01, t)))
		parts := a.Conjuncts(
			given,
			"u lies in the local ring",
			"u is not zero",
			"its residue is not zero")
		local := a.TermAs[Set[A]]("«local»")
		maximal := a.TermAs[Set[A]]("«maximal»")
		inLocal := a.Have(
			"the local ring is a subring of L with an invertible maximal ideal",
			"subring(field_ring(L), «local») ∧ invertible_fractional(field_ring(L), «local», «maximal»)",
			By(chartData, point, RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P)))
		powers := a.Have(
			"its zeroth and first powers are the local ring and the maximal ideal",
			"«power»(int_of_num(0)) = «local» ∧ «power»(int_of_num(1)) = «maximal»",
			By(inLocal, signed_power.SignedIdealPowerLaws.Read(L).At(local, maximal)))
		inField := a.Have(
			"u lies in L",
			"u ∈ L.carrier",
			BySets(parts[0], inLocal, comm_ring.SubringSubset.At(a.TermAs[RingOps[A]]("field_ring(L)"), local)))
		kernel := a.Have(
			"the maximal ideal is the kernel of evaluation",
			"{x:A | x ∈ «local» ∧ «rpEvaluation»(P, x) = L.zero} = «maximal»",
			By(curve, point, RegularPointOrderAndFiltration.Read(L).At(k, A0, A1, A01, t, P)))
		outside := a.Have(
			"u lies outside the maximal ideal",
			"u ∉ «maximal»",
			BySets(parts[0], parts[2], kernel))
		lower := a.Have(
			"lying in the zeroth power, u has order at least 0",
			"int_of_num(0) ≤ «rpOrder»(u)",
			By(
				chartData,
				point,
				inField,
				parts[0],
				parts[1],
				powers,
				OrderReadsPowers.Read(L).AsFact().At(k, A0, A1, A01, P, u, a.TermAs[Int]("int_of_num(0)"))))
		upper := a.Have(
			"lying outside the first power, u has order below 1",
			"¬(int_of_num(1) ≤ «rpOrder»(u))",
			By(
				chartData,
				point,
				inField,
				parts[1],
				powers,
				outside,
				OrderReadsPowers.Read(L).AsFact().At(k, A0, A1, A01, P, u, a.TermAs[Int]("int_of_num(1)"))))
		a.Show(
			"the only integer in between is zero",
			ByArith(lower, upper))
	}),
})}

// PoleSpaceAdditive — a pole space L(nP) holds the constants, lies in the
// field, and holds the sums and differences of its members: L(0P) is the
// constants and lies in L(nP), and L(nP) is a submodule of the field.
var PoleSpaceAdditive = poleSpaceAdditiveThm{family.Add(registry.ProofEntry{
	Name: "PoleSpaceAdditive",
	Key:  "prop_965ee50bad8f4ecd",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)). ∀n:num.",
		Hypotheses: []string{
			"«rpCurve»",
			"«rpPoint»(P)",
		},
		Conclusion: "k ⊆ «rpPoles»(n).carrier ∧ " +
			"«rpPoles»(n).carrier ⊆ L.carrier ∧ " +
			"(∀x y:A. " +
			"    x ∈ «rpPoles»(n).carrier ∧ y ∈ «rpPoles»(n).carrier ⇒ " +
			"    x + y ∈ «rpPoles»(n).carrier ∧ x - y ∈ «rpPoles»(n).carrier)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
		P *Expr[_LatticePair],
		point Fact,
		n *Expr[Nat],
	) {
		constants := a.Have(
			"L(0P) is the constants",
			"«rpPoles»(0).carrier = k",
			By(curve, point, SinglePointPoleFiltration.Read(L).At(k, A0, A1, A01, t, P)))
		allConstants := a.Have(
			"and lies in L(nP)",
			"k ⊆ «rpPoles»(n).carrier",
			ByArith(
				constants,
				curve,
				point,
				PoleSpacesNested.Read(L).At(k, A0, A1, A01, t, P, a.TermAs[Nat]("0"), n)))
		sm := a.Have(
			"L(nP) is a submodule of the field over k",
			"submodule(«rpScalars», regular_module(field_ring(L)), «rpPoles»(n).carrier)",
			By(curve, point, PoleSpaceSubmodule.Read(L).At(k, A0, A1, A01, t, P, n)))
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
		scalars := a.TermAs[RingOps[A]]("«rpScalars»")
		space := a.TermAs[Set[A]]("«rpPoles»(n).carrier")
		fields := a.Have(
			"the field's module adds and negates in the field",
			"regular_module(field_ring(L)).carrier = L.carrier ∧ "+
				"regular_module(field_ring(L)).add = field_ring(L).add ∧ "+
				"regular_module(field_ring(L)).neg = field_ring(L).neg",
			Simp(Fwd(module_record.RegularModuleDef), Fwd(field.FieldRingDef)),
			Basic())
		inside := a.Have(
			"L(nP) lies in the field",
			"«rpPoles»(n).carrier ⊆ L.carrier",
			By(sm, fields, submodule.SubmoduleSubset.At(scalars, ambient, space)))
		closed := a.Have(
			"L(nP) holds the sums and differences of its members",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ «rpPoles»(n).carrier", "y ∈ «rpPoles»(n).carrier"},
				Conclusion: "x + y ∈ «rpPoles»(n).carrier ∧ x - y ∈ «rpPoles»(n).carrier",
			},
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				members := b.Assume()
				inField := b.Have(
					"x and y lie in the field",
					"x ∈ L.carrier ∧ y ∈ L.carrier",
					BySets(members, inside))
				b.Show(
					"the submodule holds x + y and x + −y, which is x − y",
					By(
						members,
						fields,
						sm,
						inField,
						comm_ring.SubAddNegOn.Read(field.RingOn.Read(L)).AsFact().At(x, y),
						submodule.SubmoduleNeg.At(scalars, ambient, space, y),
						submodule.SubmoduleAdd.At(scalars, ambient, space, x, y),
						submodule.SubmoduleAdd.At(scalars, ambient, space, x, b.TermAs[A]("-y"))))
			}))
		a.Show(
			"collect the three properties",
			By(allConstants, inside, closed))
	}),
})}

// PoleAtPointUnitElsewhere — over infinitely many constants, for l > 0 and a
// finite set E of regular points holding P, some function has at P a pole of
// order one more than a multiple of l and order zero at the other points of
// E. The dimensions of the pole spaces at P grow by at most one a step and
// stay within the genus of n + 1, so they rise from l·a to l·a + 1 for some
// a (nat_order.RiseAfterMultiple), and a section u of L((la+1)P) outside
// L(laP) has the pole. Subtracting a constant c keeps the pole and keeps u
// regular at the other points of E; c avoiding the finitely many residues of
// u there leaves u − c a nonzero residue at each, so order zero.
var PoleAtPointUnitElsewhere = poleAtPointUnitElsewhereThm{family.Add(registry.ProofEntry{
	Name: "PoleAtPointUnitElsewhere",
	Key:  "prop_9ec4be3d1fe1a169",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀E:set(prod(set(A), set(A))). " +
			"∀P:prod(set(A), set(A)). " +
			"∀l:num.",
		Hypotheses: []string{
			"«rpCurve»",
			"infinite(k)",
			"finite(E)",
			"∀S:prod(set(A), set(A)). S ∈ E ⇒ «rpPoint»(S)",
			"P ∈ E",
			"0 < l",
		},
		Conclusion: "∃a:num. ∃v:A. " +
			"    v ∈ L.carrier ∧ " +
			"    v ≠ L.zero ∧ " +
			"    «order»(P, v) = -int_of_num(l * a + 1) ∧ " +
			"    (∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ «order»(S, v) = int_of_num(0))",
		Abbrev: Abbrev{
			{Name: "order", Text: "regular_point_order(field_ring(L), A₀, A₁)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve, constants Fact,
		E *Expr[Set[_LatticePair]],
		finite, points Fact,
		P *Expr[_LatticePair],
		inE Fact,
		l *Expr[Nat],
		positive Fact,
	) {
		point := a.Have(
			"P is a regular point",
			"«rpPoint»(P)",
			By(inE, points.At(P)))
		d, dimension := a.LetAs[Fun[Nat, Nat]]("d", "λn:num. «rpPoleDim»(n)")
		filtration := a.Conjuncts(
			GroupPremises(curve, point, SinglePointPoleFiltration.Read(L).At(k, A0, A1, A01, t, P)),
			"L(0P) is the constants",
			"products add pole bounds",
			"the dimensions lie within the genus bounds",
			"each positive step adds at most one")
		orders := a.Conjuncts(
			GroupPremises(curve, point, PoleFiltrationAtRegularPoint.Read(L).At(k, A0, A1, A01, t, P)),
			"one step adds at most one dimension",
			"a nonzero section of L(nP) has order at least −n",
			"inside L(mP), L(nP) holds zero and the sections of order at least −n",
			"sections are regular away from P")
		genus := a.TermAs[Nat]("«rpGenus»")
		growth := a.Have(
			"the dimensions stay within the genus of n + 1 and grow by at most one a step",
			"∀n:num. d(n) ≤ n + 1 ∧ n + 1 ≤ d(n) + «rpGenus» ∧ d(n + 1) ≤ d(n) + 1",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				bounds := b.Have(
					"the Riemann–Roch bounds at n",
					"d(n) ≤ n + 1 ∧ int_of_num(n) + int_of_num(1) - int_of_num(«rpGenus») ≤ int_of_num(d(n))",
					Simp(Fwd(dimension)),
					By(filtration[2].At(n)))
				step := b.Have(
					"one step adds at most one",
					"d(n + 1) ≤ d(n) + 1",
					Simp(Fwd(dimension)),
					By(orders[0].At(n)))
				lift := b.Have(
					"move the genus to the other side",
					"int_of_num(n + 1) ≤ int_of_num(d(n) + «rpGenus»)",
					ByArith(
						bounds,
						int_embed.OfNumAdd.At(n, b.TermAs[Nat]("1")),
						int_embed.OfNumAdd.At(b.TermAs[Nat]("d(n)"), genus)))
				b.Show(
					"read the integer bound in the natural numbers",
					By(
						bounds,
						step,
						lift,
						int_embed.OfNumLe.At(b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("d(n) + «rpGenus»"))))
			}))
		index, rise := a.ObtainAs[Nat](
			"so the dimensions rise from some multiple of l to the next number",
			"∃a:num. d(l * a) < d(l * a + 1)",
			By(growth, positive, nat_order.RiseAfterMultiple.At(d, genus, l)))
		low, high := a.TermAs[Nat]("l * a"), a.TermAs[Nat]("l * a + 1")
		nested := a.Have(
			"L(laP) lies in L((la+1)P)",
			"«rpPoles»(l * a).carrier ⊆ «rpPoles»(l * a + 1).carrier",
			ByArith(curve, point, PoleSpacesNested.Read(L).At(k, A0, A1, A01, t, P, low, high)))
		records := a.Have(
			"each pole space is the field's module restricted to its sections",
			"∀n:num. «rpPoles»(n) = restrict_module(regular_module(field_ring(L)), «rpPoles»(n).carrier)",
			Simp(
				Fwd(SinglePointPoleSpaceDef),
				Fwd(lattice_pair.LatticePairH0Def),
				Fwd(module_record.RestrictModuleDef)),
			Basic())
		different := a.Have(
			"the rise in dimension separates the two spaces",
			"«rpPoles»(l * a).carrier ≠ «rpPoles»(l * a + 1).carrier",
			ByArith(rise, dimension, records.At(low), records.At(high)))
		u, proper := a.ObtainAs[A](
			"take a section of L((la+1)P) outside L(laP)",
			"∃u:A. u ∈ «rpPoles»(l * a + 1).carrier ∧ u ∉ «rpPoles»(l * a).carrier",
			BySets(nested, different))
		values := a.TermAs[Fun[_LatticePair, A]]("λS:prod(set(A), set(A)). «rpEvaluation»(S, u)")
		B, bDef := a.LetAs[Set[A]]("B", "image(λS:prod(set(A), set(A)). «rpEvaluation»(S, u), E)")
		few := a.Have(
			"u has finitely many residues on E",
			"finite(B)",
			By(Normalized, bDef, finite, finite_set.FiniteImage.At(values, E)))
		left := a.TermAs[Set[A]]("k ∖ B")
		many := a.Have(
			"infinitely many constants avoid them",
			"infinite(k ∖ B)",
			By(constants, few, finite_set.InfiniteDiffFinite.At(k, B)))
		inhabited := a.Have(
			"so some constant does",
			"k ∖ B ≠ ∅",
			By(many, finite_set.InfiniteDef.At(left), finite_set.FiniteRules))
		c, avoid := a.ObtainAs[A](
			"take a constant c avoiding the residues of u on E",
			"∃c:A. c ∈ k ∖ B",
			By(inhabited, set_basic.MemberNotEmpty.At(left)))
		v, vDef := a.LetAs[A]("v", "u - c")
		lowSpace := a.Conjuncts(
			GroupPremises(curve, point, PoleSpaceAdditive.Read(L).At(k, A0, A1, A01, t, P, low)),
			"L(laP) holds the constants",
			"L(laP) lies in the field",
			"L(laP) holds sums and differences")
		highSpace := a.Conjuncts(
			GroupPremises(curve, point, PoleSpaceAdditive.Read(L).At(k, A0, A1, A01, t, P, high)),
			"L((la+1)P) holds the constants",
			"L((la+1)P) lies in the field",
			"L((la+1)P) holds sums and differences")
		constantIn := a.Have(
			"c lies in both pole spaces",
			"c ∈ «rpPoles»(l * a).carrier ∧ c ∈ «rpPoles»(l * a + 1).carrier",
			BySets(avoid, lowSpace[0], highSpace[0]))
		upper := a.Have(
			"v lies in L((la+1)P)",
			"v ∈ «rpPoles»(l * a + 1).carrier",
			By(vDef, proper, constantIn, highSpace[2].At(u, c)))
		inField := a.Have(
			"u, v and c are functions of the field",
			"u ∈ L.carrier ∧ v ∈ L.carrier ∧ c ∈ L.carrier",
			BySets(proper, upper, constantIn, highSpace[1]))
		outside := a.Have(
			"v lies outside L(laP), since v + c is u",
			"v ∉ «rpPoles»(l * a).carrier",
			By(
				vDef,
				proper,
				constantIn,
				inField,
				lowSpace[2].At(v, c),
				comm_ring.SubAddCancelOn.Read(field.RingOn.Read(L)).AsFact().At(u, c)))
		pole := a.Have(
			"so v is nonzero with the pole of order la + 1 at P",
			"v ≠ L.zero ∧ «order»(P, v) = -int_of_num(l * a + 1)",
			By(curve, point, upper, outside, PoleStepOrder.Read(L).At(k, A0, A1, A01, t, P, low, v)))
		elsewhere := a.Have(
			"v has order zero at the other points of E",
			"∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ «order»(S, v) = int_of_num(0)",
			Derive(func(b *Argument) {
				S := b.FixAs[_LatticePair]("S")
				other := b.Assume()
				regular := b.Have(
					"S is a regular point",
					"«rpPoint»(S)",
					By(other, points.At(S)))
				local := b.Have(
					"u, v and c are regular at S",
					"u ∈ «localRing»(S) ∧ v ∈ «localRing»(S) ∧ c ∈ «localRing»(S)",
					By(
						regular,
						other,
						proper,
						upper,
						constantIn,
						orders[3].At(u, high, S),
						orders[3].At(v, high, S),
						orders[3].At(c, high, S)))
				law := b.Conjuncts(
					GroupPremises(curve, regular, RegularPointOrderAndFiltration.Read(L).At(k, A0, A1, A01, t, S)),
					"the order is a valuation",
					"the order is unique",
					"evaluation gives a constant congruent to the function",
					"evaluation is a ring map",
					"evaluation fixes the constants",
					"the residue kernel is maximal",
					"dimension increases by at most one",
					"orders meet the pole bounds",
					"order tests membership",
					"regularity away from the pole")
				fixed := b.Have(
					"evaluation at S fixes c",
					"«rpEvaluation»(S, c) = c",
					BySets(avoid, law[4].At(c)))
				residue := b.Have(
					"the residue of u at S is a constant",
					"«rpEvaluation»(S, u) ∈ k",
					By(local, law[2].At(u)))
				missed := b.Have(
					"c is not that residue",
					"«rpEvaluation»(S, u) ≠ c",
					BySets(other, avoid, bDef, set_image.FunInImage.At(values, E, S)))
				ringOps := b.Have(
					"the local ring and the constants subtract as the field does",
					"restrict_ring(field_ring(L), «localRing»(S)).carrier = «localRing»(S) ∧ "+
						"restrict_ring(field_ring(L), «localRing»(S)).sub = field_ring(L).sub ∧ "+
						"«rpScalars».sub = field_ring(L).sub",
					Simp(Fwd(module_record.RestrictRingDef)),
					Basic())
				difference := b.Have(
					"evaluation at S subtracts",
					"«rpEvaluation»(S, v) = «rpEvaluation»(S, u) - c",
					By(
						Normalized,
						local,
						fixed,
						law[3],
						vDef,
						ringOps,
						ring_homomorphism.MapSub.At(
							b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), «localRing»(S))"),
							b.TermAs[RingOps[A]]("«rpScalars»"),
							b.TermAs[Fun[A, A]]("«rpEvaluation»(S)"),
							u,
							c)))
				valueIn := b.Have(
					"the residue of u and c lie in the field",
					"«rpEvaluation»(S, u) ∈ L.carrier ∧ c ∈ L.carrier",
					BySets(residue, inField, highSpace[0], highSpace[1]))
				nonzero := b.Have(
					"so v has a nonzero residue at S",
					"«rpEvaluation»(S, v) ≠ L.zero",
					By(
						difference,
						valueIn,
						missed,
						comm_ring.SubEqZeroIffOn.Read(field.RingOn.Read(L)).AsFact().At(
							b.TermAs[A]("«rpEvaluation»(S, u)"), c)))
				b.Show(
					"a nonzero residue is order zero",
					By(
						curve,
						regular,
						local,
						pole,
						nonzero,
						OrderZeroAtNonzeroResidue.Read(L).At(k, A0, A1, A01, t, S, v)))
			}))
		a.Take(index)
		a.Take(v)
		a.Show(
			"v has the pole at P and order zero elsewhere on E",
			By(inField, pole, elsewhere))
		_ = B
	}),
})}
