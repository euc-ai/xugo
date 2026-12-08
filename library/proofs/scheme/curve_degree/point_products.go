// point_products.go — products of regular points along a list: the product
// is an invertible pair inside the structure pair whose degree is minus the
// length of the list, and for points with rational residues c and d the
// products of (t − c)(1 − t·d) and of (inv(t) − d)(1 − inv(t)·c) are nonzero
// members of its two charts, the second inv(t)² to the length times the first.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// RegularPointIdeals — the two charts of a regular point are ideals of A₀
// and of A₁: each is the whole chart or the ideal of a rational point.
var RegularPointIdeals = regularPointIdealsThm{family.Add(registry.ProofEntry{
	Name: "RegularPointIdeals",
	Key:  "prop_42236778350f5c67",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{"«wcDatum»", "«wdPoint»(P)"},
		Conclusion: "ring_ideal(«wcRing»(A₀), fst(P)) ∧ " +
			"ring_ideal(«wcRing»(A₁), snd(P)) ∧ " +
			"fst(P) ⊆ A₀ ∧ " +
			"snd(P) ⊆ A₁",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[_LatticePair],
		curve, point Fact,
	) {
		datum := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		ring := field.RingOn.Read(L)
		charts := a.Have(
			"both charts are commutative rings with L's operations, and ideals of themselves",
			"comm_ring_on(«wcRing»(A₀)) ∧ "+
				"«wcRing»(A₀).carrier = A₀ ∧ "+
				"comm_ring_on(«wcRing»(A₁)) ∧ "+
				"«wcRing»(A₁).carrier = A₁ ∧ "+
				"ring_ideal(«wcRing»(A₀), A₀) ∧ "+
				"ring_ideal(«wcRing»(A₁), A₁)",
			By(
				datum,
				comm_ring.SubringRingOn.Read(ring).At(A0),
				comm_ring.SubringRingOn.Read(ring).At(A1),
				module_record.RestrictRingDef,
				module_record.RingCarrierDef,
				ring_ideal.CarrierIdeal.At(a.TermAs[RingOps[A]]("«wcRing»(A₀)")),
				ring_ideal.CarrierIdeal.At(a.TermAs[RingOps[A]]("«wcRing»(A₁)"))))
		regular := a.Conjuncts(
			a.Unfolded(point, lattice_pair_twist.BiaffineRegularPointDef),
			"P is a rational point of the datum",
			"P is invertible")
		rational := a.Conjuncts(
			a.Unfolded(regular[0], biaffine_rational_point.BiaffineRationalPointDef),
			"the first chart of P is A₀ or the ideal of a rational point of A₀",
			"the second chart of P is A₁ or the ideal of a rational point of A₁",
			"P is not the structure pair",
			"its two charts span one ideal of the overlap",
			"which is proper when neither chart is whole")
		overlap := a.TermAs[RingOps[A]]("«wcOverlap»")
		ideals := a.Have(
			"each chart of P is the whole chart or the ideal of "+
				"a rational point, an ideal of the chart either way",
			"ring_ideal(«wcRing»(A₀), fst(P)) ∧ ring_ideal(«wcRing»(A₁), snd(P))",
			By(
				rational[0],
				rational[1],
				charts,
				quotient_ring.RationalIdealDef.At(overlap, k, A0, a.TermAs[Set[A]]("fst(P)")),
				quotient_ring.RationalIdealDef.At(overlap, k, A1, a.TermAs[Set[A]]("snd(P)")),
				module_record.RestrictRingTwice))
		a.Show(
			"an ideal lies in its ring",
			By(
				ideals,
				charts,
				ring_ideal.IdealSubset.At(a.TermAs[RingOps[A]]("«wcRing»(A₀)"), a.TermAs[Set[A]]("fst(P)")),
				ring_ideal.IdealSubset.At(a.TermAs[RingOps[A]]("«wcRing»(A₁)"), a.TermAs[Set[A]]("snd(P)"))))
	}),
})}

// PointProductInvertible — the product of regular points along a list is
// an invertible pair inside the structure pair, of degree minus the length
// of the list: each factor is invertible of degree −1 (RegularPointDegree),
// degrees add (DegreeAdditive), and a product of subsets of a chart lies in
// the chart (fractional_ideal.FractionalMulInSubring).
var PointProductInvertible = pointProductInvertibleThm{family.Add(registry.ProofEntry{
	Name: "PointProductInvertible",
	Key:  "prop_94668ca234ce5bed",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀N:(B → prod(set(A), set(A))). ∀l:list(B).",
		Hypotheses: []string{"«wcDatum»", "∀b:B. list_member(b, l) ⇒ «wdPoint»(N(b))"},
		Conclusion: "«wdInvertible»(«pointProduct»(l)) ∧ " +
			"fst(«pointProduct»(l)) ⊆ A₀ ∧ " +
			"snd(«pointProduct»(l)) ⊆ A₁ ∧ " +
			"«wdDegree»(«pointProduct»(l)) = -&list_length(l)",
		Abbrev: Abbrev{
			// The product of the points N(b) along a list of labels.
			{Name: "pointProduct", Text: "λw:list(B). list_monoid_product(«wdMul», (A₀, A₁), list_map(N, w))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		N *Expr[Fun[B, _LatticePair]],
		curve Fact,
	) {
		data := a.Conjuncts(
			GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
			"the overlap lies in the field",
			"the charts and their overlap are a biaffine datum",
			"k is a subfield",
			"the structure pair is a lattice pair",
			"its ambient is the overlap",
			"the structure pair is invertible",
			"the constants form a field under L's operations",
			"the constants lie in both charts")
		datum := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		a.Induct("l")
		a.Base(
			"the empty product is the structure pair, invertible of degree 0",
			Simp(
				Fwd(list.ListMapDef),
				Fwd(list.ListMonoidProductDef),
				Fwd(list.ListFoldDef),
				Fwd(list.ListLengthDef)),
			ByArith(
				data[5],
				pairs.Fst,
				pairs.Snd,
				set_order.SubsetRefl.At(A0),
				set_order.SubsetRefl.At(A1),
				DegreeStructure.Read(L).At(k, A0, A1, A01)))
		a.Step(
			"adjoin one regular point: invertible of degree −1, inside the structure pair",
			func(b *Argument, ih Fact) {
				b.StepArgs("h", "r")
				points := b.Assume()
				next := b.Have(
					"the product along cons(h, r) is the product along r times N(h)",
					"«pointProduct»(cons(h, r)) = «wdMul»(«pointProduct»(r), N(h))",
					Simp(Fwd(list.ListMapDef), Fwd(list.ListMonoidProductDef), Fwd(list.ListFoldDef)),
					Basic())
				previous := b.Conjuncts(
					b.Have(
						"the product along the tail",
						"«wdInvertible»(«pointProduct»(r)) ∧ "+
							"fst(«pointProduct»(r)) ⊆ A₀ ∧ "+
							"snd(«pointProduct»(r)) ⊆ A₁ ∧ "+
							"«wdDegree»(«pointProduct»(r)) = -&list_length(r)",
						By(points, ih, list.ListMemberDef)),
					"it is invertible",
					"its first chart lies in A₀",
					"its second chart lies in A₁",
					"its degree is minus the length of the tail")
				product := b.TermAs[_LatticePair]("«pointProduct»(r)")
				head := b.TermAs[_LatticePair]("N(h)")
				point := b.Have(
					"N(h) is a regular point",
					"«wdPoint»(N(h))",
					By(points, list.ListMemberDef))
				pointData := b.Have(
					"so it is invertible of degree −1, and its charts are ideals of the charts",
					"«wdInvertible»(N(h)) ∧ «wdDegree»(N(h)) = -1 ∧ fst(N(h)) ⊆ A₀ ∧ snd(N(h)) ⊆ A₁",
					By(
						point,
						curve,
						RegularPointDegree.Read(L).At(k, A0, A1, A01, t, head),
						At(Read(RegularPointIdeals, L), k, A0, A1, A01, t, head)))
				invertible := b.Have(
					"the product with N(h) is invertible",
					"«wdInvertible»(«wdMul»(«pointProduct»(r), N(h)))",
					By(
						data[0],
						data[1],
						previous[0],
						pointData,
						invertible_lattice_pair.InvertibleLatticeProduct.Read(L).At(A0, A1, A01, t, product, head)))
				inside := b.Have(
					"its charts are products of subsets of the charts",
					"fst(«wdMul»(«pointProduct»(r), N(h))) ⊆ A₀ ∧ snd(«wdMul»(«pointProduct»(r), N(h))) ⊆ A₁",
					By(
						previous[1],
						previous[2],
						pointData,
						invertible_lattice_pair.LatticePairMulDef.At(
							b.TermAs[RingOps[A]]("field_ring(L)"), A0, A1, product, head),
						pairs.Fst.At(
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₀, fst(«pointProduct»(r)), fst(N(h)))"),
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₁, snd(«pointProduct»(r)), snd(N(h)))")),
						pairs.Snd.At(
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₀, fst(«pointProduct»(r)), fst(N(h)))"),
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₁, snd(«pointProduct»(r)), snd(N(h)))")),
						datum,
						fractional_ideal.FractionalMulInSubring.Read(L).At(
							A0, b.TermAs[Set[A]]("fst(«pointProduct»(r))"), b.TermAs[Set[A]]("fst(N(h))")),
						fractional_ideal.FractionalMulInSubring.Read(L).At(
							A1, b.TermAs[Set[A]]("snd(«pointProduct»(r))"), b.TermAs[Set[A]]("snd(N(h))"))))
				degree := b.Have(
					"its degree is one less",
					"«wdDegree»(«wdMul»(«pointProduct»(r), N(h))) = -&suc(list_length(r))",
					ByArith(
						curve,
						previous[0],
						previous[3],
						pointData,
						DegreeAdditive.Read(L).At(k, A0, A1, A01, t, product, head),
						int_embed.OfNumSuc.At(b.TermAs[Nat]("list_length(r)"))))
				b.Show(
					"which is invertible, inside the structure pair, of degree minus the length",
					Simp(Fwd(next), Fwd(list.ListLengthDef)),
					By(invertible, inside, degree))
			})
	}),
})}

// PointProductResidues — for regular points N(b) with rational residues c(b)
// and d(b), t − c(b) in the first chart of N(b) and inv(t) − d(b) in its
// second, the product of (t − c)(1 − t·d) along a list is a nonzero member of
// the first chart of the product of the points, and the product of
// (inv(t) − d)(1 − inv(t)·c) a member of its second chart equal to inv(t)²
// to the length of the list times the first. Each factor lies in the chart
// of its point, the second factor being inv(t)² times the first; a residue
// of k is not t, nor inv(t), which are transcendental over k.
var PointProductResidues = pointProductResiduesThm{family.Add(registry.ProofEntry{
	Name: "PointProductResidues",
	Key:  "prop_6383859fff787b1e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀N:(B → prod(set(A), set(A))). " +
			"∀c d:(B → A). " +
			"∀l:list(B).",
		Hypotheses: []string{
			"«wcDatum»",
			"∀b:B. list_member(b, l) ⇒ «residuePoint»(b)",
		},
		Conclusion: "«residues»(l) ∈ fst(«pointProduct»(l)) ∧ " +
			"(∀z:A. z ∈ A₀ ⇒ L.mul(«residues»(l), z) ∈ fst(«pointProduct»(l))) ∧ " +
			"«residues»(l) ≠ L.zero ∧ " +
			"«inverseResidues»(l) ∈ snd(«pointProduct»(l)) ∧ " +
			"(∀z:A. z ∈ A₁ ⇒ L.mul(«inverseResidues»(l), z) ∈ snd(«pointProduct»(l))) ∧ " +
			"«inverseResidues»(l) ≠ L.zero ∧ " +
			"«inverseResidues»(l) = " +
			"L.mul(monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(l)), «residues»(l))",
		Abbrev: Abbrev{
			// N(b) is a regular point at which t has the residue c(b) and inv(t) the residue d(b).
			{Name: "residuePoint", Text: "λb:B. " +
				"    «wdPoint»(N(b)) ∧ " +
				"    c(b) ∈ k ∧ " +
				"    d(b) ∈ k ∧ " +
				"    L.sub(t, c(b)) ∈ fst(N(b)) ∧ " +
				"    L.sub(L.inv(t), d(b)) ∈ snd(N(b))"},
			// The product of the points, and the two products of residue factors, along a list.
			{Name: "pointProduct", Text: "λw:list(B). list_monoid_product(«wdMul», (A₀, A₁), list_map(N, w))"},
			{Name: "residues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. L.mul(L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))), z), " +
				"        w, " +
				"        L.one)"},
			{Name: "inverseResidues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. " +
				"            L.mul(L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))), z), " +
				"        w, " +
				"        L.one)"},
			// inv(t)² to the length of a list.
			{Name: "weightPower", Text: "λw:list(B). " +
				"    monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(w))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		N *Expr[Fun[B, _LatticePair]],
		c, d *Arrow[B, A],
		curve Fact,
	) {
		datum := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		structure := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		monoid := comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))
		inverseSquare := a.TermAs[A]("L.mul(L.inv(t), L.inv(t))")
		inField := a.Have(
			"t and its inverse lie in L and in their charts, k in both charts, the charts in L",
			"t ∈ L.carrier ∧ "+
				"L.inv(t) ∈ L.carrier ∧ "+
				"t ≠ L.zero ∧ "+
				"t ∈ A₀ ∧ "+
				"L.inv(t) ∈ A₁ ∧ "+
				"k ⊆ A₀ ∧ "+
				"k ⊆ A₁ ∧ "+
				"A₀ ⊆ L.carrier ∧ "+
				"A₁ ⊆ L.carrier ∧ "+
				"k ⊆ L.carrier",
			BySets(datum, structure))
		factors := a.Have(
			"at a point with rational residues the two factors are nonzero "+
				"members of its charts, the second inv(t)² times the first",
			Statement{
				Binders:    "∀b:B.",
				Hypotheses: []string{"«residuePoint»(b)"},
				Conclusion: "L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ∈ fst(N(b)) ∧ " +
					"L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ∈ L.carrier ∧ " +
					"L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ≠ L.zero ∧ " +
					"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ∈ snd(N(b)) ∧ " +
					"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ∈ L.carrier ∧ " +
					"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ≠ L.zero ∧ " +
					"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) = " +
					"L.mul(L.mul(L.inv(t), L.inv(t)), L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))))",
			},
			Derive(func(b *Argument) {
				label := b.FixAs[B]("b")
				given := b.Conjuncts(
					b.Assume(),
					"N(b) is a regular point",
					"c(b) is a constant",
					"d(b) is a constant",
					"t − c(b) lies in its first chart",
					"inv(t) − d(b) lies in its second chart")
				ideals := b.Conjuncts(
					GroupPremises(
						curve,
						given[0],
						At(Read(RegularPointIdeals, L), k, A0, A1, A01, t, b.TermAs[_LatticePair]("N(b)"))),
					"its first chart is an ideal of A₀",
					"its second chart is an ideal of A₁",
					"its first chart lies in A₀",
					"its second chart lies in A₁")
				distinct := b.Have(
					"t and inv(t), transcendental over k, are not the constants c(b) and d(b)",
					"t ≠ c(b) ∧ L.inv(t) ≠ d(b)",
					By(
						datum,
						given[1],
						given[2],
						algebraic_element.MemberAlgebraic.Read(L).At(k, c.Apply(label)),
						algebraic_element.MemberAlgebraic.Read(L).At(k, d.Apply(label))))
				constantsInL := b.Have(
					"the residues lie in L",
					"c(b) ∈ L.carrier ∧ d(b) ∈ L.carrier",
					BySets(given[1], given[2], inField))
				apart := b.Have(
					"so the differences are nonzero",
					"L.sub(t, c(b)) ≠ L.zero ∧ L.sub(L.inv(t), d(b)) ≠ L.zero",
					ByArith(L, inField, constantsInL, distinct))
				subtractions := b.Have(
					"each difference is a sum with a negative",
					"L.sub(L.one, L.mul(t, d(b))) = L.add(L.one, L.neg(L.mul(t, d(b)))) ∧ "+
						"L.sub(L.one, L.mul(L.inv(t), c(b))) = L.add(L.one, L.neg(L.mul(L.inv(t), c(b))))",
					ByArith(L, inField, constantsInL))
				inCharts := b.Have(
					"d(b) lies in A₀ and c(b) in A₁",
					"d(b) ∈ A₀ ∧ c(b) ∈ A₁",
					BySets(given[1], given[2], inField))
				td := b.TermAs[A]("field_ring(L).mul(t, d(b))")
				tc := b.TermAs[A]("field_ring(L).mul(L.inv(t), c(b))")
				one := b.TermAs[A]("field_ring(L).one")
				others := b.Have(
					"1 − t·d(b) lies in A₀ and 1 − inv(t)·c(b) in A₁",
					"L.sub(L.one, L.mul(t, d(b))) ∈ A₀ ∧ L.sub(L.one, L.mul(L.inv(t), c(b))) ∈ A₁",
					By(
						datum,
						inField,
						inCharts,
						subtractions,
						comm_ring.SubringOne.At(R, A0),
						comm_ring.SubringOne.At(R, A1),
						comm_ring.SubringMul.At(R, A0, t, d.Apply(label)),
						comm_ring.SubringMul.At(R, A1, b.TermAs[A]("L.inv(t)"), c.Apply(label)),
						comm_ring.SubringNeg.At(R, A0, td),
						comm_ring.SubringNeg.At(R, A1, tc),
						comm_ring.SubringAdd.At(R, A0, one, b.TermAs[A]("field_ring(L).neg(field_ring(L).mul(t, d(b)))")),
						comm_ring.SubringAdd.At(
							R, A1, one, b.TermAs[A]("field_ring(L).neg(field_ring(L).mul(L.inv(t), c(b)))"))))
				firstFactor := b.TermAs[A]("L.sub(t, c(b))")
				secondFactor := b.TermAs[A]("L.sub(L.inv(t), d(b))")
				oneMinus := b.TermAs[A]("L.sub(L.one, L.mul(t, d(b)))")
				inverseOneMinus := b.TermAs[A]("L.sub(L.one, L.mul(L.inv(t), c(b)))")
				swapped := b.Have(
					"the factors commute",
					"L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) = "+
						"L.mul(L.sub(L.one, L.mul(t, d(b))), L.sub(t, c(b))) ∧ "+
						"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) = "+
						"L.mul(L.sub(L.one, L.mul(L.inv(t), c(b))), L.sub(L.inv(t), d(b)))",
					ByArith(L, inField, constantsInL))
				chartRings := b.Have(
					"the charts multiply as L does",
					"«wcRing»(A₀).carrier = A₀ ∧ "+
						"«wcRing»(A₀).mul = L.mul ∧ "+
						"«wcRing»(A₁).carrier = A₁ ∧ "+
						"«wcRing»(A₁).mul = L.mul",
					By(
						module_record.RestrictRingDef,
						module_record.RingCarrierDef,
						module_record.RingMulDef,
						field.FieldRingDef))
				absorbed := b.Have(
					"each product lies in the chart of N(b) that holds its first factor",
					"L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ∈ fst(N(b)) ∧ "+
						"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ∈ snd(N(b))",
					By(
						swapped,
						chartRings,
						ideals[0],
						ideals[1],
						others,
						given[3],
						given[4],
						ring_ideal.IdealMul.At(
							b.TermAs[RingOps[A]]("«wcRing»(A₀)"), b.TermAs[Set[A]]("fst(N(b))"), oneMinus, firstFactor),
						ring_ideal.IdealMul.At(
							b.TermAs[RingOps[A]]("«wcRing»(A₁)"),
							b.TermAs[Set[A]]("snd(N(b))"),
							inverseOneMinus,
							secondFactor)))
				oneMinusProduct := b.Have(
					"inv(t) − d(b) is inv(t) times 1 − t·d(b)",
					"L.sub(L.inv(t), d(b)) = L.mul(L.inv(t), L.sub(L.one, L.mul(t, d(b))))",
					ByArith(L, inField, constantsInL))
				oneMinusNonzero := b.Have(
					"so it is nonzero",
					"L.sub(L.one, L.mul(t, d(b))) ≠ L.zero",
					By(
						inField,
						apart,
						oneMinusProduct,
						At(Read(comm_ring.MulRightZeroOn, field.RingOn.Read(L)), b.TermAs[A]("L.inv(t)"))))
				inL := b.Have(
					"both products lie in L, through the charts of N(b)",
					"L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ∈ L.carrier ∧ "+
						"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ∈ L.carrier",
					BySets(absorbed, ideals[2], ideals[3], inField))
				factorsInL := b.Have(
					"both factors of the first product lie in L",
					"L.sub(t, c(b)) ∈ L.carrier ∧ L.sub(L.one, L.mul(t, d(b))) ∈ L.carrier",
					BySets(given[3], ideals[2], others, inField))
				nonzero := b.Have(
					"it is a product of nonzero factors",
					"L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ≠ L.zero",
					By(apart, oneMinusNonzero, factorsInL, At(Read(field.MulEqZeroOn, L), firstFactor, oneMinus)))
				inverse := b.Have(
					"the second product is inv(t)² times the first",
					"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) = "+
						"L.mul(L.mul(L.inv(t), L.inv(t)), L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))))",
					ByArith(L, inField, constantsInL))
				secondProduct := b.Have(
					"t − c(b) is t times 1 − inv(t)·c(b)",
					"L.sub(t, c(b)) = L.mul(t, L.sub(L.one, L.mul(L.inv(t), c(b))))",
					ByArith(L, inField, constantsInL))
				secondNonzero := b.Have(
					"so 1 − inv(t)·c(b) is nonzero",
					"L.sub(L.one, L.mul(L.inv(t), c(b))) ≠ L.zero",
					By(inField, apart, secondProduct, At(Read(comm_ring.MulRightZeroOn, field.RingOn.Read(L)), t)))
				secondInL := b.Have(
					"both factors of the second product lie in L",
					"L.sub(L.inv(t), d(b)) ∈ L.carrier ∧ L.sub(L.one, L.mul(L.inv(t), c(b))) ∈ L.carrier",
					BySets(given[4], ideals[3], others, inField))
				inverseNonzero := b.Have(
					"the second product is a product of nonzero factors",
					"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ≠ L.zero",
					By(apart, secondNonzero, secondInL, At(Read(field.MulEqZeroOn, L), secondFactor, inverseOneMinus)))
				b.Show(
					"the facts",
					By(absorbed, inL, nonzero, inverseNonzero, inverse))
			}))
		a.Induct("l")
		a.Base(
			"the empty products are one, which lies in both charts and fixes their members",
			Simp(
				Fwd(list.ListMapDef),
				Fwd(list.ListMonoidProductDef),
				Fwd(list.ListFoldDef),
				Fwd(list.ListLengthDef),
				Fwd(comm_monoid.MonoidPowDef)),
			Derive(func(b *Argument) {
				ones := b.Have(
					"one lies in both charts, is nonzero, and is its own square",
					"L.one ∈ A₀ ∧ L.one ∈ A₁ ∧ L.one ≠ L.zero ∧ L.one = L.mul(L.one, L.one)",
					ByArith(L, datum, inField, comm_ring.SubringOne.At(R, A0), comm_ring.SubringOne.At(R, A1)))
				unit := b.Have(
					"one times a member of L is that member",
					"∀z:A. z ∈ L.carrier ⇒ L.mul(L.one, z) = z",
					Derive(func(e *Argument) {
						e.FixAs[A]("z")
						zL := e.Assume()
						e.Show(
							"arithmetic in L",
							ByArith(L, zL))
					}))
				absorb := b.Have(
					"so one times a member of a chart lies in the chart",
					"(∀z:A. z ∈ A₀ ⇒ L.mul(L.one, z) ∈ A₀) ∧ (∀z:A. z ∈ A₁ ⇒ L.mul(L.one, z) ∈ A₁)",
					BySets(unit, inField))
				b.Show(
					"the facts at the structure pair",
					By(ones, absorb, pairs.Fst, pairs.Snd))
			}))
		a.Step(
			"adjoin the factors of one more point",
			func(b *Argument, ih Fact) {
				b.StepArgs("h", "r")
				points := b.Assume()
				next := b.Have(
					"the product along cons(h, r) is the product along r times N(h)",
					"«pointProduct»(cons(h, r)) = «wdMul»(«pointProduct»(r), N(h))",
					Simp(Fwd(list.ListMapDef), Fwd(list.ListMonoidProductDef), Fwd(list.ListFoldDef)),
					Basic())
				previous := b.Conjuncts(
					b.Have(
						"the products along the tail",
						"«residues»(r) ∈ fst(«pointProduct»(r)) ∧ "+
							"(∀z:A. z ∈ A₀ ⇒ L.mul(«residues»(r), z) ∈ fst(«pointProduct»(r))) ∧ "+
							"«residues»(r) ≠ L.zero ∧ "+
							"«inverseResidues»(r) ∈ snd(«pointProduct»(r)) ∧ "+
							"(∀z:A. z ∈ A₁ ⇒ L.mul(«inverseResidues»(r), z) ∈ snd(«pointProduct»(r))) ∧ "+
							"«inverseResidues»(r) ≠ L.zero ∧ "+
							"«inverseResidues»(r) = "+
							"L.mul(monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(r)), «residues»(r))",
						By(points, ih, list.ListMemberDef)),
					"the first lies in the first chart",
					"its multiples by A₀ lie there",
					"it is nonzero",
					"the second lies in the second chart",
					"its multiples by A₁ lie there",
					"it is nonzero too",
					"it is the power of inv(t)² times the first")
				atHead := b.Have(
					"N(h) is a regular point with rational residues",
					"«residuePoint»(h)",
					By(points, list.ListMemberDef))
				tailPoints := b.Have(
					"so are the points along the tail",
					"∀b:B. list_member(b, r) ⇒ «wdPoint»(N(b))",
					By(points, list.ListMemberDef))
				insideTail := b.Conjuncts(
					GroupPremises(
						curve,
						tailPoints,
						At(Read(PointProductInvertible, L), k, A0, A1, A01, t, N, b.TermAs[list.List[B]]("r"))),
					"the product along the tail is invertible",
					"its first chart lies in A₀",
					"its second chart lies in A₁",
					"its degree")
				head := factors.At(b.TermAs[B]("h"))
				first := b.TermAs[A]("«residues»(r)")
				second := b.TermAs[A]("«inverseResidues»(r)")
				headFirst := b.TermAs[A]("L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h))))")
				headSecond := b.TermAs[A]("L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h))))")
				holds := b.Have(
					"the products of the tail's members with the head's "+
						"factors lie in the charts of the product with N(h)",
					"L.mul(«residues»(r), L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h))))) ∈ "+
						"fst(«wdMul»(«pointProduct»(r), N(h))) ∧ "+
						"L.mul(«inverseResidues»(r), "+
						"    L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h))))) ∈ "+
						"snd(«wdMul»(«pointProduct»(r), N(h)))",
					By(
						atHead,
						previous[0],
						previous[3],
						head,
						invertible_lattice_pair.LatticePairMulDef.At(
							b.TermAs[RingOps[A]]("field_ring(L)"),
							A0,
							A1,
							b.TermAs[_LatticePair]("«pointProduct»(r)"),
							b.TermAs[_LatticePair]("N(h)")),
						pairs.Fst.At(
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₀, fst(«pointProduct»(r)), fst(N(h)))"),
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₁, snd(«pointProduct»(r)), snd(N(h)))")),
						pairs.Snd.At(
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₀, fst(«pointProduct»(r)), fst(N(h)))"),
							b.TermAs[Set[A]]("fractional_mul(field_ring(L), A₁, snd(«pointProduct»(r)), snd(N(h)))")),
						fractional_ideal.FractionalMulHolds.Read(L).At(
							A0, b.TermAs[Set[A]]("fst(«pointProduct»(r))"), b.TermAs[Set[A]]("fst(N(h))"), first, headFirst),
						fractional_ideal.FractionalMulHolds.Read(L).At(
							A1, b.TermAs[Set[A]]("snd(«pointProduct»(r))"), b.TermAs[Set[A]]("snd(N(h))"), second, headSecond)))
				headIn := b.Have(
					"the head's factors lie in L",
					"L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))) ∈ L.carrier ∧ "+
						"L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))) ∈ L.carrier",
					By(atHead, head))
				values := b.Have(
					"the tail's products and the head's factors lie in L",
					"«residues»(r) ∈ L.carrier ∧ "+
						"«inverseResidues»(r) ∈ L.carrier ∧ "+
						"L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))) ∈ L.carrier ∧ "+
						"L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))) ∈ L.carrier",
					BySets(previous[0], previous[3], insideTail[1], insideTail[2], inField, headIn))
				weights := b.Have(
					"inv(t)² and its powers lie in L",
					"L.mul(L.inv(t), L.inv(t)) ∈ L.carrier ∧ "+
						"monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(r)) ∈ L.carrier",
					By(
						inField,
						comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))),
						comm_ring.MulIn.Read(field.RingOn.Read(L)),
						field.FieldRingDef))
				nonzero := b.Have(
					"the new first product is a product of nonzero members of L",
					"L.mul(L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))), «residues»(r)) ≠ L.zero",
					By(values, atHead, head, previous[2], At(Read(field.MulEqZeroOn, L), headFirst, first)))
				commuted := b.Have(
					"the products commute",
					"L.mul(L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))), «residues»(r)) = "+
						"L.mul(«residues»(r), L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h))))) ∧ "+
						"L.mul(L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))), "+
						"    «inverseResidues»(r)) = "+
						"L.mul(«inverseResidues»(r), L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))))",
					By(
						values,
						At(Read(comm_monoid.CommOn, comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))), headFirst, first),
						At(Read(comm_monoid.CommOn, comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))), headSecond, second)))
				composites := b.Have(
					"the products regrouped lie in L",
					"L.mul(«weightPower»(r), «residues»(r)) ∈ L.carrier ∧ "+
						"L.mul(L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))), «residues»(r)) ∈ L.carrier",
					By(
						values,
						weights,
						field.FieldRingDef,
						At(Read(comm_ring.MulIn, field.RingOn.Read(L)), b.TermAs[A]("«weightPower»(r)"), first),
						At(Read(comm_ring.MulIn, field.RingOn.Read(L)), headFirst, first)))
				relation := b.Have(
					"and the second new product is one more power of inv(t)² times the first",
					"L.mul(L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))), "+
						"    «inverseResidues»(r)) = "+
						"L.mul(L.mul(L.mul(L.inv(t), L.inv(t)), "+
						"        monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(r))), "+
						"    L.mul(L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))), «residues»(r)))",
					By(
						values,
						weights,
						composites,
						atHead,
						head,
						previous[6],
						At(
							comm_monoid.AssocOn.Read(monoid),
							inverseSquare,
							headFirst,
							b.TermAs[A]("L.mul(«weightPower»(r), «residues»(r))")),
						At(comm_monoid.AssocOn.Read(monoid), headFirst, b.TermAs[A]("«weightPower»(r)"), first),
						At(comm_monoid.CommOn.Read(monoid), headFirst, b.TermAs[A]("«weightPower»(r)")),
						At(comm_monoid.AssocOn.Read(monoid), b.TermAs[A]("«weightPower»(r)"), headFirst, first),
						At(
							comm_monoid.AssocOn.Read(monoid),
							inverseSquare,
							b.TermAs[A]("«weightPower»(r)"),
							b.TermAs[A]("L.mul(L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))), «residues»(r))"))))
				absorbs := b.Have(
					"multiples of the new products by the charts lie in the charts of the product with N(h)",
					"(∀z:A. "+
						"    z ∈ A₀ ⇒ "+
						"    L.mul(L.mul(L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))), «residues»(r)), z) ∈ "+
						"    fst(«wdMul»(«pointProduct»(r), N(h)))) ∧ "+
						"(∀z:A. "+
						"    z ∈ A₁ ⇒ "+
						"    L.mul(L.mul(L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))), "+
						"            «inverseResidues»(r)), "+
						"        z) ∈ "+
						"    snd(«wdMul»(«pointProduct»(r), N(h))))",
					Derive(func(e *Argument) {
						pairMul := e.Have(
							"the product with N(h) multiplies chart by chart",
							"fst(«wdMul»(«pointProduct»(r), N(h))) = "+
								"fractional_mul(field_ring(L), A₀, fst(«pointProduct»(r)), fst(N(h))) ∧ "+
								"snd(«wdMul»(«pointProduct»(r), N(h))) = "+
								"fractional_mul(field_ring(L), A₁, snd(«pointProduct»(r)), snd(N(h)))",
							By(
								invertible_lattice_pair.LatticePairMulDef.At(
									e.TermAs[RingOps[A]]("field_ring(L)"),
									A0,
									A1,
									e.TermAs[_LatticePair]("«pointProduct»(r)"),
									e.TermAs[_LatticePair]("N(h)")),
								pairs.Fst.At(
									e.TermAs[Set[A]]("fractional_mul(field_ring(L), A₀, fst(«pointProduct»(r)), fst(N(h)))"),
									e.TermAs[Set[A]]("fractional_mul(field_ring(L), A₁, snd(«pointProduct»(r)), snd(N(h)))")),
								pairs.Snd.At(
									e.TermAs[Set[A]]("fractional_mul(field_ring(L), A₀, fst(«pointProduct»(r)), fst(N(h)))"),
									e.TermAs[Set[A]]("fractional_mul(field_ring(L), A₁, snd(«pointProduct»(r)), snd(N(h)))"))))
						first0 := e.Have(
							"in the first chart",
							Statement{
								Binders: "∀z:A.",
								Hypotheses: []string{
									"z ∈ A₀",
								},
								Conclusion: "L.mul(L.mul(L.mul(L.sub(t, c(h)), L.sub(L.one, L.mul(t, d(h)))), «residues»(r)), " +
									"    z) ∈ " +
									"fst(«wdMul»(«pointProduct»(r), N(h)))",
							},
							Derive(func(f *Argument) {
								z := f.FixAs[A]("z")
								zIn := f.Assume()
								zL := f.Have(
									"z lies in L",
									"z ∈ L.carrier",
									BySets(zIn, inField))
								tailZ := f.Have(
									"v·z lies in the first chart of the tail's product",
									"L.mul(«residues»(r), z) ∈ fst(«pointProduct»(r))",
									By(zIn, previous[1].At(z)))
								tailZL := f.Have(
									"and in L",
									"L.mul(«residues»(r), z) ∈ L.carrier",
									By(values, zL, field.FieldRingDef, At(Read(comm_ring.MulIn, field.RingOn.Read(L)), first, z)))
								f.Show(
									"(f·v)·z = (v·z)·f, a product of a member of the tail's chart and one of N(h)'s",
									By(
										pairMul,
										atHead,
										head,
										tailZ,
										values,
										zL,
										tailZL,
										fractional_ideal.FractionalMulHolds.Read(L).At(
											A0,
											f.TermAs[Set[A]]("fst(«pointProduct»(r))"),
											f.TermAs[Set[A]]("fst(N(h))"),
											f.TermAs[A]("L.mul(«residues»(r), z)"),
											headFirst),
										At(Read(comm_monoid.AssocOn, monoid), headFirst, first, z),
										At(Read(comm_monoid.CommOn, monoid), headFirst, f.TermAs[A]("L.mul(«residues»(r), z)"))))
							}))
						first1 := e.Have(
							"in the second chart",
							Statement{
								Binders: "∀z:A.",
								Hypotheses: []string{
									"z ∈ A₁",
								},
								Conclusion: "L.mul(L.mul(L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))), " +
									"        «inverseResidues»(r)), " +
									"    z) ∈ " +
									"snd(«wdMul»(«pointProduct»(r), N(h)))",
							},
							Derive(func(f *Argument) {
								z := f.FixAs[A]("z")
								zIn := f.Assume()
								zL := f.Have(
									"z lies in L",
									"z ∈ L.carrier",
									BySets(zIn, inField))
								tailZ := f.Have(
									"v'·z lies in the second chart of the tail's product",
									"L.mul(«inverseResidues»(r), z) ∈ snd(«pointProduct»(r))",
									By(zIn, previous[4].At(z)))
								tailZL := f.Have(
									"and in L",
									"L.mul(«inverseResidues»(r), z) ∈ L.carrier",
									By(values, zL, field.FieldRingDef, At(Read(comm_ring.MulIn, field.RingOn.Read(L)), second, z)))
								f.Show(
									"(f'·v')·z = (v'·z)·f', a product of a member of the tail's chart and one of N(h)'s",
									By(
										pairMul,
										atHead,
										head,
										tailZ,
										values,
										zL,
										tailZL,
										fractional_ideal.FractionalMulHolds.Read(L).At(
											A1,
											f.TermAs[Set[A]]("snd(«pointProduct»(r))"),
											f.TermAs[Set[A]]("snd(N(h))"),
											f.TermAs[A]("L.mul(«inverseResidues»(r), z)"),
											headSecond),
										At(Read(comm_monoid.AssocOn, monoid), headSecond, second, z),
										At(Read(comm_monoid.CommOn, monoid), headSecond, f.TermAs[A]("L.mul(«inverseResidues»(r), z)"))))
							}))
						e.Show(
							"both",
							By(first0, first1))
					}))
				inverseNonzero := b.Have(
					"the new second product is a product of nonzero members of L",
					"L.mul(L.mul(L.sub(L.inv(t), d(h)), L.sub(L.one, L.mul(L.inv(t), c(h)))), "+
						"    «inverseResidues»(r)) ≠ "+
						"L.zero",
					By(values, atHead, head, previous[5], At(Read(field.MulEqZeroOn, L), headSecond, second)))
				b.Show(
					"multiply in the head's factors",
					Simp(Fwd(next), Fwd(list.ListFoldDef), Fwd(list.ListLengthDef), Fwd(comm_monoid.MonoidPowDef)),
					By(holds, absorbs, commuted, nonzero, inverseNonzero, relation))
			})
	}),
})}

// PairProductCharts — the charts of a product of pairs along a list are the
// products of their charts: a product of two pairs multiplies chart by
// chart, and the empty product is the structure pair.
var PairProductCharts = pairProductChartsThm{family.Add(registry.ProofEntry{
	Name: "PairProductCharts",
	Key:  "prop_b98cde66239e1d46",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀A₀ A₁:set(A). ∀N:(B → prod(set(A), set(A))). ∀l:list(B).",
		Conclusion: "fst(«pairProduct»(l)) = " +
			"list_fold(λb:B. λY:set(A). fractional_mul(R, A₀, Y, fst(N(b))), l, A₀) ∧ " +
			"snd(«pairProduct»(l)) = list_fold(λb:B. λY:set(A). fractional_mul(R, A₁, Y, snd(N(b))), l, A₁)",
		Abbrev: Abbrev{
			// The product of the pairs N(b) along a list of labels.
			{Name: "pairProduct", Text: "λw:list(B). " +
				"    list_monoid_product(lattice_pair_mul(R, A₀, A₁), (A₀, A₁), list_map(N, w))"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			A0, A1 *Expr[Set[A]],
			N *Expr[Fun[B, _LatticePair]],
			l *Expr[list.List[B]],
		) {
			a.Induct(l)
			a.Base(
				"the empty products are the structure pair and its charts",
				Simp(
					Fwd(list.ListMapDef),
					Fwd(list.ListMonoidProductDef),
					Fwd(list.ListFoldDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd)),
				Basic())
			a.Step(
				"a product of pairs multiplies chart by chart",
				func(b *Argument, ih Fact) {
					b.StepArgs("h", "l")
					tail := b.TermAs[_LatticePair]("«pairProduct»(l)")
					head := b.TermAs[_LatticePair]("N(h)")
					first := b.TermAs[Set[A]]("fractional_mul(R, A₀, fst(«pairProduct»(l)), fst(N(h)))")
					second := b.TermAs[Set[A]]("fractional_mul(R, A₁, snd(«pairProduct»(l)), snd(N(h)))")
					next := b.Have(
						"the product along cons(h, l) is the product along l times N(h)",
						"«pairProduct»(cons(h, l)) = lattice_pair_mul(R, A₀, A₁, «pairProduct»(l), N(h))",
						Simp(Fwd(list.ListMapDef), Fwd(list.ListMonoidProductDef), Fwd(list.ListFoldDef)),
						Basic())
					b.Show(
						"read the charts of the product with the head's pair",
						Simp(Fwd(next), Fwd(list.ListFoldDef)),
						By(
							ih,
							invertible_lattice_pair.LatticePairMulDef.At(R, A0, A1, tail, head),
							pairs.Fst.At(first, second),
							pairs.Snd.At(first, second)))
				})
		}),
})}

// ProductClassCleared — two products of regular points with rational
// residues, along lists of one length, have one class exactly when a nonzero
// member u of A₀, which w = inv(t)² to the length carries into A₁, carries
// the charts of the first product into those of the second scaled by its
// residue products v and w·v. The class comparison is a nonzero scalar
// inclusion (PairClassEqByInclusion), and clearing the denominator v of the
// scalar, a member of the first chart of the first product with w·v in its
// second, bounds the numerator (ScaleInclusionsClear).
var ProductClassCleared = productClassClearedThm{family.Add(registry.ProofEntry{
	Name: "ProductClassCleared",
	Key:  "prop_3f61dfa0d85afb09",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀N:(B → prod(set(A), set(A))). " +
			"∀c d:(B → A). " +
			"∀i j:list(B).",
		Hypotheses: []string{
			"«wcDatum»",
			"list_length(i) = list_length(j)",
			"∀b:B. list_member(b, list_append(i, j)) ⇒ «residuePoint»(b)",
		},
		Conclusion: "curve_pair_class(field_ring(L), «pointProduct»(i)) = " +
			"curve_pair_class(field_ring(L), «pointProduct»(j)) ⇔ " +
			"∃u:A. " +
			"    u ∈ L.carrier ∧ " +
			"    u ≠ L.zero ∧ " +
			"    u ∈ A₀ ∧ " +
			"    L.mul(«weight», u) ∈ A₁ ∧ " +
			"    image(L.mul(u), fst(«pointProduct»(i))) ⊆ " +
			"    image(L.mul(«residues»(i)), fst(«pointProduct»(j))) ∧ " +
			"    image(L.mul(L.mul(«weight», u)), snd(«pointProduct»(i))) ⊆ " +
			"    image(L.mul(«inverseResidues»(i)), snd(«pointProduct»(j)))",
		Abbrev: Abbrev{
			// N(b) is a regular point at which t has the residue c(b) and inv(t) the residue d(b).
			{Name: "residuePoint", Text: "λb:B. " +
				"    «wdPoint»(N(b)) ∧ " +
				"    c(b) ∈ k ∧ " +
				"    d(b) ∈ k ∧ " +
				"    L.sub(t, c(b)) ∈ fst(N(b)) ∧ " +
				"    L.sub(L.inv(t), d(b)) ∈ snd(N(b))"},
			// The product of the points, and the two products of residue factors, along a list.
			{Name: "pointProduct", Text: "λw:list(B). list_monoid_product(«wdMul», (A₀, A₁), list_map(N, w))"},
			{Name: "residues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. L.mul(L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))), z), " +
				"        w, " +
				"        L.one)"},
			{Name: "inverseResidues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. " +
				"            L.mul(L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))), z), " +
				"        w, " +
				"        L.one)"},
			// inv(t)² to the length of i.
			{Name: "weight", Text: "monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(i))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		N *Expr[Fun[B, _LatticePair]],
		c, d *Arrow[B, A],
		i, j *Expr[list.List[B]],
		curve, lengths, points Fact,
	) {
		datum := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		structure := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		pointsOf := a.Have(
			"the points along i and along j have rational residues",
			"(∀b:B. list_member(b, i) ⇒ «residuePoint»(b)) ∧ (∀b:B. list_member(b, j) ⇒ «residuePoint»(b))",
			By(points, list.MemberAppend))
		regular := a.Have(
			"so they are regular points",
			"(∀b:B. list_member(b, i) ⇒ «wdPoint»(N(b))) ∧ (∀b:B. list_member(b, j) ⇒ «wdPoint»(N(b)))",
			By(pointsOf))
		first := a.Conjuncts(
			GroupPremises(curve, regular, At(Read(PointProductInvertible, L), k, A0, A1, A01, t, N, i)),
			"the product along i is invertible",
			"its first chart lies in A₀",
			"its second chart lies in A₁",
			"its degree is minus the length of i")
		second := a.Conjuncts(
			GroupPremises(curve, regular, At(Read(PointProductInvertible, L), k, A0, A1, A01, t, N, j)),
			"the product along j is invertible",
			"its first chart lies in A₀",
			"its second chart lies in A₁",
			"its degree is minus the length of j")
		residues := a.Conjuncts(
			GroupPremises(curve, pointsOf, At(Read(PointProductResidues, L), k, A0, A1, A01, t, N, c, d, i)),
			"the residue product v of i lies in the first chart of the product along i",
			"so do its multiples by A₀",
			"v is nonzero",
			"the inverse residue product lies in its second chart",
			"so do its multiples by A₁",
			"it is nonzero",
			"it is w times v")
		inField := a.Have(
			"t and its inverse lie in L, t is nonzero, and the charts lie in L",
			"t ∈ L.carrier ∧ L.inv(t) ∈ L.carrier ∧ t ≠ L.zero ∧ A₀ ⊆ L.carrier ∧ A₁ ⊆ L.carrier",
			BySets(datum, structure))
		powers := comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))
		square := a.TermAs[A]("L.mul(t, t)")
		inverseSquare := a.TermAs[A]("L.mul(L.inv(t), L.inv(t))")
		squares := a.Have(
			"t² and inv(t)² lie in L and multiply to one",
			"L.mul(t, t) ∈ L.carrier ∧ "+
				"L.mul(L.inv(t), L.inv(t)) ∈ L.carrier ∧ "+
				"L.mul(L.mul(L.inv(t), L.inv(t)), L.mul(t, t)) = L.one",
			Derive(func(b *Argument) {
				product := b.Have(
					"their product is one",
					"L.mul(L.mul(L.inv(t), L.inv(t)), L.mul(t, t)) = L.one",
					ByArith(L, inField))
				b.Show(
					"and L is closed under multiplication",
					By(
						inField,
						product,
						field.FieldRingDef,
						At(Read(comm_ring.MulIn, field.RingOn.Read(L)), t, t),
						At(Read(comm_ring.MulIn, field.RingOn.Read(L)), b.TermAs[A]("L.inv(t)"), b.TermAs[A]("L.inv(t)"))))
			}))
		weight := a.Have(
			"w is a nonzero member of L, inverted by t² to the length of i",
			"«weight» ∈ L.carrier ∧ «weight» ≠ L.zero",
			Derive(func(b *Argument) {
				inverted := b.Have(
					"t² to the length inverts w",
					"L.mul(«weight», monoid_pow(L.mul, L.one, L.mul(t, t), list_length(i))) = L.one ∧ "+
						"«weight» ∈ L.carrier ∧ "+
						"monoid_pow(L.mul, L.one, L.mul(t, t), list_length(i)) ∈ L.carrier",
					By(
						squares,
						At(comm_monoid.PowInverseOn.Read(powers), inverseSquare, square, b.TermAs[Nat]("list_length(i)")),
						At(comm_monoid.PowIn.Read(powers), inverseSquare, b.TermAs[Nat]("list_length(i)")),
						At(comm_monoid.PowIn.Read(powers), square, b.TermAs[Nat]("list_length(i)"))))
				b.Show(
					"a member with an inverse is nonzero: zero times anything is zero, and one is not zero",
					By(
						inverted,
						field.OneNotZeroOn.Read(L),
						At(
							Read(comm_ring.MulLeftZeroOn, field.RingOn.Read(L)),
							b.TermAs[A]("monoid_pow(L.mul, L.one, L.mul(t, t), list_length(i))")),
						field.FieldRingDef))
			}))
		degrees := a.Have(
			"the two products have one degree",
			"«wdDegree»(«pointProduct»(i)) = «wdDegree»(«pointProduct»(j))",
			By(lengths, first[3], second[3]))
		inclusion := a.Have(
			"so they have one class exactly when a nonzero scalar "+
				"carries the charts of the first into the second",
			"curve_pair_class(field_ring(L), «pointProduct»(i)) = "+
				"curve_pair_class(field_ring(L), «pointProduct»(j)) ⇔ "+
				"∃f:A. "+
				"    f ∈ L.carrier ∧ "+
				"    f ≠ L.zero ∧ "+
				"    image(L.mul(f), fst(«pointProduct»(i))) ⊆ fst(«pointProduct»(j)) ∧ "+
				"    image(L.mul(f), snd(«pointProduct»(i))) ⊆ snd(«pointProduct»(j))",
			Derive(func(b *Argument) {
				scalar := b.Have(
					"a nonzero scalar inclusion compares the classes",
					"curve_pair_class(field_ring(L), «pointProduct»(i)) = "+
						"curve_pair_class(field_ring(L), «pointProduct»(j)) ⇔ "+
						"∃f:A. "+
						"    f ∈ L.carrier ∧ "+
						"    f ≠ L.zero ∧ "+
						"    (∀x:A. x ∈ fst(«pointProduct»(i)) ⇒ L.mul(f, x) ∈ fst(«pointProduct»(j))) ∧ "+
						"    (∀x:A. x ∈ snd(«pointProduct»(i)) ⇒ L.mul(f, x) ∈ snd(«pointProduct»(j)))",
					By(
						curve,
						first[0],
						second[0],
						degrees,
						PairClassEqByInclusion.Read(L).At(
							k,
							A0,
							A1,
							A01,
							t,
							b.TermAs[_LatticePair]("«pointProduct»(i)"),
							b.TermAs[_LatticePair]("«pointProduct»(j)"))))
				b.Show(
					"an image lies in a set exactly when each of its points does",
					By(
						scalar,
						b.Have(
							"an image lies in a set exactly when each of its points does",
							"∀f:A. "+
								"    ((∀x:A. x ∈ fst(«pointProduct»(i)) ⇒ L.mul(f, x) ∈ fst(«pointProduct»(j))) ⇔ "+
								"        image(L.mul(f), fst(«pointProduct»(i))) ⊆ fst(«pointProduct»(j))) ∧ "+
								"    ((∀x:A. x ∈ snd(«pointProduct»(i)) ⇒ L.mul(f, x) ∈ snd(«pointProduct»(j))) ⇔ "+
								"        image(L.mul(f), snd(«pointProduct»(i))) ⊆ snd(«pointProduct»(j)))",
							BySets())))
			}))
		v := a.TermAs[A]("«residues»(i)")
		w := a.TermAs[A]("«weight»")
		ambient := a.Have(
			"the charts of both products lie in L, and so does v",
			"fst(«pointProduct»(i)) ⊆ L.carrier ∧ "+
				"snd(«pointProduct»(i)) ⊆ L.carrier ∧ "+
				"fst(«pointProduct»(j)) ⊆ L.carrier ∧ "+
				"snd(«pointProduct»(j)) ⊆ L.carrier ∧ "+
				"«residues»(i) ∈ L.carrier",
			BySets(inField, first[1], first[2], second[1], second[2], residues[0]))
		scaledResidue := a.Have(
			"w·v lies in the second chart of the product along i",
			"L.mul(«weight», «residues»(i)) ∈ snd(«pointProduct»(i))",
			By(residues[3], residues[6]))
		cleared := a.Have(
			"clearing the denominator v bounds the numerator",
			"(∃f:A. "+
				"    f ∈ L.carrier ∧ "+
				"    f ≠ L.zero ∧ "+
				"    image(L.mul(f), fst(«pointProduct»(i))) ⊆ fst(«pointProduct»(j)) ∧ "+
				"    image(L.mul(f), snd(«pointProduct»(i))) ⊆ snd(«pointProduct»(j))) ⇔ "+
				"∃u:A. "+
				"    u ∈ L.carrier ∧ "+
				"    u ≠ L.zero ∧ "+
				"    u ∈ A₀ ∧ "+
				"    L.mul(«weight», u) ∈ A₁ ∧ "+
				"    image(L.mul(u), fst(«pointProduct»(i))) ⊆ "+
				"    image(L.mul(«residues»(i)), fst(«pointProduct»(j))) ∧ "+
				"    image(L.mul(L.mul(«weight», u)), snd(«pointProduct»(i))) ⊆ "+
				"    image(L.mul(L.mul(«weight», «residues»(i))), snd(«pointProduct»(j)))",
			By(
				ambient,
				scaledResidue,
				second[1],
				second[2],
				residues[0],
				residues[2],
				weight,
				At(
					Read(fractional_ideal.ScaleInclusionsClear, L),
					a.TermAs[Set[A]]("fst(«pointProduct»(i))"),
					a.TermAs[Set[A]]("snd(«pointProduct»(i))"),
					a.TermAs[Set[A]]("fst(«pointProduct»(j))"),
					a.TermAs[Set[A]]("snd(«pointProduct»(j))"),
					A0,
					A1,
					v,
					w)))
		a.Show(
			"w·v is the inverse residue product",
			By(inclusion, cleared, residues[6]))
	}),
})}
