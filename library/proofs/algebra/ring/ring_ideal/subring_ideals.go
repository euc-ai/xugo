// subring_ideals.go — the ideal a set generates in a subring, grown along subrings
// and along a chain of them, and a ring whose zero ideal is maximal.

package ring_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ZeroMaximalIdealUnique — where the zero ideal of a ring is maximal it is the only maximal ideal: a maximal ideal holds zero, so it holds the zero ideal, and being proper it is that ideal.
var ZeroMaximalIdealUnique = zeroMaximalIdealUniqueThm{family.Add(registry.ProofEntry{
	Name: "ZeroMaximalIdealUnique",
	Key:  "prop_dea6d0becb3fb575",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀m:set(A).",
		Hypotheses: []string{
			"maximal_ideal(R, {R.zero})",
			"maximal_ideal(R, m)",
		},
		Conclusion: "m = {R.zero}",
	}, func(a *Argument, R *Expr[RingOps[A]], m *Expr[Set[A]], maximal Fact) {
		a.Show(
			"m holds the zero ideal and does not hold one",
			BySets(
				maximal,
				At(MaximalIdealDef.Inst[A](), R, a.TermAs[Set[A]]("{R.zero}")),
				At(MaximalIdealDef.Inst[A](), R, m),
				At(IdealZero.Inst[A](), R, m)))
	}),
})}

// spanSubringMono — the ideal a set I generates in a subring B lies in the
// ideal it generates in a larger subring C: the latter meets B in an ideal
// of B holding I.
var spanSubringMono = spanSubringMonoThm{family.Add(registry.ProofEntry{
	Name: "spanSubringMono",
	Key:  "prop_45ee2d6589cb08f3",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B C I:set(A).",
		Hypotheses: []string{
			"subring(R, B)",
			"subring(R, C)",
			"B ⊆ C",
			"I ⊆ B",
		},
		Conclusion: "ideal_span(restrict_ring(R, B), I) ⊆ ideal_span(restrict_ring(R, C), I)",
	}, func(a *Argument, ring comm_ring.CommRingFact[on.R], B, C, I *Expr[Set[A]], h Fact) {
		given := a.Conjuncts(
			h,
			"B is a subring",
			"C is a subring",
			"B lies in C",
			"I lies in B")
		ringC := a.Have(
			"C is a ring under the operations of R",
			"comm_ring_on(restrict_ring(R, C))",
			By(given[1], comm_ring.SubringRingOn.Read(ring)))
		spanC := a.Have(
			"I generates an ideal of C",
			"ring_ideal(restrict_ring(R, C), ideal_span(restrict_ring(R, C), I))",
			By(given[2], given[3], set_basic.SubsetDef, SpanIdeal.Read(ringC)))
		meet := a.Have(
			"which meets B in an ideal of B",
			"ring_ideal(restrict_ring(R, B), B ∩ ideal_span(restrict_ring(R, C), I))",
			By(given[0], given[2], spanC, IdealContraction))
		holds := a.Have(
			"holding I",
			"I ⊆ B ∩ ideal_span(restrict_ring(R, C), I)",
			BySets(given[3], SpanContains))
		least := a.Have(
			"so the ideal I generates in B lies in the meet",
			"ideal_span(restrict_ring(R, B), I) ⊆ B ∩ ideal_span(restrict_ring(R, C), I)",
			By(meet, holds, SpanLeast))
		a.Show(
			"and so in the ideal I generates in C",
			BySets(least))
	}),
})}

// ChainUnionSpanProper — when I generates a proper ideal in every member of
// a nonempty chain of subrings holding I, it generates a proper ideal in
// their union: the union U of the ideals it generates in the members is an
// ideal of the union holding I, two of its points lying in the ideal of the
// larger of their members (spanSubringMono), so the ideal I generates there
// lies in U, which does not hold one.
var ChainUnionSpanProper = chainUnionSpanProperThm{family.Add(registry.ProofEntry{
	Name: "ChainUnionSpanProper",
	Key:  "prop_79afbe91a6644222",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀I:set(A). ∀c:set(set(A)).",
		Hypotheses: []string{
			"c ≠ ∅",
			"∀B:set(A). B ∈ c ⇒ subring(R, B) ∧ I ⊆ B ∧ R.one ∉ ideal_span(restrict_ring(R, B), I)",
			"∀B C:set(A). B ∈ c ∧ C ∈ c ⇒ B ⊆ C ∨ C ⊆ B",
		},
		Conclusion: "R.one ∉ ideal_span(restrict_ring(R, ⋃c), I)",
		Abbrev: Abbrev{
			{Name: "spans", Text: "{u:A | ∃B:set(A). B ∈ c ∧ u ∈ ideal_span(restrict_ring(R, B), I)}"},
		},
	}, func(
		a *Argument,
		ring comm_ring.CommRingFact[on.R],
		I *Expr[Set[A]],
		c *Expr[Set[Set[A]]],
		nonempty, members, chain Fact,
	) {
		ideals := a.Have(
			"in every member B, I generates an ideal of B lying in B",
			Statement{
				Binders:    "∀B:set(A).",
				Hypotheses: []string{"B ∈ c"},
				Conclusion: "ring_ideal(restrict_ring(R, B), ideal_span(restrict_ring(R, B), I)) ∧ " +
					"ideal_span(restrict_ring(R, B), I) ⊆ B",
			},
			Derive(func(b *Argument) {
				B := b.FixAs[Set[A]]("B")
				inC := b.Assume()
				member := b.Conjuncts(
					GroupPremises(inC, members.At(B)),
					"B is a subring",
					"I lies in B",
					"one is not in the ideal I generates in B")
				ringB := b.Have(
					"B is a ring under the operations of R",
					"comm_ring_on(restrict_ring(R, B))",
					By(member[0], comm_ring.SubringRingOn.Read(ring)))
				spanIdeal := b.Have(
					"I generates an ideal of B",
					"ring_ideal(restrict_ring(R, B), ideal_span(restrict_ring(R, B), I))",
					By(member[1], SpanIdeal.Read(ringB)))
				b.Show(
					"which lies in B",
					By(spanIdeal, IdealSubset.Read(spanIdeal)))
			}))
		mono := a.Have(
			"the ideals grow with the members",
			Statement{
				Binders: "∀B C:set(A).",
				Hypotheses: []string{
					"B ∈ c",
					"C ∈ c",
					"B ⊆ C",
				},
				Conclusion: "ideal_span(restrict_ring(R, B), I) ⊆ ideal_span(restrict_ring(R, C), I)",
			},
			Derive(func(b *Argument) {
				B := b.FixAs[Set[A]]("B")
				C := b.FixAs[Set[A]]("C")
				given := b.Conjuncts(
					b.Assume(),
					"B is a member",
					"C is a member",
					"B lies in C")
				memberB := b.Conjuncts(
					GroupPremises(given[0], members.At(B)),
					"B is a subring",
					"I lies in B",
					"B is proper")
				memberC := b.Conjuncts(
					GroupPremises(given[1], members.At(C)),
					"C is a subring",
					"I lies in C",
					"C is proper")
				b.Show(
					"by spanSubringMono",
					By(memberB[0], memberC[0], given[2], memberB[1], Read(spanSubringMono, ring).At(B, C, I)))
			}))
		member, inC := a.UnpackAs[Set[A]](
			a.Have(
				"the chain has a member B₀",
				"∃B₀:set(A). B₀ ∈ c",
				By(nonempty, set_basic.MemberNotEmpty)),
			"B₀")
		base := a.Conjuncts(
			GroupPremises(inC, ideals.At(member)),
			"I generates an ideal of B₀",
			"lying in B₀")
		inside := a.Have(
			"U lies in the union",
			"«spans» ⊆ ⋃c",
			BySets(ideals, set_basic.InUnions))
		zero := a.Have(
			"zero lies in U",
			"R.zero ∈ «spans»",
			By(inC, IdealZero.Read(base[0])))
		holds := a.Have(
			"U holds I",
			"I ⊆ «spans»",
			BySets(inC, SpanContains))
		sums := a.Have(
			"a sum of two points of U lies in U",
			"∀u v:A. u ∈ «spans» ∧ v ∈ «spans» ⇒ u + v ∈ «spans»",
			Derive(func(b *Argument) {
				b.FixAs[A]("u")
				b.FixAs[A]("v")
				points := b.Conjuncts(
					b.Assume(),
					"u lies in U",
					"v lies in U")
				first, uIn := b.UnpackAs[Set[A]](points[0], "B₁")
				second, vIn := b.UnpackAs[Set[A]](points[1], "B₂")
				uParts := b.Conjuncts(
					uIn,
					"B₁ is a member",
					"u lies in its ideal")
				vParts := b.Conjuncts(
					vIn,
					"B₂ is a member",
					"v lies in its ideal")
				idealOne := b.Conjuncts(
					GroupPremises(uParts[0], ideals.At(first)),
					"an ideal of B₁",
					"in B₁")
				idealTwo := b.Conjuncts(
					GroupPremises(vParts[0], ideals.At(second)),
					"an ideal of B₂",
					"in B₂")
				b.Cases(b.Term("B₁ ⊆ B₂"))
				b.When(
					"B₁ lies in B₂: both points lie in the ideal of B₂",
					func(c *Argument, smaller Fact) {
						c.Show(
							"which holds their sum",
							By(
								uParts[0],
								vParts[0],
								smaller,
								uParts[1],
								vParts[1],
								mono.At(first, second),
								set_basic.SubsetDef,
								IdealAdd.Read(idealTwo[0])))
					})
				b.Otherwise(
					"B₂ lies in B₁: both points lie in the ideal of B₁",
					func(c *Argument, notSmaller Fact) {
						c.Show(
							"which holds their sum",
							By(
								uParts[0],
								vParts[0],
								notSmaller,
								chain.At(first, second),
								uParts[1],
								vParts[1],
								mono.At(second, first),
								set_basic.SubsetDef,
								IdealAdd.Read(idealOne[0])))
					})
			}))
		multiples := a.Have(
			"a point of the union times a point of U lies in U",
			"∀r u:A. r ∈ ⋃c ∧ u ∈ «spans» ⇒ r * u ∈ «spans»",
			Derive(func(b *Argument) {
				b.FixAs[A]("r")
				b.FixAs[A]("u")
				points := b.Conjuncts(
					b.Assume(),
					"r lies in the union",
					"u lies in U")
				first, rIn := b.UnpackAs[Set[A]](
					b.Have(
						"r lies in a member B₁",
						"∃B₁:set(A). B₁ ∈ c ∧ r ∈ B₁",
						By(points[0], set_basic.InUnions)),
					"B₁")
				second, uIn := b.UnpackAs[Set[A]](points[1], "B₂")
				rParts := b.Conjuncts(
					rIn,
					"B₁ is a member",
					"r lies in B₁")
				uParts := b.Conjuncts(
					uIn,
					"B₂ is a member",
					"u lies in its ideal")
				idealOne := b.Conjuncts(
					GroupPremises(rParts[0], ideals.At(first)),
					"an ideal of B₁",
					"in B₁")
				idealTwo := b.Conjuncts(
					GroupPremises(uParts[0], ideals.At(second)),
					"an ideal of B₂",
					"in B₂")
				b.Cases(b.Term("B₁ ⊆ B₂"))
				b.When(
					"B₁ lies in B₂: r lies in B₂, whose ideal holds u",
					func(c *Argument, smaller Fact) {
						rInB2 := c.Have(
							"r lies in B₂",
							"r ∈ B₂",
							BySets(smaller, rParts[1]))
						product := c.Have(
							"so r * u lies in the ideal of B₂",
							"r * u ∈ ideal_span(restrict_ring(R, B₂), I)",
							By(rInB2, uParts[1], IdealMul.Read(idealTwo[0])))
						c.Show(
							"a point of U",
							By(uParts[0], product))
					})
				b.Otherwise(
					"B₂ lies in B₁: the ideal of B₁ holds u, and r lies in B₁",
					func(c *Argument, notSmaller Fact) {
						larger := c.Have(
							"B₂ lies in B₁",
							"B₂ ⊆ B₁",
							By(notSmaller, rParts[0], uParts[0], chain.At(first, second)))
						grown := c.Have(
							"whose ideal holds that of B₂",
							"ideal_span(restrict_ring(R, B₂), I) ⊆ ideal_span(restrict_ring(R, B₁), I)",
							By(uParts[0], rParts[0], larger, mono.At(second, first)))
						uInB1 := c.Have(
							"u lies in the ideal of B₁",
							"u ∈ ideal_span(restrict_ring(R, B₁), I)",
							BySets(uParts[1], grown))
						product := c.Have(
							"so r * u lies in it",
							"r * u ∈ ideal_span(restrict_ring(R, B₁), I)",
							By(rParts[1], uInB1, IdealMul.Read(idealOne[0])))
						c.Show(
							"a point of U",
							By(rParts[0], product))
					})
			}))
		unionIdeal := a.Have(
			"so U is an ideal of the union",
			"ring_ideal(restrict_ring(R, ⋃c), «spans»)",
			Simp(Fwd(RingIdealDef)),
			By(inside, zero, sums, multiples))
		least := a.Have(
			"and the ideal I generates in the union lies in U",
			"ideal_span(restrict_ring(R, ⋃c), I) ⊆ «spans»",
			By(unionIdeal, holds, SpanLeast))
		a.Show(
			"which does not hold one, no member's ideal holding it",
			BySets(least, members))
	}),
})}
