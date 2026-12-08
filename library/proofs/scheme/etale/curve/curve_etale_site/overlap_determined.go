// A generated tuple of the étale site of the geometric curve is determined
// by its members and the maps of its legs: the object it lives over is its
// core, which those maps spell with the targets of the legs, the sources of
// the members.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// etaleOverlapGeneratedDetermined — two generated tuples with the same members and the same leg maps are equal: the legs then have the same targets, so the two cores agree, and with them the objects the tuples live over, from which every leg starts; past p both tuples are junk.
var etaleOverlapGeneratedDetermined = etaleOverlapGeneratedDeterminedThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapGeneratedDetermined",
	Key:  "prop_7da0706c599b32f6",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c d:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«etaleSite», S, p)",
			"d ∈ overlap_tuples(«etaleSite», S, p)",
			"«W»(c) = «core»(c, p)",
			"«W»(d) = «core»(d, p)",
			"∀j:num. j ≤ p ⇒ fst(snd(c, j)) = fst(snd(d, j)) ∧ «leg»(c, j).map = «leg»(d, j).map",
		},
		Conclusion: "c = d",
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c, d *Expr[etaleOverlap],
		cTuple, dTuple, cGenerated, dGenerated, agree Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		shape := a.Have(
			"both tuples have degree p, and their entries past p are junk",
			"fst(c) = p ∧ fst(d) = p ∧ (∀j:num. p < j ⇒ snd(c, j) = junk ∧ snd(d, j) = junk)",
			By(
				cTuple,
				dTuple,
				cech_complex.InOverlapTuples.At(C, S, p, c),
				cech_complex.InOverlapTuples.At(C, S, p, d)))
		legs := a.Have(
			"up to p, each leg starts at the object its tuple lives over, "+
				"and the legs of c and d end at the source of their common member",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "«leg»(c, j).source = «W»(c) ∧ " +
					"«leg»(d, j).source = «W»(d) ∧ " +
					"«leg»(c, j).target = «leg»(d, j).target",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the legs of a tuple read off its entries",
					By(
						cTuple,
						dTuple,
						bound,
						agree.At(j),
						curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, c, j),
						curve_etale_objects.EtaleOverlapLegs.At(site, t, chart0, chart1, S, p, d, j)))
			}))
		same := a.Have(
			"so at every index the legs of c and d have the same map and the same target",
			"∀j:num. «leg»(c, j).map = «leg»(d, j).map ∧ «leg»(c, j).target = «leg»(d, j).target",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("j ≤ p"))
				b.When(
					"up to p, by hypothesis and by the members' sources",
					func(r *Argument, bound Fact) {
						r.Show(
							"the maps agree by hypothesis, the targets as sources of one member",
							By(bound, agree.At(j), legs.At(j)))
					})
				b.Otherwise(
					"past p both entries are junk",
					func(r *Argument, past Fact) {
						r.Show(
							"one junk entry has one leg",
							By(
								shape,
								r.Have(
									"j lies past p",
									"p < j",
									ByArith(past))))
					})
			}))
		over := a.Have(
			"so c and d live over one object, their common core",
			"«W»(c) = «W»(d)",
			cGenerated.Rw(),
			dGenerated.Rw(),
			Simp(Fwd(same)),
			Basic())
		entries := a.Have(
			"so c and d have the same entries",
			"∀j:num. snd(c, j) = snd(d, j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("j ≤ p"))
				b.When(
					"up to p, the members agree, and so do the legs, with the same ends and the same map",
					func(r *Argument, bound Fact) {
						legsAgree := r.Have(
							"the legs agree",
							"«leg»(c, j) = «leg»(d, j)",
							By(
								bound,
								legs.At(j),
								same.At(j),
								over,
								At(
									category.MorphismTripleData.Ext,
									r.TermAs[etaleArrow]("«leg»(c, j)"),
									r.TermAs[etaleArrow]("«leg»(d, j)"))))
						r.Show(
							"an entry is the pair of its member and its leg",
							By(
								bound,
								agree.At(j),
								legsAgree,
								pairs.PairEta.At(r.TermAs[Prod[etaleArrow, etaleArrow]]("snd(c, j)")),
								pairs.PairEta.At(r.TermAs[Prod[etaleArrow, etaleArrow]]("snd(d, j)"))))
					})
				b.Otherwise(
					"past p both entries are junk",
					func(r *Argument, past Fact) {
						r.Show(
							"both are junk",
							By(
								shape,
								r.Have(
									"j lies past p",
									"p < j",
									ByArith(past))))
					})
			}))
		a.Show(
			"a tuple is the pair of its degree and its entries",
			By(
				shape,
				a.Have(
					"their entries are one function",
					"snd(c) = snd(d)",
					Funext(),
					By(entries)),
				pairs.PairEta.At(c),
				pairs.PairEta.At(d)))
	}),
})}
