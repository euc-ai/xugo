// etale_site_basis.go — the objects of the étale site are a basis: a subring
// of the separable field étale over the first chart of the geometric curve is
// covered by finitely many localizations, each the first chart of an object.

package curve_etale_basis

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleSiteIsBasis — A subring of the ambient field that is étale over the
// first chart of the geometric curve is covered by finitely many
// localizations each of which is the first chart ring of an object of the
// site. EtaleLocallyStandard gives E with each B[1/e] a standard étale
// extension of the first chart. B[1/e] with t inverted is the ring B[1/e] and
// the overlap ring of the base generate, so it is a standard étale step over
// the overlap ring (StandardEtaleBaseChange along the identity), itself the
// second chart with 1/t inverted; the triple is then an object over the first
// chart (ObjectOverFirstChart).
var EtaleSiteIsBasis = etaleSiteIsBasisThm{family.Add(registry.ProofEntry{
	Name: "EtaleSiteIsBasis",
	Key:  "prop_29d42d5df7c82410",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀B:set(A).",
		Hypotheses: []string{
			"subring(field_ring(«separableField»), B)",
			"etale_algebra(restrict_ring(field_ring(«separableField»), «geometricChart0»), " +
				"    restrict_ring(field_ring(«separableField»), B), " +
				"    λx:A. x)",
		},
		Conclusion: "∃E:set(A). " +
			"    finite(E) ∧ " +
			"    E ⊆ B ∧ " +
			"    ideal_span(restrict_ring(field_ring(«separableField»), B), E) = B ∧ " +
			"    (∀e:A. " +
			"        e ∈ E ⇒ " +
			"        e ≠ X.ambient.zero ∧ " +
			"        (ring_away(field_ring(«separableField»), B, e), " +
			"            ring_away(field_ring(«separableField»), " +
			"                ring_away(field_ring(«separableField»), B, e), " +
			"                X.coordinate), " +
			"            ring_away(field_ring(«separableField»), " +
			"                ring_away(field_ring(«separableField»), B, e), " +
			"                X.coordinate)) ∈ " +
			"        «etaleSite».objects)",
	}, func(arg *Argument, x Fact, B *Expr[Set[A]], subring, etale Fact) {
		curveX := smooth_curve.ReadGeometricCurve(arg, x)
		t := curveX.Coordinate
		base := readCurveBase(arg, x)
		siteField := base.field
		ringF := arg.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := arg.TermAs[Set[A]]("«geometricChart0»")
		chart1 := arg.TermAs[Set[A]]("«geometricChart1»")
		overlap := arg.TermAs[Set[A]]("«geometricOverlap»")
		inverse := arg.TermAs[A]("«separableField».inv(X.coordinate)")
		identity := arg.TermAs[Fun[A, A]]("λx:A. x")
		glued := arg.Have(
			"the base is a biaffine triple in the separable field",
			"«geometricOverlap» ⊆ «separableField».carrier ∧ "+
				"biaffine(restrict_ring(field_ring(«separableField»), «geometricOverlap»), "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    X.coordinate, "+
				"    «separableField».inv(X.coordinate))",
			By(curve_etale_objects.GeometricBaseBiaffine.Read(x)))
		charts := arg.Have(
			"its rings are subrings, the overlap holding 1/t and the first chart, which it is with t inverted",
			"subring(field_ring(«separableField»), «geometricChart0») ∧ "+
				"subring(field_ring(«separableField»), «geometricChart1») ∧ "+
				"subring(field_ring(«separableField»), «geometricOverlap») ∧ "+
				"«geometricChart0» ⊆ «geometricOverlap» ∧ "+
				"«separableField».inv(X.coordinate) ∈ «geometricOverlap» ∧ "+
				"«geometricOverlap» = ring_away(field_ring(«separableField»), «geometricChart0», X.coordinate) ∧ "+
				"«geometricOverlap» = "+
				"ring_away(field_ring(«separableField»), «geometricChart1», «separableField».inv(X.coordinate))",
			By(
				glued,
				At(Read(invertible_lattice_pair.ChartRingsInField, siteField), chart0, chart1, overlap, t),
				At(Read(smooth_curve.ChartOverlap, siteField), chart0, chart1, overlap, t),
				At(Read(smooth_curve.BiaffineFieldSwap, siteField), chart0, chart1, overlap, t),
				At(Read(smooth_curve.ChartOverlap, siteField), chart1, chart0, overlap, inverse)))
		tm := arg.Have(
			"t lies in the separable field, a unit there",
			"X.coordinate ∈ «separableField».carrier ∧ "+
				"«separableField».inv(X.coordinate) ∈ «separableField».carrier ∧ "+
				"X.coordinate * «separableField».inv(X.coordinate) = «separableField».one",
			BySets(
				base.glue,
				charts,
				Read(field.InvIn, siteField),
				Read(field.MulRightInverseOn, siteField),
				comm_ring.SubringSubset.At(ringF, chart0)))
		toOverlap := arg.Have(
			"inverting 1/t is a standard étale step from the second chart to the overlap",
			"standard_etale_tower(«separableField», «geometricChart1», «geometricOverlap»)",
			By(
				charts,
				base.glue,
				At(Read(etale_algebra.StandardEtaleExamples, siteField), chart1, inverse),
				At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart1, overlap, overlap)))
		E, local := arg.UnpackAs[Set[A]](
			GroupPremises(
				charts, subring, etale, At(Read(etale_algebra.EtaleLocallyStandard, siteField), chart0, B)),
			"E")
		parts := arg.Conjuncts(
			local,
			"E is finite",
			"it lies in B",
			"it generates the unit ideal of B",
			"each e of it is nonzero, B[1/e] a standard étale step over the first chart")
		pieces := arg.Have(
			"each B[1/e] is the first chart of an object over the first chart",
			Statement{
				Binders:    "∀e:A.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "e ≠ X.ambient.zero ∧ " +
					"(ring_away(field_ring(«separableField»), B, e), " +
					"    ring_away(field_ring(«separableField»), " +
					"        ring_away(field_ring(«separableField»), B, e), " +
					"        X.coordinate), " +
					"    ring_away(field_ring(«separableField»), " +
					"        ring_away(field_ring(«separableField»), B, e), " +
					"        X.coordinate)) ∈ " +
					"«etaleSite».objects",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[A]("e")
				given := b.Conjuncts(
					GroupPremises(b.Assume(), parts[3].At(e)),
					"e is nonzero",
					"B[1/e] is a standard étale step over the first chart")
				localized := b.TermAs[Set[A]]("ring_away(field_ring(«separableField»), B, e)")
				inverted := b.TermAs[Set[A]](
					"ring_away(field_ring(«separableField»), " +
						"    ring_away(field_ring(«separableField»), B, e), " +
						"    X.coordinate)")
				firstTower := b.Have(
					"so B[1/e] is a tower over the first chart, a subring holding it",
					"standard_etale_tower(«separableField», "+
						"    «geometricChart0», "+
						"    ring_away(field_ring(«separableField»), B, e)) ∧ "+
						"subring(field_ring(«separableField»), ring_away(field_ring(«separableField»), B, e)) ∧ "+
						"«geometricChart0» ⊆ ring_away(field_ring(«separableField»), B, e)",
					By(
						given[1],
						At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart0, localized, localized),
						At(Read(etale_algebra.StandardEtaleTowerSubring, siteField), chart0, localized)))
				away := b.Have(
					"B[1/e] with t inverted is a subring holding B[1/e] and 1/t",
					"subring(field_ring(«separableField»), "+
						"    ring_away(field_ring(«separableField»), "+
						"        ring_away(field_ring(«separableField»), B, e), "+
						"        X.coordinate)) ∧ "+
						"ring_away(field_ring(«separableField»), B, e) ⊆ "+
						"ring_away(field_ring(«separableField»), "+
						"    ring_away(field_ring(«separableField»), B, e), "+
						"    X.coordinate) ∧ "+
						"«separableField».inv(X.coordinate) ∈ "+
						"ring_away(field_ring(«separableField»), "+
						"    ring_away(field_ring(«separableField»), B, e), "+
						"    X.coordinate)",
					BySets(
						firstTower,
						base.glue,
						tm,
						Read(field.RingOn, siteField),
						ring_away.RingAwaySubring.At(ringF, localized, t)))
				generatedRing := b.TermAs[Set[A]](
					"generated_subring(field_ring(«separableField»), " +
						"    «geometricOverlap», " +
						"    ring_away(field_ring(«separableField»), B, e))")
				structure := b.Conjuncts(
					GroupPremises(
						charts,
						b.Have(
							"B[1/e] lies in the field",
							"ring_away(field_ring(«separableField»), B, e) ⊆ «separableField».carrier",
							By(firstTower, comm_ring.SubringSubset.At(ringF, localized))),
						At(Read(algebraic_element.GeneratedSubringStructure, siteField), overlap, localized)),
					"the ring the overlap and B[1/e] generate is a subring",
					"holding both",
					"inside every subring that holds both")
				above := b.Have(
					"B[1/e] with t inverted holds the first chart, so the overlap, the first chart with t inverted",
					"«geometricOverlap» ⊆ "+
						"ring_away(field_ring(«separableField»), "+
						"    ring_away(field_ring(«separableField»), B, e), "+
						"    X.coordinate)",
					By(
						charts,
						away,
						base.glue,
						tm,
						b.Have(
							"the first chart lies in B[1/e], so in B[1/e] with t inverted",
							"«geometricChart0» ⊆ "+
								"ring_away(field_ring(«separableField»), "+
								"    ring_away(field_ring(«separableField»), B, e), "+
								"    X.coordinate)",
							BySets(firstTower, away)),
						At(Read(ring_away.RingAwayLeast, siteField), chart0, inverted, t)))
				below := b.Have(
					"the generated ring holds B[1/e] and 1/t, so B[1/e] with t inverted",
					"ring_away(field_ring(«separableField»), "+
						"    ring_away(field_ring(«separableField»), B, e), "+
						"    X.coordinate) ⊆ "+
						"generated_subring(field_ring(«separableField»), "+
						"    «geometricOverlap», "+
						"    ring_away(field_ring(«separableField»), B, e))",
					By(
						structure[0],
						base.glue,
						tm,
						b.Have(
							"the generated ring holds B[1/e] and 1/t, which the overlap holds",
							"ring_away(field_ring(«separableField»), B, e) ⊆ "+
								"generated_subring(field_ring(«separableField»), "+
								"    «geometricOverlap», "+
								"    ring_away(field_ring(«separableField»), B, e)) ∧ "+
								"«separableField».inv(X.coordinate) ∈ "+
								"generated_subring(field_ring(«separableField»), "+
								"    «geometricOverlap», "+
								"    ring_away(field_ring(«separableField»), B, e))",
							BySets(structure[1], charts)),
						At(Read(ring_away.RingAwayLeast, siteField), localized, generatedRing, t)))
				generated := b.Have(
					"B[1/e] with t inverted is the ring that B[1/e] and the overlap generate",
					"generated_subring(field_ring(«separableField»), "+
						"    «geometricOverlap», "+
						"    ring_away(field_ring(«separableField»), B, e)) = "+
						"ring_away(field_ring(«separableField»), "+
						"    ring_away(field_ring(«separableField»), B, e), "+
						"    X.coordinate)",
					BySets(
						below,
						above,
						away,
						algebraic_element.GeneratedSubringLeast.At(ringF, overlap, localized, inverted)))
				overOverlap := b.Have(
					"so it is a standard étale step over the overlap, the base change of B[1/e] along the identity",
					"standard_etale_extension(«separableField», "+
						"    «geometricOverlap», "+
						"    ring_away(field_ring(«separableField»), "+
						"        ring_away(field_ring(«separableField»), B, e), "+
						"        X.coordinate))",
					By(
						given[1],
						generated,
						charts,
						set_image.ImageIdentity.At(localized),
						set_image.ImageIdentity.At(chart0),
						ring_homomorphism.RingHomIdentity.Read(Read(field.RingOn, siteField)),
						At(Read(etale_algebra.StandardEtaleBaseChange, siteField), chart0, overlap, localized, identity)))
				secondTower := b.Have(
					"and a tower over the second chart",
					"standard_etale_tower(«separableField», "+
						"    «geometricChart1», "+
						"    ring_away(field_ring(«separableField»), "+
						"        ring_away(field_ring(«separableField»), B, e), "+
						"        X.coordinate))",
					By(
						overOverlap,
						toOverlap,
						At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), overlap, inverted, inverted),
						At(Read(etale_algebra.StandardEtaleTowerCompose, siteField), chart1, overlap, inverted)))
				b.Show(
					"the triple is an object over the first chart",
					By(
						given[0],
						base.glue,
						firstTower,
						secondTower,
						At(Read(ObjectOverFirstChart, siteField), t, chart0, chart1, localized, inverted)))
			}))
		arg.Take(E)
		arg.Show(
			"the localizations at E cover B, each the first chart of an object",
			By(parts[0], parts[1], parts[2], pieces))
	}),
})}
