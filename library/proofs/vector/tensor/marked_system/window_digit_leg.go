package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowDigitLeg supplies a group value read by a leg at depth zero.
// The coordinate fixes the sector of the reading, while the leg carrying
// the value can occur anywhere in the test.
var WindowDigitLeg = windowDigitLegThm{family.Add(registry.ProofEntry{
	Name: "WindowDigitLeg",
	Key:  "prop_8964212772a5fd9",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀l j:num. " +
			"∀X:group_ops(num). " +
			"∀v:(num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, «C»)",
			"l < T.arity",
			"j < T.legs",
			"T.tapped(j) = «value»",
			"T.site(j) = depth_site(&0)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"∀u:num. u ∈ T.alphabet(l) ⇒ v(u) ∈ X.carrier",
		},
		Conclusion: "probe_limit_on(U, K, ν, λi:D. X, λi:D. T.sector(l), «tap») ∧ " +
			"probe_limit_argument(U, «C», λi:D. X, λi:D. T.sector(l), λi:D. «value») ∧ " +
			"probe_limit_supplied(U, K, ν, p, «C», «tap», λi:D. «value»)",
		Abbrev: Abbrev{
			{Name: "C", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "value", Text: "λx:(num → num). v(x(l))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X, T.sector(l), depth_site(&0))"},
			{Name: "common", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «C»(i))}"},
			{Name: "valid", Text: "λi:D. probe_on(K(i), ν(i), X, T.sector(l), «tap»(i))"},
			{Name: "argument", Text: "λi:D. probe_argument(«C»(i), X, T.sector(l), «value»)"},
			{Name: "supplied", Text: "λi:D. probe_supplied(K(i), ν(i), p(i), «C»(i), «tap»(i), «value»)"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			T *Expr[WindowTest],
			l, j *Expr[Nat],
			X *Expr[GroupOps[Nat]],
			v *Arrow[Nat, Nat],
			system, contexts, active, leg, reads, site, abelian, finite, inGroup Fact,
		) {
			pointwise := a.Have(
				"At every index with a functional and a context the digit gives a supplied probe",
				Statement{
					Binders:    "∀i:D.",
					Hypotheses: []string{"tensor_functional(K(i), ν(i), p(i))", "cone_context_on(K(i), ν(i), «C»(i))"},
					Conclusion: "«valid»(i) ∧ «argument»(i) ∧ «supplied»(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					data := b.Conjuncts(
						b.Assume(),
						"The probe has a tensor functional",
						"The test gives a context")
					field := K.Apply(i)
					valuation := b.TermAs[Fun[A, Real]]("ν(i)")
					price := b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
					sector := b.TermAs[Prod[Real, Real]]("T.sector(l)")
					origin := b.TermAs[Fun[Nat, Real]]("depth_site(&0)")

					positive := b.Have(
						"An active coordinate in the context has a sector of positive width",
						"fst(T.sector(l)) < snd(T.sector(l))",
						By(
							active,
							cone_context.ConeAlphabets.Read(data[1]).At(l),
							window_product_formula.WindowTestBodyDef.At(field, T)))
					argument := b.Have(
						"The digit is a group-valued function of the letters visible in its sector",
						"«argument»(i)",
						Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
						SplitConj(
							Case(
								"Agreement on the sector includes coordinate l",
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Nat]]("x")
									c.FixAs[Fun[Nat, Nat]]("y")
									c.Show(
										"Apply v to the common letter",
										By(active, c.Assume(), plane_sector.SectorWithinDef, real_order_ring.LessEqRefl))
								})),
							Case(
								"Each assignment chooses a letter mapped into the carrier",
								By(inGroup, active, WindowTestVariable.At(field, T, l)))))
					explicit := b.Have(
						"Leg j carries the digit at depth zero",
						"cone_explicit_tap(K(i), «C»(i), «value», depth_site(&0))",
						reads.RwRev(),
						site.RwRev(),
						By(leg, WindowTestLegExplicit))
					b.Show(
						"The explicit leg supplies the tap of this argument at its own site",
						By(
							abelian,
							finite,
							positive,
							data[1],
							data[0],
							explicit,
							argument,
							plane_sector.DepthSiteInPlane,
							cone_probe.ProbeTapOn.At(field, valuation, price, X, sector, origin),
							probe_lattice.ProbeExplicitTapSupplied.At(
								field, valuation, price, X, sector,
								b.TermAs[ConeContext[A]]("«C»(i)"),
								b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«value»"),
								origin)))
				}))
			base := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"They admit an unbounded scale",
				"A large set carries tensor functionals")
			laws := a.Unfolded(base[0], ultrafilter.UltraOnDef)
			common := a.Have(
				"Intersect the functional and context sets",
				"«common» ∈ U",
				By(base[2], a.Unfolded(contexts, probe_limit.ProbeLimitContextDef), laws))
			inside := a.Have(
				"All three properties hold throughout that intersection",
				"«common» ⊆ {i:D | «valid»(i)} ∧ "+
					"«common» ⊆ {i:D | «argument»(i)} ∧ "+
					"«common» ⊆ {i:D | «supplied»(i)}",
				BySets(pointwise))
			supply := a.Have(
				"The indices with pointwise supply form a large set",
				"{i:D | «supplied»(i)} ∈ U",
				By(common, inside, laws))
			a.Show(
				"Pass validity, admissibility and supply to the limit",
				Simp(Fwd(probe_limit.ProbeLimitOnDef), Fwd(probe_limit.ProbeLimitArgumentDef)),
				By(
					base[0],
					common,
					inside,
					laws,
					supply,
					probe_limit.ProbeLimitPointwiseSupplied.At(
						U,
						K,
						ν,
						p,
						a.TermAs[Fun[D, ConeContext[A]]]("«C»"),
						a.TermAs[Fun[D, ConeProbe[A]]]("«tap»"),
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «value»"))))
		}),
})}
