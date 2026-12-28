package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowDigitTap reads any finite abelian group value assigned to the letters
// of one window coordinate. Its own leg at depth zero carries the number label
// of that coordinate, so the label alone determines the value.
var WindowDigitTap = windowDigitTapThm{family.Add(registry.ProofEntry{
	Name: "WindowDigitTap",
	Key:  "prop_71bc096451710fba",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀l:num. " +
			"∀X:group_ops(num). " +
			"∀v:(num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, «C»)",
			"l < T.arity",
			"l < T.legs",
			"T.tapped(l) = «coordinate»",
			"T.site(l) = depth_site(&0)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"∀u:num. u ∈ T.alphabet(l) ⇒ v(u) ∈ X.carrier",
		},
		Conclusion: "probe_limit_on(U, K, ν, λi:D. X, λi:D. T.sector(l), «tap») ∧ " +
			"probe_limit_argument(U, «C», λi:D. X, λi:D. T.sector(l), λi:D. «value») ∧ " +
			"probe_limit_supplied(U, K, ν, p, «C», «tap», λi:D. «value»)",
		Abbrev: Abbrev{
			{Name: "C", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "coordinate", Text: "λx:(num → num). x(l)"},
			{Name: "value", Text: "λx:(num → num). v(x(l))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X, T.sector(l), depth_site(&0))"},
			{Name: "label", Text: "λx:(num → num). number_label(x(l))"},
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
			l *Expr[Nat],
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
					inPlane := plane_sector.DepthSiteInPlane.At(b.TermAs[Real]("&0"))
					positive := b.Have(
						"An active coordinate in the context has a sector of positive width",
						"fst(T.sector(l)) < snd(T.sector(l))",
						By(
							active,
							cone_context.ConeAlphabets.Read(data[1]).At(l),
							window_product_formula.WindowTestBodyDef.At(field, T)))
					variable := b.Conjuncts(
						GroupPremises(active, WindowTestVariable.At(field, T, l)),
						"The sector determines the coordinate",
						"Every assignment chooses a letter in the alphabet")
					local := b.Unfolded(variable[0], cone_context.ConeTypeDef)
					rangeIn := b.Have(
						"The map sends each chosen letter into the group",
						"∀x:(num → num). x ∈ cone_assignments(«C»(i)) ⇒ «value»(x) ∈ X.carrier",
						By(variable[1], inGroup))
					b.Do(SplitConjAll(
						Case(
							"The tap lies in the plane and the sector has positive width",
							By(
								abelian,
								finite,
								positive,
								data[0],
								inPlane,
								cone_probe.ProbeTapOn.At(field, valuation, price, X, sector, origin))),
						Case(
							"The reading is an argument of the probe",
							Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
							SplitConj(
								Case(
									"Apply v to equal letters",
									Derive(func(c *Argument) {
										x, y := c.FixAs[Fun[Nat, Nat]]("x"), c.FixAs[Fun[Nat, Nat]]("y")
										c.Show(
											"Sector agreement fixes the letter",
											By(c.Assume(), local.At(x, y)))
									})),
								Case(
									"The values lie in the carrier",
									By(rangeIn)))),
						Case(
							"Read the digit from the single explicit leg",
							Derive(func(c *Argument) {
								tap := c.Have(
									"Leg l reads its own coordinate at depth zero",
									"cone_explicit_tap(K(i), «C»(i), «coordinate», depth_site(&0))",
									reads.RwRev(),
									site.RwRev(),
									By(leg, WindowTestLegExplicit))
								j, witness := c.UnpackAs[Nat](c.Unfolded(tap, cone_tap.ConeExplicitTapDef), "j")
								source := c.Conjuncts(
									witness,
									"The leg belongs to the test",
									"It stands at depth zero",
									"It carries the number label on supported words")
								alphabet := c.Have(
									"The finite variable alphabets give finitely many possible labels at this leg",
									"∀r:num. ∀x:(num → num). r ∈ {j} ∧ x ∈ cone_assignments(«C»(i)) ⇒ finite(«C»(i).body(x).labels(j))",
									Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(site_tensor.SiteWordDef)),
									By(source[0], cone_context.ConeAlphabets.Read(data[1]), WindowTestLabelsFinite.At(T, j)))
								displacement := c.Have(
									"The probe and the reading leg coincide",
									"(λk:num. depth_site(&0, k) - T.site(j, k)) = depth_site(&0)",
									source[1].Rw(),
									Funext(),
									Derive(func(d *Argument) {
										d.FixAs[Nat]("k")
										d.Show(
											"Each coordinate cancels",
											ByArith(plane_sector.DepthSiteDef))
									}))
								slopes := c.Have(
									"The origin has zero projection at every slope",
									"∀s:real. dot⟨2⟩(real_add, real_mul, depth_site(&0), slope_direction(s)) ≤ &0",
									Derive(func(d *Argument) {
										d.FixAs[Real]("s")
										d.Show(
											"Both coordinates vanish",
											Simp(
												Fwd(finite_polyhedra.PlaneDotCoordinates),
												Fwd(plane_sector.DepthSiteDef),
												Fwd(plane_sector.SlopeDirectionDef)),
											ByArith())
									}))
								location := c.Have(
									"The probe lies in the rear cone from the chosen leg",
									Statement{
										Binders:    "∀r:num.",
										Hypotheses: []string{"r ∈ {j}"},
										Conclusion: "j < T.legs ∧ " +
											"(λk:num. depth_site(&0, k) - T.site(j, k)) ∈ sector_rear_cone(T.sector(l))",
									},
									displacement.Rw(),
									Unfold(plane_sector.SectorRearConeDef),
									BySets(slopes, source[0], plane_sector.DepthSiteInPlane))
								words := c.Have(
									"Every supported word carries the label of the chosen letter",
									Statement{Binders: "∀r:num. ∀x:(num → num). ∀y:(num → num → num).",
										Hypotheses: []string{
											"r ∈ {j}",
											"x ∈ cone_assignments(«C»(i))",
											"«C»(i).body(x).coeff(y) ≠ K(i).zero",
										},
										Conclusion: "y(j) = «label»(x)"},
									By(source[2]))
								labels := c.Have(
									"Sector agreement fixes the label",
									Statement{Binders: "∀r:num. ∀x y:(num → num).",
										Hypotheses: []string{
											"r ∈ {j}",
											"x ∈ cone_assignments(«C»(i))",
											"y ∈ cone_assignments(«C»(i))",
											"∀k:num. k < «C»(i).arity ∧ sector_within(«C»(i).sector(k), T.sector(l)) ⇒ x(k) = y(k)",
										},
										Conclusion: "«label»(x) = «label»(y)"},
									Derive(func(d *Argument) {
										d.FixAs[Nat]("r")
										x, y := d.FixAs[Fun[Nat, Nat]]("x"), d.FixAs[Fun[Nat, Nat]]("y")
										d.Show(
											"Equal letters have equal number labels",
											By(d.Assume(), local.At(x, y)))
									}))
								recover := c.Have(
									"The single number label determines the group value",
									Statement{
										Binders: "∀x y:(num → num).",
										Hypotheses: []string{
											"x ∈ cone_assignments(«C»(i))",
											"y ∈ cone_assignments(«C»(i))",
											"∀r:num. r ∈ {j} ⇒ «label»(x) = «label»(y)",
										},
										Conclusion: "«value»(x) = «value»(y)",
									},
									Derive(func(d *Argument) {
										d.FixAs[Fun[Nat, Nat]]("x")
										d.FixAs[Fun[Nat, Nat]]("y")
										d.Show(
											"Decode the common label at j and apply v",
											By(
												Normalized,
												d.Assume(),
												set_basic.InSing.At(j, j),
												site_tensor.NumberLabelInjective.At(d.TermAs[Nat]("x(l)"), d.TermAs[Nat]("y(l)"))))
									}))
								c.Show(
									"The singleton leg supplies its determined reading",
									By(
										data[0],
										data[1],
										abelian,
										finite,
										positive,
										location,
										words,
										alphabet,
										labels,
										recover,
										rangeIn,
										inPlane,
										finite_set.FiniteSing.At(j),
										probe_limit.ProbeTapFunctionFree.At(
											field,
											valuation,
											price,
											X,
											sector,
											c.TermAs[ConeContext[A]]("«C»(i)"),
											c.TermAs[Set[Nat]]("{j}"),
											c.TermAs[Fun[Nat, Nat]]("λr:num. j"),
											c.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λr:num. «label»"),
											c.TermAs[Fun[Fun[Nat, Nat], Nat]]("«value»"),
											origin)))
							}))))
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
