package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowDigitInverse recovers a coordinate from a finite list of digit legs
// at depth zero. Separation on the alphabet makes the letter a function of
// the supplied digits, including the constant case of an empty list.
var WindowDigitInverse = windowDigitInverseThm{family.Add(registry.ProofEntry{
	Name: "WindowDigitInverse",
	Key:  "prop_2bd2fda645124f43",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀l m:num. " +
			"∀Y:group_ops(num). " +
			"∀X:(num → group_ops(num)). " +
			"∀v:(num → num → num). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, «C»)",
			"l < T.arity",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"T.alphabet(l) ⊆ Y.carrier",
			"∀k:num. " +
				"    k < m ⇒ " +
				"    w(k) < T.legs ∧ " +
				"    T.tapped(w(k)) = «digit»(k) ∧ " +
				"    T.site(w(k)) = depth_site(&0) ∧ " +
				"    abelian_group_on(X(k)) ∧ " +
				"    finite(X(k).carrier) ∧ " +
				"    (∀u:num. u ∈ T.alphabet(l) ⇒ v(k, u) ∈ X(k).carrier)",
			"∀a b:num. a ∈ T.alphabet(l) ∧ b ∈ T.alphabet(l) ∧ (∀k:num. k < m ⇒ v(k, a) = v(k, b)) ⇒ a = b",
		},
		Conclusion: "probe_limit_on(U, K, ν, λi:D. Y, λi:D. T.sector(l), «tap») ∧ " +
			"probe_limit_argument(U, «C», λi:D. Y, λi:D. T.sector(l), λi:D. «coordinate») ∧ " +
			"probe_limit_supplied(U, K, ν, p, «C», «tap», λi:D. «coordinate»)",
		Abbrev: Abbrev{
			{Name: "C", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "coordinate", Text: "λx:(num → num). x(l)"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), Y, T.sector(l), depth_site(&0))"},
			{Name: "common", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «C»(i))}"},
			{Name: "valid", Text: "λi:D. probe_on(K(i), ν(i), Y, T.sector(l), «tap»(i))"},
			{Name: "argument", Text: "λi:D. probe_argument(«C»(i), Y, T.sector(l), «coordinate»)"},
			{Name: "digit", Text: "λk:num. λx:(num → num). v(k, x(l))"},
			{Name: "recovery", Text: "λi:D. " +
				"    fst(T.sector(l)) < snd(T.sector(l)) ∧ " +
				"    abelian_group_on(Y) ∧ " +
				"    finite(Y.carrier) ∧ " +
				"    depth_site(&0) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < m ⇒ " +
				"        abelian_group_on(X(j)) ∧ " +
				"        finite(X(j).carrier) ∧ " +
				"        depth_site(&0) ∈ vec_plane ∧ " +
				"        (λk:num. depth_site(&0, k) - depth_site(&0, k)) ∈ sector_rear_cone(T.sector(l))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(«C»(i)) ⇒ x(l) ∈ Y.carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(«C»(i)) ∧ " +
				"        y ∈ cone_assignments(«C»(i)) ∧ " +
				"        (∀j:num. j < m ⇒ «digit»(j, x) = «digit»(j, y)) ⇒ " +
				"        x(l) = y(l))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			T *Expr[WindowTest],
			l, m *Expr[Nat],
			Y *Expr[GroupOps[Nat]],
			X *Arrow[Nat, GroupOps[Nat]],
			v *Arrow2[Nat, Nat, Nat],
			w *Arrow[Nat, Nat],
			system, contexts, active, abelian, finite, contained, digits, separates Fact,
		) {
			pointwise := a.Have(
				"The coordinate is an admissible tap and the digits determine its value on every valid test",
				Statement{
					Binders:    "∀i:D.",
					Hypotheses: []string{"tensor_functional(K(i), ν(i), p(i))", "cone_context_on(K(i), ν(i), «C»(i))"},
					Conclusion: "«valid»(i) ∧ «argument»(i) ∧ «recovery»(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					data := b.Conjuncts(
						b.Assume(),
						"The functional is defined",
						"The test is a context")
					field := K.Apply(i)
					sector := b.TermAs[Prod[Real, Real]]("T.sector(l)")
					positive := b.Have(
						"The sector of the active coordinate has positive width",
						"fst(T.sector(l)) < snd(T.sector(l))",
						By(
							active,
							cone_context.ConeAlphabets.Read(data[1]).At(l),
							window_product_formula.WindowTestBodyDef.At(field, T)))
					variable := b.Conjuncts(
						GroupPremises(active, WindowTestVariable.At(field, T, l)),
						"The sector determines the coordinate",
						"Assignments choose letters from its alphabet")
					rangeIn := b.Have(
						"The carrier contains every chosen letter",
						"∀x:(num → num). x ∈ cone_assignments(«C»(i)) ⇒ x(l) ∈ Y.carrier",
						BySets(variable[1], contained))
					rear := b.Have(
						"All taps stand at the origin, so their displacement belongs to the rear cone",
						"(λk:num. depth_site(&0, k) - depth_site(&0, k)) ∈ sector_rear_cone(T.sector(l))",
						Derive(func(c *Argument) {
							displacement := c.Have(
								"The difference of the two sites vanishes",
								"(λk:num. depth_site(&0, k) - depth_site(&0, k)) = depth_site(&0)",
								Funext(),
								Derive(func(d *Argument) {
									d.FixAs[Nat]("k")
									d.Show(
										"Each coordinate cancels",
										ByArith(plane_sector.DepthSiteDef))
								}))
							slopes := c.Have(
								"Every slope has zero projection at the origin",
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
							c.Show(
								"The rear cone contains the origin",
								displacement.Rw(),
								Unfold(plane_sector.SectorRearConeDef),
								BySets(slopes, plane_sector.DepthSiteInPlane))
						}))
					determined := b.Have(
						"Equal digit lists force the chosen letters to coincide",
						Statement{
							Binders: "∀x y:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(«C»(i))",
								"y ∈ cone_assignments(«C»(i))",
								"∀j:num. j < m ⇒ «digit»(j, x) = «digit»(j, y)",
							},
							Conclusion: "x(l) = y(l)",
						},
						Derive(func(c *Argument) {
							x, y := c.FixAs[Fun[Nat, Nat]]("x"), c.FixAs[Fun[Nat, Nat]]("y")
							c.Show(
								"Apply separation inside the alphabet",
								By(
									c.Assume(),
									variable[1].At(x),
									variable[1].At(y),
									separates.At(c.TermAs[Nat]("x(l)"), c.TermAs[Nat]("y(l)"))))
						}))
					b.Show(
						"The letter is a valid reading at the common site and a function of the digits",
						Simp(Fwd(cone_probe.ProbeArgumentDef)),
						By(
							abelian,
							finite,
							determined,
							rangeIn,
							digits,
							positive,
							rear,
							variable[0],
							data[0],
							plane_sector.DepthSiteInPlane.At(b.TermAs[Real]("&0")),
							cone_probe.ProbeTapOn.At(
								field,
								b.TermAs[Fun[A, Real]]("ν(i)"),
								b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
								Y,
								sector,
								b.TermAs[Fun[Nat, Real]]("depth_site(&0)"))))
				}))
			base := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"The scale is unbounded",
				"Tensor functionals exist on a large set")
			laws := a.Unfolded(base[0], ultrafilter.UltraOnDef)
			common := a.Have(
				"Intersect the functional and context sets",
				"«common» ∈ U",
				By(base[2], a.Unfolded(contexts, probe_limit.ProbeLimitContextDef), laws))
			inside := a.Have(
				"The intersection supports both the probe and the recovery of its letter",
				"«common» ⊆ {i:D | «valid»(i)} ∧ "+
					"«common» ⊆ {i:D | «argument»(i)} ∧ "+
					"«common» ⊆ {i:D | «recovery»(i)}",
				SplitConj(
					Case(
						"Validity and admissibility hold throughout the intersection",
						BySets(pointwise)),
					Case(
						"Every such index also meets the conditions for recovery",
						Unfold(set_basic.SubsetDef),
						Derive(func(b *Argument) {
							x := b.FixAs[D]("x")
							b.Show(
								"Read the two conditions at this index",
								By(pointwise.At(x), b.Assume(), set_basic.InInter))
						}))))
			large := a.Have(
				"Recovery holds on a large set",
				"{i:D | «recovery»(i)} ∈ U",
				By(common, inside, laws))
			inputs := a.Have(
				"Each digit is supplied by its own leg",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < m"},
					Conclusion: "probe_limit_argument(U, «C», λi:D. X(j), λi:D. T.sector(l), λi:D. «digit»(j)) ∧ " +
						"probe_limit_supplied(U, " +
						"    K, " +
						"    ν, " +
						"    p, " +
						"    «C», " +
						"    λi:D. probe_tap(K(i), X(j), T.sector(l), depth_site(&0)), " +
						"    λi:D. «digit»(j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"Read digit j at leg w(j)",
						By(
							system,
							contexts,
							active,
							b.Assume(),
							digits.At(j),
							WindowDigitLeg.At(U, K, ν, p, T, l, w.Apply(j), X.Apply(j), b.TermAs[Fun[Nat, Nat]]("v(j)"))))
				}))
			a.Show(
				"Supply the letter as a function of its digits at depth zero",
				Simp(Fwd(probe_limit.ProbeLimitOnDef), Fwd(probe_limit.ProbeLimitArgumentDef)),
				By(
					inputs,
					large,
					common,
					inside,
					laws,
					contexts,
					system,
					probe_limit.ProbeLimitTapFunctionSupplied.At(U, K, ν, p,
						a.TermAs[Fun[D, ConeContext[A]]]("«C»"),
						m,
						a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. X"),
						a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y"),
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. T.sector(l)"),
						a.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. depth_site(&0)"),
						a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(&0)"),
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. «digit»"),
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «coordinate»"))),
			)
		}),
})}
