package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestVariable gives an active coordinate its own sector as type
// and its own alphabet as a bound on its values.
var WindowTestVariable = windowTestVariableThm{family.Add(registry.ProofEntry{
	Name: "WindowTestVariable",
	Key:  "prop_26f12ca0c319b4bb",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀T:window_test. ∀i:num.",
		Hypotheses: []string{"i < T.arity"},
		Conclusion: "cone_type(window_test_body(K, T), T.sector(i), λx:(num → num). x(i)) ∧ " +
			"(∀x:(num → num). x ∈ cone_assignments(window_test_body(K, T)) ⇒ x(i) ∈ T.alphabet(i))",
	}, func(a *Argument, K *Expr[FieldOps[A]], T *Expr[WindowTest], i *Expr[Nat], active Fact) {
		a.Do(SplitConj(
			Case(
				"Agreement on the sector includes coordinate i because the sector contains itself",
				Simp(
					Fwd(cone_context.ConeTypeDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(plane_sector.SectorWithinDef)),
				By(active, real_order_ring.LessEqRefl)),
			Case(
				"Read the alphabet at i from the indexed product of choices",
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
				Derive(func(a *Argument) {
					a.FixAs[Fun[Nat, Nat]]()
					choice := a.Assume()
					a.Show(
						"The assignment chooses a letter at every active coordinate",
						ByIndex(active, choice))
				}))))
	}),
})}

// WindowLiteralReading taps any function of one window variable at every
// depth up to a leg that reads the variable. The same leg works at each
// index of the probe limit.
var WindowLiteralReading = windowLiteralReadingThm{family.Add(registry.ProofEntry{
	Name: "WindowLiteralReading",
	Key:  "prop_61bf58f20f0dfc20",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀d i j:num. " +
			"∀a b:real. " +
			"∀v:(num → num → int).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, «C»)",
			"i < T.arity",
			"j < T.legs",
			"T.tapped(j) = «coordinate»",
			"T.site(j) = depth_site(b)",
			"a ≤ b",
		},
		Conclusion: "literal_tapped(U, K, ν, p, «C», d, T.sector(i), «value», a)",
		Abbrev: Abbrev{
			{Name: "C", Text: "λz:D. window_test_body(K(z), T)"},
			{Name: "coordinate", Text: "λx:(num → num). x(i)"},
			{Name: "value", Text: "λz:D. λx:(num → num). v(x(i))"},
			{Name: "finite leg", Text: "λL:field_ops(A). " +
				"λB:cone_context(A). " +
				"λq:((num → num) → num). " +
				"λs:real. " +
				"∃j:num. " +
				"    j < B.legs ∧ " +
				"    B.site(j) = depth_site(s) ∧ " +
				"    (∀x:(num → num). ∀y:(num → num → num). " +
				"        x ∈ cone_assignments(B) ∧ B.body(x).coeff(y) ≠ L.zero ⇒ y(j) = number_label(q(x))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(B) ⇒ finite(B.body(x).labels(j)))"},
			{Name: "explicit", Text: "λz:D. " +
				"    cone_type(«C»(z), T.sector(i), «coordinate») ∧ " +
				"    «finite leg»(K(z), «C»(z), «coordinate», b) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(«C»(z)) ∧ y ∈ cone_assignments(«C»(z)) ∧ x(i) = y(i) ⇒ " +
				"        «value»(z, x) = «value»(z, y))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		T *Expr[WindowTest],
		d, i, j *Expr[Nat],
		a, b *Expr[Real],
		v *Arrow2[Nat, Nat, Int],
		system, context, active, leg, reads, site, lower Fact,
	) {
		_, valid := arg.ObtainAs[D](
			"The indices where the test gives a context form a large set, so choose one",
			"∃r:D. cone_context_on(K(r), ν(r), «C»(r))",
			BySets(
				system,
				context,
				probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
				probe_limit.ProbeLimitContextDef.At(U, K, ν, arg.TermAs[Fun[D, ConeContext[A]]]("«C»")),
				ultrafilter.UltraOnDef.At(U)))
		variables := cone_context.ConeAlphabets.Read(valid)
		pointwise := arg.Have(
			"At each index the coordinate is an explicit tap determining the literal value",
			"∀z:D. «explicit»(z)",
			Derive(func(c *Argument) {
				z := c.FixAs[D]()
				finite := c.Have(
					"Every leg has finitely many labels because the variable alphabets are finite",
					"cone_finite_legs(«C»(z))",
					Simp(
						Fwd(cone_context.ConeFiniteLegsDef),
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(site_tensor.SiteWordDef)),
					By(variables, WindowTestLabelsFinite))
				tap := c.Have(
					"Leg j reads coordinate i at depth b",
					"cone_explicit_tap(K(z), «C»(z), «coordinate», depth_site(b))",
					reads.RwRev(),
					site.RwRev(),
					By(leg, WindowTestLegExplicit))
				source := c.Have(
					"The witnessing leg in this test has a finite alphabet",
					"«finite leg»(K(z), «C»(z), «coordinate», b)",
					Derive(func(d *Argument) {
						k, witness := d.UnpackAs[Nat](d.Unfolded(tap, cone_tap.ConeExplicitTapDef), "k")
						d.Take(k)
						d.Show(
							"Use finiteness at this very leg",
							By(witness, d.Unfolded(finite, cone_context.ConeFiniteLegsDef)))
					}))
				c.Show(
					"The coordinate has its own sector type and equal letters give equal values under v",
					By(active, source, WindowTestVariable.At(K.Apply(z), T, i)))
			}))
		contains := arg.Have(
			"The tap conditions hold in particular wherever the probe is a tensor functional",
			"{z:D | tensor_functional(K(z), ν(z), p(z))} ⊆ {z:D | «explicit»(z)}",
			BySets(pointwise))
		large := arg.Have(
			"Upward closure makes the set of tap indices large",
			"{z:D | «explicit»(z)} ∈ U",
			By(contains, system, probe_limit.ProbeLimitSystemDef, ultrafilter.UltraOnDef.At(U)))
		arg.Show(
			"Read the literal from this coordinate at the lower depth",
			By(
				system,
				context,
				active,
				lower,
				large,
				variables.At(i),
				Where(
					term_circuit.LiteralTappedOfExplicit,
					"g",
					arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λz:D. «coordinate»"))))
	}),
})}

// WindowRaisedLiteralReading reads any function of one of the first m
// coordinates at depth h. The appended leg for i has index F.legs + i.
var WindowRaisedLiteralReading = windowRaisedLiteralReadingThm{family.Add(registry.ProofEntry{
	Name: "WindowRaisedLiteralReading",
	Key:  "prop_df1d7713604a88e9",
	Build: family.Theorem(Statement{
		Binders: "∀F:window_test. " +
			"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀m d i:num. " +
			"∀h:real. " +
			"∀v:(num → num → int).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, «C»)",
			"i < m",
			"i < F.arity",
		},
		Conclusion: "literal_tapped(U, K, ν, p, «C», d, F.sector(i), «reading», h)",
		Abbrev: Abbrev{
			{Name: "coordinates", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "heights", Text: "λj:num. h"},
			{Name: "T", Text: "window_test_taps(F, m, «coordinates», «heights»)"},
			{Name: "C", Text: "λz:D. window_test_body(K(z), «T»)"},
			{Name: "j", Text: "F.legs + i"},
			{Name: "coord", Text: "λy:(num → num). y(i)"},
			{Name: "reading", Text: "λz:D. λy:(num → num). v(y(i))"},
		},
	},
		func(
			a *Argument,
			F *Expr[WindowTest],
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			m, d, i *Expr[Nat],
			h *Expr[Real],
			v *Arrow2[Nat, Nat, Int],
			system, context, appended, active Fact,
		) {
			leg := a.Have(
				"The appended leg reads coordinate i at depth h",
				"«j» < «T».legs ∧ «T».tapped(«j») = «coord» ∧ «T».site(«j») = depth_site(h)",
				Simp(Fwd(WindowTestTapsDef)),
				ByArith(appended))
			frame := a.Have(
				"Appending legs keeps coordinate i active in its original sector",
				"i < «T».arity ∧ «T».sector(i) = F.sector(i)",
				Simp(Fwd(WindowTestTapsDef)),
				By(active))
			a.Show(
				"Read the literal at the depth of the appended leg",
				By(
					system,
					context,
					frame,
					leg,
					real_order_ring.LessEqRefl,
					WindowLiteralReading.At(
						U, K, ν, p, a.TermAs[WindowTest]("«T»"), d, i, a.TermAs[Nat]("«j»"), h, h, v)))
		}),
})}

// WindowLeafExtensionReading preserves the alphabet constraint and the tap
// of a decoded window variable in a prefix extension. Pullback fixes the
// active coordinate even on inputs outside the assignment set.
var WindowLeafExtensionReading = windowLeafExtensionReadingThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafExtensionReading",
	Key:  "prop_f3f30fa28f917fa7",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀E:(D → cone_context(A)). " +
			"∀d i j:num. " +
			"∀a b:real. " +
			"∀v:(num → num → int).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_extension(U, K, ν, «C», E, «inclusion»)",
			"i < T.arity",
			"j < T.legs",
			"T.tapped(j) = «coordinate»",
			"T.site(j) = depth_site(b)",
			"a ≤ b",
		},
		Conclusion: "{z:D | " +
			"    ∀x:(num → num). x ∈ cone_assignments(E(z)) ⇒ «coordinate»(x) ∈ T.alphabet(i)} ∈ " +
			"U ∧ " +
			"literal_tapped(U, K, ν, p, E, d, T.sector(i), «value», a)",
		Abbrev: Abbrev{
			{Name: "C", Text: "λz:D. window_test_body(K(z), T)"},
			{Name: "coordinate", Text: "λx:(num → num). x(i)"},
			{Name: "value", Text: "λz:D. λx:(num → num). v(«coordinate»(x))"},
			{Name: "inclusion", Text: "λz:D. λk:num. k"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			T *Expr[WindowTest],
			E *Arrow[D, ConeContext[A]],
			d, i, j *Expr[Nat],
			a, b *Expr[Real],
			v *Arrow2[Nat, Nat, Int],
			system, extension, active, leg, reads, site, lower Fact,
		) {
			window := arg.TermAs[Fun[D, ConeContext[A]]]("«C»")
			inclusion := arg.TermAs[Fun2[D, Nat, Nat]]("«inclusion»")
			preserved := arg.Have(
				"Pulling back along the inclusion keeps the active coordinate",
				"∀z:D. ∀x:(num → num). cone_assignment_pull(«C»(z).arity, «inclusion»(z), x, i) = «coordinate»(x)",
				Simp(
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(cone_context.ConeAssignmentPullDef),
					Fwd(active)),
				Basic())
			ultra := arg.Have(
				"The probe system uses an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			filter := arg.Conjuncts(
				arg.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is small",
				"Large sets are closed under intersection",
				"A superset of a large set is large",
				"A set or its complement is large")
			upward := filter[2]

			context := arg.Have(
				"The window is valid on the large set where it extends to E",
				"probe_limit_context(U, K, ν, «C»)",
				By(ultra, extension, probe_limit.ProbeLimitExtensionSource.At(U, K, ν, window, E, inclusion)))

			alphabet := Derive(func(c *Argument) {
				letters := c.Have(
					"At each extension a pulled back assignment chooses a letter of the original alphabet",
					Statement{
						Binders:    "∀z:D.",
						Hypotheses: []string{"cone_extension(K(z), ν(z), «C»(z), E(z), «inclusion»(z))"},
						Conclusion: "∀x:(num → num). x ∈ cone_assignments(E(z)) ⇒ «coordinate»(x) ∈ T.alphabet(i)",
					},
					Derive(func(letter *Argument) {
						z := letter.FixAs[D]()
						extends := letter.Assume()
						x := letter.FixAs[Fun[Nat, Nat]]()
						assignment := letter.Assume()
						letter.Show(
							"Read the same letter on the window assignment",
							By(
								extends,
								assignment,
								active,
								preserved.At(z, x),
								cone_context.ConeExtensionPull.At(
									K.Apply(z),
									letter.TermAs[Fun[A, Real]]("ν(z)"),
									letter.TermAs[ConeContext[A]]("«C»(z)"),
									E.Apply(z),
									letter.TermAs[Fun[Nat, Nat]]("«inclusion»(z)"),
									x),
								WindowTestVariable.At(K.Apply(z), T, i)))
					}))
				c.Show(
					"The extension holds on a large set of indices",
					BySets(
						extension,
						upward,
						letters,
						probe_limit.ProbeLimitExtensionDef.At(U, K, ν, window, E, inclusion)))
			})

			reading := Derive(func(c *Argument) {
				original := GroupPremises(
					system,
					context,
					active,
					leg,
					reads,
					site,
					lower,
					WindowLiteralReading.At(U, K, ν, p, T, d, i, j, a, b, v))
				tapped := c.Conjuncts(
					c.Unfolded(original, term_circuit.LiteralTappedDef),
					"The window sector has positive width",
					"Every additive image is a supplied tap argument on the window")
				transport := Derive(func(transfer *Argument) {
					X := transfer.FixAs[Fun[D, GroupOps[Nat]]]()
					φ := transfer.FixAs[Fun2[D, Fun[Nat, Int], Nat]]()
					additive := transfer.Assume()
					base := tapped[1].At(X, φ)
					fixed := transfer.Have(
						"The additive image depends only on the coordinate fixed by pullback",
						"probe_limit_carry(«C», «inclusion», literal_image(φ, «value»)) = literal_image(φ, «value»)",
						Funext(),
						Simp(Fwd(probe_limit.ProbeLimitCarryDef), Fwd(term_circuit.LiteralImageDef), Fwd(preserved)),
						Basic())
					image := transfer.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("literal_image(φ, «value»)")
					sector := transfer.TermAs[Fun[D, Prod[Real, Real]]]("λz:D. T.sector(i)")
					tap := transfer.TermAs[Fun[D, ConeProbe[A]]](
						"λz:D. probe_tap(K(z), X(z), T.sector(i), depth_site(a))")
					transfer.Show(
						"Transport both properties of the same image",
						SplitConj(
							Case(
								"The image is an argument in the extended context",
								By(
									ultra,
									extension,
									additive,
									base,
									fixed,
									probe_limit.ProbeLimitArgumentCarry.At(U, K, ν, window, E, inclusion, X, sector, image))),
							Case(
								"The extended context supplies the tap at the same depth",
								By(
									system,
									extension,
									additive,
									base,
									fixed,
									probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, window, E, inclusion, tap, image)))))
				})
				c.Show(
					"Keep the sector and carry each additive reading",
					Unfold(term_circuit.LiteralTappedDef),
					SplitConj(
						Case(
							"The sector is unchanged",
							By(tapped[0])),
						Case(
							"Each additive image retains its tap",
							transport)))
			})
			arg.Show(
				"Read the decoded variable in the larger context",
				SplitConj(
					Case(
						"The original alphabet still bounds the variable on a large set",
						alphabet),
					Case(
						"The decoded value is tapped",
						reading)))
		}),
})}
