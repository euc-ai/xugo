package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// PacketRaisedShadow realizes the packet output on the frame with the leaf
// taps raised to depth h. Read the leaves in a separate test, adjoin the
// frame at unit scale and move the leaf legs behind the frame's own legs.
var PacketRaisedShadow = packetRaisedShadowThm{family.Add(registry.ProofEntry{
	Name: "PacketRaisedShadow",
	Key:  "prop_cafd00d02dbf4c8",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"∀F:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀h:real.",
		Hypotheses: []string{
			"packet_shadow(E, Θ, x, G, δ, μ, P, F, w)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"probe_limit_system(«U», «K», «ν», «price»)",
			"&0 ≤ h",
			"probe_limit_context(«U», «K», «ν», «D»)",
		},
		Conclusion: "literal_shadow(«U», " +
			"    «K», " +
			"    «ν», " +
			"    «price», " +
			"    «D», " +
			"    batch_structure(E, calibration_batch(G), δ), " +
			"    «d», " +
			"    «leaf», " +
			"    «v», " +
			"    «tree», " +
			"    «out», " +
			"    calibration_marker_top(G))",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "K", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "read", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "D", Text: "λz:prod(num, num). " +
				"    window_test_body(«K»(z), window_test_taps(F, «m», «read», λj:num. h))"},
			{Name: "d", Text: "calibration_batch(G) * nf_degree(E)"},
			{Name: "leaf", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "v", Text: "λl:num. λz:prod(num, num). λy:(num → num). " +
				"    batch_coordinates(E, " +
				"        batch_apply(calibration_batch(G), μ(l), P.decode(l, COND(l < «m», y(l), 0))))"},
			{Name: "tree", Text: "tree_term(calibration_pitch(G), log(&G) ^ 5, window_tree_depth(x))"},
			{Name: "out", Text: "λz:prod(num, num). λy:(num → num). batch_coordinates(E, w(y))"},
			{Name: "C", Text: "λT:window_test. λz:prod(num, num). window_test_body(«K»(z), T)"},
			{Name: "adjoined", Text: "λT:window_test. λz:prod(num, num). " +
				"    cone_adjoin(«K»(z), «C»(T, z), window_test_scale(&1, F), «m», «read»)"},
			{Name: "fields", Text: "{z:prod(num, num) | field_on(«K»(z))}"},
			{Name: "good", Text: "{z:prod(num, num) | cone_context_on(«K»(z), «ν»(z), «D»(z))}"},
			{Name: "extended", Text: "λT:window_test. " +
				"    {z:prod(num, num) | cone_extension(«K»(z), «ν»(z), «adjoined»(T, z), «D»(z), λi:num. i)}"},
			{Name: "input", Text: "λT:window_test. λz:prod(num, num). λy:(num → num). λk:num. " +
				"    COND(k < «C»(T, z).arity, y(k), 0)"},
			{Name: "joined", Text: "λT:window_test. λz:prod(num, num). λy:(num → num). λi:num. " +
				"    COND(i ≤ window_far_leaves(x), «input»(T, z, y, i), y(«C»(T, z).arity + i - «m»))"},
			{Name: "letters", Text: "λT:window_test. λi:num. " +
				"    {z:prod(num, num) | ∀y:(num → num). y ∈ cone_assignments(«C»(T, z)) ⇒ y(i) ∈ P.letters(i)}"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			P *Expr[TreePacket],
			F *Expr[WindowTest],
			w *Arrow2[Fun[Nat, Nat], Nat, Complex],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[Nat]],
			h *Expr[Real],

			shadow, rescaled, system, nonnegative, raised Fact,
		) {
			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			U := a.TermAs[Set[Set[index]]]("«U»")
			K := a.TermAs[Fun[index, FieldOps[scalar]]]("«K»")
			ν := a.TermAs[Fun2[index, scalar, Real]]("«ν»")
			price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
			m := a.TermAs[Nat]("«m»")
			leafData := a.Have(
				"The frame contains the leaf variables with their packet alphabets and sectors",
				"window_test_on(E, Θ, F) ∧ "+
					"«m» ≤ F.arity ∧ "+
					"(∀l:num. l ≤ window_far_leaves(x) ⇒ F.alphabet(l) = P.letters(l) ∧ F.sector(l) = «leaf»(l))",
				By(a.Unfolded(shadow, PacketShadowDef)))
			frameData := a.Conjuncts(
				leafData,
				"The frame is admissible",
				"Every leaf has a coordinate",
				"The leaf coordinates retain their alphabets and sectors")
			frame, within, leaves := frameData[0], frameData[1], frameData[2]
			conditions := testConditions(a, frame)
			variables, plane, separate := conditions[0], conditions[1], conditions[2]
			initial := a.Have(
				"The leaf coordinates inherit admissible alphabets and sectors from the frame",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < «m»"},
					Conclusion: "finite(F.alphabet(i)) ∧ " +
						"F.alphabet(i) ≠ ∅ ∧ " +
						"fst(F.sector(i)) < snd(F.sector(i)) ∧ " +
						"fst(F.sector(i)) ∈ Θ ∧ " +
						"snd(F.sector(i)) ∈ Θ",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					active := b.Assume()
					member := b.Have(
						"The coordinate belongs to the frame",
						"i < F.arity",
						ByArith(active, within))
					b.Show(
						"Use the frame conditions there",
						By(member, variables.At(i)))
				}))
			L, leafTest := a.UnpackAs[WindowTest](
				GroupPremises(initial, WindowLeafTestOn.At(E, Θ, F, m, h)), "L")
			data := a.Conjuncts(
				leafTest,
				"An admissible leaf test",
				"One variable per leaf",
				"The same alphabets as the frame",
				"The same sectors as the frame",
				"One leg per leaf",
				"Each leg reads its coordinate",
				"All these legs are at depth h",
				"No masks",
				"No windows")
			test, arity, alphabet, sectors := data[0], data[1], data[2], data[3]
			legs, reading, vertical := data[4], data[5], data[6]

			ultra := ultrafilter.UltraOnDef.At(U)
			overFields := a.Have(
				"Every index carrying a tensor functional has a field",
				"{z:prod(num, num) | tensor_functional(«K»(z), «ν»(z), «price»(z))} ⊆ «fields»",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"The valuation of a tensor functional is defined over a field",
						"∀z:prod(num, num). tensor_functional(«K»(z), «ν»(z), «price»(z)) ⇒ field_on(«K»(z))",
						Derive(func(c *Argument) {
							c.FixAs[index]("z")
							functional := c.Assume()
							c.Do(By(
								ultrametric_log_abs.LogAbsField.Read(tensor_functional.TensorFunctionalValuation.Read(functional))))
						}))
					b.Do(BySets(pointwise))
				}))
			fields := a.Have(
				"The field indices form a large set",
				"«fields» ∈ «U»",
				By(overFields, system, probe_limit.ProbeLimitSystemDef, ultra))
			valid := a.Have(
				"The leaf test gives a context over each of these fields",
				"«fields» ⊆ {z:prod(num, num) | cone_context_on(«K»(z), «ν»(z), «C»(L, z))}",
				BySets(test, WindowTestBodyOn))
			context := a.Have(
				"The leaf test gives a context in the probe limit",
				"probe_limit_context(«U», «K», «ν», «C»(L))",
				Simp(Fwd(probe_limit.ProbeLimitContextDef)),
				By(fields, valid, system, probe_limit.ProbeLimitSystemDef, ultra))

			tapped := a.Have(
				"Every leaf supplies a packet letter and its decoded value is tapped at the origin",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l ≤ window_far_leaves(x)"},
					Conclusion: "«letters»(L, l) ∈ «U» ∧ " +
						"literal_tapped(«U», " +
						"    «K», " +
						"    «ν», " +
						"    «price», " +
						"    «C»(L), " +
						"    «d», " +
						"    «leaf»(l), " +
						"    λz:prod(num, num). λy:(num → num). batch_coordinates(E, P.decode(l, y(l))), " +
						"    &0)",
				},
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					leaf := b.Assume()
					active := b.Have(
						"The leaf has both a variable and a leg",
						"l < L.arity ∧ l < L.legs",
						ByArith(leaf, arity, legs))
					agree := b.Have(
						"The alphabet and sector at l are those of the packet",
						"L.alphabet(l) = P.letters(l) ∧ L.sector(l) = «leaf»(l)",
						Simp(Fwd(alphabet), Fwd(sectors)),
						By(leaf, leaves.At(l)))
					match := b.Conjuncts(
						agree,
						"The packet alphabet",
						"The leaf sector")
					b.Do(SplitConj(
						Case(
							"Assignments choose a letter in the packet alphabet",
							Derive(func(c *Argument) {
								rangeOnFields := c.Have(
									"The coordinate of an assignment lies in the corresponding alphabet",
									"«fields» ⊆ «letters»(L, l)",
									match[0].RwRev(),
									BySets(active, WindowTestVariable))
								c.Do(By(fields, rangeOnFields, system, probe_limit.ProbeLimitSystemDef, ultra))
							})),
						Case(
							"Read the decoded coordinate at depth zero using its leg at depth h",
							match[1].RwRev(),
							By(
								system,
								context,
								active,
								reading,
								vertical,
								nonnegative,
								WindowLiteralReading.At(
									U,
									K,
									ν,
									price,
									L,
									b.TermAs[Nat]("«d»"),
									l,
									l,
									b.TermAs[Real]("&0"),
									h,
									b.TermAs[Fun2[Nat, Nat, Int]]("λu:num. batch_coordinates(E, P.decode(l, u))"))))))
				}))

			count := a.Have(
				"The leaf context uses exactly the first m variables",
				"∀z:prod(num, num). «C»(L, z).arity = «m»",
				Simp(Fwd(window_product_formula.WindowTestBodyDef)),
				By(arity))
			joined := a.Have(
				"The leaf prefix and the remaining coordinates recover the original assignment",
				"∀z:prod(num, num). ∀y:(num → num). «joined»(L, z, y) = y",
				Funext(),
				Simp(Fwd(count)),
				ByArith())
			adjoined := a.Have(
				"Adjoin the original frame to the leaf test at unit scale",
				"literal_shadow(«U», "+
					"    «K», "+
					"    «ν», "+
					"    «price», "+
					"    «adjoined»(L), "+
					"    batch_structure(E, calibration_batch(G), δ), "+
					"    «d», "+
					"    «leaf», "+
					"    λl:num. λz:prod(num, num). λy:(num → num). "+
					"        batch_coordinates(E, "+
					"            batch_apply(calibration_batch(G), μ(l), P.decode(l, «input»(L, z, y, l)))), "+
					"    «tree», "+
					"    λz:prod(num, num). λy:(num → num). batch_coordinates(E, w(«joined»(L, z, y))), "+
					"    &1 * calibration_marker_top(G))",
				By(
					shadow,
					rescaled,
					context,
					tapped,
					tensor_window.WindowContextDef,
					real_order_ring.ZeroLessThanOne,
					PacketShadowAdjoin.At(
						E,
						Θ,
						x,
						G,
						δ,
						μ,
						P,
						F,
						w,
						H,
						p,
						t,
						V,
						Z,
						a.TermAs[Fun[index, ConeContext[scalar]]]("«C»(L)"),
						a.TermAs[Fun3[index, Nat, Fun[Nat, Nat], Nat]]("λz:prod(num, num). «read»"),
						a.TermAs[Real]("&1"))))
			realized := a.Simplified(adjoined, Fwd(joined), Fwd(count), Fwd(real_construction.MulLeftId))

			extends := a.Have(
				"Moving the leaf legs behind the frame preserves all variable indices",
				"«fields» ∩ «good» ⊆ «extended»(L)",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"Apply the leg permutation over each field where the raised test is a context",
						Statement{
							Binders:    "∀z:prod(num, num).",
							Hypotheses: []string{"field_on(«K»(z))", "cone_context_on(«K»(z), «ν»(z), «D»(z))"},
							Conclusion: "cone_extension(«K»(z), «ν»(z), «adjoined»(L, z), «D»(z), λi:num. i)",
						},
						Derive(func(c *Argument) {
							c.FixAs[index]("z")
							atIndex := c.Assume()
							c.Do(By(
								atIndex,
								variables,
								plane,
								separate,
								within,
								arity,
								alphabet,
								sectors,
								legs,
								reading,
								vertical,
								WindowLeafAdjoinExtension.At(
									c.TermAs[FieldOps[scalar]]("«K»(z)"), c.TermAs[Fun[scalar, Real]]("«ν»(z)"), E, Θ, F, L, m, h)))
						}))
					b.Do(BySets(pointwise))
				}))
			extension := a.Have(
				"The identity therefore gives an extension in the probe limit",
				"probe_limit_extension(«U», «K», «ν», «adjoined»(L), «D», λz:prod(num, num). λi:num. i)",
				Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
				Derive(func(b *Argument) {
					common := b.Have(
						"The field and context conditions hold together on a large set",
						"«fields» ∩ «good» ∈ «U»",
						By(
							fields,
							raised,
							system,
							probe_limit.ProbeLimitContextDef,
							probe_limit.ProbeLimitSystemDef,
							ultra))
					b.Do(By(common, extends, system, probe_limit.ProbeLimitSystemDef, ultra))
				}))
			sameArity := a.Have(
				"Both arrangements have the arity of the original frame at every index",
				"∀z:prod(num, num). «D»(z).arity = «adjoined»(L, z).arity",
				Simp(
					Fwd(ConeAdjoinDef),
					Fwd(WindowTestTapsDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(window_product_formula.WindowTestScaleDef),
					Fwd(window_product_formula.WindowTestMoveDef)),
				ByArith(within, arity))
			a.Show(
				"Transfer the shadow without changing the padded inputs or the output",
				By(system, realized, extension, sameArity, term_circuit.LiteralShadowExtension))
		}),
})}
