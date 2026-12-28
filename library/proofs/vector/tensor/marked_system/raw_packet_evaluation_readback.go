package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketEvaluationReadback recovers the reduced tree root from a tap of
// the packet output. The leaf variables keep their indices through both
// extensions, and equal output labels determine the same quotient class.
var RawPacketEvaluationReadback = rawPacketEvaluationReadbackThm{family.Add(registry.ProofEntry{
	Name: "RawPacketEvaluationReadback",
	Key:  "prop_6e870b08f6c8de50",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀L:window_test. " +
			"∀C:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f:((num → complex) → num). " +
			"∀h:real. " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num). " +
			"∀β:(num → num → num). " +
			"∀r:(gate_term(prod(num, num)) → prod(num, num) → (num → num) → num).",
		Hypotheses: []string{
			"packet_shadow(K, Θ, x, G, δ, μ, B, «F», «w»)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"L.arity = «m»",
			"L.alphabet = «F».alphabet",
			"L.sector = «F».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"probe_limit_extension(«U», «field», «ν», «body», C, «identity»)",
			"∀z:prod(num, num). «m» ≤ C(z).arity",
			"∀z:prod(num, num). ∀j:num. " +
				"    j < «m» ⇒ C(z).alphabet(j) = «F».alphabet(j) ∧ C(z).sector(j) = «F».sector(j)",
			"literal_quotient(«γ», «d», X, φ, β)",
			"∀u v:(num → complex). " +
				"    u ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
				"    v ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
				"    f(u) = f(v) ⇒ " +
				"    φ(batch_coordinates(K, u)) = φ(batch_coordinates(K, v))",
			"h ≤ calibration_marker_top(G)",
			"«literal» = «root»",
			"fst(«root») < snd(«root»)",
			"term_formed(«U», λl:num. «groups», «sector», «leaves», «T»)",
			"term_realized(«U», " +
				"    «field», " +
				"    «ν», " +
				"    «price», " +
				"    C, " +
				"    λl:num. «groups», " +
				"    «sector», " +
				"    λl:num. " +
				"        probe_limit_carry(«body», " +
				"            «identity», " +
				"            λz:prod(num, num). λy:(num → num). φ(«v»(l, z, y(l)))), " +
				"    r, " +
				"    «T»)",
			"probe_limit_argument(«U», C, «groups», λz:prod(num, num). «root», r(«T»))",
		},
		Conclusion: "probe_limit_supplied(«U», " +
			"    «field», " +
			"    «ν», " +
			"    «price», " +
			"    «tap», " +
			"    λz:prod(num, num). probe_tap(«field»(z), X, «root», depth_site(h)), " +
			"    probe_limit_carry(C, «identity», r(«T»)))",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "F", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "w", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "coordinates", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "body", Text: "λz:prod(num, num). window_test_body(«field»(z), L)"},
			{Name: "identity", Text: "λz:prod(num, num). λj:num. j"},
			{Name: "d", Text: "calibration_batch(G) * nf_degree(K)"},
			{Name: "sector", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "tree", Text: "tree_term⟨D:prod(num, num)⟩(calibration_pitch(G), " +
				"    log(&G) ^ 5, " +
				"    window_tree_depth(x))"},
			{Name: "γ", Text: "batch_structure(K, calibration_batch(G), δ)"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
			{Name: "literal", Text: "literal_sector⟨D:prod(num, num)⟩(«sector», «tree»)"},
			{Name: "groups", Text: "λz:prod(num, num). X"},
			{Name: "classes", Text: "λz:prod(num, num). φ"},
			{Name: "products", Text: "λz:prod(num, num). β"},
			{Name: "T", Text: "literal_reduce(«sector», «groups», «classes», «products», «tree»)"},
			{Name: "leaves", Text: "{l:num | l ≤ window_far_leaves(x)}"},
			{Name: "v", Text: "λl:num. λz:prod(num, num). λj:num. " +
				"    batch_coordinates(K, batch_apply(calibration_batch(G), μ(l), B.decode(l, j)))"},
			{Name: "window", Text: "λz:prod(num, num). λy:(num → num). λj:num. " +
				"    COND(j < «m», y(j), y(C(z).arity + j - «m»))"},
			{Name: "recovered", Text: "λz:prod(num, num). λy:(num → num). f(«w»(«window»(z, y)))"},
			{Name: "adjoined", Text: "λz:prod(num, num). " +
				"    cone_adjoin(«field»(z), C(z), «F», «m», «coordinates»)"},
			{Name: "tap", Text: "λz:prod(num, num). " +
				"    cone_tap(«field»(z), «adjoined»(z), «recovered»(z), depth_site(h))"},
			{Name: "result", Text: "λz:prod(num, num). λy:(num → num). " +
				"    batch_coordinates(K, «w»(«window»(z, y)))"},
			{Name: "padded", Text: "λl:num. λz:prod(num, num). λy:(num → num). " +
				"    «v»(l, z, COND(l < C(z).arity, y(l), 0))"},
			{Name: "functionals", Text: "{z:prod(num, num) | " +
				"    tensor_functional(«field»(z), «ν»(z), «price»(z))}"},
			{Name: "sources", Text: "{z:prod(num, num) | cone_context_on(«field»(z), «ν»(z), C(z))}"},
			{Name: "frames", Text: "{z:prod(num, num) | " +
				"    cone_context_on(«field»(z), «ν»(z), window_test_body(«field»(z), «F»))}"},
			{Name: "extensions", Text: "{z:prod(num, num) | " +
				"    cone_context_on(«field»(z), «ν»(z), «adjoined»(z)) ∧ " +
				"    cone_extension(«field»(z), «ν»(z), C(z), «tap»(z), λj:num. j)}"},
			{Name: "labels", Text: "{z:prod(num, num) | " +
				"    cone_type(«adjoined»(z), «root», «recovered»(z)) ∧ " +
				"    (∀u v:(num → num). " +
				"        u ∈ cone_assignments(«adjoined»(z)) ∧ " +
				"        v ∈ cone_assignments(«adjoined»(z)) ∧ " +
				"        «recovered»(z, u) = «recovered»(z, v) ⇒ " +
				"        φ(«result»(z, u)) = φ(«result»(z, v)))}"},
		},
	},
		func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[Nat]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			L *Expr[WindowTest],
			C *Arrow[Prod[Nat, Nat], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			f *Arrow[Fun[Nat, Complex], Nat],
			h *Expr[Real],
			X *Expr[GroupOps[Nat]],
			φ *Arrow[Fun[Nat, Int], Nat],
			β *Arrow2[Nat, Nat, Nat],
			r *Expr[Fun3[GateTerm[Prod[Nat, Nat]], Prod[Nat, Nat], Fun[Nat, Nat], Nat]],
			shadow, rescaled, arity, alphabet, sector, legs, tapped, sites Fact,
			extension, room, prefix, quotient, determines, height, root, width Fact,
			formed, realized, argument Fact,
		) {
			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			S := a.TermAs[WindowSystem[index]]("rescaled_system(V, Z)")
			system := a.Have(
				"Rescaling gives a limit system for probes",
				"probe_limit_system(«U», «field», «ν», «price»)",
				By(
					rescaled,
					tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
					tensor_window.WindowSystemLimit.At(H, p, S)))
			base := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The filter is an ultrafilter",
				"A sequence tends to infinity along the filter",
				"The tensor functionals are defined on a large set")
			valid := base[2]
			filter := a.Conjuncts(
				a.Unfolded(base[0], ultrafilter.UltraOnDef),
				"The empty set is small",
				"Intersections of large sets are large",
				"Supersets of large sets are large",
				"Either a set or its complement is large")
			meet, upward := filter[1], filter[2]

			U := a.TermAs[Set[Set[index]]]("«U»")
			field := a.TermAs[Fun[index, FieldOps[scalar]]]("«field»")
			ν := a.TermAs[Fun2[index, scalar, Real]]("«ν»")
			price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
			frame := a.TermAs[WindowTest]("«F»")
			output := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("«w»")
			m := a.TermAs[Nat]("«m»")
			body := a.TermAs[Fun[index, ConeContext[scalar]]]("«body»")
			identity := a.TermAs[Fun2[index, Nat, Nat]]("«identity»")
			frameData := a.Have(
				"The packet frame is a test with room for the leaf prefix",
				"window_test_on(K, Θ, «F») ∧ «m» ≤ «F».arity",
				By(shadow, PacketShadowDef.At(K, Θ, x, G, δ, μ, B, frame, output)))
			contexts := a.Have(
				"Both the extension of the leaf test and the frame give limit contexts",
				"probe_limit_context(«U», «field», «ν», C) ∧ "+
					"probe_limit_context(«U», «field», «ν», λz:prod(num, num). window_test_body(«field»(z), «F»))",
				By(
					base[0],
					valid,
					extension,
					frameData,
					probe_limit.ProbeLimitExtensionTarget.At(U, field, ν, body, C, identity),
					WindowTestLimitContext.At(U, field, ν, price, K, Θ, frame)))

			joint := a.Have(
				"Where both contexts and the functional are defined, "+
					"adjoining and tapping preserve the variables of C",
				"«functionals» ∩ «sources» ∩ «frames» ⊆ «extensions»",
				Derive(func(b *Argument) {
					point := b.Have(
						"The shared prefix lets the frame use the first m coordinates of C",
						Statement{
							Binders: "∀z:prod(num, num).",
							Hypotheses: []string{
								"tensor_functional(«field»(z), «ν»(z), «price»(z))",
								"cone_context_on(«field»(z), «ν»(z), C(z))",
								"cone_context_on(«field»(z), «ν»(z), window_test_body(«field»(z), «F»))",
							},
							Conclusion: "cone_context_on(«field»(z), «ν»(z), «adjoined»(z)) ∧ " +
								"cone_extension(«field»(z), «ν»(z), C(z), «tap»(z), λj:num. j)",
						},
						Derive(func(c *Argument) {
							z := c.FixAs[index]("z")
							data := c.Assume()
							c.Show(
								"Adjoin the remaining variables and tap the recovered label",
								By(
									data,
									frameData,
									room,
									prefix,
									tensor_functional.TensorFunctionalValuation,
									ConeAdjoinTapExtension.At(
										c.TermAs[FieldOps[scalar]]("«field»(z)"),
										c.TermAs[Fun[scalar, Real]]("«ν»(z)"),
										C.Apply(z),
										frame,
										m,
										c.TermAs[Fun[Fun[Nat, Nat], Nat]]("«recovered»(z)"),
										h)))
						}))
					b.Show(
						"Apply the extension at every index of the intersection",
						BySets(point))
				}))
			frameBody := a.TermAs[Fun[index, ConeContext[scalar]]](
				"λz:prod(num, num). window_test_body(«field»(z), «F»)")
			large := a.Have(
				"The extension holds on a large set",
				"«extensions» ∈ «U»",
				By(
					upward,
					meet,
					valid,
					contexts,
					joint,
					probe_limit.ProbeLimitContextDef.At(U, field, ν, C),
					probe_limit.ProbeLimitContextDef.At(U, field, ν, frameBody)))
			joined := a.Have(
				"The adjoined frame defines a limit context and the tap extends C by the identity",
				"probe_limit_context(«U», «field», «ν», «adjoined») ∧ "+
					"probe_limit_extension(«U», «field», «ν», C, «tap», «identity»)",
				Simp(Fwd(probe_limit.ProbeLimitContextDef), Fwd(probe_limit.ProbeLimitExtensionDef)),
				BySets(upward, large))

			labels := a.Have(
				"The recovered label determines the quotient class of the output in the limit",
				"«labels» ∈ «U»",
				Derive(func(b *Argument) {
					point := b.Have(
						"At every index the output label has root sector and separates distinct classes",
						"∀z:prod(num, num). "+
							"    cone_type(«adjoined»(z), «root», «recovered»(z)) ∧ "+
							"    (∀u v:(num → num). "+
							"        u ∈ cone_assignments(«adjoined»(z)) ∧ "+
							"        v ∈ cone_assignments(«adjoined»(z)) ∧ "+
							"        «recovered»(z, u) = «recovered»(z, v) ⇒ "+
							"        φ(«result»(z, u)) = φ(«result»(z, v)))",
						Derive(func(c *Argument) {
							z := c.FixAs[index]("z")
							c.Show(
								"Recover the packet output along the common leaf prefix",
								By(
									shadow,
									room,
									prefix,
									determines,
									RawPacketAdjoinLabel.At(
										c.TermAs[FieldOps[scalar]]("«field»(z)"), C.Apply(z), K, Θ, x, G, δ, μ, B, frame, output, m, f, φ)))
						}))
					included := b.Have(
						"In particular the label works wherever the functional is defined",
						"«functionals» ⊆ «labels»",
						BySets(point))
					b.Show(
						"The label condition holds on a superset of a large set",
						By(
							upward.At(b.TermAs[Set[index]]("«functionals»"), b.TermAs[Set[index]]("«labels»")),
							valid,
							included))
				}))
			quotients := a.Have(
				"The same quotient works at every index",
				"{z:prod(num, num) | literal_quotient(«γ», «d», X, φ, β)} ∈ «U»",
				BySets(upward, valid, quotient))
			sizes := a.Have(
				"The active leaves lie in the original prefix, which both extensions retain",
				"(∀z:prod(num, num). «body»(z).arity ≤ C(z).arity ∧ C(z).arity ≤ «adjoined»(z).arity) ∧ "+
					"(∀l:num. ∀z:prod(num, num). l ∈ «leaves» ⇒ l < «body»(z).arity)",
				Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(ConeAdjoinDef)),
				ByArith(arity, room))
			literal := a.Have(
				"The padded inputs have the packet output as their literal shadow",
				"literal_shadow(«U», "+
					"    «field», "+
					"    «ν», "+
					"    «price», "+
					"    «adjoined», "+
					"    «γ», "+
					"    «d», "+
					"    «sector», "+
					"    «padded», "+
					"    «tree», "+
					"    «result», "+
					"    calibration_marker_top(G))",
				By(
					shadow,
					rescaled,
					arity,
					alphabet,
					sector,
					legs,
					tapped,
					sites,
					extension,
					room,
					RawLeafExtensionShadow.At(H, K, Θ, V, Z, x, G, δ, μ, B, p, t, L, C)))

			adjoined := a.TermAs[Fun[index, ConeContext[scalar]]]("«adjoined»")
			γ := a.TermAs[Fun3[Nat, Nat, Nat, Int]]("«γ»")
			d := a.TermAs[Nat]("«d»")
			sectors := a.TermAs[Fun[Nat, Prod[Real, Real]]]("«sector»")
			v := a.TermAs[Fun[Nat, Fun3[index, Nat, Nat, Int]]]("«v»")
			tree := a.TermAs[term_circuit.LiteralTerm[index]]("«tree»")
			result := a.TermAs[Fun3[index, Fun[Nat, Nat], Nat, Int]]("«result»")
			top := a.TermAs[Real]("calibration_marker_top(G)")
			groups := a.TermAs[Fun[index, GroupOps[Nat]]]("«groups»")
			classes := a.TermAs[Fun2[index, Fun[Nat, Int], Nat]]("«classes»")
			products := a.TermAs[Fun3[index, Nat, Nat, Nat]]("«products»")
			recovered := a.TermAs[Fun2[index, Fun[Nat, Nat], Nat]]("«recovered»")
			leaves := a.TermAs[Set[Nat]]("«leaves»")
			a.Show(
				"Read the carried root from the label at height h",
				Simp(Rev(root)),
				By(
					system,
					joined,
					sizes,
					literal,
					quotients,
					a.Simplified(labels, Rev(root)),
					formed,
					realized,
					a.Simplified(width, Rev(root)),
					a.Simplified(argument, Rev(root)),
					height,
					term_circuit.LiteralShadowPrefixReadback.At(
						U,
						field,
						ν,
						price,
						body,
						C,
						adjoined,
						γ,
						d,
						sectors,
						v,
						tree,
						result,
						top,
						groups,
						classes,
						products,
						recovered,
						leaves,
						r,
						h)))
		}),
})}
