package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketZeroCost bounds the singleton list cost of a reduced packet tree
// with no markers. Evaluation preserves the leaf coordinates, so the packet
// output supplies the root tap and the frame change costs at most one pitch.
var RawPacketZeroCost = rawPacketZeroCostThm{family.Add(registry.ProofEntry{
	Name: "RawPacketZeroCost",
	Key:  "prop_d42e2e3db036393d",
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
			"∀R:(window_test → real). " +
			"∀f:((num → complex) → num). " +
			"∀h:real. " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num). " +
			"∀β:(num → num → num).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, R)",
			"∀T:window_test. " +
				"    window_test_on(K, Θ, T) ⇒ " +
				"    ultra_equal(«U», window_test_values(V, Z, T), λz:prod(num, num). R(T))",
			"packet_shadow(K, Θ, x, G, δ, μ, B, «frame», «output»)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"L.arity = «m»",
			"L.alphabet = «frame».alphabet",
			"L.sector = «frame».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"window_test_on(K, Θ, L)",
			"B.markers = 0",
			"&0 < «mass»",
			"literal_quotient(batch_structure(K, calibration_batch(G), δ), " +
				"    calibration_batch(G) * nf_degree(K), " +
				"    X, " +
				"    φ, " +
				"    β)",
			"∀u v:(num → complex). " +
				"    u ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
				"    v ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
				"    f(u) = f(v) ⇒ " +
				"    φ(batch_coordinates(K, u)) = φ(batch_coordinates(K, v))",
			"h ≤ calibration_marker_top(G)",
			"term_formed(«U», «inputs», «sector», «leaves», «T»)",
			"term_group(«inputs», «T») = «groups»",
			"term_sector(«sector», «T») = «root»",
			"literal_sector⟨D:prod(num, num)⟩(«sector», «tree») = «root»",
		},
		Conclusion: "probe_limit_system(«U», «field», «ν», «price») ∧ " +
			"probe_limit_context(«U», «field», «ν», «body») ∧ " +
			"(∀l:num. " +
			"    l ∈ «leaves» ⇒ " +
			"    probe_limit_tempered(«U», " +
			"        «field», " +
			"        «ν», " +
			"        «price», " +
			"        «body», " +
			"        «groups», " +
			"        «sector»(l), " +
			"        «labels»(l)) ∧ " +
			"    probe_limit_supplied(«U», " +
			"        «field», " +
			"        «ν», " +
			"        «price», " +
			"        «body», " +
			"        λz:prod(num, num). probe_tap(«field»(z), X, «sector»(l), depth_site(&0)), " +
			"        «labels»(l))) ∧ " +
			"ultra_below(«U», «cost», «budget»)",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "coordinates", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "body", Text: "λz:prod(num, num). window_test_body(«field»(z), L)"},
			{Name: "identity", Text: "λz:prod(num, num). λj:num. j"},
			{Name: "sector", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "tree", Text: "tree_term⟨D:prod(num, num)⟩(calibration_pitch(G), " +
				"    log(&G) ^ 5, " +
				"    window_tree_depth(x))"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
			{Name: "groups", Text: "λz:prod(num, num). X"},
			{Name: "inputs", Text: "λl:num. «groups»"},
			{Name: "T", Text: "literal_reduce(«sector», " +
				"    «groups», " +
				"    λz:prod(num, num). φ, " +
				"    λz:prod(num, num). β, " +
				"    «tree»)"},
			{Name: "leaves", Text: "{l:num | l ≤ window_far_leaves(x)}"},
			{Name: "labels", Text: "λl:num. λz:prod(num, num). λy:(num → num). " +
				"    φ(batch_coordinates(K, batch_apply(calibration_batch(G), μ(l), B.decode(l, y(l)))))"},
			{Name: "endpoint", Text: "λP:(prod(num, num) → " +
				"        num → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λg:(prod(num, num) → num → (num → num) → num). " +
				"λn:num. " +
				"λz:prod(num, num). " +
				"    probe_chain(«field»(z), «body»(z), P(z), g(z), n)"},
			{Name: "chain", Text: "«endpoint»(P, g, n)"},
			{Name: "tap", Text: "λz:prod(num, num). probe_tap(«field»(z), X, «root», depth_site(h))"},
			{Name: "mass", Text: "&calibration_batch(G) * sector_width(«root», {depth_site(&1)})"},
			{Name: "net", Text: "packet_net_cost(R, " +
				"    K, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    1, " +
				"    λα:num. B, " +
				"    1, " +
				"    λj:num. λy:(num → num → complex). f(y(0)), " +
				"    λj:num. h)"},
			{Name: "budget", Text: "λz:prod(num, num). «mass» * («net» + calibration_pitch(G))"},
			{Name: "cost", Text: "term_list_cost(«U», " +
				"    «field», " +
				"    «ν», " +
				"    «price», " +
				"    «body», " +
				"    «inputs», " +
				"    «sector», " +
				"    «labels», " +
				"    λj:num. «T», " +
				"    λz:prod(num, num). λj:num. «tap»(z), " +
				"    1)"},
			{Name: "probe", Text: "λz:prod(num, num). " +
				"    probe_cost(«field»(z), «price»(z), «chain»(z), «tap»(z), r(«T», z))"},
			{Name: "adjoined", Text: "λz:prod(num, num). " +
				"    cone_adjoin(«field»(z), «chain»(z), «frame», «m», «coordinates»)"},
			{Name: "recovered", Text: "λz:prod(num, num). λy:(num → num). " +
				"    f(«output»(λj:num. COND(j < «m», y(j), y(«chain»(z).arity + j - «m»))))"},
			{Name: "attached", Text: "λz:prod(num, num). " +
				"    cone_tap(«field»(z), «adjoined»(z), «recovered»(z), depth_site(h))"},
		},
	}, func(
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
		R *Arrow[WindowTest, Real],
		f *Arrow[Fun[Nat, Complex], Nat],
		h *Expr[Real],
		X *Expr[GroupOps[Nat]],
		φ *Arrow[Fun[Nat, Int], Nat],
		β *Arrow2[Nat, Nat, Nat],
		cost, limits, shadow, rescaled Fact,
		arity, alphabet, sector, legs, tapped, sites, test Fact,
		unmarked, positive, quotient, same, height Fact,
		formed, rootGroup, rootSector, literalSector Fact,
	) {
		type index = Prod[Nat, Nat]
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		S := a.TermAs[WindowSystem[index]]("rescaled_system(V, Z)")
		U := a.TermAs[Set[Set[index]]]("«U»")
		field := a.TermAs[Fun[index, FieldOps[scalar]]]("«field»")
		ν := a.TermAs[Fun2[index, scalar, Real]]("«ν»")
		price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
		system := a.Have(
			"The rescaled window supplies a limit system for probes",
			"probe_limit_system(«U», «field», «ν», «price»)",
			By(
				rescaled,
				tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
				tensor_window.WindowSystemLimit.At(H, p, S)))
		base := a.Conjuncts(
			a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
			"The filter is an ultrafilter",
			"A sequence tends to infinity along it",
			"Tensor functionals exist on a large set")
		context := a.Have(
			"The leaf test is a context on a large set",
			"probe_limit_context(«U», «field», «ν», «body»)",
			By(base[0], base[2], test, WindowTestLimitContext.At(U, field, ν, price, K, Θ, L)))
		inputs := a.Have(
			"Every transformed leaf is tempered and tapped at depth zero",
			Statement{
				Binders:    "∀l:num.",
				Hypotheses: []string{"l ∈ «leaves»"},
				Conclusion: "probe_limit_tempered(«U», " +
					"    «field», " +
					"    «ν», " +
					"    «price», " +
					"    «body», " +
					"    «groups», " +
					"    «sector»(l), " +
					"    «labels»(l)) ∧ " +
					"probe_limit_supplied(«U», " +
					"    «field», " +
					"    «ν», " +
					"    «price», " +
					"    «body», " +
					"    λz:prod(num, num). probe_tap(«field»(z), X, «sector»(l), depth_site(&0)), " +
					"    «labels»(l))",
			},
			By(
				shadow,
				rescaled,
				arity,
				sector,
				legs,
				tapped,
				sites,
				test,
				quotient,
				term_circuit.LiteralQuotientDef.At(
					a.TermAs[Fun3[Nat, Nat, Nat, Int]]("batch_structure(K, calibration_batch(G), δ)"),
					a.TermAs[Nat]("calibration_batch(G) * nf_degree(K)"), X, φ, β),
				At(RawPacketLeafTaps, H, K, Θ, V, Z, x, G, δ, μ, B, p, t, L, X, φ)))

		body := a.TermAs[Fun[index, ConeContext[scalar]]]("«body»")
		families := a.TermAs[Fun2[Nat, index, GroupOps[Nat]]]("«inputs»")
		sectors := a.TermAs[Fun[Nat, Prod[Real, Real]]]("«sector»")
		labels := a.TermAs[Fun3[Nat, index, Fun[Nat, Nat], Nat]]("«labels»")
		leaves := a.TermAs[Set[Nat]]("«leaves»")
		tree := a.TermAs[GateTerm[index]]("«T»")
		P, g, n, r, evaluated := a.Obtain4As[Fun2[index, Nat, ConeProbe[scalar]], Fun3[index, Nat, Fun[Nat, Nat], Nat], Nat, Fun3[GateTerm[index], index, Fun[Nat, Nat], Nat]](
			"Evaluate the tree and identify its list cost with the probe cost at the root",
			"∃P:(prod(num, num) → "+
				"        num → "+
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). "+
				"∃g:(prod(num, num) → num → (num → num) → num). "+
				"∃n:num. "+
				"∃r:(gate_term(prod(num, num)) → prod(num, num) → (num → num) → num). "+
				"    probe_limit_evaluation(«U», «field», «ν», «price», «body», P, g, n) ∧ "+
				"    probe_limit_extension(«U», «field», «ν», «body», «endpoint»(P, g, n), «identity») ∧ "+
				"    term_realized(«U», "+
				"        «field», "+
				"        «ν», "+
				"        «price», "+
				"        «endpoint»(P, g, n), "+
				"        «inputs», "+
				"        «sector», "+
				"        λl:num. probe_limit_carry(«body», «identity», «labels»(l)), "+
				"        r, "+
				"        «T») ∧ "+
				"    probe_limit_tempered(«U», "+
				"        «field», "+
				"        «ν», "+
				"        «price», "+
				"        «endpoint»(P, g, n), "+
				"        «groups», "+
				"        «root», "+
				"        r(«T»)) ∧ "+
				"    probe_limit_supplied(«U», "+
				"        «field», "+
				"        «ν», "+
				"        «price», "+
				"        «endpoint»(P, g, n), "+
				"        λz:prod(num, num). probe_tap(«field»(z), X, «root», depth_site(&0)), "+
				"        r(«T»)) ∧ "+
				"    ultra_equal(«U», "+
				"        «cost», "+
				"        λz:prod(num, num). "+
				"            probe_cost(«field»(z), «price»(z), «endpoint»(P, g, n, z), «tap»(z), r(«T», z)))",
			By(
				system,
				context,
				inputs,
				formed,
				rootGroup,
				rootSector,
				term_circuit.TermSingleTapEvaluation.At(
					U, field, ν, price, body, families, sectors, labels, leaves, tree, a.TermAs[Real]("&0"), h)))
		results := a.Conjuncts(
			evaluated,
			"The attachments form an evaluation",
			"The chain extends the leaf context by the identity",
			"The carried labels realize the reduced tree",
			"The root is tempered",
			"The root inherits the tap at zero",
			"The singleton list and the root probe have the same cost")
		root := a.Conjuncts(
			a.Unfolded(results[3], term_circuit.ProbeLimitTemperedDef),
			"The root sector has positive width",
			"The quotient groups are finite abelian on a large set",
			"The realized root gives a probe argument",
			"Some depth tap supplies the root")
		groups := a.TermAs[Fun[index, GroupOps[Nat]]]("«groups»")
		interval := a.TermAs[Prod[Real, Real]]("«root»")
		probe := a.Have(
			"The tap at height h is a valid probe on the root sector",
			"probe_limit_on(«U», «field», «ν», «groups», λz:prod(num, num). «root», «tap»)",
			By(
				system,
				root[1],
				root[0],
				term_circuit.ProbeLimitDepthTapOn.At(U, field, ν, price, groups, interval, h)))
		prefix := a.Have(
			"Every attachment preserves the original leaf alphabets and sectors",
			"∀z:prod(num, num). "+
				"    «m» ≤ «chain»(z).arity ∧ "+
				"    (∀j:num. "+
				"        j < «m» ⇒ "+
				"        «chain»(z).alphabet(j) = «frame».alphabet(j) ∧ «chain»(z).sector(j) = «frame».sector(j))",
			Derive(func(b *Argument) {
				b.FixAs[index]("z")
				F := b.TermAs[FieldOps[scalar]]("«field»(z)")
				C := b.TermAs[ConeContext[scalar]]("«body»(z)")
				probes := b.TermAs[Fun[Nat, ConeProbe[scalar]]]("P(z)")
				arguments := b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("g(z)")
				b.Show(
					"The initial variables have the fields of the leaf test",
					By(
						arity,
						alphabet,
						sector,
						term_circuit.ProbeChainPrefix.At(F, C, probes, arguments, n),
						window_product_formula.WindowTestBodyDef.At(F, L)))
			}))
		chain := a.TermAs[Fun[index, ConeContext[scalar]]]("«chain»")
		supply := a.Have(
			"Reading the packet output supplies the carried root",
			"probe_limit_supplied(«U», "+
				"    «field», "+
				"    «ν», "+
				"    «price», "+
				"    «attached», "+
				"    «tap», "+
				"    probe_limit_carry(«chain», «identity», r(«T»)))",
			By(
				shadow,
				rescaled,
				arity,
				alphabet,
				sector,
				legs,
				tapped,
				sites,
				results[1],
				prefix,
				quotient,
				same,
				height,
				literalSector,
				root[0],
				formed,
				results[2],
				root[2],
				RawPacketEvaluationReadback.At(H, K, Θ, V, Z, x, G, δ, μ, B, p, t, L, chain, f, h, X, φ, β, r)))
		intervals := a.TermAs[Fun[index, Prod[Real, Real]]]("λz:prod(num, num). «root»")
		tap := a.TermAs[Fun[index, ConeProbe[scalar]]]("«tap»")
		argument := a.TermAs[Fun2[index, Fun[Nat, Nat], Nat]]("r(«T»)")
		bound := a.Have(
			"The root probe costs at most the net charge plus one pitch in units of root mass",
			"ultra_below(«U», «probe», «budget»)",
			By(
				cost,
				rescaled,
				limits,
				shadow,
				unmarked,
				positive,
				test,
				arity,
				alphabet,
				sector,
				legs,
				tapped,
				sites,
				results[0],
				probe,
				root[2],
				supply,
				RawPacketEvaluationProbeBound.At(
					H, K, Θ, V, R, Z, x, G, δ, μ, B, f, h, L, P, g, n, p, t, groups, intervals, tap, argument)))
		a.Show(
			"Keep the leaf taps and transfer the root bound to the singleton list",
			By(
				system,
				context,
				inputs,
				base[0],
				results[5],
				bound,
				probe_limit.UltraEqualBelow.At(
					U,
					a.TermAs[Fun[index, Real]]("«cost»"),
					a.TermAs[Fun[index, Real]]("«probe»"),
					a.TermAs[Fun[index, Real]]("«budget»"))))
	}),
})}
