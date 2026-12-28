package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketZeroComparison realizes the literal quotient of a raw packet's
// label at scale zero: past one threshold the rescaled system of the
// zero-scale cost, the leaf test of the packet's frame and the quotient of
// the label form a zero-scale realization whose cost bound is the root mass
// times the packet net cost at depth h plus one pitch; the packet has no
// markers and the root mass is positive.
var RawPacketZeroComparison = rawPacketZeroComparisonThm{family.Add(registry.ProofEntry{
	Name: "RawPacketZeroComparison",
	Key:  "prop_67a1fb89202c24b0",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀x:real.",
		Hypotheses: []string{"nf_galois(K)"},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀R:(window_test → real). " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀q d a₁ a₂ n:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀h:real. " +
			"∀f:((num → complex) → num). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, K, Θ, V, R) ∧ " +
			"    batch_ring_on(K, Θ, x, G, δ, μ) ∧ " +
			"    digit_frame(K, x, G, F, q, d, a₁, a₂, δ) ∧ " +
			"    tree_packet_on(K, x, G, B) ∧ " +
			"    packet_raw(K, x, G, q, d, «M»(F, q, a₁, a₂, n), μ, B) ∧ " +
			"    h ≤ calibration_marker_top(G) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ «batches»(G) ∧ w ∈ «batches»(G) ⇒ " +
			"        (f(v) = f(w) ⇔ " +
			"            (λi:num. v(i) - w(i)) ∈ " +
			"            digit_lattice(K, " +
			"                calibration_batch(G), " +
			"                raw_digits(K, G, q, d, «M»(F, q, a₁, a₂, n))))) ⇒ " +
			"    ∃t:(num → real). " +
			"    ∃Z:(num → window_system(num)). " +
			"    ∃L:window_test. " +
			"    ∃X:group_ops(num). " +
			"    ∃φ:((num → int) → num). " +
			"    ∃β:(num → num → num). " +
			"        zero_scale_realization(H, " +
			"            K, " +
			"            Θ, " +
			"            V, " +
			"            R, " +
			"            x, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            B, " +
			"            t, " +
			"            Z, " +
			"            L, " +
			"            X, " +
			"            φ, " +
			"            β, " +
			"            f, " +
			"            h, " +
			"            «budget»(R, Θ, G, δ, μ, B, h, f)) ∧ " +
			"        B.markers = 0 ∧ " +
			"        &0 < (&calibration_batch(G) * sector_width(«root»(G), {depth_site(&1)}))",
		Abbrev: Abbrev{
			{Name: "frame", Text: "λΘ:set(real). " +
				"λG:num. " +
				"λδ:complex. " +
				"λμ:(num → num → num → complex). " +
				"λB:tree_packet. " +
				"    packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "M", Text: "λF:set(num). λq a₁ a₂ n:num. raw_modulus(x, F, q, a₁, a₂, n)"},
			{Name: "batches", Text: "λG:num. batch_vectors(K, calibration_batch(G))"},
			{Name: "dim", Text: "λG:num. calibration_batch(G) * nf_degree(K)"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "root", Text: "λG:num. root_sector(calibration_pitch(G))"},
			{Name: "leaf", Text: "λG:num. leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "tree", Text: "λG:num. tree_term(calibration_pitch(G), log(&G) ^ 5, window_tree_depth(x))"},
			{Name: "U", Text: "λV:set(set(num)). λZ:(num → window_system(num)). rescaled_system(V, Z).filter"},
			{Name: "groups", Text: "λX:group_ops(num). λz:prod(num, num). X"},
			{Name: "maps", Text: "λφ:((num → int) → num). λz:prod(num, num). φ"},
			{Name: "gates", Text: "λβ:(num → num → num). λz:prod(num, num). β"},
			{Name: "inputs", Text: "λX:group_ops(num). λl:num. «groups»(X)"},
			{Name: "reduced", Text: "λG:num. " +
				"λX:group_ops(num). " +
				"λφ:((num → int) → num). " +
				"λβ:(num → num → num). " +
				"    literal_reduce(«leaf»(G), «groups»(X), «maps»(φ), «gates»(β), «tree»(G))"},
			{Name: "budget", Text: "λR:(window_test → real). " +
				"λΘ:set(real). " +
				"λG:num. " +
				"λδ:complex. " +
				"λμ:(num → num → num → complex). " +
				"λB:tree_packet. " +
				"λh:real. " +
				"λf:((num → complex) → num). " +
				"λz:prod(num, num). " +
				"    (&calibration_batch(G) * sector_width(«root»(G), {depth_site(&1)})) * " +
				"    (packet_net_cost(R, " +
				"            K, " +
				"            Θ, " +
				"            x, " +
				"            G, " +
				"            δ, " +
				"            μ, " +
				"            1, " +
				"            λα:num. B, " +
				"            1, " +
				"            λj:num. λy:(num → num → complex). f(y(0)), " +
				"            λj:num. h) + " +
				"        calibration_pitch(G))"},
			{Name: "good", Text: "λX:group_ops(num). λβ:(num → num → num). " +
				"    {z:prod(num, num) | abelian_group_on(X) ∧ finite(X.carrier) ∧ gate_biadditive(X, X, X, β)}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Real], galois Fact) {
		threshold, estimates := a.UnpackAs[Nat](
			GroupPremises(galois, RawPacketUpperThreshold.At(K, x)), "J")
		a.Take(threshold)
		H := a.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
		Θ := a.FixAs[Set[Real]]("Θ")
		V := a.FixAs[Set[Set[Nat]]]("V")
		R := a.FixAs[Fun[WindowTest, Real]]("R")
		G := a.FixAs[Nat]("G")
		F := a.FixAs[Set[Nat]]("F")
		q, d := a.FixAs[Nat]("q"), a.FixAs[Nat]("d")
		a1, a2 := a.FixAs[Nat]("a₁"), a.FixAs[Nat]("a₂")
		n := a.FixAs[Nat]("n")
		δ := a.FixAs[Complex]("δ")
		μ := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
		B := a.FixAs[TreePacket]("B")
		h := a.FixAs[Real]("h")
		f := a.FixAs[Fun[Fun[Nat, Complex], Nat]]("f")
		data := a.Conjuncts(
			a.Assume(),
			"The threshold is reached",
			"The prescribed cost has scale zero",
			"The batch ring is admissible",
			"The digits form a frame",
			"The packet lies on the tree",
			"The packet uses the raw modulus",
			"The reading depth lies within the marker precision",
			"The label identifies exactly the digit lattice classes")
		large, cost, ring, digits := data[0], data[1], data[2], data[3]
		packet, raw, precision, classes := data[4], data[5], data[6], data[7]
		modulus := a.TermAs[Nat]("«M»(F, q, a₁, a₂, n)")
		nonnegative := a.Have(
			"Use the threshold at depth zero",
			"&0 ≤ &0",
			ByArith())
		bounds := a.Conjuncts(
			GroupPremises(large, ring, packet, raw, nonnegative,
				estimates.At(G, Θ, δ, μ, B, q, d, modulus, a.TermAs[Real]("&0"))),
			"The frame and output realize the packet shadow",
			"The root mass is positive",
			"The root lies between its children",
			"Each far sector lies between its children",
			"The raw width bounds the leaf charges")
		shadow, mass, root, ordered := bounds[0], bounds[1], bounds[2], bounds[3]
		empty := a.Have(
			"Raw packets have no markers",
			"B.markers = 0",
			By(raw, PacketRawDef.At(K, x, G, q, d, modulus, μ, B)))

		frame := a.TermAs[WindowTest]("«frame»(Θ, G, δ, μ, B)")
		output := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("packet_output(K, Θ, x, G, δ, μ, B)")
		leaves := a.Have(
			"The frame is an admissible test with a coordinate for every leaf",
			"window_test_on(K, Θ, «frame»(Θ, G, δ, μ, B)) ∧ «m» ≤ «frame»(Θ, G, δ, μ, B).arity",
			By(a.Unfolded(shadow, PacketShadowDef)))
		frameData := a.Conjuncts(
			leaves,
			"The frame is admissible",
			"Every leaf has a coordinate")
		variables := testConditions(a, frameData[0])[0]
		within := frameData[1]
		initial := a.Have(
			"The initial coordinates inherit finite nonempty alphabets and admissible sectors",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «m»"},
				Conclusion: "finite(«frame»(Θ, G, δ, μ, B).alphabet(i)) ∧ " +
					"«frame»(Θ, G, δ, μ, B).alphabet(i) ≠ ∅ ∧ " +
					"fst(«frame»(Θ, G, δ, μ, B).sector(i)) < snd(«frame»(Θ, G, δ, μ, B).sector(i)) ∧ " +
					"fst(«frame»(Θ, G, δ, μ, B).sector(i)) ∈ Θ ∧ " +
					"snd(«frame»(Θ, G, δ, μ, B).sector(i)) ∈ Θ",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				active := b.Assume()
				inside := b.Have(
					"The coordinate belongs to the frame",
					"i < «frame»(Θ, G, δ, μ, B).arity",
					ByArith(active, within))
				b.Show(
					"Read the frame conditions at this coordinate",
					By(inside, variables.At(i)))
			}))
		L, leafTest := a.UnpackAs[WindowTest](
			GroupPremises(
				initial, WindowLeafTestOn.At(K, Θ, frame, a.TermAs[Nat]("«m»"), a.TermAs[Real]("&0"))),
			"L")

		shift := a.Have(
			"The shift is integral",
			"δ ∈ nf_integers(K).carrier",
			By(ring, BatchRingOnDef.At(K, Θ, x, G, δ, μ)))
		host := a.Have(
			"The zero-scale cost is over a number field",
			"nf_host(K)",
			By(cost, window_product_formula.WindowZeroCostDef.At(H, K, Θ, V, R)))
		X, φ, β, quotient := a.Unpack3As[GroupOps[Nat], Fun[Fun[Nat, Int], Nat], Fun2[Nat, Nat, Nat]](
			GroupPremises(
				host, digits, shift, classes, RawPacketLiteralQuotient.At(K, x, G, F, q, d, a1, a2, n, δ, f)),
			"X",
			"φ",
			"β")
		same := a.Have(
			"Equal output labels determine equal quotient classes",
			Statement{
				Binders: "∀u v:(num → complex).",
				Hypotheses: []string{
					"u ∈ batch_vectors(K, calibration_batch(G))",
					"v ∈ batch_vectors(K, calibration_batch(G))",
					"f(u) = f(v)",
				},
				Conclusion: "φ(batch_coordinates(K, u)) = φ(batch_coordinates(K, v))",
			},
			By(quotient))
		dim := a.TermAs[Nat]("«dim»(G)")
		structure := a.TermAs[Fun3[Nat, Nat, Nat, Int]]("batch_structure(K, calibration_batch(G), δ)")
		gate := a.Have(
			"The quotient gate is biadditive on a finite abelian group",
			"abelian_group_on(X) ∧ finite(X.carrier) ∧ gate_biadditive(X, X, X, β)",
			By(
				quotient,
				term_circuit.LiteralQuotientDef.At(structure, dim, X, φ, β),
				term_circuit.LiteralAdditiveDef.At(dim, X, φ)))

		t, Z, realized := a.Unpack2As[Fun[Nat, Real], Fun[Nat, WindowSystem[Nat]]](
			GroupPremises(cost, WindowZeroCostRealization.At(H, K, Θ, V, R)), "t", "Z")
		type index = Prod[Nat, Nat]
		U := a.TermAs[Set[Set[index]]]("«U»(V, Z)")
		ultra := a.Have(
			"The rescaled limit uses an ultrafilter",
			"ultra_on(«U»(V, Z))",
			By(realized, probe_limit.ProbeLimitSystemDef))
		contains := a.Have(
			"The gate laws hold at every index carrying a tensor functional",
			"{z:prod(num, num) | "+
				"    tensor_functional(window_field(rescaled_system(V, Z), z), "+
				"        window_valuation(rescaled_system(V, Z), z), "+
				"        window_price(rescaled_system(V, Z), z))} ⊆ "+
				"«good»(X, β)",
			BySets(gate))
		gates := a.Have(
			"The constant gate satisfies the laws on a large set",
			"«good»(X, β) ∈ «U»(V, Z)",
			By(realized, contains, probe_limit.ProbeLimitSystemDef, ultrafilter.UltraOnDef.At(U)))
		tree := a.Have(
			"The reduced tree is formed over this quotient and retains the root sector",
			"term_formed(«U»(V, Z), "+
				"    «inputs»(X), "+
				"    «leaf»(G), "+
				"    {l:num | l ≤ window_far_leaves(x)}, "+
				"    «reduced»(G, X, φ, β)) ∧ "+
				"term_group(«inputs»(X), «reduced»(G, X, φ, β)) = «groups»(X) ∧ "+
				"term_sector(«leaf»(G), «reduced»(G, X, φ, β)) = «root»(G) ∧ "+
				"literal_sector⟨D:prod(num, num)⟩(«leaf»(G), «tree»(G)) = «root»(G)",
			Simp(Fwd(double_window.WindowFarLeavesDef)),
			By(
				ultra,
				gates,
				shadow,
				At(PacketLeafSectorsOrdered, K, Θ, x, G, δ, μ, B, frame, output),
				root,
				ordered,
				TreeReductionFormed.At(
					U,
					a.TermAs[Real]("calibration_pitch(G)"),
					a.TermAs[Real]("log(&G) ^ 5"),
					a.TermAs[Nat]("window_tree_depth(x)"),
					a.TermAs[Fun[index, GroupOps[Nat]]]("«groups»(X)"),
					a.TermAs[Fun2[index, Fun[Nat, Int], Nat]]("«maps»(φ)"),
					a.TermAs[Fun3[index, Nat, Nat, Nat]]("«gates»(β)"))))
		reading := a.Conjuncts(
			GroupPremises(realized, shadow, leafTest, empty, mass, quotient, same, tree, cost, precision,
				RawPacketZeroCost.At(H, K, Θ, V, Z, x, G, δ, μ, B, a.TermAs[Nat]("2"), t, L, R, f, h, X, φ, β)),
			"The rescaled system supports probes",
			"The original leaf test is an admissible context",
			"Its coordinate legs supply the transformed leaves at depth zero",
			"The singleton reading costs at most the packet charge with one pitch of error")
		a.Take(t)
		a.Take(Z)
		a.Take(L)
		a.Take(X)
		a.Take(φ)
		a.Take(β)
		a.Show(
			"Read the quotient on the original leaf window at scale zero",
			Simp(Fwd(ZeroScaleRealizationDef)),
			By(realized, shadow, leafTest, empty, mass, quotient, tree, reading[0], reading[1], reading[3]))
	}),
})}
