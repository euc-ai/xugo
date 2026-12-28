package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketSaturation gives the same capacity estimate for the quotient
// and literal readings of a raw packet: past one threshold both net costs
// at a depth within the marker precision are within 1/G^A of the degree
// times the raw width times the depth. The zero-scale realization of the
// label, the two curves of the packet and the uniform scale of its constants
// feed the gradient comparison, which transfers the agreement of the curves
// far along the gradient back to the gradient zero.
var RawPacketSaturation = rawPacketSaturationThm{family.Add(registry.ProofEntry{
	Name: "RawPacketSaturation",
	Key:  "prop_450bdae795ed181b",
	Build: family.Sections(Statement{
		Binders:    "∀E:field_ops(complex). ∀x:real. ∀F:set(num). ∀A:num.",
		Hypotheses: []string{"nf_galois(E)"},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂ n:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀h:real. " +
			"∀f:((num → complex) → num). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, E, Θ, V, C) ∧ " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ∧ " +
			"    digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ∧ " +
			"    tree_packet_on(E, x, G, B) ∧ " +
			"    packet_raw(E, x, G, p, d, raw_modulus(x, F, p, a₁, a₂, n), μ, B) ∧ " +
			"    &0 ≤ h ∧ " +
			"    h ≤ calibration_marker_top(G) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, calibration_batch(G)) ∧ " +
			"        w ∈ batch_vectors(E, calibration_batch(G)) ⇒ " +
			"        (f(v) = f(w) ⇔ " +
			"            (λi:num. v(i) - w(i)) ∈ " +
			"            digit_lattice(E, " +
			"                calibration_batch(G), " +
			"                raw_digits(E, G, p, d, raw_modulus(x, F, p, a₁, a₂, n))))) ⇒ " +
			"    |packet_net_cost(C, " +
			"            E, " +
			"            Θ, " +
			"            x, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            1, " +
			"            λα:num. B, " +
			"            1, " +
			"            λj:num. λy:(num → num → complex). f(y(0)), " +
			"            λj:num. h) - " +
			"        &nf_degree(E) * raw_width(G, p, d, raw_modulus(x, F, p, a₁, a₂, n)) * h| ≤ " +
			"    &1 / &G ^ A ∧ " +
			"    |packet_net_cost(C, " +
			"            E, " +
			"            Θ, " +
			"            x, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            1, " +
			"            λα:num. B, " +
			"            1, " +
			"            λj:num. λy:(num → num → complex). literal_code(E, calibration_batch(G), y(0)), " +
			"            λj:num. h) - " +
			"        &nf_degree(E) * raw_width(G, p, d, raw_modulus(x, F, p, a₁, a₂, n)) * h| ≤ " +
			"    &1 / &G ^ A",
		Abbrev: Abbrev{
			{Name: "modulus", Text: "raw_modulus(x, F, p, a₁, a₂, n)"},
			{Name: "digits", Text: "raw_digits(E, G, p, d, «modulus»)"},
			{Name: "active", Text: "{P:set(complex) | nf_prime(E, P) ∧ 0 < «digits»(P)}"},
			{Name: "w", Text: "&nf_degree(E) * raw_width(G, p, d, «modulus»)"},
			{Name: "order", Text: "&2 * &(window_tree_depth(x) + 1)"},
			{Name: "span", Text: "&(2 ^ (window_tree_depth(x) + 1))"},
			{Name: "loss", Text: "l * (&8 * &nf_degree(E))"},
			{Name: "widthCoeff", Text: "&nf_degree(E) * (&3 + &2 * log(&(Π_{q∈F} q)))"},
			{Name: "batches", Text: "batch_vectors(E, calibration_batch(G))"},
			{Name: "cap", Text: "λz:real. z * &calibration_batch(G) * &G ^ 100"},
			{Name: "frame", Text: "packet_frame(E, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(E, Θ, x, G, δ, μ, B)"},
			{Name: "leaf", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "rootWidth", Text: "sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "mass", Text: "&calibration_batch(G) * «rootWidth»"},
			{Name: "charge", Text: "λg:((num → complex) → num). " +
				"    packet_net_cost(C, " +
				"        E, " +
				"        Θ, " +
				"        x, " +
				"        G, " +
				"        δ, " +
				"        μ, " +
				"        1, " +
				"        λα:num. B, " +
				"        1, " +
				"        λj:num. λy:(num → num → complex). g(y(0)), " +
				"        λj:num. h)"},
			{Name: "budget", Text: "λi:prod(num, num). «mass» * («charge»(f) + calibration_pitch(G))"},
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "near", Text: "λη:real. gate_child(η, root_sector(η), 0)"},
			{Name: "lower", Text: "λη:real. λd:num. λk:num. far_sector(η, suc(d), 2 * k)"},
			{Name: "upper", Text: "λη:real. λd:num. λk:num. far_sector(η, suc(d), 2 * k + 1)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		sectorData := ctx.Lemma("∀n:num. ∃c e:real. "+
			"    &0 < c ∧ "+
			"    &0 < e ∧ "+
			"    (∀η:real. "+
			"        &0 < η ∧ "+
			"        η ≤ e ∧ "+
			"        (∀l:num. l ≤ 2 ^ n ⇒ fst(leaf_sector(η, n, l)) < snd(leaf_sector(η, n, l))) ⇒ "+
			"        &0 ≤ sector_width(root_sector(η), {depth_site(&1)}) ∧ tree_shares(η, c * η, n))", func(
			a *Argument,
			n *Expr[Nat],
		) {
			c, e, estimates := a.Unpack2As[Real, Real](TreeSectorShares.At(n), "c", "e")
			tree := a.Conjuncts(
				estimates,
				"The share coefficient is positive",
				"The admissible pitch is positive",
				"The root and all far gates have controlled shares")
			a.Take(c)
			a.Take(e)
			a.Do(SplitConj(
				Case(
					"Retain the constants from the share estimate",
					By(tree[0], tree[1])),
				Case(
					"Order every child down to the terminal sectors",
					Derive(func(a *Argument) {
						η := a.FixAs[Real]("η")
						pitch := a.Assume()
						conditions := a.Conjuncts(
							pitch,
							"The pitch is positive",
							"The pitch is small",
							"Each leaf is ordered")
						leaves := conditions[2]
						gates := a.Conjuncts(
							GroupPremises(pitch, tree[2].At(η)),
							"The root has quadratic width from below",
							"The root has quadratic width from above",
							"The root lies between its children",
							"The near share is close to half",
							"The far share is close to half",
							"The near width has a lower bound",
							"The near width is at most the root width",
							"The far widths have bounds at all levels",
							"The two shares are controlled at every internal far gate")
						zero := a.TermAs[Nat]("0")
						near := a.Have(
							"The near child is leaf zero",
							"fst(«near»(η)) ≤ snd(«near»(η))",
							ByArith(leaves.At(zero), LeafSectorDef.At(η, n, zero)))
						width := a.Have(
							"The quadratic lower bound makes the root width nonnegative",
							"&0 ≤ sector_width(root_sector(η), {depth_site(&1)})",
							ByArith(gates[0]))
						tolerance := a.Have(
							"The share tolerance is nonnegative",
							"&0 ≤ c * η",
							ByArith(tree[0], conditions[0], real_order_ring.MulPos.At(c, η)))
						ordered := a.Have(
							"Every far sector is ordered",
							"∀a j:num. a ≤ n ∧ j < 2 ^ a ⇒ fst(far_sector(η, a, j)) ≤ snd(far_sector(η, a, j))",
							Derive(func(b *Argument) {
								level := b.FixAs[Nat]("a")
								j := b.FixAs[Nat]("j")
								node := b.Assume()
								b.Cases(b.TermAs[Bool]("a < n"))
								b.When(
									"An internal sector lies between its own children",
									func(b *Argument, internal Fact) {
										b.Show(
											"The middle interval is ordered",
											ByArith(
												internal,
												node,
												gates[8].At(level, j),
												term_circuit.SectorBetweenDef.At(
													b.TermAs[Prod[Real, Real]]("«lower»(η, a, j)"),
													b.TermAs[Prod[Real, Real]]("far_sector(η, a, j)"),
													b.TermAs[Prod[Real, Real]]("«upper»(η, a, j)"))))
									})
								b.Otherwise(
									"At a terminal node the leaf index is j plus one",
									func(b *Argument, terminal Fact) {
										leaf := b.TermAs[Nat]("j + 1")
										b.Show(
											"Read the order of leaf j plus one",
											ByArith(terminal, node, leaves.At(leaf), LeafSectorDef.At(η, n, leaf)))
									})
							}))
						subtree := a.Have(
							"Both children of every internal far gate have admissible indices",
							Statement{
								Binders: "∀a j:num.",
								Hypotheses: []string{
									"a < n",
									"j < 2 ^ a",
								},
								Conclusion: "fst(«lower»(η, a, j)) ≤ snd(«lower»(η, a, j)) ∧ " +
									"fst(«upper»(η, a, j)) ≤ snd(«upper»(η, a, j)) ∧ " +
									"sector_between(«lower»(η, a, j), far_sector(η, a, j), «upper»(η, a, j)) ∧ " +
									"|gate_share(«lower»(η, a, j), «upper»(η, a, j), far_sector(η, a, j)) - &1 / &2| ≤ c * η ∧ " +
									"|gate_share(«upper»(η, a, j), «lower»(η, a, j), far_sector(η, a, j)) - &1 / &2| ≤ c * η",
							},
							Derive(func(b *Argument) {
								level := b.FixAs[Nat]("a")
								j := b.FixAs[Nat]("j")
								node := b.Assume()
								next := b.TermAs[Nat]("suc(a)")
								b.Show(
									"Combine their order with the gate estimates",
									ByArith(
										node,
										gates[8].At(level, j),
										ordered.At(next, b.TermAs[Nat]("2 * j")),
										ordered.At(next, b.TermAs[Nat]("2 * j + 1")),
										nat_arith.PowTwoSuc.At(level)))
							}))
						farRoot := a.Have(
							"The far subtree starts with an ordered sector",
							"fst(far_sector(η, 0, 0)) ≤ snd(far_sector(η, 0, 0))",
							ByArith(ordered.At(zero, zero)))
						first := a.Have(
							"The first far sector is the other child of the root",
							"far_sector(η, 0, 0) = gate_child(η, root_sector(η), 1)",
							By(FarSectorDef))
						a.Show(
							"The root width is nonnegative, and the root and all "+
								"far gates share their sectors within the tolerance",
							Simp(Fwd(TreeSharesDef)),
							By(width, tolerance, subtree, first, farRoot, near, gates[2], gates[3], gates[4]))
					}))))
		})
		uniformScale := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀x:real. ∀F:set(num). ∀c l:real.",
			Hypotheses: []string{
				"nf_host(E)",
				"&0 < c",
				"&0 < l",
			},
			Conclusion: "∃R:real. " +
				"    &1 ≤ R ∧ " +
				"    &0 ≤ «order» ∧ " +
				"    «order» ≤ R ∧ " +
				"    &0 ≤ «span» ∧ " +
				"    «span» ≤ R ∧ " +
				"    &0 ≤ c ∧ " +
				"    c ≤ R ∧ " +
				"    &0 ≤ «loss» ∧ " +
				"    «loss» ≤ R ∧ " +
				"    (∀G p d a₁ a₂ n:num. ∀δ:complex. ∀h:real. " +
				"        digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ∧ " +
				"        1 ≤ G ∧ " +
				"        0 < calibration_batch(G) ∧ " +
				"        &0 ≤ h ∧ " +
				"        h ≤ calibration_marker_top(G) ⇒ " +
				"        &0 ≤ &nf_degree(E) * raw_width(G, p, d, raw_modulus(x, F, p, a₁, a₂, n)) ∧ " +
				"        &nf_degree(E) * raw_width(G, p, d, raw_modulus(x, F, p, a₁, a₂, n)) * h ≤ " +
				"        R * &G ^ 400 ∧ " +
				"        &0 ≤ R * &calibration_batch(G) * &G ^ 100 ∧ " +
				"        &1 ≤ R * &calibration_batch(G) * &G ^ 100 ∧ " +
				"        (∀P:set(complex). " +
				"            P ∈ " +
				"            {Q:set(complex) | " +
				"                nf_prime(E, Q) ∧ " +
				"                0 < raw_digits(E, G, p, d, raw_modulus(x, F, p, a₁, a₂, n), Q)} ⇒ " +
				"            &raw_digits(E, G, p, d, raw_modulus(x, F, p, a₁, a₂, n), P) ≤ " +
				"            R * &calibration_batch(G) * &G ^ 100))",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			F *Expr[Set[Nat]],
			c, l *Expr[Real],
			host, share, loss Fact,
		) {
			R, digitData := a.UnpackAs[Real](GroupPremises(host, RawDigitsBound.At(E, x, F)), "R")
			digits := a.Conjuncts(
				digitData,
				"The digit coefficient is at least one",
				"The digit coefficient works at every prime")
			B, definition := a.LetAs[Real]("B", "R + «order» + «span» + c + «loss» + |«widthCoeff»|")
			a.Take(B)
			majorants := a.Have(
				"The common bound covers the digit and width coefficients",
				"R ≤ B ∧ «widthCoeff» ≤ B",
				ByArith(definition, share, loss, digits[0]))
			a.Do(SplitConj(
				Case(
					"The same bound covers depth, reciprocal share and both loss coefficients",
					ByArith(definition, share, loss, digits[0])),
				Case(
					"Scale the height and the digit estimates at the chosen calibration",
					Derive(func(a *Argument) {
						G := a.FixAs[Nat]("G")
						p := a.FixAs[Nat]("p")
						d := a.FixAs[Nat]("d")
						a1 := a.FixAs[Nat]("a₁")
						a2 := a.FixAs[Nat]("a₂")
						n := a.FixAs[Nat]("n")
						δ := a.FixAs[Complex]("δ")
						h := a.FixAs[Real]("h")
						frame := a.Assume()
						hundred := a.TermAs[Real]("&G ^ 100")
						width := a.Have(
							"Multiply the raw width bound by the degree",
							"&0 ≤ «w» ∧ «w» ≤ B * &G ^ 100",
							ByArith(
								host,
								majorants,
								frame,
								RawWidthBound.At(E, x, G, F, p, d, a1, a2, n, δ),
								real_order_ring.LessEqMulLeft.At(
									a.TermAs[Real]("&nf_degree(E)"),
									a.TermAs[Real]("raw_width(G, p, d, «modulus»)"),
									a.TermAs[Real]("(&3 + &2 * log(&(Π_{q∈F} q))) * &G ^ 100")),
								real_order_ring.LessEqMulRight.At(a.TermAs[Real]("«widthCoeff»"), B, hundred)))
						capacity := a.Have(
							"Multiply by the allowed height to obtain the capacity bound",
							"&0 ≤ «w» ∧ «w» * h ≤ B * &G ^ 400",
							ByArith(
								width,
								frame,
								CalibrationMarkerTopDef.At(G),
								real_order_ring.LessEqMul2.At(
									a.TermAs[Real]("«w»"), a.TermAs[Real]("B * &G ^ 100"), h, a.TermAs[Real]("&G ^ 300"))))
						one := a.TermAs[Real]("&1")
						a.Do(SplitConj(
							Case(
								"The digit cap contains the unit interval",
								ByArith(
									digits[0],
									majorants,
									capacity,
									frame,
									real_pow.OneLessEqPow.At(a.TermAs[Real]("&G"), a.TermAs[Nat]("100")),
									real_order_ring.LessEqMul2.At(one, B, one, a.TermAs[Real]("&calibration_batch(G)")),
									real_order_ring.LessEqMul2.At(one, a.TermAs[Real]("B * &calibration_batch(G)"), one, hundred))),
							Case(
								"Bound every active prime with the same cap",
								Derive(func(a *Argument) {
									P := a.FixAs[Set[Complex]]("P")
									active := a.Assume()
									prime := a.Have(
										"The support consists of primes",
										"nf_prime(E, P)",
										BySets(active))
									a.Show(
										"Enlarge the digit coefficient before multiplying by the batch size",
										ByArith(
											prime,
											majorants,
											frame,
											digits[1].At(G, p, d, a1, a2, n, δ, P),
											real_order_ring.LessEqMulRight.At(R, B, a.TermAs[Real]("&calibration_batch(G) * &G ^ 100"))))
								}))))
					}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			F *Expr[Set[Nat]],
			A *Expr[Nat],
			galois Fact,
		) {
			type index = Prod[Nat, Nat]
			type curve = Fun2[Real, index, Real]
			host := a.Have(
				"The Galois field is a number field",
				"nf_host(E)",
				By(galois, number_field_places.NfGaloisDef.At(E)))
			l, e, models := a.Unpack2As[Real, Real](RawPacketCurves.At(x), "l", "e")
			model := a.Conjuncts(
				models,
				"Positive field loss coefficient",
				"Positive pitch range for the curves",
				"Comparison curves at each admissible realization")
			c, s, sectors := a.Unpack2As[Real, Real](
				At(sectorData, a.TermAs[Nat]("window_tree_depth(x)")), "c", "s")
			tree := a.Conjuncts(
				sectors,
				"Positive share error coefficient",
				"Positive pitch range for the tree",
				"The root width is nonnegative and the gates share their sectors within the error")
			R, controls := a.UnpackAs[Real](
				GroupPremises(host, tree[0], model[0], At(uniformScale, E, x, F, c, l)), "R")
			scale := a.Conjuncts(
				controls,
				"The scale is at least one",
				"The depth factor is nonnegative",
				"The depth factor fits the scale",
				"The reciprocal share is nonnegative",
				"The reciprocal share fits the scale",
				"The share error is nonnegative",
				"The share error fits the scale",
				"The field loss is nonnegative",
				"The field loss fits the scale",
				"Width and digit estimates at this scale")
			_, forModel := a.UnpackAs[Nat](GroupPremises(model[1], CalibrationPitchSmall.At(e)), "J")
			_, forTree := a.UnpackAs[Nat](GroupPremises(tree[1], CalibrationPitchSmall.At(s)), "K")
			_, gradient := a.UnpackAs[Nat](
				GroupPremises(galois, scale[0], RawPacketGradientComparison.At[index](E, x, A, R)), "N")
			_, upper := a.UnpackAs[Nat](GroupPremises(galois, RawPacketUpperBound.At(E, x)), "P")
			_, zero := a.UnpackAs[Nat](GroupPremises(galois, RawPacketZeroComparison.At(E, x)), "Q")
			a.Take(a.TermAs[Nat]("N + P + Q + J + K"))
			H := a.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
			Θ := a.FixAs[Set[Real]]("Θ")
			V := a.FixAs[Set[Set[Nat]]]("V")
			C := a.FixAs[Fun[WindowTest, Real]]("C")
			G := a.FixAs[Nat]("G")
			p, d := a.FixAs[Nat]("p"), a.FixAs[Nat]("d")
			a1, a2 := a.FixAs[Nat]("a₁"), a.FixAs[Nat]("a₂")
			n := a.FixAs[Nat]("n")
			δ := a.FixAs[Complex]("δ")
			μ := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
			B := a.FixAs[TreePacket]("B")
			h := a.FixAs[Real]("h")
			f := a.FixAs[Fun[Fun[Nat, Complex], Nat]]("f")
			data := a.Assume()
			thresholds := a.Have(
				"All five estimates apply at this calibration",
				"N ≤ G ∧ P ≤ G ∧ Q ≤ G ∧ J ≤ G ∧ K ≤ G",
				ByArith(data))
			t, Z, L, X, φ, quotient := a.Unpack5As[Fun[Nat, Real], Fun[Nat, WindowSystem[Nat]], WindowTest, GroupOps[Nat], Fun[Fun[Nat, Int], Nat]](
				GroupPremises(thresholds, data, zero.At(H, Θ, V, C, G, F, p, d, a1, a2, n, δ, μ, B, h, f)),
				"t",
				"Z",
				"L",
				"X",
				"φ")
			β, realized := a.UnpackAs[Fun2[Nat, Nat, Nat]](quotient, "β")
			realization := a.Conjuncts(
				realized,
				"The quotient of the label is realized at scale zero within the budget",
				"The packet has no markers",
				"The root mass is positive")
			zeroScale, empty, mass := realization[0], realization[1], realization[2]
			system := a.Conjuncts(
				a.Unfolded(zeroScale, ZeroScaleRealizationDef),
				"The rescaled limit system",
				"Its initial scale",
				"The test values converge",
				"The probe limit system",
				"The packet has its prescribed shadow",
				"The test has one input per leaf",
				"The alphabets match",
				"The sectors match",
				"The legs match",
				"Each leg reads its own coordinate",
				"All inputs have depth zero",
				"The test is admissible",
				"The test defines a limit context",
				"The literal quotient",
				"Reduction is onto",
				"Reduction preserves sums",
				"Reduction preserves products",
				"The literal map agrees with reduction",
				"The reduced term is formed",
				"Its group is fixed",
				"Its sector is the root",
				"The test budget bounds the reduced cost")
			probes, shadow := system[3], system[4]
			large := a.Have(
				"The calibration is positive",
				"1 ≤ G",
				ByArith(data, BatchRingOnDef.At(E, Θ, x, G, δ, μ)))
			pitch := a.Have(
				"One positive pitch meets both bounds and the batch is nonempty",
				"&0 < calibration_pitch(G) ∧ "+
					"calibration_pitch(G) ≤ e ∧ "+
					"calibration_pitch(G) ≤ s ∧ "+
					"0 < calibration_batch(G) ∧ "+
					"calibration_batch(G) ≠ 0",
				ByArith(thresholds, forModel.At(G), forTree.At(G)))
			leaves := a.Have(
				"All leaf sectors have strictly ordered endpoints",
				"∀i:num. i ≤ 2 ^ window_tree_depth(x) ⇒ fst(«leaf»(i)) < snd(«leaf»(i))",
				By(
					shadow,
					At(
						PacketLeafSectorsOrdered,
						E, Θ, x, G, δ, μ, B,
						a.TermAs[WindowTest]("«frame»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("«output»"))))
			lattice := a.Have(
				"Equal labels differ by a digit lattice vector",
				Statement{
					Binders: "∀v w:(num → complex).",
					Hypotheses: []string{
						"v ∈ «batches»",
						"w ∈ «batches»",
						"f(v) = f(w)",
					},
					Conclusion: "(λi:num. v(i) - w(i)) ∈ digit_lattice(E, calibration_batch(G), «digits»)",
				},
				By(data))
			primeFrame := a.Have(
				"The packet with its digit frame and its active primes is a raw prime frame",
				"raw_prime_frame(E, Θ, x, G, δ, μ, B, p, d, F, a₁, a₂, n, «modulus», «active»)",
				Simp(Fwd(RawPrimeFrameDef)),
				By(host, data, pitch))
			modulus := a.TermAs[Nat]("«modulus»")
			active := a.TermAs[Set[Set[Complex]]]("«active»")
			budget := a.TermAs[Fun[index, Real]]("«budget»")
			ε := a.TermAs[Real]("c * calibration_pitch(G)")
			cap := a.TermAs[Real]("«cap»(R)")
			bounds := a.Simplified(GroupPremises(data, large, pitch, scale[9].At(G, p, d, a1, a2, n, δ, h)))
			geometry := a.Conjuncts(
				GroupPremises(pitch, leaves, tree[2].At(a.TermAs[Real]("calibration_pitch(G)"))),
				"The root width is nonnegative",
				"The gates of the tree share their sectors within the share error times the pitch")
			α, γ, curves := a.Unpack2As[curve, curve](
				GroupPremises(
					primeFrame,
					pitch,
					data,
					zeroScale,
					geometry[0],
					lattice,
					bounds,
					geometry[1],
					model[2].At(
						H,
						E,
						Θ,
						V,
						C,
						t,
						Z,
						G,
						p,
						d,
						a1,
						a2,
						n,
						δ,
						μ,
						B,
						F,
						modulus,
						active,
						L,
						X,
						φ,
						β,
						f,
						budget,
						h,
						ε,
						cap)),
				"α",
				"γ")
			U := a.TermAs[Set[Set[index]]]("«U»")
			filter := a.Have(
				"The realizing filter is an ultrafilter",
				"ultra_on(«U»)",
				By(probes, probe_limit.ProbeLimitSystemDef))
			literal := a.TermAs[Fun[Fun[Nat, Complex], Nat]]("literal_code(E, calibration_batch(G))")
			ceiling := a.Have(
				"The literal reading cannot exceed capacity",
				"«charge»(literal_code(E, calibration_batch(G))) ≤ «w» * h",
				By(thresholds, data, upper.At(H, Θ, V, C, G, F, p, d, a1, a2, modulus, δ, μ, B, h, literal)))
			comparison := gradient.At(
				H,
				Θ,
				V,
				C,
				G,
				δ,
				μ,
				B,
				f,
				h,
				a.TermAs[Real]("«w»"),
				a.TermAs[Real]("«order»"),
				a.TermAs[Real]("«span»"),
				cap,
				c,
				a.TermAs[Real]("«loss»"),
				U,
				α,
				γ)
			a.Show(
				"Compare the two curves far along the gradient and transfer the estimate to both readings",
				By(
					thresholds,
					data,
					controls,
					empty,
					mass,
					filter,
					curves,
					ceiling,
					large,
					pitch,
					bounds,
					real_order_ring.LessEqRefl.At(cap),
					comparison))
		})
	}),
})}
