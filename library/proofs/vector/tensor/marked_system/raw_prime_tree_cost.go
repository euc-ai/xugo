package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPrimeTreeCost bounds the combined cost of the projected trees at the active primes.
// The saturation constants depend only on the tree depth. The digit counts
// let every prime use those constants and compare its loss to the batch scale.
var RawPrimeTreeCost = rawPrimeTreeCostThm{family.Add(registry.ProofEntry{
	Name: "RawPrimeTreeCost",
	Key:  "prop_b561fa01fe7b49ed",
	Build: family.Theorem(Statement{
		Binders: "∀x:real.",
		Conclusion: "∃c e:real. " +
			"    &0 < c ∧ " +
			"    &0 < e ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀K:field_ops(complex). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀p:num. " +
			"    ∀t:(num → real). " +
			"    ∀Z:(num → window_system(num)). " +
			"    ∀G q d a₁ a₂ j:num. " +
			"    ∀δ:complex. " +
			"    ∀μ:(num → num → num → complex). " +
			"    ∀Q:tree_packet. " +
			"    ∀T:set(num). " +
			"    ∀M:num. " +
			"    ∀S:set(set(complex)). " +
			"    ∀B Y:(set(complex) → group_ops(num)). " +
			"    ∀X:(set(complex) → num → num → group_ops(num)). " +
			"    ∀γ:(set(complex) → num → num → num). " +
			"    ∀β:(set(complex) → num → num → num → num → num). " +
			"    ∀F:(set(complex) → field_ops(num)). " +
			"    ∀υ:(set(complex) → num → num → num). " +
			"    ∀χ:(set(complex) → num → num → num). " +
			"    ∀ψ:(set(complex) → num → num → num → num → num). " +
			"    ∀a₀ h:real. " +
			"        raw_prime_frame(K, Θ, x, G, δ, μ, Q, q, d, T, a₁, a₂, j, M, S) ∧ " +
			"        (∀P:set(complex). P ∈ S ⇒ card(F(P).carrier) = number_ideal_norm(field_ring(K), P)) ∧ " +
			"        &0 < calibration_pitch(G) ∧ " +
			"        calibration_pitch(G) ≤ e ∧ " +
			"        calibrated_window_system(H, K, Θ, V, C, p, t, Z, G, x) ∧ " +
			"        dense_sector_angles(Θ, G, x) ∧ " +
			"        a₀ ≤ &0 ∧ " +
			"        &0 ≤ h ∧ " +
			"        (∀P:set(complex). " +
			"            P ∈ S ⇒ " +
			"            convolution_tree_coding(x, " +
			"                raw_digits(K, G, q, d, M, P), " +
			"                B(P), " +
			"                Y(P), " +
			"                X(P), " +
			"                γ(P), " +
			"                β(P), " +
			"                F(P), " +
			"                υ(P), " +
			"                χ(P), " +
			"                ψ(P))) ⇒ " +
			"        (∀P:set(complex). " +
			"            P ∈ S ⇒ " +
			"            term_list_on(rescaled_system(V, Z).filter, " +
			"                «field»(V, Z), " +
			"                «valuation»(V, Z), " +
			"                «price»(V, Z), " +
			"                «fresh»(V, Z, G, B, X, P), " +
			"                «groups»(B, X, P), " +
			"                «leaves»(G), " +
			"                «reading», " +
			"                {k:num | k < 2 ^ window_tree_depth(x) + 1}, " +
			"                «copies»(G, γ, Y, β, X, P), " +
			"                «pull»(V, Z, G, υ, Y, F, a₀, h, P), " +
			"                raw_digits(K, G, q, d, M, P))) ∧ " +
			"        ultra_below(rescaled_system(V, Z).filter, " +
			"            «lower»(G, K, q, d, M, c, h), " +
			"            λi:prod(num, num). " +
			"                real_sum(S, " +
			"                    λP:set(complex). " +
			"                        term_list_cost(rescaled_system(V, Z).filter, " +
			"                            «field»(V, Z), " +
			"                            «valuation»(V, Z), " +
			"                            «price»(V, Z), " +
			"                            «fresh»(V, Z, G, B, X, P), " +
			"                            «groups»(B, X, P), " +
			"                            «leaves»(G), " +
			"                            «reading», " +
			"                            «copies»(G, γ, Y, β, X, P), " +
			"                            «pull»(V, Z, G, υ, Y, F, a₀, h, P), " +
			"                            raw_digits(K, G, q, d, M, P), " +
			"                            i))))",
		Abbrev: Abbrev{
			{Name: "ω", Text: "λG:num. sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "field", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
				"    window_field(rescaled_system(V, Z))"},
			{Name: "valuation", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
				"    window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
				"    window_price(rescaled_system(V, Z))"},
			{Name: "leaves", Text: "λG:num. leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "alphabet", Text: "λB:(set(complex) → group_ops(num)). " +
				"λX:(set(complex) → num → num → group_ops(num)). " +
				"λP:set(complex). " +
				"λu:num. " +
				"    COND(u = 0, B(P).carrier, X(P, window_tree_depth(x), u-1).carrier)"},
			{Name: "fresh", Text: "λV:set(set(num)). " +
				"λZ:(num → window_system(num)). " +
				"λG:num. " +
				"λB:(set(complex) → group_ops(num)). " +
				"λX:(set(complex) → num → num → group_ops(num)). " +
				"λP:set(complex). " +
				"λi:prod(num, num). " +
				"    fresh_context(«field»(V, Z, i), " +
				"        2 ^ window_tree_depth(x) + 1, " +
				"        «alphabet»(B, X, P), " +
				"        «leaves»(G))"},
			{Name: "groups", Text: "λB:(set(complex) → group_ops(num)). " +
				"λX:(set(complex) → num → num → group_ops(num)). " +
				"λP:set(complex). " +
				"λl:num. " +
				"λi:prod(num, num). " +
				"    COND(l = 0, B(P), X(P, window_tree_depth(x), l - 1))"},
			{Name: "reading", Text: "λl:num. λi:prod(num, num). λy:(num → num). y(l)"},
			{Name: "copies", Text: "λG:num. " +
				"λγ:(set(complex) → num → num → num). " +
				"λY:(set(complex) → group_ops(num)). " +
				"λβ:(set(complex) → num → num → num → num → num). " +
				"λX:(set(complex) → num → num → group_ops(num)). " +
				"λP:set(complex). " +
				"λk:num. " +
				"    tree_gate(calibration_pitch(G), window_tree_depth(x), γ(P), Y(P), β(P), X(P))"},
			{Name: "pull", Text: "λV:set(set(num)). " +
				"λZ:(num → window_system(num)). " +
				"λG:num. " +
				"λυ:(set(complex) → num → num → num). " +
				"λY:(set(complex) → group_ops(num)). " +
				"λF:(set(complex) → field_ops(num)). " +
				"λa₀:real. " +
				"λh:real. " +
				"λP:set(complex). " +
				"λi:prod(num, num). " +
				"λk:num. " +
				"    probe_pull(«field»(V, Z, i), " +
				"        λu:num. υ(P, u, k), " +
				"        Y(P), " +
				"        depth_site(a₀), " +
				"        probe_tap(«field»(V, Z, i), " +
				"            additive_group(field_ring(F(P))), " +
				"            root_sector(calibration_pitch(G)), " +
				"            depth_site(h)))"},
			{Name: "tap", Text: "λV:set(set(num)). " +
				"λZ:(num → window_system(num)). " +
				"λG:num. " +
				"λY:(set(complex) → group_ops(num)). " +
				"λh:real. " +
				"λP:set(complex). " +
				"λi:prod(num, num). " +
				"λk:num. " +
				"    probe_tap(«field»(V, Z, i), Y(P), root_sector(calibration_pitch(G)), depth_site(h))"},
			{Name: "loss", Text: "λc:real. " +
				"λh:real. " +
				"λG:num. " +
				"λK:field_ops(complex). " +
				"λq:num. " +
				"λd:num. " +
				"λM:num. " +
				"λF:(set(complex) → field_ops(num)). " +
				"λP:set(complex). " +
				"    c * " +
				"    (h * «ω»(G) * &raw_digits(K, G, q, d, M, P) * log(&card(F(P).carrier))) * " +
				"    (&1 / real_sqrt(&raw_digits(K, G, q, d, M, P)) + calibration_pitch(G))"},
			{Name: "lower", Text: "λG:num. λK:field_ops(complex). λq d M:num. λc h:real. λi:prod(num, num). " +
				"    (&calibration_batch(G) * «ω»(G)) * " +
				"    ((&nf_degree(K) * raw_width(G, q, d, M)) * h - " +
				"        (&nf_degree(K) * raw_width(G, q, d, M)) * " +
				"        h * " +
				"        (c * (&8 * &nf_degree(K))) * " +
				"        (&1 / real_sqrt(&calibration_batch(G)) + calibration_pitch(G)))"},
		},
	}, func(a *Argument, x *Expr[Real]) {
		depth := a.TermAs[Nat]("window_tree_depth(x)")
		c, e, estimates := a.Unpack2As[Real, Real](TreeConvolutionSaturation.At(depth))
		tree := a.Conjuncts(
			estimates,
			"Positive loss coefficient",
			"Positive pitch threshold",
			"Uniform deficit bound at this depth")
		a.Take(c)
		a.Take(e)
		bound := Derive(func(b *Argument) {
			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			type prime = Set[Complex]
			type gate = Fun[Nat, Fun3[Nat, Nat, Nat, Nat]]
			H := b.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
			K := b.FixAs[FieldOps[Complex]]("K")
			Θ := b.FixAs[Set[Real]]("Θ")
			V := b.FixAs[Set[Set[Nat]]]("V")
			C := b.FixAs[Fun[WindowTest, Real]]("C")
			p := b.FixAs[Nat]("p")
			t := b.FixAs[Fun[Nat, Real]]("t")
			Z := b.FixAs[Fun[Nat, WindowSystem[Nat]]]("Z")
			G, q, d := b.FixAs[Nat]("G"), b.FixAs[Nat]("q"), b.FixAs[Nat]("d")
			a1, a2, j := b.FixAs[Nat]("a₁"), b.FixAs[Nat]("a₂"), b.FixAs[Nat]("j")
			δ := b.FixAs[Complex]("δ")
			μ := b.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
			Q := b.FixAs[TreePacket]("Q")
			T := b.FixAs[Set[Nat]]("T")
			M := b.FixAs[Nat]("M")
			S := b.FixAs[Set[prime]]("S")
			B := b.FixAs[Fun[prime, GroupOps[Nat]]]("B")
			Y := b.FixAs[Fun[prime, GroupOps[Nat]]]("Y")
			X := b.FixAs[Fun3[prime, Nat, Nat, GroupOps[Nat]]]("X")
			γ := b.FixAs[Fun[prime, Op[Nat]]]("γ")
			β := b.FixAs[Fun[prime, gate]]("β")
			F := b.FixAs[Fun[prime, FieldOps[Nat]]]("F")
			υ := b.FixAs[Fun[prime, Op[Nat]]]("υ")
			b.FixAs[Fun[prime, Op[Nat]]]("χ")
			b.FixAs[Fun[prime, gate]]("ψ")
			a0, h := b.FixAs[Real]("a₀"), b.FixAs[Real]("h")

			data := b.Conjuncts(
				b.Assume(),
				"Raw prime frame",
				"Residue field sizes",
				"Positive pitch",
				"Pitch within the threshold",
				"Calibrated window system",
				"Dense sector angles",
				"Nonpositive input floor",
				"Nonnegative height",
				"Convolution tree coding at each active prime")
			sizes, positive, small, floor, height := data[1], data[2], data[3], data[6], data[7]
			frameData := b.Conjuncts(
				b.Unfolded(data[0], RawPrimeFrameDef),
				"Number field host",
				"Batch ring",
				"Tree packet",
				"Raw packet",
				"Nonzero batch",
				"Digit frame",
				"Raw modulus",
				"Active primes")
			host, batch, packet, raw, nonzero :=
				frameData[0], frameData[1], frameData[2], frameData[3], frameData[4]
			frame, modulus, support := frameData[5], frameData[6], frameData[7]
			window := b.Conjuncts(
				b.Unfolded(data[4], CalibratedWindowSystemDef),
				"Zero-scale cost",
				"Rescaled limit system",
				"Scale zero",
				"Realization of each window test",
				"Probe limit system",
				"Nonnegative root width",
				"Positive leaf widths",
				"Ordered root sectors",
				"Ordered far sectors")
			cost, limit, tests, system := window[0], window[1], window[3], window[4]
			width, widths, rootOrder, ordered := window[5], window[6], window[7], window[8]
			angles := b.Conjuncts(
				b.Unfolded(data[5], DenseSectorAnglesDef),
				"Dense angles",
				"The angles hold the ends of the sectors of the tree")
			sectorAngles := angles[1]
			codings := b.Unfolded(data[8], ConvolutionTreeCodingDef)
			trees := b.Simplified(data[8], Fwd(ConvolutionTreeCodingDef), Fwd(ConvolutionTreeCodesDef))

			scales := b.Conjuncts(
				GroupPremises(
					host, frame, modulus, support, RawPrimeScales.At(K, x, G, q, d, M, δ, T, a1, a2, j, S)),
				"Only finitely many primes contribute",
				"The common scale is at least one",
				"Each digit count is positive and controls the batch",
				"Each digit count admits every dyadic split")
			finite, scale, counts, divisible := scales[0], scales[1], scales[2], scales[3]
			pitch := b.TermAs[Real]("calibration_pitch(G)")
			digits := b.TermAs[Fun[prime, Nat]]("raw_digits(K, G, q, d, M)")
			deficits := b.Have(
				"At each prime the root deficit is bounded by its local loss",
				Statement{
					Binders:    "∀P:set(complex).",
					Hypotheses: []string{"P ∈ S"},
					Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
						"    term_list_deficit(rescaled_system(V, Z).filter, " +
						"        «field»(V, Z), " +
						"        «valuation»(V, Z), " +
						"        «price»(V, Z), " +
						"        «fresh»(V, Z, G, B, X, P), " +
						"        «groups»(B, X, P), " +
						"        «leaves»(G), " +
						"        «reading», " +
						"        «copies»(G, γ, Y, β, X, P), " +
						"        «tap»(V, Z, G, Y, h, P), " +
						"        λk:num. &0, " +
						"        1), " +
						"    λi:prod(num, num). «loss»(c, h, G, K, q, d, M, F, P))",
				},
				Derive(func(f *Argument) {
					P := f.FixAs[prime]("P")
					inside := f.Assume()
					saturation := tree[2].At(
						pitch,
						H,
						K,
						Θ,
						V,
						C,
						p,
						t,
						Z,
						f.TermAs[FieldOps[Nat]]("F(P)"),
						f.TermAs[Nat]("raw_digits(K, G, q, d, M, P)"),
						f.TermAs[GroupOps[Nat]]("Y(P)"),
						f.TermAs[GroupOps[Nat]]("B(P)"),
						f.TermAs[Op[Nat]]("υ(P)"),
						f.TermAs[Op[Nat]]("χ(P)"),
						f.TermAs[Fun2[Nat, Nat, GroupOps[Nat]]]("X(P)"),
						f.TermAs[gate]("ψ(P)"),
						f.TermAs[Op[Nat]]("γ(P)"),
						f.TermAs[gate]("β(P)"),
						h)
					f.Show(
						"Apply saturation to the convolution tree on the digits at this prime",
						By(
							positive,
							small,
							cost,
							limit,
							tests,
							sectorAngles,
							height,
							inside,
							counts.At(P),
							divisible.At(P),
							codings.At(P),
							saturation))
				}))

			mass := RawPrimeMass.At(K, Θ, x, G, q, d, M, δ, μ, Q, T, a1, a2, j, S, F)
			filter := b.TermAs[Set[Set[index]]]("rescaled_system(V, Z).filter")
			field := b.TermAs[Fun[index, FieldOps[scalar]]]("«field»(V, Z)")
			valuation := b.TermAs[Fun2[index, scalar, Real]]("«valuation»(V, Z)")
			price := b.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»(V, Z)")
			total := GateTreeCostSum.At(
				filter,
				field,
				valuation,
				price,
				pitch,
				depth,
				S,
				B,
				Y,
				X,
				γ,
				β,
				F,
				digits,
				υ,
				a0,
				h,
				c,
				b.TermAs[Real]("&8 * &nf_degree(K)"),
				b.TermAs[Real]("&nf_degree(K) * raw_width(G, q, d, M)"),
				b.TermAs[Nat]("calibration_batch(G)"))
			b.Show(
				"Sum the admissible projections using the exact logarithmic mass and the common scale",
				ByArith(
					host,
					batch,
					packet,
					raw,
					nonzero,
					frame,
					modulus,
					support,
					sizes,
					system,
					finite,
					floor,
					height,
					scale,
					tree[0],
					positive,
					width,
					counts,
					widths,
					rootOrder,
					ordered,
					trees,
					deficits,
					mass,
					total))
		})
		a.Show(
			"Use the same constants throughout the window",
			SplitConj(
				Case(
					"Both constants are positive",
					By(tree[0], tree[1])),
				Case(
					"All families of active prime trees satisfy the bound",
					bound)))
	}),
})}
