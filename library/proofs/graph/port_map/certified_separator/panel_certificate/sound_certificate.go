package panel_certificate

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PanelStackBases — the five constants of a stacked panel label are positive
// and the alphabet (M + n + 2)¹⁰⁰⁰ is the square of the stacking base C. With
// P = M + n + 2 and Q = M(n+1)⁴ + 2, neither of them 0, the tree base B = Q⁴,
// the label base L = Q²⁰, the field base W = P¹⁰, the tag base Γ = P⁶ and
// C = P⁵⁰⁰ are powers of numbers that are not 0, and P¹⁰⁰⁰ is P⁵⁰⁰·P⁵⁰⁰.
var PanelStackBases = panelStackBasesThm{family.Add(registry.ProofEntry{
	Name: "PanelStackBases",
	Key:  "prop_61c8f3ffd2abc598",
	Build: family.Theorem(Statement{
		Binders: "∀M n B L W Γ C:num.",
		Hypotheses: []string{
			"B = (M * (n + 1) ^ 4 + 2) ^ 4",
			"L = (M * (n + 1) ^ 4 + 2) ^ 20",
			"W = (M + n + 2) ^ 10",
			"Γ = (M + n + 2) ^ 6",
			"C = (M + n + 2) ^ 500",
		},
		Conclusion: "0 < B ∧ 0 < L ∧ 0 < W ∧ 0 < Γ ∧ 0 < C ∧ (M + n + 2) ^ 1000 = C * C",
	}, func(a *Argument, M, n, B, L, W, Γ, C *Expr[Nat], base, letters, wide, tagged, half Fact) {
		P := a.TermAs[Nat]("M + n + 2")
		Q := a.TermAs[Nat]("M * (n + 1) ^ 4 + 2")
		nonzero := a.Have(
			"neither Q nor P is 0",
			"M * (n + 1) ^ 4 + 2 ≠ 0 ∧ M + n + 2 ≠ 0",
			ByArith())
		bases := a.Have(
			"so the four bases, powers of them, are positive",
			"0 < B ∧ 0 < L ∧ 0 < W ∧ 0 < Γ",
			By(
				base,
				letters,
				wide,
				tagged,
				nonzero,
				nat_order.PowPositive.At(Q, a.TermAs[Nat]("4")),
				nat_order.PowPositive.At(Q, a.TermAs[Nat]("20")),
				nat_order.PowPositive.At(P, a.TermAs[Nat]("10")),
				nat_order.PowPositive.At(P, a.TermAs[Nat]("6"))))
		stacking := a.Have(
			"and so is C",
			"0 < C",
			By(Normalized, half, nonzero, nat_order.PowPositive.At(P, a.TermAs[Nat]("500"))))
		square := a.Have(
			"P¹⁰⁰⁰ is P⁵⁰⁰ · P⁵⁰⁰",
			"(M + n + 2) ^ 1000 = C * C",
			ByArith(half, nat_arith.PowAdd.At(P, a.TermAs[Nat]("500"), a.TermAs[Nat]("500"))))
		a.Show(
			"the five constants are positive and the alphabet is C · C",
			By(bases, stacking, square))
	}),
})}

// PanelStackAlphabet — the bounds a stacked panel label is checked under, in
// the bases the checks are stated in. With P = M + n + 2 and Q = M(n+1)⁴ + 2,
// the tree base B = Q⁴ exceeds M and n and is at least 4; the dart codes and
// the terminal indices fit below the tag base Γ = P⁶, a dart field and a total
// below the field base W = P¹⁰ (PanelAlphabet); and a panel label, below L·W⁵
// with L = Q²⁰, and a tree label in base B, below B⁵, both fit below C = P⁵⁰⁰:
// M + 3 and n + 1 are at most P, so Q is at most P⁵ and Q²⁰ at most P¹⁰⁰.
var PanelStackAlphabet = panelStackAlphabetThm{family.Add(registry.ProofEntry{
	Name: "PanelStackAlphabet",
	Key:  "prop_3123eb8e40341701",
	Build: family.Sections(Statement{
		Binders: "∀M n B L W Γ C:num.",
		Hypotheses: []string{
			"0 < M",
			"0 < n",
			"B = (M * (n + 1) ^ 4 + 2) ^ 4",
			"L = (M * (n + 1) ^ 4 + 2) ^ 20",
			"W = (M + n + 2) ^ 10",
			"Γ = (M + n + 2) ^ 6",
			"C = (M + n + 2) ^ 500",
		},
		Conclusion: "M < B ∧ " +
			"n < B ∧ " +
			"4 ≤ B ∧ " +
			"4 * (M * (n + 1) ^ 4) ≤ Γ ∧ " +
			"n ≤ Γ ∧ " +
			"8 * (M * Γ) ≤ W ∧ " +
			"4 * M + 2 * n + 2 < W ∧ " +
			"L * W ^ 5 ≤ C ∧ " +
			"B ^ 5 ≤ C",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A panel label and a tree label both fit below P⁵⁰⁰.
		stacked := ctx.Lemma(Statement{
			Binders: "∀M n:num.",
			Hypotheses: []string{
				"0 < M",
				"0 < n",
			},
			Conclusion: "(M * (n + 1) ^ 4 + 2) ^ 20 * ((M + n + 2) ^ 10) ^ 5 ≤ (M + n + 2) ^ 500 ∧ " +
				"((M * (n + 1) ^ 4 + 2) ^ 4) ^ 5 ≤ (M + n + 2) ^ 500",
		}, func(a *Argument, M, n *Expr[Nat], positive Fact) {
			Q, qDef := a.LetAs[Nat]("Q", "M * (n + 1) ^ 4 + 2")
			P, pDef := a.LetAs[Nat]("P", "M + n + 2")
			sizes := a.Have(
				"M + 3, n + 1 and 4 are at most P",
				"M + 3 ≤ P ∧ n + 1 ≤ P ∧ 4 ≤ P",
				ByArith(positive, pDef))
			fourth := a.Have(
				"so (n + 1)⁴ is at most P⁴",
				"(n + 1) ^ 4 ≤ P ^ 4",
				By(sizes, nat_order.PowBaseMonotone.At(a.TermAs[Nat]("n + 1"), P, a.TermAs[Nat]("4"))))
			product := a.Have(
				"and (M + 3)(n + 1)⁴ is at most P⁵",
				"(M + 3) * (n + 1) ^ 4 ≤ P * P ^ 4",
				By(
					sizes,
					fourth,
					nat_order.LessEqMul2.At(
						a.TermAs[Nat]("M + 3"), P, a.TermAs[Nat]("(n + 1) ^ 4"), a.TermAs[Nat]("P ^ 4"))))
			room := a.Have(
				"so Q is at most P⁵",
				"Q ≤ P ^ 5",
				ByArith(product, qDef))
			power := a.Have(
				"so Q²⁰ is at most P¹⁰⁰",
				"Q ^ 20 ≤ P ^ 100",
				ByArith(
					GroupPremises(room, nat_order.PowBaseMonotone.At(Q, a.TermAs[Nat]("P ^ 5"), a.TermAs[Nat]("20"))),
					nat_arith.PowPow.At(P, a.TermAs[Nat]("5"), a.TermAs[Nat]("20"))))
			nonzero := a.Have(
				"P is not 0",
				"P ≠ 0",
				ByArith(sizes))
			upper := a.Have(
				"P³⁵⁰ and P⁴⁰⁰ are positive",
				"1 ≤ P ^ 350 ∧ 1 ≤ P ^ 400",
				ByArith(
					a.Have(
						"they are not 0",
						"0 < P ^ 350 ∧ 0 < P ^ 400",
						By(
							nonzero,
							nat_order.PowPositive.At(P, a.TermAs[Nat]("350")),
							nat_order.PowPositive.At(P, a.TermAs[Nat]("400"))))))
			label := a.Have(
				"a panel label is below Q²⁰·P⁵⁰, at most P¹⁵⁰, so below P⁵⁰⁰",
				"Q ^ 20 * (P ^ 10) ^ 5 ≤ P ^ 500",
				ByArith(
					power,
					upper,
					nat_arith.PowPow.At(P, a.TermAs[Nat]("10"), a.TermAs[Nat]("5")),
					nat_arith.PowAdd.At(P, a.TermAs[Nat]("100"), a.TermAs[Nat]("50")),
					nat_arith.PowAdd.At(P, a.TermAs[Nat]("150"), a.TermAs[Nat]("350"))))
			tree := a.Have(
				"a tree label in base Q⁴ is below Q²⁰, so below P⁵⁰⁰",
				"(Q ^ 4) ^ 5 ≤ P ^ 500",
				ByArith(
					power,
					upper,
					nat_arith.PowPow.At(Q, a.TermAs[Nat]("4"), a.TermAs[Nat]("5")),
					nat_arith.PowAdd.At(P, a.TermAs[Nat]("100"), a.TermAs[Nat]("400"))))
			a.Show(
				"both bounds",
				By(label, tree))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			M, n, B, L, W, Γ, C *Expr[Nat],
			mPositive, nPositive, base, letters, wide, tagged, half Fact,
		) {
			Q := a.TermAs[Nat]("M * (n + 1) ^ 4 + 2")
			four := a.TermAs[Nat]("4")
			room := a.Have(
				"B exceeds M and n and is at least 4",
				"M < B ∧ n < B ∧ 4 ≤ B",
				ByArith(
					mPositive,
					base,
					nat_order.LessEqSelfPow.At(Q, four),
					nat_order.PowBaseMonotone.At(a.TermAs[Nat]("2"), Q, four)))
			fits := a.Have(
				"the fields fit below their bases, and the two labels below C",
				"4 * (M * (n + 1) ^ 4) ≤ Γ ∧ "+
					"n ≤ Γ ∧ "+
					"8 * (M * Γ) ≤ W ∧ "+
					"4 * M + 2 * n + 2 < W ∧ "+
					"L * W ^ 5 ≤ C ∧ "+
					"B ^ 5 ≤ C",
				tagged.Rw(),
				wide.Rw(),
				letters.Rw(),
				base.Rw(),
				half.Rw(),
				By(mPositive, nPositive, PanelAlphabet.At(M, n), At(stacked, M, n)))
			a.Show(
				"the nine bounds",
				By(room, fits))
		})
	}),
})}

// PanelCertificateSound — one radius-one check certifies disk patches, as
// PanelCertificate does, and is sound on every named port map. A label stacks
// the panel label below C = (M + n + 2)⁵⁰⁰ and, above it, a rooted tree label
// whose names put the vertex of the first terminal first; a passing labeling
// passes both layers (PortChecksStack). On a patch the panel labels exist
// exactly on a disk and are unique (PanelChecksExist, PanelChecksUnique,
// PanelChecksDisk), and the rooted labels exist and are unique
// (PanelRootedExist, PanelRootedUnique), so exactly one stacked labeling
// passes (PortChecksStackUnique). On any nonempty port map with distinct names
// below M and n distinct terminals among its darts, a passing label makes the
// map a patch (PanelRootedSound) and then a disk (PanelChecksDisk).
var PanelCertificateSound = panelCertificateSoundThm{family.Add(registry.ProofEntry{
	Name: "PanelCertificateSound",
	Key:  "prop_6ed9bf688124d769",
	Reading: "For every M and n one radius-one check over an alphabet of (M+n+2)^1000 " +
		"letters does two things. On a patch (a connected port map with n > 0 distinct " +
		"open terminals) with distinct names below M, the patch is a disk exactly when " +
		"one labeling, and only one, passes. On any nonempty port map with distinct names " +
		"below M and n distinct terminals among its darts, a passing labeling makes the " +
		"map a patch and a disk. The names and the terminals are inputs of the check.",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num.",
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p:(num → num). " +
			"    (port_patch(V, σ, n, b) ∧ port_names(V, M, p) ⇒ " +
			"        (port_disk(V, σ, n, b) ⇔ " +
			"            ∃!z:(num → num). " +
			"                port_checks(V, σ, panel_label(M, n, b, p), (M + n + 2) ^ 1000, t, z))) ∧ " +
			"    (port_map_on(V, σ) ∧ " +
			"        port_names(V, M, p) ∧ " +
			"        V ≠ ∅ ∧ " +
			"        injective_on({i:num | i < n}, b) ∧ " +
			"        port_boundary(n, b) ⊆ port_darts(V) ∧ " +
			"        (∃z:(num → num). " +
			"            port_checks(V, σ, panel_label(M, n, b, p), (M + n + 2) ^ 1000, t, z)) ⇒ " +
			"        port_patch(V, σ, n, b) ∧ port_disk(V, σ, n, b))",
		Abbrev: Abbrev{
			// The check: the panel check on the residue mod C and the rooted test on the
			// quotient by C. The stacking base C, the bases of «check» and the rooted
			// names q are fixed in the proof.
			{Name: "stack", Text: "λa x:num. λP Q Z:(num → num). " +
				"    «check»(a, rem(x, C), P, Q, λi:num. rem(Z(i), C)) ∧ " +
				"    port_rooted_test(M, n, B, q, a, div(x, C), P, Q, λi:num. div(Z(i), C))"},
		},
	}, func(a *Argument, M, n *Expr[Nat]) {
		B, base := a.LetAs[Nat]("B", "(M * (n + 1) ^ 4 + 2) ^ 4")
		L, letters := a.LetAs[Nat]("L", "(M * (n + 1) ^ 4 + 2) ^ 20")
		W, wide := a.LetAs[Nat]("W", "(M + n + 2) ^ 10")
		Γ, tagged := a.LetAs[Nat]("Γ", "(M + n + 2) ^ 6")
		C, half := a.LetAs[Nat]("C", "(M + n + 2) ^ 500")
		// The rooted names are obtained with their rule stated at every label, the form
		// PanelRootedExist reads it in.
		q, rootedName := a.ObtainAs[Fun[Nat, Nat]](
			"rooted names: 0 for a label holding the first terminal, the label plus one otherwise",
			"∃q:(num → num). ∀a:num. q(a) = COND(«first»(a), 0, a + 1)",
			Witness(a.TermAs[Fun[Nat, Nat]]("λa:num. COND(«first»(a), 0, a + 1)")),
			Basic())
		constants := a.Conjuncts(
			GroupPremises(base, letters, wide, tagged, half, At(PanelStackBases, M, n, B, L, W, Γ, C)),
			"B is positive",
			"L is positive",
			"W is positive",
			"Γ is positive",
			"C is positive",
			"the alphabet is C · C")
		bPositive, lPositive, wPositive, gPositive := constants[0], constants[1], constants[2], constants[3]
		cPositive, square := constants[4], constants[5]
		a.Take(a.Term("«stack»"))
		V := a.FixAs[Set[Nat]]("V")
		σ := a.FixAs[Fun[portDart, portDart]]("σ")
		b := a.FixAs[Fun[Nat, portDart]]("b")
		p := a.FixAs[Fun[Nat, Nat]]("p")
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		check, rootedTest := a.Term("«check»"), a.Term("port_rooted_test(M, n, B, q)")
		// Both layers are tested under the panel labels: the input of the lower layer is the
		// input itself.
		sameInput := a.Term("λa d:num. a")
		layers := a.Have(
			"the residues mod C of a passing labeling pass the panel "+
				"checks and its quotients the rooted checks, both below C",
			Statement{
				Binders: "∀z:(num → num).",
				Hypotheses: []string{
					"port_checks(V, σ, «label», (M + n + 2) ^ 1000, «stack», z)",
				},
				Conclusion: "port_checks(V, σ, «label», C, «check», λu:num. rem(z(u), C)) ∧ " +
					"port_checks(V, σ, «label», C, port_rooted_test(M, n, B, q), λu:num. div(z(u), C))",
			},
			Derive(func(c *Argument) {
				z := c.FixAs[Fun[Nat, Nat]]("z")
				passes := c.Assume()
				c.Show(
					"the stacked check splits into its two layers",
					By(
						passes,
						square,
						cPositive,
						At(PortChecksStack, V, σ, label, C, C, sameInput, check, rootedTest, z)))
			}))
		a.Do(SplitConj(
			Case(
				"on a named patch, a disk carries exactly one passing "+
					"labeling, and a passing labeling makes the patch a disk",
				Derive(func(c *Argument) {
					given := c.Conjuncts(
						c.Assume(),
						"V, σ, n and b form a patch",
						"p names V below M")
					patch, named := given[0], given[1]
					facts := c.Conjuncts(
						GroupPremises(patch, named, PanelPatchFacts.At(M, n, V, σ, b, p)),
						"the terminals are darts",
						"the first terminal sits at a vertex",
						"M is positive",
						"n is positive")
					portMap := c.Conjuncts(
						c.Unfolded(patch, port_map.PortPatchDef),
						"σ is a port map on V",
						"V is connected",
						"there is a terminal",
						"the terminals are distinct",
						"the terminals are open darts")[0]
					room := c.Conjuncts(
						GroupPremises(
							facts[2],
							facts[3],
							base,
							letters,
							wide,
							tagged,
							half,
							At(PanelStackAlphabet, M, n, B, L, W, Γ, C)),
						"B exceeds M",
						"B exceeds n",
						"B is at least 4",
						"the dart codes fit below Γ",
						"the terminal indices fit below Γ",
						"a dart field fits below W",
						"a total fits below W",
						"a panel label fits below C",
						"a rooted tree label fits below C")
					codes, indices, field, total, panelFits, treeFits :=
						room[3], room[4], room[5], room[6], room[7], room[8]
					c.Iff()
					c.Forward(
						"a disk carries exactly one passing labeling",
						func(d *Argument, disk Fact) {
							w, panel := d.ObtainAs[Fun[Nat, Nat]](
								"a labeling passing the panel checks below C",
								"∃w:(num → num). port_checks(V, σ, «label», C, «check», w)",
								By(GroupPremises(
									patch,
									named,
									base,
									letters,
									codes,
									indices,
									field,
									total,
									panelFits,
									disk,
									PanelChecksExist.At(M, n, B, L, W, Γ, C, V, σ, b, p))))
							y, rooted := d.ObtainAs[Fun[Nat, Nat]](
								"a labeling passing the rooted checks below B⁵",
								"∃y:(num → num). port_checks(V, σ, «label», B ^ 5, port_rooted_test(M, n, B, q), y)",
								By(GroupPremises(patch, named, base, rootedName, At(PanelRootedExist, M, n, B, V, σ, b, p, q))))
							readY := d.Conjuncts(
								GroupPremises(rooted, At(PanelRootedRead, M, n, B, d.TermAs[Nat]("B ^ 5"), V, σ, b, p, q, y)),
								"y vanishes off V",
								"y is below B⁵ on V",
								"y passes the tree test on the names q",
								"a vertex of depth 0 under y holds the first terminal",
								"behind the port of a terminal lies a vertex with the same label, at the same port")
							yBelow := d.Have(
								"so y is below C on V",
								"∀u:num. u ∈ V ⇒ y(u) < C",
								Derive(func(e *Argument) {
									u := e.FixAs[Nat]("u")
									inV := e.Assume()
									e.Show(
										"B⁵ is at most C",
										ByArith(inV, readY[1].At(u), treeFits))
								}))
							atVertices := d.Have(
								"y passes the rooted test at every vertex",
								Statement{
									Binders: "∀u:num.",
									Hypotheses: []string{
										"u ∈ V",
									},
									Conclusion: "port_rooted_test(M, " +
										"    n, " +
										"    B, " +
										"    q, " +
										"    «label»(u), " +
										"    y(u), " +
										"    λi:num. snd(σ((u, i))), " +
										"    λi:num. «label»(«far»(u, i)), " +
										"    λi:num. y(«far»(u, i)))",
								},
								By(rooted, At(PanelRootedChecks, M, n, B, d.TermAs[Nat]("B ^ 5"), V, σ, b, p, q, y)))
							rootedC := d.Have(
								"and y passes the rooted checks below C",
								"port_checks(V, σ, «label», C, port_rooted_test(M, n, B, q), y)",
								By(readY[0], yBelow, atVertices, At(PanelRootedChecks, M, n, B, C, V, σ, b, p, q, y)))
							onlyRooted := d.Have(
								"y is the only labeling passing the rooted checks below C",
								"∀x':(num → num). port_checks(V, σ, «label», C, port_rooted_test(M, n, B, q), x') ⇒ x' = y",
								Derive(func(e *Argument) {
									other := e.FixAs[Fun[Nat, Nat]]("x'")
									passes := e.Assume()
									e.Show(
										"two labelings passing the rooted checks are equal",
										By(GroupPremises(
											portMap,
											bPositive,
											passes,
											rootedC,
											At(PanelRootedUnique, M, n, B, C, V, σ, b, p, q, other, y))))
								}))
							onlyPanel := d.Have(
								"and w the only one passing the panel checks below C",
								"∀w':(num → num). port_checks(V, σ, «label», C, «check», w') ⇒ w' = w",
								Derive(func(e *Argument) {
									other := e.FixAs[Fun[Nat, Nat]]("w'")
									passes := e.Assume()
									e.Show(
										"two labelings passing the panel checks are equal",
										By(GroupPremises(
											patch,
											named,
											bPositive,
											lPositive,
											wPositive,
											gPositive,
											passes,
											panel,
											PanelChecksUnique.At(M, n, B, L, W, Γ, C, V, σ, b, p, other, w))))
								}))
							d.Do(square.Rw())
							d.Show(
								"so exactly one labeling passes the stack of the two checks",
								By(
									cPositive,
									rootedC,
									onlyRooted,
									panel,
									onlyPanel,
									At(PortChecksStackUnique, V, σ, label, C, C, sameInput, check, rootedTest, y, w)))
						})
					c.Backward(
						"a passing labeling makes the patch a disk",
						func(d *Argument, unique Fact) {
							z, sole := d.UnpackAs[Fun[Nat, Nat]](unique, "z")
							passes := d.Have(
								"z passes the checks",
								"port_checks(V, σ, «label», (M + n + 2) ^ 1000, «stack», z)",
								By(sole.At(z)))
							parts := d.Conjuncts(
								GroupPremises(passes, layers.At(z)),
								"its residues pass the panel checks below C",
								"its quotients pass the rooted checks below C")
							d.Show(
								"the panel checks make the patch a disk",
								By(GroupPremises(
									patch,
									named,
									base,
									letters,
									parts[0],
									PanelChecksDisk.At(
										M, n, B, L, W, Γ, C, V, σ, b, p, d.TermAs[Fun[Nat, Nat]]("λu:num. rem(z(u), C)")))))
						})
				})),
			Case(
				"a nonempty named map with distinct terminals among "+
					"its darts that a labeling passes is a patch and a disk",
				Derive(func(c *Argument) {
					given := c.Conjuncts(
						c.Assume(),
						"σ is a port map on V",
						"p names V below M",
						"V is not empty",
						"the terminals are distinct",
						"the terminals are darts",
						"some labeling passes")
					portMap, named, occupied, distinct, onDarts := given[0], given[1], given[2], given[3], given[4]
					z, passes := c.UnpackAs[Fun[Nat, Nat]](given[5], "z")
					parts := c.Conjuncts(
						GroupPremises(passes, layers.At(z)),
						"its residues pass the panel checks below C",
						"its quotients pass the rooted checks below C")
					patch := c.Have(
						"the rooted checks make the map a patch",
						"port_patch(V, σ, n, b)",
						By(GroupPremises(
							portMap,
							named,
							distinct,
							onDarts,
							occupied,
							parts[1],
							At(PanelRootedSound, M, n, B, C, V, σ, b, p, q, c.TermAs[Fun[Nat, Nat]]("λu:num. div(z(u), C)")))))
					disk := c.Have(
						"and the panel checks a disk",
						"port_disk(V, σ, n, b)",
						By(GroupPremises(
							patch,
							named,
							base,
							letters,
							parts[0],
							PanelChecksDisk.At(
								M, n, B, L, W, Γ, C, V, σ, b, p, c.TermAs[Fun[Nat, Nat]]("λu:num. rem(z(u), C)")))))
					c.Show(
						"a patch and a disk",
						By(patch, disk))
				}))))
	}),
})}
