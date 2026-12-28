package panel_naming

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PanelNamingCertificate — for every M and every n > 0 one radius-one check
// over an alphabet of (M + n + 2)¹⁰⁰⁰ letters, reading only the marks ρ, and
// one reading ν of names off the labels certify the panels: on a panel with at
// most M vertices exactly one labeling passes; on a port map with exactly one
// vertex marked 1 a passing labeling makes it a panel whose names ν tell its
// vertices apart below M; and on a nonempty port map a passing labeling finds a
// vertex marked 1. A label stacks the panel label below C = (M + n + 2)⁵⁰⁰ and,
// above it, a naming label; the panel checks read the names the naming labels
// give plus M times the marks, and a passing labeling passes both layers
// (PortChecksStack). On a panel the naming labels exist and are unique
// (MarkedNamesExist, MarkedNamesUnique), their names with the marks are the
// panel labels (PanelMarkLabel), so the panel labels exist and are unique
// (PanelChecksExist, PanelChecksUnique), and exactly one stacked labeling
// passes (PortChecksStackUnique). Under one vertex marked 1 the naming labels
// make the map connected with n marked vertices, each reading itself behind
// port 0 (MarkedNamesSound), the run and chain tests give every index to one
// marked vertex (PanelMarksEach), so the marks list the terminals of a patch
// (PanelFromMarks), which the panel checks make a disk (PanelChecksDisk). On a
// nonempty map every vertex reaches a vertex marked 1 (MarkedNamesRooted).
var PanelNamingCertificate = panelNamingCertificateThm{family.Add(registry.ProofEntry{
	Name: "PanelNamingCertificate",
	Key:  "prop_6000288f2c6ce7c0",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num.",
		Hypotheses: []string{
			"0 < n",
		},
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃ν:(num → num). " +
			"    (∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ:(num → num). " +
			"        port_map_on(V, σ) ∧ card(V) ≤ M ∧ port_panel(V, σ, n, ρ) ⇒ " +
			"        ∃!y:(num → num). port_checks(V, σ, ρ, (M + n + 2) ^ 1000, t, y)) ∧ " +
			"    (∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
			"        port_map_on(V, σ) ∧ " +
			"        card({v:num | v ∈ V ∧ ρ(v) = 1}) = 1 ∧ " +
			"        port_checks(V, σ, ρ, (M + n + 2) ^ 1000, t, y) ⇒ " +
			"        port_panel(V, σ, n, ρ) ∧ port_names(V, M, λv:num. ν(y(v)))) ∧ " +
			"    (∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
			"        port_map_on(V, σ) ∧ V ≠ ∅ ∧ port_checks(V, σ, ρ, (M + n + 2) ^ 1000, t, y) ⇒ " +
			"        ∃v:num. v ∈ V ∧ ρ(v) = 1)",
		Abbrev: Abbrev{
			// The check: the panel check on the residue mod C, under the name read off
			// the quotient plus M times the mark, and the naming test on the quotient
			// by C. The bases B, L, W, Γ and C are fixed in the proof.
			{Name: "stack", Text: "λa x:num. λP Q Z:(num → num). " +
				"    «check»(«root»(div(x, C)) + M * a, " +
				"        rem(x, C), " +
				"        P, " +
				"        λi:num. «root»(div(Z(i), C)) + M * Q(i), " +
				"        λi:num. rem(Z(i), C)) ∧ " +
				"    port_name_test(M, n, B, a, div(x, C), P, Q, λi:num. div(Z(i), C))"},
		},
	}, func(a *Argument, M, n *Expr[Nat], positive Fact) {
		B, base := a.LetAs[Nat]("B", "(M * (n + 1) ^ 4 + 2) ^ 4")
		L, letters := a.LetAs[Nat]("L", "(M * (n + 1) ^ 4 + 2) ^ 20")
		W, wide := a.LetAs[Nat]("W", "(M + n + 2) ^ 10")
		Γ, tagged := a.LetAs[Nat]("Γ", "(M + n + 2) ^ 6")
		C, half := a.LetAs[Nat]("C", "(M + n + 2) ^ 500")
		constants := a.Conjuncts(
			GroupPremises(
				base, letters, wide, tagged, half, At(panel_certificate.PanelStackBases, M, n, B, L, W, Γ, C)),
			"B is positive",
			"L is positive",
			"W is positive",
			"Γ is positive",
			"C is positive",
			"the alphabet is C · C")
		bPositive, lPositive, wPositive, gPositive := constants[0], constants[1], constants[2], constants[3]
		cPositive, square := constants[4], constants[5]
		a.Take(a.Term("«stack»"))
		a.Take(a.TermAs[Fun[Nat, Nat]]("λy:num. «root»(div(y, C))"))
		check := a.Term("«check»")
		nameTest := a.Term("port_name_test(M, n, B)")
		// The panel checks read, as the name of a vertex of mark a with naming label y, the root
		// field of y plus M·a.
		nameOf := a.Term("λa y:num. «root»(y) + M * a")
		rootZero := a.Have(
			"the root field of 0 is 0",
			"«root»(0) = 0",
			By(Normalized, nat_div_mod.ZeroDiv.At(B), nat_div_mod.ZeroMod.At(B)))
		atZero := a.Have(
			"so the name computed from the mark 0 and the label 0 is 0",
			"«root»(0) + M * 0 = 0",
			ByArith(rootZero))
		local := At(MarkedNamesLocal, M, n, B)
		layers := a.Have(
			"a passing labeling's residues pass the panel checks under the names "+
				"its quotients give, and its quotients the naming test at every vertex",
			Statement{
				Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num).",
				Hypotheses: []string{
					"port_checks(V, σ, ρ, (M + n + 2) ^ 1000, «stack», y)",
				},
				Conclusion: "port_checks(V, " +
					"    σ, " +
					"    λu:num. «root»(div(y(u), C)) + M * ρ(u), " +
					"    C, " +
					"    «check», " +
					"    λu:num. rem(y(u), C)) ∧ " +
					"(∀v:num. " +
					"    v ∈ V ⇒ " +
					"    port_name_test(M, " +
					"        n, " +
					"        B, " +
					"        ρ(v), " +
					"        div(y(v), C), " +
					"        λi:num. snd(σ((v, i))), " +
					"        λi:num. ρ(fst(σ((v, i)))), " +
					"        λi:num. div(y(fst(σ((v, i)))), C)))",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[Set[Nat]]("V")
				σ := c.FixAs[Fun[portDart, portDart]]("σ")
				ρ := c.FixAs[Fun[Nat, Nat]]("ρ")
				y := c.FixAs[Fun[Nat, Nat]]("y")
				passes := c.Assume()
				both := c.Conjuncts(
					c.Have(
						"the stacked check splits into its two layers",
						"port_checks(V, σ, λu:num. «root»(div(y(u), C)) + M * ρ(u), C, «check», λu:num. rem(y(u), C)) ∧ "+
							"port_checks(V, σ, ρ, C, port_name_test(M, n, B), λu:num. div(y(u), C))",
						By(
							passes,
							square,
							cPositive,
							atZero,
							At(panel_certificate.PortChecksStack, V, σ, ρ, C, C, nameOf, check, nameTest, y))),
					"its residues pass the panel checks under the names its quotients give",
					"its quotients pass the naming checks")
				read := c.Conjuncts(
					GroupPremises(
						local,
						both[1],
						At(
							panel_certificate.PortChecksRead,
							V,
							σ,
							ρ,
							C,
							c.TermAs[Fun[Nat, Nat]]("λu:num. div(y(u), C)"),
							nameTest)),
					"the quotients vanish off V",
					"the quotients are below C on V",
					"the quotients pass the naming test at every vertex")
				c.Show(
					"the panel checks of the residues, and the naming test of the quotients",
					By(both[0], read[2]))
			}))
		a.Do(SplitConjAll(
			Case(
				"on a panel of at most M vertices exactly one labeling passes",
				Derive(func(c *Argument) {
					V := c.FixAs[Set[Nat]]("V")
					σ := c.FixAs[Fun[portDart, portDart]]("σ")
					ρ := c.FixAs[Fun[Nat, Nat]]("ρ")
					given := c.Conjuncts(
						c.Assume(),
						"σ is a port map on V",
						"V has at most M vertices",
						"ρ marks the terminals of a disk")
					portMap, small := given[0], given[1]
					b, panel := c.UnpackAs[Fun[Nat, portDart]](
						c.Unfolded(given[2], panel_certificate.PortPanelDef),
						"b")
					listing := c.Conjuncts(
						panel,
						"the marks list the terminals b",
						"V, σ, n and b form a patch",
						"and a disk")
					marked, patch, disk := listing[0], listing[1], listing[2]
					sits := c.Conjuncts(
						c.Unfolded(marked, panel_certificate.PortMarkedDef),
						"the terminals sit at port 0 of vertices marked with their indices plus one",
						"every marked vertex holds a terminal")[0]
					connected := c.Conjuncts(
						c.Unfolded(patch, port_map.PortPatchDef),
						"σ is a port map on V",
						"V is connected",
						"there is a terminal",
						"the terminals are distinct",
						"the terminals are open darts")[1]
					marks := c.Conjuncts(
						GroupPremises(marked, patch, At(PanelMarks, n, V, σ, ρ, b)),
						"one vertex is marked 1",
						"every mark is at most n",
						"n vertices are marked",
						"port 0 of each marked vertex is open")
					oneRoot, bounded, counted, open := marks[0], marks[1], marks[2], marks[3]
					occupied := c.Have(
						"V is not empty: it holds the vertex of the first terminal",
						"V ≠ ∅",
						BySets(positive, sits.At(c.TermAs[Nat]("0"))))
					finite := c.Have(
						"V is finite",
						"finite(V)",
						By(portMap, port_map.PortMapOnDef.At(V, σ)))
					mPositive := c.Have(
						"so M, at least the number of vertices, is positive",
						"0 < M",
						ByArith(small, occupied, GroupPremises(finite, cardinality.CardEqZero.At(V))))
					room := c.Conjuncts(
						GroupPremises(
							mPositive,
							positive,
							base,
							letters,
							wide,
							tagged,
							half,
							At(panel_certificate.PanelStackAlphabet, M, n, B, L, W, Γ, C)),
						"B exceeds M",
						"B exceeds n",
						"B is at least 4",
						"the dart codes fit below Γ",
						"the terminal indices fit below Γ",
						"a dart field fits below W",
						"a total fits below W",
						"a panel label fits below C",
						"a naming label fits below C")
					codes, indices, field, total, panelFits, namingFits :=
						room[3], room[4], room[5], room[6], room[7], room[8]
					x, labeling := c.UnpackAs[Fun[Nat, Nat]](
						GroupPremises(
							portMap,
							connected,
							oneRoot,
							small,
							bounded,
							counted,
							open,
							room[0],
							room[1],
							room[2],
							At(MarkedNamesExist, M, n, B, V, σ, ρ)),
						"x")
					naming := c.Conjuncts(
						labeling,
						"x vanishes off V",
						"x is below B⁵ on V",
						"x passes the naming test at every vertex")
					vanishes, belowTree, namedX := naming[0], naming[1], naming[2]
					roots := c.Conjuncts(
						GroupPremises(portMap, bPositive, oneRoot, namedX, At(MarkedNamesSound, M, n, B, V, σ, ρ, x)),
						"V is connected",
						"the roots of x name V apart below M",
						"every mark is at most n",
						"n vertices are marked",
						"port 0 of each marked vertex is open")
					// The panel label «label» reads its names off a function named p.
					p, pDef := c.ObtainAs[Fun[Nat, Nat]](
						"name each vertex by the root field of x",
						"∃p:(num → num). p = (λv:num. «root»(x(v)))",
						Witness(c.TermAs[Fun[Nat, Nat]]("λv:num. «root»(x(v))")),
						Basic())
					named := c.Have(
						"p names V apart below M",
						"port_names(V, M, p)",
						By(Normalized, roots[1], pDef))
					w, panelLabels := c.UnpackAs[Fun[Nat, Nat]](
						GroupPremises(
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
							panel_certificate.PanelChecksExist.At(M, n, B, L, W, Γ, C, V, σ, b, p)),
						"w")
					xBelow := c.Have(
						"so x is below C on V",
						"∀u:num. u ∈ V ⇒ x(u) < C",
						Derive(func(d *Argument) {
							u := d.FixAs[Nat]("u")
							inV := d.Assume()
							d.Show(
								"B⁵ is at most C",
								ByArith(inV, belowTree.At(u), namingFits))
						}))
					label := c.TermAs[Fun[Nat, Nat]]("«label»")
					input := c.TermAs[Fun[Nat, Nat]]("λu:num. «root»(x(u)) + M * ρ(u)")
					inputs := c.Have(
						"on V the panel labels are the names x gives plus M times the marks",
						"∀u:num. u ∈ V ⇒ «label»(u) = «root»(x(u)) + M * ρ(u)",
						Derive(func(d *Argument) {
							u := d.FixAs[Nat]("u")
							inV := d.Assume()
							d.Show(
								"the label of a vertex is its name plus M times its mark",
								By(Normalized, inV, pDef, marked, At(PanelMarkLabel, M, n, V, b, p, ρ, u)))
						}))
					xChecks := c.Have(
						"x passes the naming checks below C",
						"port_checks(V, σ, ρ, C, port_name_test(M, n, B), x)",
						By(local, vanishes, xBelow, namedX, At(panel_certificate.PortChecksPlain, V, σ, ρ, C, x, nameTest)))
					onlyNaming := c.Have(
						"and is the only labeling that does",
						"∀x':(num → num). port_checks(V, σ, ρ, C, port_name_test(M, n, B), x') ⇒ x' = x",
						Derive(func(d *Argument) {
							other := d.FixAs[Fun[Nat, Nat]]("x'")
							passes := d.Assume()
							read := d.Conjuncts(
								GroupPremises(
									local, passes, At(panel_certificate.PortChecksRead, V, σ, ρ, C, other, nameTest)),
								"it vanishes off V",
								"it is below C on V",
								"it passes the naming test at every vertex")
							d.Show(
								"two labelings passing the naming test and vanishing off V are equal",
								By(GroupPremises(
									portMap,
									bPositive,
									read[2],
									namedX,
									read[0],
									vanishes,
									At(MarkedNamesUnique, M, n, B, V, σ, ρ, other, x))))
						}))
					wChecks := c.Have(
						"w passes the panel checks under the names x gives plus M times the marks",
						"port_checks(V, σ, λu:num. «root»(x(u)) + M * ρ(u), C, «check», w)",
						By(GroupPremises(
							portMap,
							inputs,
							panelLabels,
							At(panel_certificate.PortChecksInputs, V, σ, label, input, C, check, w))))
					onlyPanel := c.Have(
						"and is the only labeling that does",
						"∀w':(num → num). port_checks(V, σ, λu:num. «root»(x(u)) + M * ρ(u), C, «check», w') ⇒ w' = w",
						Derive(func(d *Argument) {
							other := d.FixAs[Fun[Nat, Nat]]("w'")
							passes := d.Assume()
							labelled := d.Have(
								"it passes the panel checks under the panel labels, the same inputs on V",
								"port_checks(V, σ, «label», C, «check», w')",
								By(
									portMap,
									inputs,
									passes,
									At(panel_certificate.PortChecksInputs, V, σ, input, label, C, check, other)))
							d.Show(
								"two labelings passing the panel checks are equal",
								By(GroupPremises(
									patch,
									named,
									bPositive,
									lPositive,
									wPositive,
									gPositive,
									labelled,
									panelLabels,
									panel_certificate.PanelChecksUnique.At(M, n, B, L, W, Γ, C, V, σ, b, p, other, w))))
						}))
					c.Do(square.Rw())
					c.Show(
						"so exactly one labeling passes the stack of the two checks",
						By(
							cPositive,
							atZero,
							xChecks,
							onlyNaming,
							wChecks,
							onlyPanel,
							At(panel_certificate.PortChecksStackUnique, V, σ, ρ, C, C, nameOf, check, nameTest, x, w)))
				})),
			Case(
				"under one vertex marked 1 a passing labeling makes the map a panel named apart below M",
				Derive(func(c *Argument) {
					V := c.FixAs[Set[Nat]]("V")
					σ := c.FixAs[Fun[portDart, portDart]]("σ")
					ρ := c.FixAs[Fun[Nat, Nat]]("ρ")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					given := c.Conjuncts(
						c.Assume(),
						"σ is a port map on V",
						"exactly one vertex is marked 1",
						"y passes the check")
					portMap, single := given[0], given[1]
					parts := c.Conjuncts(
						GroupPremises(given[2], layers.At(V, σ, ρ, y)),
						"its residues pass the panel checks under the names its quotients give",
						"its quotients pass the naming test at every vertex")
					quotient := c.TermAs[Fun[Nat, Nat]]("λu:num. div(y(u), C)")
					residue := c.TermAs[Fun[Nat, Nat]]("λu:num. rem(y(u), C)")
					input := c.TermAs[Fun[Nat, Nat]]("λu:num. «root»(div(y(u), C)) + M * ρ(u)")
					sound := c.Conjuncts(
						GroupPremises(
							portMap, bPositive, single, parts[1], At(MarkedNamesSound, M, n, B, V, σ, ρ, quotient)),
						"V is connected",
						"the quotients name V apart below M",
						"every mark is at most n",
						"n vertices are marked",
						"port 0 of each marked vertex is open")
					connected, apart, bounded, counted, open := sound[0], sound[1], sound[2], sound[3], sound[4]
					belowM := c.Conjuncts(
						c.Unfolded(apart, port_tree_label.PortNamesDef),
						"the names the quotients give are distinct on V",
						"and below M")[1]
					splitting := c.Have(
						"the panel checks of the residues split into the tree checks and the tests at the plain ports",
						"port_checks(V, σ, λu:num. «root»(div(y(u), C)) + M * ρ(u), C, «check», λu:num. rem(y(u), C)) ⇔ "+
							"port_checks(V, "+
							"    σ, "+
							"    λu:num. «root»(div(y(u), C)) + M * ρ(u), "+
							"    L, "+
							"    port_tree_test(B), "+
							"    λu:num. rem(rem(y(u), C), L)) ∧ "+
							"(∀u:num. u ∉ V ⇒ rem(y(u), C) = 0) ∧ "+
							"(∀u:num. "+
							"    u ∈ V ⇒ "+
							"    rem(y(u), C) < C ∧ "+
							"    «rest»(«root»(div(y(u), C)) + M * ρ(u), "+
							"        rem(y(u), C), "+
							"        λi:num. snd(σ((u, i))), "+
							"        λi:num. «root»(div(y(fst(σ((u, i)))), C)) + M * ρ(fst(σ((u, i)))), "+
							"        λi:num. rem(y(fst(σ((u, i)))), C)))",
						By(lPositive, panel_certificate.PanelChecksSplit.At(M, n, B, L, W, Γ, V, σ, input, C, residue)))
					runs := c.Have(
						"so the run and chain tests hold at every port",
						Statement{
							Binders: "∀v k:num.",
							Hypotheses: []string{
								"v ∈ V",
								"k < 4",
							},
							Conclusion: "«run»(«root»(div(y(v), C)) + M * ρ(v), " +
								"    rem(y(v), C), " +
								"    rem(y(«far»(v, k)), C), " +
								"    k, " +
								"    snd(σ((v, k)))) ∧ " +
								"«chain»(«root»(div(y(v), C)) + M * ρ(v), rem(y(v), C), k)",
						},
						Derive(func(d *Argument) {
							v, k := d.FixAs[Nat]("v"), d.FixAs[Nat]("k")
							at := d.Conjuncts(
								d.Assume(),
								"v lies in V",
								"k is a port")
							d.Do(splitting.Rw())
							split := d.Conjuncts(
								parts[0],
								"the lowest fields pass the tree checks",
								"the residues vanish off V",
								"the residues pass the tests at every vertex")
							atV := d.Conjuncts(
								GroupPremises(at[0], split[2].At(v)),
								"y(v) is below C",
								"the run and chain tests at v",
								"the sum test at v",
								"the root test at v")
							d.Show(
								"the run and chain tests at k",
								By(at[1], atV[1].At(k)))
						}))
					finiteMarks := c.Have(
						"the vertices marked 1 form a finite set",
						"finite({v:num | v ∈ V ∧ ρ(v) = 1})",
						By(
							portMap,
							port_map.PortMapOnDef.At(V, σ),
							finite_set.FiniteRestrict.At(V, c.TermAs[Fun[Nat, Bool]]("λv:num. ρ(v) = 1"))))
					some := c.Have(
						"of one element, so not empty",
						"{v:num | v ∈ V ∧ ρ(v) = 1} ≠ ∅",
						ByArith(
							finiteMarks,
							single,
							cardinality.CardEqZero.At(c.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ ρ(v) = 1}"))))
					root := c.Have(
						"so some vertex is marked 1",
						"∃v:num. v ∈ V ∧ ρ(v) = 1",
						BySets(some))
					each := c.Conjuncts(
						GroupPremises(
							portMap,
							belowM,
							bounded,
							counted,
							root,
							runs,
							At(
								PanelMarksEach,
								M,
								n,
								L,
								W,
								Γ,
								V,
								σ,
								ρ,
								c.TermAs[Fun[Nat, Nat]]("λv:num. «root»(div(y(v), C))"),
								residue)),
						"every index below n is the mark of a vertex, less one",
						"the marked vertices carry distinct marks")
					b, listed := c.UnpackAs[Fun[Nat, portDart]](
						GroupPremises(
							portMap,
							connected,
							positive,
							bounded,
							open,
							each[0],
							each[1],
							At(PanelFromMarks, n, V, σ, ρ)),
						"b")
					listing := c.Conjuncts(
						listed,
						"the marks list the terminals b",
						"V, σ, n and b form a patch")
					marked, patch := listing[0], listing[1]
					// The panel label «label» reads its names off a function named p.
					p, pDef := c.ObtainAs[Fun[Nat, Nat]](
						"name each vertex by the root field of its quotient",
						"∃p:(num → num). p = (λv:num. «root»(div(y(v), C)))",
						Witness(c.TermAs[Fun[Nat, Nat]]("λv:num. «root»(div(y(v), C))")),
						Basic())
					agree := c.Have(
						"on V the names the quotients give plus M times the marks are the panel labels",
						"∀u:num. u ∈ V ⇒ «root»(div(y(u), C)) + M * ρ(u) = «label»(u)",
						Derive(func(d *Argument) {
							u := d.FixAs[Nat]("u")
							inV := d.Assume()
							d.Show(
								"the label of a vertex is its name plus M times its mark",
								By(Normalized, inV, pDef, marked, At(PanelMarkLabel, M, n, V, b, p, ρ, u)))
						}))
					named := c.Have(
						"p names V apart below M",
						"port_names(V, M, p)",
						By(apart, pDef))
					checks := c.Have(
						"so the residues pass the panel checks under the panel labels",
						"port_checks(V, σ, «label», C, «check», λu:num. rem(y(u), C))",
						By(GroupPremises(
							portMap,
							agree,
							parts[0],
							At(
								panel_certificate.PortChecksInputs,
								V,
								σ,
								input,
								c.TermAs[Fun[Nat, Nat]]("«label»"),
								C,
								check,
								residue))))
					disk := c.Have(
						"and the panel checks make the patch a disk",
						"port_disk(V, σ, n, b)",
						By(GroupPremises(
							patch,
							named,
							base,
							letters,
							checks,
							panel_certificate.PanelChecksDisk.At(M, n, B, L, W, Γ, C, V, σ, b, p, residue))))
					c.Do(SplitConj(
						Case(
							"the marks list the terminals of a disk",
							Derive(func(d *Argument) {
								d.Do(Simp(Fwd(panel_certificate.PortPanelDef)))
								d.Take(b)
								d.Show(
									"b lists them",
									By(marked, patch, disk))
							})),
						Case(
							"and the quotients name the vertices apart below M",
							By(apart))))
				})),
			Case(
				"on a nonempty map a passing labeling has a vertex marked 1",
				Derive(func(c *Argument) {
					V := c.FixAs[Set[Nat]]("V")
					σ := c.FixAs[Fun[portDart, portDart]]("σ")
					ρ := c.FixAs[Fun[Nat, Nat]]("ρ")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					given := c.Conjuncts(
						c.Assume(),
						"σ is a port map on V",
						"V is not empty",
						"y passes the check")
					parts := c.Conjuncts(
						GroupPremises(given[2], layers.At(V, σ, ρ, y)),
						"its residues pass the panel checks under the names its quotients give",
						"its quotients pass the naming test at every vertex")
					u, inV := c.ObtainAs[Nat](
						"V has a vertex u",
						"∃u:num. u ∈ V",
						BySets(given[1]))
					r, reached := c.UnpackAs[Nat](
						GroupPremises(
							given[0],
							parts[1],
							inV,
							At(
								MarkedNamesRooted,
								M,
								n,
								B,
								V,
								σ,
								ρ,
								c.TermAs[Fun[Nat, Nat]]("λu:num. div(y(u), C)"),
								u)),
						"r")
					c.Take(r)
					c.Show(
						"u reaches a vertex r marked 1",
						By(reached))
				}))))
	}),
})}
