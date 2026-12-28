package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogBalance — substituting windows keeps balance and roots: let each window y of Y₀ be laid
// out twice, once on the old records by ρ(y) and once as new records (y, u), the old layout
// pairing its darts off the stubs with reversed old sockets, the new one its darts off the stubs
// with reversed new sockets, the stubs of the two layouts carrying the same sockets and the two
// layouts the same number of roots. Taking window y c(y) times, the new records balance exactly
// when the old records, counted as often as the windows place them, balance, and the two have as
// many roots. Counted window by window (WindowDartSum, WindowVertexSum), each side balances
// exactly when its stubs do (WindowBalance), and the stubs carry the same sockets.
var CatalogBalance = catalogBalanceThm{family.Add(registry.ProofEntry{
	Name: "CatalogBalance",
	Key:  "prop_af630c8bb77a62fd",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀t:(A → num). " +
			"∀Y₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀U₁:(C → set(num)). " +
			"∀τ₁:(C → prod(num, num) → prod(num, num)). " +
			"∀b₁:(C → num → prod(num, num)). " +
			"∀κ₁:(prod(C, num) → num → prod(B, B)). " +
			"∀t₁:(prod(C, num) → num). " +
			"∀c:(C → num).",
		Hypotheses: []string{
			"finite(R)",
			"finite(Y₀)",
			"∀y:C. y ∈ Y₀ ⇒ port_window(U(y), τ(y), s(y), b(y)) ∧ image(ρ(y), U(y)) ⊆ R",
			"∀y:C. ∀d:prod(num, num). " +
				"    y ∈ Y₀ ∧ d ∈ port_darts(U(y)) ∧ d ∉ port_boundary(s(y), b(y)) ⇒ " +
				"    κ(ρ(y, fst(τ(y, d))), snd(τ(y, d))) = pair_swap(κ(ρ(y, fst(d)), snd(d)))",
			"∀y:C. y ∈ Y₀ ⇒ port_window(U₁(y), τ₁(y), s(y), b₁(y))",
			"∀y:C. ∀d:prod(num, num). " +
				"    y ∈ Y₀ ∧ d ∈ port_darts(U₁(y)) ∧ d ∉ port_boundary(s(y), b₁(y)) ⇒ " +
				"    κ₁((y, fst(τ₁(y, d))), snd(τ₁(y, d))) = pair_swap(κ₁((y, fst(d)), snd(d)))",
			"∀y:C. ∀i:num. " +
				"    y ∈ Y₀ ∧ i < s(y) ⇒ " +
				"    κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = κ(ρ(y, fst(b(y, i))), snd(b(y, i)))",
			"∀y:C. " +
				"    y ∈ Y₀ ⇒ " +
				"    card({u:num | u ∈ U₁(y) ∧ t₁((y, u)) = 1}) = card({u:num | u ∈ U(y) ∧ t(ρ(y, u)) = 1})",
		},
		Conclusion: "(disk_balanced(«records», κ₁, λr:prod(C, num). c(fst(r))) ⇔ " +
			"    disk_balanced(R, κ, «copies»)) ∧ " +
			"Σ_{r∈{r:prod(C, num) | r ∈ «records» ∧ t₁(r) = 1}} c(fst(r)) = " +
			"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} «copies»(a)",
		Abbrev: Abbrev{
			{Name: "records", Text: "{r:prod(C, num) | fst(r) ∈ Y₀ ∧ snd(r) ∈ U₁(fst(r))}"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			κ *Arrow2[A, Nat, Prod[B, B]],
			t *Arrow[A, Nat],
			Y0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			U1 *Arrow[C, Set[Nat]],
			τ1 *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			b1 *Arrow2[C, Nat, Prod[Nat, Nat]],
			κ1 *Arrow2[Prod[C, Nat], Nat, Prod[B, B]],
			t1 *Arrow[Prod[C, Nat], Nat],
			c *Arrow[C, Nat],
			finiteR, finiteY, oldWindows, oldInside, newWindows, newInside, stubs, roots Fact,
		) {
			records := a.TermAs[Set[Prod[C, Nat]]]("«records»")
			pair := a.TermAs[Fun2[C, Nat, Prod[C, Nat]]]("λy:C. λu:num. (y, u)")
			listed := a.Have(
				"the new records are the pairs of a window and one of its vertices",
				"«records» = {(y, u) | y:C, u:num | y ∈ Y₀ ∧ u ∈ U₁(y)}",
				BySets(pairs.PairEta, pairs.Fst, pairs.Snd))
			finiteRecords := a.Have(
				"finitely many finite windows have finitely many records",
				"finite(«records»)",
				By(
					finiteY,
					newWindows,
					listed,
					finite_set.FiniteProductDependent.At(pair, Y0, U1),
					port_map.PortWindowDef,
					port_map.PortMapOnDef))
			oldLaid := a.Have(
				"an old window is finite and lays its vertices on R",
				"∀y:C. y ∈ Y₀ ⇒ finite(U(y)) ∧ image(ρ(y), U(y)) ⊆ R",
				Derive(func(p *Argument) {
					y := p.FixAs[C]("y")
					inY := p.Assume()
					p.Show(
						"a port map lives on a finite set",
						By(oldWindows.At(y), inY, port_map.PortWindowDef, port_map.PortMapOnDef))
				}))
			newLaid := a.Have(
				"a new window is finite and lays its vertex u on the record (y, u)",
				"∀y:C. y ∈ Y₀ ⇒ finite(U₁(y)) ∧ image(λu:num. (y, u), U₁(y)) ⊆ «records»",
				Derive(func(p *Argument) {
					y := p.FixAs[C]("y")
					inY := p.Assume()
					p.Show(
						"a port map lives on a finite set, and (y, u) is a record for u in U₁(y)",
						BySets(newWindows.At(y), inY, port_map.PortWindowDef, port_map.PortMapOnDef, pairs.Fst, pairs.Snd))
				}))
			placed := a.Have(
				"window y alone places the record (y, u), so the windows count it c(y) times",
				Statement{
					Binders: "∀r:prod(C, num).",
					Hypotheses: []string{
						"r ∈ «records»",
					},
					Conclusion: "Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U₁(y) ∧ (y, u) = r}) = c(fst(r))",
				},
				Derive(func(p *Argument) {
					p.FixAs[Prod[C, Nat]]("r")
					inRecords := p.Assume()
					once := p.Have(
						"window y places r at one vertex if it is the window of r, and nowhere else",
						"∀y:C. y ∈ Y₀ ⇒ c(y) * card({u:num | u ∈ U₁(y) ∧ (y, u) = r}) = COND(y = fst(r), c(y), 0)",
						Derive(func(q *Argument) {
							q.FixAs[C]("y")
							q.Assume()
							q.Cases(q.TermAs[Bool]("y = fst(r)"))
							q.When(
								"y is the window of r",
								func(e *Argument, same Fact) {
									single := e.Have(
										"its one vertex placing r is snd(r)",
										"{u:num | u ∈ U₁(y) ∧ (y, u) = r} = {snd(r)}",
										BySets(same, inRecords, pairs.PairEta, pairs.Fst, pairs.Snd))
									e.Show(
										"so r is counted c(y) times",
										ByArith(same, single, cardinality.CardSing.At(e.TermAs[Nat]("snd(r)"))))
								})
							q.Otherwise(
								"another window does not place r",
								func(e *Argument, other Fact) {
									none := e.Have(
										"no vertex of y is placed at r",
										"{u:num | u ∈ U₁(y) ∧ (y, u) = r} = ∅",
										BySets(other, pairs.Fst))
									e.Show(
										"so r is not counted",
										ByArith(other, none, cardinality.CardClauses))
								})
						}))
					window := p.Have(
						"the window of r is one of Y₀",
						"fst(r) ∈ Y₀",
						BySets(inRecords))
					p.Show(
						"the sum picks out the window of r",
						By(
							window,
							once,
							nat_sum.Congruence.At(
								Y0,
								p.TermAs[Fun[C, Nat]]("λy:C. c(y) * card({u:num | u ∈ U₁(y) ∧ (y, u) = r})"),
								p.TermAs[Fun[C, Nat]]("λy:C. COND(y = fst(r), c(y), 0)")),
							monoidal.Delta.Read(nat_sum.MonoidalNatAdd).At(Y0, c, p.TermAs[C]("fst(r)")),
							nat_sum.NatSumDef,
							nat_sum.NeutralNatAdd))
				}))
			newDarts := a.Have(
				"the new records, counted c(fst(r)) times, carry a socket "+
					"as often as the new windows do, window y taken c(y) times",
				"∀k:prod(B, B). "+
					"    Σ_{r∈«records»} c(fst(r)) * card({p:num | p < 4 ∧ κ₁(r, p) = k}) = "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({d:prod(num, num) | d ∈ port_darts(U₁(y)) ∧ κ₁((y, fst(d)), snd(d)) = k})",
				Derive(func(p *Argument) {
					p.FixAs[Prod[B, B]]("k")
					counted := p.Have(
						"counted window by window, record r is carried as often as the windows place it",
						"Σ_{y∈Y₀} c(y) * "+
							"card({d:prod(num, num) | d ∈ port_darts(U₁(y)) ∧ κ₁((y, fst(d)), snd(d)) = k}) = "+
							"Σ_{r∈«records»} (Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U₁(y) ∧ (y, u) = r})) * "+
							"card({p:num | p < 4 ∧ κ₁(r, p) = k})",
						By(
							finiteY,
							finiteRecords,
							newLaid,
							At(
								disk_knit.WindowDartSum,
								records,
								Y0,
								U1,
								pair,
								c,
								p.TermAs[Fun2[Prod[C, Nat], Nat, Bool]]("λr:prod(C, num). λp:num. κ₁(r, p) = k"))))
					termwise := p.Have(
						"and the windows place record r c(fst(r)) times",
						Statement{
							Binders: "∀r:prod(C, num).",
							Hypotheses: []string{
								"r ∈ «records»",
							},
							Conclusion: "(Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U₁(y) ∧ (y, u) = r})) * " +
								"card({p:num | p < 4 ∧ κ₁(r, p) = k}) = " +
								"c(fst(r)) * card({p:num | p < 4 ∧ κ₁(r, p) = k})",
						},
						By(placed))
					p.Show(
						"so the two counts agree record by record",
						By(
							termwise,
							counted,
							nat_sum.Congruence.At(
								records,
								p.TermAs[Fun[Prod[C, Nat], Nat]](
									"λr:prod(C, num). "+
										"    (Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U₁(y) ∧ (y, u) = r})) * "+
										"    card({p:num | p < 4 ∧ κ₁(r, p) = k})"),
								p.TermAs[Fun[Prod[C, Nat], Nat]](
									"λr:prod(C, num). c(fst(r)) * card({p:num | p < 4 ∧ κ₁(r, p) = k})"))))
				}))
			oldDarts := a.Have(
				"the old windows, window y taken c(y) times, carry a socket as "+
					"often as the old records counted as often as the windows place them",
				"∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ κ(ρ(y, fst(d)), snd(d)) = k}) = "+
					"    Σ_{a∈R} «copies»(a) * card({p:num | p < 4 ∧ κ(a, p) = k})",
				Derive(func(p *Argument) {
					p.FixAs[Prod[B, B]]("k")
					p.Show(
						"counted window by window",
						By(
							finiteR,
							finiteY,
							oldLaid,
							At(
								disk_knit.WindowDartSum,
								R,
								Y0,
								U,
								ρ,
								c,
								p.TermAs[Fun2[A, Nat, Bool]]("λa:A. λp:num. κ(a, p) = k"))))
				}))
			newBalance := a.Have(
				"the new windows balance exactly when their stubs do",
				"(∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({d:prod(num, num) | d ∈ port_darts(U₁(y)) ∧ κ₁((y, fst(d)), snd(d)) = pair_swap(k)}) = "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({d:prod(num, num) | d ∈ port_darts(U₁(y)) ∧ κ₁((y, fst(d)), snd(d)) = k})) ⇔ "+
					"(∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = pair_swap(k)}) = "+
					"    Σ_{y∈Y₀} c(y) * card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = k}))",
				By(
					finiteY,
					newWindows,
					newInside,
					At(
						WindowBalance,
						Y0,
						U1,
						τ1,
						s,
						b1,
						a.TermAs[Fun2[C, Prod[Nat, Nat], Prod[B, B]]]("λy:C. λd:prod(num, num). κ₁((y, fst(d)), snd(d))"),
						c)))
			oldBalance := a.Have(
				"the old windows balance exactly when their stubs do",
				"(∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ κ(ρ(y, fst(d)), snd(d)) = pair_swap(k)}) = "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ κ(ρ(y, fst(d)), snd(d)) = k})) ⇔ "+
					"(∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({i:num | i < s(y) ∧ κ(ρ(y, fst(b(y, i))), snd(b(y, i))) = pair_swap(k)}) = "+
					"    Σ_{y∈Y₀} c(y) * card({i:num | i < s(y) ∧ κ(ρ(y, fst(b(y, i))), snd(b(y, i))) = k}))",
				By(
					finiteY,
					oldWindows,
					oldInside,
					At(
						WindowBalance,
						Y0,
						U,
						τ,
						s,
						b,
						a.TermAs[Fun2[C, Prod[Nat, Nat], Prod[B, B]]]("λy:C. λd:prod(num, num). κ(ρ(y, fst(d)), snd(d))"),
						c)))
			stubSets := a.Have(
				"the stubs of a new window carrying a socket are those of the old window carrying it",
				Statement{
					Binders: "∀y:C. ∀k:prod(B, B).",
					Hypotheses: []string{
						"y ∈ Y₀",
					},
					Conclusion: "{i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = k} = " +
						"{i:num | i < s(y) ∧ κ(ρ(y, fst(b(y, i))), snd(b(y, i))) = k}",
				},
				Derive(func(p *Argument) {
					p.FixAs[C]("y")
					p.FixAs[Prod[B, B]]("k")
					inY := p.Assume()
					p.Show(
						"the two layouts carry the same sockets at their stubs",
						BySets(stubs, inY))
				}))
			stubSums := a.Have(
				"so the stubs of the new windows carry each socket as often as those of the old",
				"∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = k}) = "+
					"    Σ_{y∈Y₀} c(y) * card({i:num | i < s(y) ∧ κ(ρ(y, fst(b(y, i))), snd(b(y, i))) = k})",
				Derive(func(p *Argument) {
					k := p.FixAs[Prod[B, B]]("k")
					termwise := p.Have(
						"window by window",
						Statement{
							Binders: "∀y:C.",
							Hypotheses: []string{
								"y ∈ Y₀",
							},
							Conclusion: "c(y) * card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = k}) = " +
								"c(y) * card({i:num | i < s(y) ∧ κ(ρ(y, fst(b(y, i))), snd(b(y, i))) = k})",
						},
						Derive(func(q *Argument) {
							y := q.FixAs[C]("y")
							inY := q.Assume()
							q.Show(
								"the stubs carrying k are the same",
								By(stubSets.At(y, k), inY))
						}))
					p.Show(
						"summed over the windows",
						By(
							termwise,
							nat_sum.Congruence.At(
								Y0,
								p.TermAs[Fun[C, Nat]](
									"λy:C. c(y) * card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = k})"),
								p.TermAs[Fun[C, Nat]](
									"λy:C. c(y) * card({i:num | i < s(y) ∧ κ(ρ(y, fst(b(y, i))), snd(b(y, i))) = k})"))))
				}))
			newRoots := a.Have(
				"the roots of the new windows, window y taken c(y) times, "+
					"are the new roots, counted as often as the windows place them",
				"Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U₁(y) ∧ t₁((y, u)) = 1}) = "+
					"Σ_{r∈{r:prod(C, num) | r ∈ «records» ∧ t₁(r) = 1}} Σ_{y∈Y₀} c(y) * "+
					"card({u:num | u ∈ U₁(y) ∧ (y, u) = r})",
				By(
					finiteY,
					finiteRecords,
					newLaid,
					At(
						disk_knit.WindowVertexSum,
						records,
						Y0,
						U1,
						pair,
						c,
						a.TermAs[Fun[Prod[C, Nat], Bool]]("λr:prod(C, num). t₁(r) = 1"))))
			oldRoots := a.Have(
				"the roots of the old windows, window y taken c(y) times, "+
					"are the old roots, counted as often as the windows place them",
				"Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ t(ρ(y, u)) = 1}) = "+
					"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} «copies»(a)",
				By(
					finiteR,
					finiteY,
					oldLaid,
					At(disk_knit.WindowVertexSum, R, Y0, U, ρ, c, a.TermAs[Fun[A, Bool]]("λa:A. t(a) = 1"))))
			sameRoots := a.Have(
				"window by window the two layouts have as many roots",
				Statement{
					Binders: "∀y:C.",
					Hypotheses: []string{
						"y ∈ Y₀",
					},
					Conclusion: "c(y) * card({u:num | u ∈ U₁(y) ∧ t₁((y, u)) = 1}) = " +
						"c(y) * card({u:num | u ∈ U(y) ∧ t(ρ(y, u)) = 1})",
				},
				Derive(func(p *Argument) {
					y := p.FixAs[C]("y")
					inY := p.Assume()
					p.Show(
						"as the layouts of y have",
						By(roots.At(y), inY))
				}))
			newSide := a.Have(
				"so the new records balance exactly when the stubs of the new windows do",
				"disk_balanced(«records», κ₁, λr:prod(C, num). c(fst(r))) ⇔ "+
					"(∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = pair_swap(k)}) = "+
					"    Σ_{y∈Y₀} c(y) * card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = k}))",
				Unfold(disk_knit.DiskBalancedDef),
				Simp(Fwd(newDarts)),
				newBalance.Rw(),
				Basic())
			oldSide := a.Have(
				"and the old records, counted as often as the windows place them, exactly "+
					"when the stubs of the old windows do, which carry the same sockets",
				"disk_balanced(R, κ, «copies») ⇔ "+
					"(∀k:prod(B, B). "+
					"    Σ_{y∈Y₀} c(y) * "+
					"    card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = pair_swap(k)}) = "+
					"    Σ_{y∈Y₀} c(y) * card({i:num | i < s(y) ∧ κ₁((y, fst(b₁(y, i))), snd(b₁(y, i))) = k}))",
				Unfold(disk_knit.DiskBalancedDef),
				Simp(Rev(oldDarts)),
				oldBalance.Rw(),
				Simp(Fwd(stubSums)),
				Basic())
			a.Show(
				"the balances match through the stubs, and the roots window by window",
				SplitConj(
					Case(
						"the new records balance exactly when the old records counted with multiplicity do",
						By(newSide, oldSide)),
					Case(
						"and they have as many roots",
						By(
							sameRoots,
							placed,
							newRoots,
							oldRoots,
							nat_sum.Congruence.At(
								Y0,
								a.TermAs[Fun[C, Nat]]("λy:C. c(y) * card({u:num | u ∈ U₁(y) ∧ t₁((y, u)) = 1})"),
								a.TermAs[Fun[C, Nat]]("λy:C. c(y) * card({u:num | u ∈ U(y) ∧ t(ρ(y, u)) = 1})")),
							nat_sum.Congruence.At(
								a.TermAs[Set[Prod[C, Nat]]]("{r:prod(C, num) | r ∈ «records» ∧ t₁(r) = 1}"),
								a.TermAs[Fun[Prod[C, Nat], Nat]](
									"λr:prod(C, num). Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U₁(y) ∧ (y, u) = r})"),
								a.TermAs[Fun[Prod[C, Nat], Nat]]("λr:prod(C, num). c(fst(r))"))))))
		}),
})}
