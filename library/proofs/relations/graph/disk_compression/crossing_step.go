package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// AbsorbedTablesDyadic — when the grid tables F are dyadic at precision H, the absorbed corner
// tables of GridAbsorption are dyadic at every h ≥ H + C·w + k, at every site of a web of cost C.
// At a corner the absorbed table sums, over the 2^k digits, a value of F times a table of the
// web, each product dyadic at H + C·w, so the sum is an integer at H + C·w and at most
// 2^(H + C·w + k); off the corners it is the web's own table, dyadic at C·w.
var AbsorbedTablesDyadic = absorbedTablesDyadicThm{family.Add(registry.ProofEntry{
	Name: "AbsorbedTablesDyadic",
	Key:  "prop_63a3a9d3f33b5a0e",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀C a b c d k H h:num. " +
			"∀F:(num → num → num → num → real). " +
			"∀v z:num. " +
			"∀r:(num → num).",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
			"a < N",
			"b < N",
			"c < N",
			"d < N",
			"∀i y p q:num. disk_dyadic(H, F(i, y, p, q))",
			"H + C * w + k ≤ h",
			"v < N",
		},
		Conclusion: "disk_dyadic(h, «absorbed»(v, z, r))",
		Abbrev: Abbrev{
			{Name: "exposed", Text: "λy₀ y₁ y₂ y₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c), " +
				"                v(j) + 2 ^ (u((a, c)) - k) * y₀, " +
				"                COND((i, j) = (b, d), " +
				"                    v(j) + 2 ^ (u((b, d)) - k) * y₁, " +
				"                    COND((i, j) = (c, a), " +
				"                        v(j) + 2 ^ (u((a, c)) - k) * y₂, " +
				"                        COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * y₃, v(j))))))"},
			{Name: "absorb", Text: "λi v p q z:num. λr:num → num. " +
				"    Σ_{y<2 ^ k} F(i, y, div(r(p), 2 ^ u((v, p))), div(r(q), 2 ^ u((v, q)))) * " +
				"    «exposed»(y, y, y, y, v, z, λj:num. COND(j = p ∨ j = q, rem(r(j), 2 ^ u((v, j))), r(j)))"},
			{Name: "absorbed", Text: "λv z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        «absorb»(0, a, d, b, z, r), " +
				"        COND(v = b, " +
				"            «absorb»(1, b, a, c, z, r), " +
				"            COND(v = c, " +
				"                «absorb»(2, c, b, d, z, r), " +
				"                COND(v = d, «absorb»(3, d, c, a, z, r), g(v, z, r)))))"},
		},
	},
		func(
			arg *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			C, a, b, c, d, k, H, h *Expr[Nat],
			F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
			web, aN, bN, cN, dN, gridTables, budget Fact,
			v, z *Expr[Nat],
			r *Arrow[Nat, Nat],
			vN Fact,
		) {
			rows := arg.Conjuncts(
				arg.Unfolded(web, PolygonWebDef),
				"there is a terminal",
				"the terminals are sites",
				"each site has load at most 32w, no loop, symmetric wires and tables dyadic at C·w")[2]
			tables := arg.Have(
				"the tables of the web are dyadic at C·w",
				"∀i z:num. ∀ρ:num → num. i < N ⇒ disk_dyadic(C * w, g(i, z, ρ))",
				By(rows))
			two := arg.TermAs[Real]("&2")
			cw := arg.TermAs[Nat]("C * w")
			corners := arg.TermAs[Nat]("H + C * w")
			exponents := arg.Have(
				"both precisions fit under h",
				"C * w ≤ h ∧ H + C * w ≤ h ∧ &2 ^ (C * w) ≤ &2 ^ h ∧ &2 ^ (H + C * w + k) ≤ &2 ^ h",
				ByArith(
					budget,
					At(real_pow.PowMonoExp, two, cw, h),
					At(real_pow.PowMonoExp, two, arg.TermAs[Nat]("H + C * w + k"), h)))
			cornerSums := arg.Have(
				"each corner sum is dyadic at h",
				"∀i t p q:num. t < N ⇒ disk_dyadic(h, «absorb»(i, t, p, q, z, r))",
				Derive(func(cs *Argument) {
					cs.FixAs[Nat]("i")
					cs.FixAs[Nat]("t")
					cs.FixAs[Nat]("p")
					cs.FixAs[Nat]("q")
					tN := cs.Assume()
					terms := cs.Have(
						"each term weighs a value of F, dyadic at H, by a table of the web, dyadic at C·w",
						"∀y:num. "+
							"    disk_dyadic(H + C * w, "+
							"        F(i, y, div(r(p), 2 ^ u((t, p))), div(r(q), 2 ^ u((t, q)))) * "+
							"        «exposed»(y, y, y, y, t, z, λj:num. COND(j = p ∨ j = q, rem(r(j), 2 ^ u((t, j))), r(j))))",
						By(tables, gridTables, tN, At(DiskDyadicMul, H, cw)))
					digits := cs.TermAs[Set[Nat]]("{y:num | y < 2 ^ k}")
					count := cs.TermAs[Nat]("2 ^ k")
					few := cs.Have(
						"there are 2^k digits",
						"finite({y:num | y < 2 ^ k}) ∧ card({y:num | y < 2 ^ k}) ≤ 2 ^ k",
						ByArith(num_segment.FiniteBelowStrict.At(count), num_segment.CardBelowStrict.At(count)))
					summed := cs.Have(
						"so the corner sum is an integer at H + C·w and at most 2^(H + C·w + k) in size",
						"integer(&2 ^ (H + C * w) * «absorb»(i, t, p, q, z, r)) ∧ "+
							"|«absorb»(i, t, p, q, z, r)| ≤ &2 ^ (H + C * w + k)",
						By(terms, few, Where(DiskDyadicSum, "S", digits).Where("h", corners).Where("m", k)))
					cs.Show(
						"it is dyadic at h",
						ByArith(summed, exponents, At(DiskDyadicWiden, corners, h)))
				}))
			ownTable := arg.Have(
				"the web's table at v is an integer at C·w and at most 2^(C·w) in size",
				"integer(&2 ^ (C * w) * g(v, z, r)) ∧ |g(v, z, r)| ≤ &2 ^ (C * w)",
				By(tables, vN, DiskDyadicDef))
			own := arg.Have(
				"so it is dyadic at h",
				"disk_dyadic(h, g(v, z, r))",
				ByArith(ownTable, exponents, At(DiskDyadicWiden, cw, h)))
			i0 := arg.TermAs[Nat]("0")
			i1 := arg.TermAs[Nat]("1")
			i2 := arg.TermAs[Nat]("2")
			i3 := arg.TermAs[Nat]("3")
			offA := arg.Unless(
				arg.TermAs[Bool]("v = a"),
				"at a the absorbed table is the corner sum at a",
				Given(func(at *Argument, atA Fact) {
					at.Show(
						"the corner sum at a is dyadic at h",
						By(atA, aN, cornerSums.At(i0, a, d, b)))
				}))
			offB := arg.Unless(
				arg.TermAs[Bool]("v = b"),
				"at b the absorbed table is the corner sum at b",
				Given(func(at *Argument, atB Fact) {
					at.Show(
						"the corner sum at b is dyadic at h",
						By(offA, atB, bN, cornerSums.At(i1, b, a, c)))
				}))
			offC := arg.Unless(
				arg.TermAs[Bool]("v = c"),
				"at c the absorbed table is the corner sum at c",
				Given(func(at *Argument, atC Fact) {
					at.Show(
						"the corner sum at c is dyadic at h",
						By(offA, offB, atC, cN, cornerSums.At(i2, c, b, d)))
				}))
			offD := arg.Unless(
				arg.TermAs[Bool]("v = d"),
				"at d the absorbed table is the corner sum at d",
				Given(func(at *Argument, atD Fact) {
					at.Show(
						"the corner sum at d is dyadic at h",
						By(offA, offB, offC, atD, dN, cornerSums.At(i3, d, c, a)))
				}))
			arg.Show(
				"off the corners the absorbed table is the web's own",
				By(offA, offB, offC, offD, own))
		}),
})}

// ExposedWeb — the narrowed web of CrossingExposure, k bits taken off the two diagonals, with the
// exposed tables is again a web of cost C: narrowing raises no load and keeps the loops empty and
// the wires symmetric, and an exposed table is a table of the web read at a shifted row.
var ExposedWeb = exposedWebThm{family.Add(registry.ProofEntry{
	Name: "ExposedWeb",
	Key:  "prop_3a6c193632b08283",
	Build: family.Sections(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀C a b c d k:num. " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
		},
		Conclusion: "polygon_web(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), C)",
		Abbrev: Abbrev{
			{Name: "narrowed", Text: "λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), u(e) - k, u(e))"},
			{Name: "exposed", Text: "λy₀ y₁ y₂ y₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c), " +
				"                v(j) + 2 ^ (u((a, c)) - k) * y₀, " +
				"                COND((i, j) = (b, d), " +
				"                    v(j) + 2 ^ (u((b, d)) - k) * y₁, " +
				"                    COND((i, j) = (c, a), " +
				"                        v(j) + 2 ^ (u((a, c)) - k) * y₂, " +
				"                        COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * y₃, v(j))))))"},
		},
	}, exposedWebSections),
})}

func exposedWebSections(ctx *Script, headline string) *GoalStackNode {
	// A finite sum of numbers is at most the sum of numbers at least as large.
	sumBelow := ctx.Lemma(Statement{
		Binders: "∀s:set(num). ∀f g:(num → num).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:num. x ∈ s ⇒ f(x) ≤ g(x)",
		},
		Conclusion: "Σ_{x∈s} f(x) ≤ Σ_{x∈s} g(x)",
	},
		func(a *Argument, s *Expr[Set[Nat]], f, g *Arrow[Nat, Nat], finite, below Fact) {
			gaps := a.Have(
				"each g(x) is f(x) plus the gap between them",
				"∀x:num. x ∈ s ⇒ g(x) = f(x) + (g(x) - f(x))",
				Derive(func(p *Argument) {
					x := p.FixAs[Nat]("x")
					inS := p.Assume()
					p.Show(
						"f(x) ≤ g(x), so the gap is what g(x) exceeds f(x) by",
						ByArith(below.At(x), inS))
				}))
			split := a.Have(
				"so Σ g is the sum of f plus the gaps",
				"Σ_{x∈s} g(x) = Σ_{x∈s} (f(x) + (g(x) - f(x)))",
				By(gaps, nat_sum.Congruence))
			a.Show(
				"Σ g splits into Σ f and the sum of the gaps, which adds nothing negative",
				ByArith(split, finite, nat_sum.Add.At(f, a.TermAs[Fun[Nat, Nat]]("λx:num. g(x) - f(x)"), s)))
		})

	return ctx.Theorem(headline, func(
		arg *Argument,
		N, s, w *Expr[Nat],
		u *Arrow[Prod[Nat, Nat], Nat],
		g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
		C, a, b, c, d, k *Expr[Nat],
		y *Arrow[Nat, Nat],
		web Fact,
	) {
		parts := arg.Conjuncts(
			arg.Unfolded(web, PolygonWebDef),
			"there is a terminal",
			"the terminals are sites",
			"each site has load at most 32w, no loop, symmetric wires and tables dyadic at C·w")
		rows := parts[2]
		narrower := arg.Have(
			"narrowing takes bits off the diagonals and adds none",
			"∀e:prod(num, num). «narrowed»(e) ≤ u(e)",
			ByArith())
		row := arg.Have(
			"each site of the narrowed web keeps its bounds, "+
				"its empty loop, its symmetric wires and its tables",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < N",
				},
				Conclusion: "polygon_load(N, «narrowed», i) ≤ 32 * w ∧ " +
					"«narrowed»((i, i)) = 0 ∧ " +
					"(∀j:num. j < N ⇒ «narrowed»((i, j)) = «narrowed»((j, i))) ∧ " +
					"(∀z:num. ∀v:num → num. disk_dyadic(C * w, «exposed»(y(0), y(1), y(2), y(3), i, z, v)))",
			},
			Derive(func(p *Argument) {
				i := p.FixAs[Nat]("i")
				iN := p.Assume()
				site := p.Conjuncts(
					GroupPremises(iN, rows.At(i)),
					"the load at i is at most 32w",
					"the loop at i is empty",
					"the wires at i are symmetric",
					"the tables at i are dyadic at C·w")
				lighter := p.Have(
					"the narrowed load at i is at most the load of u",
					"polygon_load(N, «narrowed», i) ≤ polygon_load(N, u, i)",
					Simp(Fwd(PolygonLoadDef)),
					By(
						narrower,
						num_segment.FiniteBelowStrict.At(N),
						At(
							sumBelow,
							p.TermAs[Set[Nat]]("{j:num | j < N}"),
							p.TermAs[Fun[Nat, Nat]]("λj:num. «narrowed»((i, j))"),
							p.TermAs[Fun[Nat, Nat]]("λj:num. u((i, j))"))))
				symmetric := p.Have(
					"the narrowed wires at i are symmetric",
					"∀j:num. j < N ⇒ «narrowed»((i, j)) = «narrowed»((j, i))",
					Derive(func(q *Argument) {
						j := q.FixAs[Nat]("j")
						jN := q.Assume()
						swapped := q.Have(
							"the wire from i to j is the wire from j to i",
							"u((i, j)) = u((j, i))",
							By(site[2].At(j), jN))
						q.Show(
							"the diagonals are closed under swapping the ends",
							By(swapped, pairs.PairEq))
					}))
				bounded := p.Have(
					"so the narrowed load is at most 32w",
					"polygon_load(N, «narrowed», i) ≤ 32 * w",
					ByArith(lighter, site[0]))
				loop := p.Have(
					"narrowing an empty loop leaves it empty",
					"«narrowed»((i, i)) = 0",
					ByArith(site[1]))
				p.Show(
					"an exposed table is a table of the web at a shifted row",
					By(bounded, loop, symmetric, site[3]))
			}))
		arg.Show(
			"the narrowed web has the same terminals",
			Unfold(PolygonWebDef),
			By(parts[0], parts[1], row))
	})
}

// PolygonSidePairing — moving k bits off the two crossing diagonals (a, c) and
// (b, d) of the quadrilateral a < b < c < d onto its sides, m bits onto each of
// the sides ab and cd and n bits onto each of bc and da with m + n ≤ k, lowers the
// polygon energy by at least k and raises the load of no vertex. Each corner
// gives up k bits on its diagonal and takes m + n on its two sides, and in the
// energy a unit on the diagonals outweighs a unit on either pair of opposite sides
// by twice a product of two gaps of the quadrilateral.
var PolygonSidePairing = polygonSidePairingThm{family.Add(registry.ProofEntry{
	Name: "PolygonSidePairing",
	Key:  "prop_b17057037f1537c2",
	Build: family.Sections(Statement{
		Binders: "∀N a b c d k m n:num. ∀u:(prod(num, num) → num).",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"k ≤ u((a, c))",
			"k ≤ u((c, a))",
			"k ≤ u((b, d))",
			"k ≤ u((d, b))",
			"m + n ≤ k",
		},
		Conclusion: "polygon_energy(N, «paired») + k ≤ polygon_energy(N, u) ∧ " +
			"(∀i:num. i < N ⇒ polygon_load(N, «paired», i) ≤ polygon_load(N, u, i))",
		Abbrev: Abbrev{
			{Name: "paired", Text: "λq:prod(num, num). " +
				"    COND(q = (a, c) ∨ q = (c, a) ∨ q = (b, d) ∨ q = (d, b), " +
				"        u(q) - k, " +
				"        COND(q = (a, b) ∨ q = (b, a) ∨ q = (c, d) ∨ q = (d, c), " +
				"            u(q) + m, " +
				"            COND(q = (b, c) ∨ q = (c, b) ∨ q = (a, d) ∨ q = (d, a), u(q) + n, u(q))))"},
			{Name: "energy row", Text: "λi:num. λf:(prod(num, num) → num). " +
				"    Σ_{j∈{j:num | i < j ∧ j < N}} f((i, j)) * (j - i) * (N - (j - i))"},
		},
	}, polygonSidePairingSections),
})}

func polygonSidePairingSections(ctx *Script, headline string) *GoalStackNode {
	// A summand supported at one index contributes its value there, when that
	// index is summed over.
	pointSum := ctx.Lemma("∀s:set(num). ∀f:(num → num). ∀p:num. "+
		"    Σ_{j∈s} COND(j = p, f(j), 0) = COND(p ∈ s, f(p), 0)",
		func(a *Argument, s *Expr[Set[Nat]], f *Arrow[Nat, Nat], p *Expr[Nat]) {
			a.Show(
				"only the term at p survives",
				Unfold(nat_sum.NatSumDef),
				By(monoidal.Delta.Read(nat_sum.MonoidalNatAdd).At(s, f, p), nat_sum.NeutralNatAdd))
		})

	// Taking k from the entry of a row at p and adding x at q and y at r changes
	// its weighted sum by exactly those amounts at the indices summed over.
	weightedRowShift := ctx.Lemma(Statement{
		Binders: "∀s:set(num). ∀p q r k x y:num. ∀f v w:(num → num).",
		Hypotheses: []string{
			"finite(s)",
			"p ≠ q",
			"p ≠ r",
			"q ≠ r",
			"k ≤ f(p)",
		},
		Conclusion: "Σ_{j∈s} COND(j = p, f(j) - k, COND(j = q, f(j) + x, COND(j = r, f(j) + y, f(j)))) * " +
			"v(j) * " +
			"w(j) + " +
			"COND(p ∈ s, k * v(p) * w(p), 0) = " +
			"Σ_{j∈s} f(j) * v(j) * w(j) + COND(q ∈ s, x * v(q) * w(q), 0) + COND(r ∈ s, y * v(r) * w(r), 0)",
	},
		func(
			a *Argument,
			s *Expr[Set[Nat]],
			p, q, r, k, x, y *Expr[Nat],
			f, v, w *Arrow[Nat, Nat],
			finite, pq, pr, qr, kf Fact,
		) {
			_, remainder := a.ObtainAs[Nat](
				"the entry at p is k plus a remainder",
				"∃m:num. f(p) = k + m",
				By(kf, nat_order.LessEqExists.At(f.Apply(p), k)))
			balanced := a.Have(
				"each weighted term balances the k taken at p against the x and y added at q and r",
				"∀j:num. "+
					"    COND(j = p, f(j) - k, COND(j = q, f(j) + x, COND(j = r, f(j) + y, f(j)))) * v(j) * w(j) + "+
					"    COND(j = p, k * v(j) * w(j), 0) = "+
					"    f(j) * v(j) * w(j) + COND(j = q, x * v(j) * w(j), 0) + COND(j = r, y * v(j) * w(j), 0)",
				Derive(func(term *Argument) {
					term.Fix("j")
					term.Cases(term.TermAs[Bool]("j = p"))
					term.When(
						"at p the k taken comes back",
						func(at *Argument, isP Fact) {
							at.Show(
								"the entry at p is k plus the remainder",
								ByArith(isP, remainder, pq, pr))
						})
					term.Otherwise(
						"away from p at most one of x and y is added",
						func(away *Argument, notP Fact) {
							away.Show(
								"q and r are distinct",
								ByArith(notP, qr))
						})
				}))
			summed := a.Have(
				"so the sums of the balanced terms over s agree",
				"Σ_{j∈s} (COND(j = p, f(j) - k, COND(j = q, f(j) + x, COND(j = r, f(j) + y, f(j)))) * v(j) * w(j) + COND(j = p, k * v(j) * w(j), 0)) = "+
					"Σ_{j∈s} (f(j) * v(j) * w(j) + COND(j = q, x * v(j) * w(j), 0) + COND(j = r, y * v(j) * w(j), 0))",
				By(balanced, nat_sum.Congruence))
			shifted := a.TermAs[Fun[Nat, Nat]](
				"λj:num. COND(j = p, f(j) - k, COND(j = q, f(j) + x, COND(j = r, f(j) + y, f(j)))) * v(j) * w(j)")
			weighted := a.TermAs[Fun[Nat, Nat]]("λj:num. f(j) * v(j) * w(j)")
			taken := a.TermAs[Fun[Nat, Nat]]("λj:num. k * v(j) * w(j)")
			addedX := a.TermAs[Fun[Nat, Nat]]("λj:num. x * v(j) * w(j)")
			addedY := a.TermAs[Fun[Nat, Nat]]("λj:num. y * v(j) * w(j)")
			a.Show(
				"split both sums and read off the single terms",
				ByArith(
					summed,
					finite,
					nat_sum.Add.At(shifted, a.TermAs[Fun[Nat, Nat]]("λj:num. COND(j = p, k * v(j) * w(j), 0)"), s),
					nat_sum.Add.At(weighted, a.TermAs[Fun[Nat, Nat]]("λj:num. COND(j = q, x * v(j) * w(j), 0)"), s),
					nat_sum.Add.At(
						a.TermAs[Fun[Nat, Nat]]("λj:num. f(j) * v(j) * w(j) + COND(j = q, x * v(j) * w(j), 0)"),
						a.TermAs[Fun[Nat, Nat]]("λj:num. COND(j = r, y * v(j) * w(j), 0)"),
						s),
					At(pointSum, s, taken, p),
					At(pointSum, s, addedX, q),
					At(pointSum, s, addedY, r)))
		})

	// The same shift on an unweighted row.
	rowShift := ctx.Lemma(Statement{
		Binders: "∀s:set(num). ∀p q r k x y:num. ∀f:(num → num).",
		Hypotheses: []string{
			"finite(s)",
			"p ≠ q",
			"p ≠ r",
			"q ≠ r",
			"k ≤ f(p)",
		},
		Conclusion: "Σ_{j∈s} COND(j = p, f(j) - k, COND(j = q, f(j) + x, COND(j = r, f(j) + y, f(j)))) + " +
			"COND(p ∈ s, k, 0) = " +
			"Σ_{j∈s} f(j) + COND(q ∈ s, x, 0) + COND(r ∈ s, y, 0)",
	},
		func(
			a *Argument,
			s *Expr[Set[Nat]],
			p, q, r, k, x, y *Expr[Nat],
			f *Arrow[Nat, Nat],
			finite, pq, pr, qr, kf Fact,
		) {
			one := a.TermAs[Fun[Nat, Nat]]("λj:num. 1")
			a.Show(
				"weigh every entry by 1",
				By(a.Simplified(
					GroupPremises(finite, pq, pr, qr, kf, At(weightedRowShift, s, p, q, r, k, x, y, f, one, one)),
					Fwd(nat_arith.MulOne))))
		})

	// The side pairing gains: with p, q, r and t the gaps of the quadrilateral,
	// a unit on the two diagonals outweighs a unit on the sides ab and cd by
	// 2qt and a unit on the sides bc and da by 2pr.
	sidePairingGain := ctx.Lemma(Statement{
		Binders: "∀N a b c d k m n:num.",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"m + n ≤ k",
		},
		Conclusion: "m * (b - a) * (N - (b - a)) + " +
			"n * (d - a) * (N - (d - a)) + " +
			"n * (c - b) * (N - (c - b)) + " +
			"m * (d - c) * (N - (d - c)) + " +
			"k ≤ " +
			"k * (c - a) * (N - (c - a)) + k * (d - b) * (N - (d - b))",
	},
		func(arg *Argument, N, a, b, c, d, k, m, n *Expr[Nat], ab, bc, cd, dN, sides Fact) {
			_, pDef := arg.LetAs[Nat]("p", "b - a")
			_, qDef := arg.LetAs[Nat]("q", "c - b")
			_, rDef := arg.LetAs[Nat]("r", "d - c")
			_, tDef := arg.LetAs[Nat]("t", "N - (d - a)")
			positive := arg.Have(
				"the four gaps are positive",
				"0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < t",
				ByArith(pDef, qDef, rDef, tDef, ab, bc, cd, dN))
			gaps := arg.Have(
				"the chords of the quadrilateral and their complements, in terms of the gaps",
				"N - p = q + r + t ∧ "+
					"d - a = p + q + r ∧ "+
					"N - q = p + r + t ∧ "+
					"N - r = p + q + t ∧ "+
					"c - a = p + q ∧ "+
					"d - b = q + r ∧ "+
					"N - (p + q) = r + t ∧ "+
					"N - (q + r) = p + t",
				ByArith(pDef, qDef, rDef, tDef, ab, bc, cd, dN))
			arg.Do(Simp(Fwd(gaps)))
			_, slack := arg.ObtainAs[Nat](
				"k exceeds m + n by some e",
				"∃e:num. k = m + n + e",
				By(sides, nat_order.LessEqExists.At(k, arg.TermAs[Nat]("m + n"))))
			xGain := arg.Have(
				"a unit of m gains at least itself across q and t",
				"m ≤ m * (q * t)",
				ByArith(positive))
			yGain := arg.Have(
				"a unit of n gains at least itself across p and r",
				"n ≤ n * (p * r)",
				ByArith(positive))
			eGain := arg.Have(
				"so does a unit of the slack",
				"e ≤ e * (p * r)",
				ByArith(positive))
			arg.Show(
				"expand the products in the gaps",
				ByArith(slack, xGain, yGain, eGain))
		})

	return ctx.Theorem(headline, func(
		arg *Argument,
		N, a, b, c, d, k, m, n *Expr[Nat],
		u *Arrow[Prod[Nat, Nat], Nat],
		ab, bc, cd, dN, ac, ca, bd, db, sides Fact,
	) {
		rowA := arg.Have(
			"along the row of a the pairing takes k towards c and adds m towards b and n towards d",
			"∀j:num. "+
				"    «paired»((a, j)) = "+
				"    COND(j = c, u((a, j)) - k, COND(j = b, u((a, j)) + m, COND(j = d, u((a, j)) + n, u((a, j)))))",
			Derive(func(row *Argument) {
				row.Fix("j")
				row.Do(Simp(Fwd(pairs.PairEq)))
				row.Show(
					"the corners are distinct",
					ByArith(ab, bc, cd))
			}))
		rowB := arg.Have(
			"along the row of b it takes k towards d and adds m towards a and n towards c",
			"∀j:num. "+
				"    «paired»((b, j)) = "+
				"    COND(j = d, u((b, j)) - k, COND(j = a, u((b, j)) + m, COND(j = c, u((b, j)) + n, u((b, j)))))",
			Derive(func(row *Argument) {
				row.Fix("j")
				row.Do(Simp(Fwd(pairs.PairEq)))
				row.Show(
					"the corners are distinct",
					ByArith(ab, bc, cd))
			}))
		rowC := arg.Have(
			"along the row of c it takes k towards a and adds m towards d and n towards b",
			"∀j:num. "+
				"    «paired»((c, j)) = "+
				"    COND(j = a, u((c, j)) - k, COND(j = d, u((c, j)) + m, COND(j = b, u((c, j)) + n, u((c, j)))))",
			Derive(func(row *Argument) {
				row.Fix("j")
				row.Do(Simp(Fwd(pairs.PairEq)))
				row.Show(
					"the corners are distinct",
					ByArith(ab, bc, cd))
			}))
		rowD := arg.Have(
			"along the row of d it takes k towards b and adds m towards c and n towards a",
			"∀j:num. "+
				"    «paired»((d, j)) = "+
				"    COND(j = b, u((d, j)) - k, COND(j = c, u((d, j)) + m, COND(j = a, u((d, j)) + n, u((d, j)))))",
			Derive(func(row *Argument) {
				row.Fix("j")
				row.Do(Simp(Fwd(pairs.PairEq)))
				row.Show(
					"the corners are distinct",
					ByArith(ab, bc, cd))
			}))
		rowOther := arg.Have(
			"away from the corners nothing changes",
			"∀i j:num. i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ⇒ «paired»((i, j)) = u((i, j))",
			Derive(func(row *Argument) {
				row.Fix("i")
				row.Fix("j")
				away := row.Assume()
				row.Do(Simp(Fwd(pairs.PairEq)))
				row.Show(
					"no pair at i is a diagonal or a side",
					ByArith(away))
			}))
		rowBeyond := arg.Have(
			"beyond its first three corners the pairing changes no entry of a row",
			"∀i j:num. i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i < j ⇒ «paired»((i, j)) = u((i, j))",
			Derive(func(row *Argument) {
				row.Fix("i")
				row.Fix("j")
				beyond := row.Assume()
				row.Do(Simp(Fwd(pairs.PairEq)))
				row.Show(
					"a pair (d, j) with d < j is no diagonal or side",
					ByArith(beyond, ab, bc, cd))
			}))

		vertices := arg.TermAs[Set[Nat]]("{i:num | i < N}")
		finiteVertices := arg.Have(
			"the vertices are finitely many",
			"finite({i:num | i < N})",
			By(num_segment.FiniteBelowStrict.At(N)))
		finiteBeyond := arg.Have(
			"so are the vertices beyond any vertex",
			"∀i:num. finite({j:num | i < j ∧ j < N})",
			Derive(func(row *Argument) {
				row.FixAs[Nat]("i")
				beyond := row.TermAs[Set[Nat]]("{j:num | i < j ∧ j < N}")
				inside := row.Have(
					"they are vertices",
					"{j:num | i < j ∧ j < N} ⊆ {i:num | i < N}",
					BySets())
				row.Show(
					"a subset of a finite set is finite",
					By(finiteVertices, inside, finite_set.FiniteSubset.At(beyond, vertices)))
			}))
		spread := arg.Have(
			"the corners are ordered around the polygon",
			"a < c ∧ a < d ∧ b < d ∧ a < N ∧ b < N ∧ c < N ∧ ¬(b < a) ∧ ¬(c < a) ∧ ¬(c < b)",
			ByArith(ab, bc, cd, dN))
		corners := arg.Have(
			"the corners are vertices",
			"a ∈ {i:num | i < N} ∧ b ∈ {i:num | i < N} ∧ c ∈ {i:num | i < N} ∧ d ∈ {i:num | i < N}",
			BySets(spread, dN))

		loadA := arg.Have(
			"the load at a does not grow",
			"polygon_load(N, «paired», a) ≤ polygon_load(N, u, a)",
			Simp(Fwd(PolygonLoadDef), Fwd(rowA)),
			ByArith(
				At(rowShift, vertices, c, b, d, k, m, n, arg.TermAs[Fun[Nat, Nat]]("λj:num. u((a, j))")),
				finiteVertices,
				corners,
				ab,
				bc,
				cd,
				ac,
				sides))
		loadB := arg.Have(
			"nor does the load at b",
			"polygon_load(N, «paired», b) ≤ polygon_load(N, u, b)",
			Simp(Fwd(PolygonLoadDef), Fwd(rowB)),
			ByArith(
				At(rowShift, vertices, d, a, c, k, m, n, arg.TermAs[Fun[Nat, Nat]]("λj:num. u((b, j))")),
				finiteVertices,
				corners,
				ab,
				bc,
				cd,
				bd,
				sides))
		loadC := arg.Have(
			"nor the load at c",
			"polygon_load(N, «paired», c) ≤ polygon_load(N, u, c)",
			Simp(Fwd(PolygonLoadDef), Fwd(rowC)),
			ByArith(
				At(rowShift, vertices, a, d, b, k, m, n, arg.TermAs[Fun[Nat, Nat]]("λj:num. u((c, j))")),
				finiteVertices,
				corners,
				ab,
				bc,
				cd,
				ca,
				sides))
		loadD := arg.Have(
			"nor the load at d",
			"polygon_load(N, «paired», d) ≤ polygon_load(N, u, d)",
			Simp(Fwd(PolygonLoadDef), Fwd(rowD)),
			ByArith(
				At(rowShift, vertices, b, c, a, k, m, n, arg.TermAs[Fun[Nat, Nat]]("λj:num. u((d, j))")),
				finiteVertices,
				corners,
				ab,
				bc,
				cd,
				db,
				sides))
		loads := arg.Have(
			"no load grows",
			"∀i:num. i < N ⇒ polygon_load(N, «paired», i) ≤ polygon_load(N, u, i)",
			Derive(func(row *Argument) {
				row.FixAs[Nat]("i")
				row.Assume()
				notA := row.Unless(
					row.TermAs[Bool]("i = a"),
					"at a",
					Given(func(at *Argument, isA Fact) {
						at.Show(
							"the corner bound at a",
							By(isA, loadA))
					}))
				notB := row.Unless(
					row.TermAs[Bool]("i = b"),
					"at b",
					Given(func(at *Argument, isB Fact) {
						at.Show(
							"the corner bound at b",
							By(isB, loadB))
					}))
				notC := row.Unless(
					row.TermAs[Bool]("i = c"),
					"at c",
					Given(func(at *Argument, isC Fact) {
						at.Show(
							"the corner bound at c",
							By(isC, loadC))
					}))
				notD := row.Unless(
					row.TermAs[Bool]("i = d"),
					"at d",
					Given(func(at *Argument, isD Fact) {
						at.Show(
							"the corner bound at d",
							By(isD, loadD))
					}))
				unchanged := row.Have(
					"away from the corners the row is unchanged",
					"Σ_{j<N} «paired»((i, j)) = Σ_{j<N} u((i, j))",
					By(notA, notB, notC, notD, rowOther, nat_sum.Congruence))
				row.Show(
					"so its load is unchanged",
					Simp(Fwd(PolygonLoadDef)),
					ByArith(unchanged))
			}))

		beyondA := arg.TermAs[Set[Nat]]("{j:num | a < j ∧ j < N}")
		beyondB := arg.TermAs[Set[Nat]]("{j:num | b < j ∧ j < N}")
		beyondC := arg.TermAs[Set[Nat]]("{j:num | c < j ∧ j < N}")
		placesA := arg.Have(
			"b, c and d lie beyond a",
			"b ∈ {j:num | a < j ∧ j < N} ∧ c ∈ {j:num | a < j ∧ j < N} ∧ d ∈ {j:num | a < j ∧ j < N}",
			BySets(ab, spread, dN))
		placesB := arg.Have(
			"c and d lie beyond b, and a does not",
			"c ∈ {j:num | b < j ∧ j < N} ∧ d ∈ {j:num | b < j ∧ j < N} ∧ a ∉ {j:num | b < j ∧ j < N}",
			BySets(bc, spread, dN))
		placesC := arg.Have(
			"d lies beyond c, and a and b do not",
			"d ∈ {j:num | c < j ∧ j < N} ∧ a ∉ {j:num | c < j ∧ j < N} ∧ b ∉ {j:num | c < j ∧ j < N}",
			BySets(cd, spread, dN))
		energyA := arg.Have(
			"the energy row of a gives up k on (a, c) and gains m on (a, b) and n on (a, d)",
			"«energy row»(a, «paired») + k * (c - a) * (N - (c - a)) = "+
				"«energy row»(a, u) + m * (b - a) * (N - (b - a)) + n * (d - a) * (N - (d - a))",
			Simp(Fwd(rowA)),
			ByArith(
				At(weightedRowShift, beyondA, c, b, d, k, m, n,
					arg.TermAs[Fun[Nat, Nat]]("λj:num. u((a, j))"),
					arg.TermAs[Fun[Nat, Nat]]("λj:num. j - a"),
					arg.TermAs[Fun[Nat, Nat]]("λj:num. N - (j - a)")),
				finiteBeyond.At(a),
				placesA,
				ab,
				bc,
				cd,
				ac))
		energyB := arg.Have(
			"the energy row of b gives up k on (b, d) and gains n on (b, c)",
			"«energy row»(b, «paired») + k * (d - b) * (N - (d - b)) = "+
				"«energy row»(b, u) + n * (c - b) * (N - (c - b))",
			Simp(Fwd(rowB)),
			ByArith(
				At(weightedRowShift, beyondB, d, a, c, k, m, n,
					arg.TermAs[Fun[Nat, Nat]]("λj:num. u((b, j))"),
					arg.TermAs[Fun[Nat, Nat]]("λj:num. j - b"),
					arg.TermAs[Fun[Nat, Nat]]("λj:num. N - (j - b)")),
				finiteBeyond.At(b),
				placesB,
				ab,
				bc,
				cd,
				bd))
		energyC := arg.Have(
			"the energy row of c gains m on (c, d)",
			"«energy row»(c, «paired») = «energy row»(c, u) + m * (d - c) * (N - (d - c))",
			Simp(Fwd(rowC)),
			ByArith(
				At(weightedRowShift, beyondC, a, d, b, k, m, n,
					arg.TermAs[Fun[Nat, Nat]]("λj:num. u((c, j))"),
					arg.TermAs[Fun[Nat, Nat]]("λj:num. j - c"),
					arg.TermAs[Fun[Nat, Nat]]("λj:num. N - (j - c)")),
				finiteBeyond.At(c),
				placesC,
				ab,
				bc,
				cd,
				ca))
		energyRows := arg.Have(
			"row by row, the energy of the pairing plus the "+
				"diagonal bits is the energy of u plus the side bits",
			"∀i:num. "+
				"    «energy row»(i, «paired») + "+
				"    COND(i = a, k * (c - a) * (N - (c - a)), 0) + "+
				"    COND(i = b, k * (d - b) * (N - (d - b)), 0) = "+
				"    «energy row»(i, u) + "+
				"    COND(i = a, m * (b - a) * (N - (b - a)) + n * (d - a) * (N - (d - a)), 0) + "+
				"    COND(i = b, n * (c - b) * (N - (c - b)), 0) + "+
				"    COND(i = c, m * (d - c) * (N - (d - c)), 0)",
			Derive(func(row *Argument) {
				i := row.FixAs[Nat]("i")
				notA := row.Unless(
					row.TermAs[Bool]("i = a"),
					"at a",
					Given(func(at *Argument, isA Fact) {
						at.Do(isA.Subst())
						at.Show(
							"the row of a",
							ByArith(energyA, ab, bc))
					}))
				notB := row.Unless(
					row.TermAs[Bool]("i = b"),
					"at b",
					Given(func(at *Argument, isB Fact) {
						at.Do(isB.Subst())
						at.Show(
							"the row of b",
							ByArith(energyB, ab, bc))
					}))
				notC := row.Unless(
					row.TermAs[Bool]("i = c"),
					"at c",
					Given(func(at *Argument, isC Fact) {
						at.Do(isC.Subst())
						at.Show(
							"the row of c",
							ByArith(energyC, ab, bc))
					}))
				entries := row.Have(
					"every other row keeps each weighted entry",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ∈ {j:num | i < j ∧ j < N}",
						},
						Conclusion: "«paired»((i, j)) * (j - i) * (N - (j - i)) = u((i, j)) * (j - i) * (N - (j - i))",
					},
					Derive(func(entry *Argument) {
						j := entry.FixAs[Nat]("j")
						inRow := entry.Assume()
						after := entry.Have(
							"j lies beyond i",
							"i < j",
							BySets(inRow))
						entry.Show(
							"the entry is unchanged",
							By(notA, notB, notC, after, rowBeyond.At(i, j)))
					}))
				unchanged := row.Have(
					"so the row is unchanged",
					"«energy row»(i, «paired») = «energy row»(i, u)",
					By(entries, nat_sum.Congruence))
				row.Show(
					"so no bits enter its row",
					ByArith(unchanged, notA, notB, notC))
			}))
		summedRows := arg.Have(
			"summing the rows over the vertices",
			"Σ_{i<N} («energy row»(i, «paired») + COND(i = a, k * (c - a) * (N - (c - a)), 0) + COND(i = b, k * (d - b) * (N - (d - b)), 0)) = "+
				"Σ_{i<N} («energy row»(i, u) + COND(i = a, m * (b - a) * (N - (b - a)) + n * (d - a) * (N - (d - a)), 0) + COND(i = b, n * (c - b) * (N - (c - b)), 0) + COND(i = c, m * (d - c) * (N - (d - c)), 0))",
			By(energyRows, nat_sum.Congruence))
		energy := arg.Have(
			"the energy of the pairing plus the diagonal bits is the energy of u plus the side bits",
			"polygon_energy(N, «paired») + k * (c - a) * (N - (c - a)) + k * (d - b) * (N - (d - b)) = "+
				"polygon_energy(N, u) + "+
				"m * (b - a) * (N - (b - a)) + "+
				"n * (d - a) * (N - (d - a)) + "+
				"n * (c - b) * (N - (c - b)) + "+
				"m * (d - c) * (N - (d - c))",
			Simp(Fwd(PolygonEnergyDef)),
			ByArith(
				summedRows,
				finiteVertices,
				corners,
				nat_sum.Add.At(
					arg.TermAs[Fun[Nat, Nat]]("λi:num. «energy row»(i, «paired»)"),
					arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = a, k * (c - a) * (N - (c - a)), 0)"),
					vertices),
				nat_sum.Add.At(
					arg.TermAs[Fun[Nat, Nat]](
						"λi:num. «energy row»(i, «paired») + COND(i = a, k * (c - a) * (N - (c - a)), 0)"),
					arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = b, k * (d - b) * (N - (d - b)), 0)"),
					vertices),
				nat_sum.Add.At(
					arg.TermAs[Fun[Nat, Nat]]("λi:num. «energy row»(i, u)"),
					arg.TermAs[Fun[Nat, Nat]](
						"λi:num. COND(i = a, m * (b - a) * (N - (b - a)) + n * (d - a) * (N - (d - a)), 0)"),
					vertices),
				nat_sum.Add.At(
					arg.TermAs[Fun[Nat, Nat]]("λi:num. "+
						"    «energy row»(i, u) + "+
						"    COND(i = a, m * (b - a) * (N - (b - a)) + n * (d - a) * (N - (d - a)), 0)"),
					arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = b, n * (c - b) * (N - (c - b)), 0)"),
					vertices),
				nat_sum.Add.At(
					arg.TermAs[Fun[Nat, Nat]]("λi:num. "+
						"    «energy row»(i, u) + "+
						"    COND(i = a, m * (b - a) * (N - (b - a)) + n * (d - a) * (N - (d - a)), 0) + "+
						"    COND(i = b, n * (c - b) * (N - (c - b)), 0)"),
					arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = c, m * (d - c) * (N - (d - c)), 0)"),
					vertices),
				At(pointSum, vertices, arg.TermAs[Fun[Nat, Nat]]("λi:num. k * (c - a) * (N - (c - a))"), a),
				At(pointSum, vertices, arg.TermAs[Fun[Nat, Nat]]("λi:num. k * (d - b) * (N - (d - b))"), b),
				At(pointSum, vertices,
					arg.TermAs[Fun[Nat, Nat]]("λi:num. m * (b - a) * (N - (b - a)) + n * (d - a) * (N - (d - a))"), a),
				At(pointSum, vertices, arg.TermAs[Fun[Nat, Nat]]("λi:num. n * (c - b) * (N - (c - b))"), b),
				At(pointSum, vertices, arg.TermAs[Fun[Nat, Nat]]("λi:num. m * (d - c) * (N - (d - c))"), c)))
		arg.Show(
			"the energy drops by at least k, and no load grows",
			SplitConj(
				Case(
					"the energy drops",
					ByArith(energy, At(sidePairingGain, N, a, b, c, d, k, m, n), ab, bc, cd, dN, sides)),
				Case(
					"no load grows",
					By(loads))))
	})
}

// AbsorbedWeb — moving the k bits of the two crossing diagonals onto the sides, m bits onto ab
// and cd and n onto bc and da with m + n ≤ k, and absorbing a grid of tables dyadic at H into the
// corners gives a web of every cost B with H + C·w + k ≤ B·w. The side pairing raises no load
// (PolygonSidePairing), the loops stay empty because the four corners are distinct, the three
// classes of moved wires are closed under swapping the ends, and the absorbed tables are dyadic at
// B·w (AbsorbedTablesDyadic).
var AbsorbedWeb = absorbedWebThm{family.Add(registry.ProofEntry{
	Name: "AbsorbedWeb",
	Key:  "prop_b0c84acbc6a8191d",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀C a b c d k m n H B:num. " +
			"∀F:(num → num → num → num → real).",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"k ≤ u((a, c))",
			"k ≤ u((b, d))",
			"m + n ≤ k",
			"∀i y p q:num. disk_dyadic(H, F(i, y, p, q))",
			"H + C * w + k ≤ B * w",
		},
		Conclusion: "polygon_web(N, s, w, «paired», «absorbed», B)",
		Abbrev: Abbrev{
			{Name: "paired", Text: "λq:prod(num, num). " +
				"    COND(q = (a, c) ∨ q = (c, a) ∨ q = (b, d) ∨ q = (d, b), " +
				"        u(q) - k, " +
				"        COND(q = (a, b) ∨ q = (b, a) ∨ q = (c, d) ∨ q = (d, c), " +
				"            u(q) + m, " +
				"            COND(q = (b, c) ∨ q = (c, b) ∨ q = (a, d) ∨ q = (d, a), u(q) + n, u(q))))"},
			{Name: "exposed", Text: "λy₀ y₁ y₂ y₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c), " +
				"                v(j) + 2 ^ (u((a, c)) - k) * y₀, " +
				"                COND((i, j) = (b, d), " +
				"                    v(j) + 2 ^ (u((b, d)) - k) * y₁, " +
				"                    COND((i, j) = (c, a), " +
				"                        v(j) + 2 ^ (u((a, c)) - k) * y₂, " +
				"                        COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * y₃, v(j))))))"},
			{Name: "absorb", Text: "λi v p q z:num. λr:num → num. " +
				"    Σ_{y<2 ^ k} F(i, y, div(r(p), 2 ^ u((v, p))), div(r(q), 2 ^ u((v, q)))) * " +
				"    «exposed»(y, y, y, y, v, z, λj:num. COND(j = p ∨ j = q, rem(r(j), 2 ^ u((v, j))), r(j)))"},
			{Name: "absorbed", Text: "λv z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        «absorb»(0, a, d, b, z, r), " +
				"        COND(v = b, " +
				"            «absorb»(1, b, a, c, z, r), " +
				"            COND(v = c, " +
				"                «absorb»(2, c, b, d, z, r), " +
				"                COND(v = d, «absorb»(3, d, c, a, z, r), g(v, z, r)))))"},
		},
	},
		func(
			arg *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			C, a, b, c, d, k, m, n, H, B *Expr[Nat],
			F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
			web, ab, bc, cd, dN, kAC, kBD, sides, gridTables, budget Fact,
		) {
			corners := arg.Have(
				"the four corners are distinct sites",
				"a < N ∧ b < N ∧ c < N ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d",
				ByArith(ab, bc, cd, dN))
			parts := arg.Conjuncts(
				arg.Unfolded(web, PolygonWebDef),
				"there is a terminal",
				"the terminals are sites",
				"each site has load at most 32w, no loop, symmetric wires and tables dyadic at C·w")
			rows := parts[2]
			reversed := arg.Have(
				"the diagonals read backwards carry the same bits, the wires being symmetric",
				"k ≤ u((c, a)) ∧ k ≤ u((d, b))",
				By(kAC, kBD, corners, dN, rows.At(a), rows.At(b)))
			tables := arg.Have(
				"the absorbed tables are dyadic at B·w",
				"∀v z:num. ∀r:num → num. v < N ⇒ disk_dyadic(B * w, «absorbed»(v, z, r))",
				By(
					web,
					corners,
					dN,
					gridTables,
					budget,
					At(AbsorbedTablesDyadic, N, s, w, u, g, C, a, b, c, d, k, H, arg.TermAs[Nat]("B * w"), F)))
			lighter := arg.Have(
				"the side pairing raises no load",
				"∀i:num. i < N ⇒ polygon_load(N, «paired», i) ≤ polygon_load(N, u, i)",
				By(ab, bc, cd, dN, kAC, kBD, reversed, sides, PolygonSidePairing.At(N, a, b, c, d, k, m, n, u)))
			row := arg.Have(
				"each site of the paired web keeps its bounds, its "+
					"empty loop, its symmetric wires and dyadic tables",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < N",
					},
					Conclusion: "polygon_load(N, «paired», i) ≤ 32 * w ∧ " +
						"«paired»((i, i)) = 0 ∧ " +
						"(∀j:num. j < N ⇒ «paired»((i, j)) = «paired»((j, i))) ∧ " +
						"(∀z:num. ∀r:num → num. disk_dyadic(B * w, «absorbed»(i, z, r)))",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					iN := p.Assume()
					site := p.Conjuncts(
						GroupPremises(iN, rows.At(i)),
						"the load at i is at most 32w",
						"the loop at i is empty",
						"the wires at i are symmetric",
						"the tables at i are dyadic at C·w")
					symmetric := p.Have(
						"the paired wires at i are symmetric",
						"∀j:num. j < N ⇒ «paired»((i, j)) = «paired»((j, i))",
						Derive(func(q *Argument) {
							j := q.FixAs[Nat]("j")
							jN := q.Assume()
							swapped := q.Have(
								"the wire from i to j is the wire from j to i",
								"u((i, j)) = u((j, i))",
								By(site[2].At(j), jN))
							classes := q.Have(
								"the diagonals, the sides ab and cd, and the sides "+
									"bc and da are each closed under swapping the ends",
								"((i, j) = (a, c) ∨ (i, j) = (c, a) ∨ (i, j) = (b, d) ∨ (i, j) = (d, b) ⇔ "+
									"    (j, i) = (a, c) ∨ (j, i) = (c, a) ∨ (j, i) = (b, d) ∨ (j, i) = (d, b)) ∧ "+
									"((i, j) = (a, b) ∨ (i, j) = (b, a) ∨ (i, j) = (c, d) ∨ (i, j) = (d, c) ⇔ "+
									"    (j, i) = (a, b) ∨ (j, i) = (b, a) ∨ (j, i) = (c, d) ∨ (j, i) = (d, c)) ∧ "+
									"((i, j) = (b, c) ∨ (i, j) = (c, b) ∨ (i, j) = (a, d) ∨ (i, j) = (d, a) ⇔ "+
									"    (j, i) = (b, c) ∨ (j, i) = (c, b) ∨ (j, i) = (a, d) ∨ (j, i) = (d, a))",
								By(pairs.PairEq))
							q.Show(
								"so each wire moves with its reverse",
								ByArith(swapped, classes))
						}))
					bounded := p.Have(
						"the paired load at i is at most the load of u, so at most 32w",
						"polygon_load(N, «paired», i) ≤ 32 * w",
						ByArith(lighter.At(i), iN, site[0]))
					loop := p.Have(
						"a loop is none of the moved wires, the corners being distinct",
						"«paired»((i, i)) = 0",
						By(corners, site[1], pairs.PairEq))
					p.Show(
						"and the tables at i are the absorbed ones",
						By(bounded, loop, symmetric, tables, iN))
				}))
			arg.Show(
				"the paired web has the same terminals",
				Unfold(PolygonWebDef),
				By(parts[0], parts[1], row))
		}),
})}

// CrossingNear — at a quadrilateral whose two diagonals carry k bits each, if the crossing
// indicator of four k-bit digits is near the sum of m grids at precision H, then the value of the
// web is near the sum of the m webs that absorb those grids, at every precision h with
// h + (C + 32)·N·w + 4k ≤ H. Exposing the diagonals writes the value as a sum over the 2^(4k)
// words of exposed values against the crossing indicator (CrossingExposure); each exposed value
// is the value of a web of cost C (ExposedWeb), so an integer at precision N·C·w and at most
// 2^((C + 32)·N·w) (PolygonValueDyadic), and the weighted sum keeps the closeness (DiskNearWeightedSum). Summed
// against the exposed values, each grid becomes one absorbed web (GridAbsorption).
var CrossingNear = crossingNearThm{family.Add(registry.ProofEntry{
	Name: "CrossingNear",
	Key:  "prop_7f381cfc51a7ce11",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀C a b c d k m h H:num. " +
			"∀α β:(num → num). " +
			"∀F:(num → num → num → num → num → real). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"k ≤ u((a, c))",
			"k ≤ u((b, d))",
			"∀i:num. i < s ⇒ x(i) < 2 ^ w",
			"∀y:(num → num). " +
				"    (∀i:num. i < 4 ⇒ y(i) < 2 ^ k) ⇒ " +
				"    disk_near(H, &1 / &2 ^ H, disk_cross(y), Σ_{j<m} disk_grid(α(j), β(j), F(j), y))",
			"h + (C + 32) * N * w + 4 * k ≤ H",
		},
		Conclusion: "disk_near(h, " +
			"    &1 / &2 ^ h, " +
			"    polygon_value(N, s, w, u, g, x), " +
			"    Σ_{j<m} polygon_value(N, s, w, «paired»(j), «absorbed»(j), x))",
		Abbrev: Abbrev{
			{Name: "words", Text: "indexed_functions({i:num | i < 4}, λi:num. 0, λi:num. {j:num | j < 2 ^ k})"},
			{Name: "narrowed", Text: "λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), u(e) - k, u(e))"},
			{Name: "paired", Text: "λt:num. λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), " +
				"        u(e) - k, " +
				"        COND(e = (a, b) ∨ e = (b, a) ∨ e = (c, d) ∨ e = (d, c), " +
				"            u(e) + α(t), " +
				"            COND(e = (b, c) ∨ e = (c, b) ∨ e = (a, d) ∨ e = (d, a), u(e) + β(t), u(e))))"},
			{Name: "exposed", Text: "λy₀ y₁ y₂ y₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c), " +
				"                v(j) + 2 ^ (u((a, c)) - k) * y₀, " +
				"                COND((i, j) = (b, d), " +
				"                    v(j) + 2 ^ (u((b, d)) - k) * y₁, " +
				"                    COND((i, j) = (c, a), " +
				"                        v(j) + 2 ^ (u((a, c)) - k) * y₂, " +
				"                        COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * y₃, v(j))))))"},
			{Name: "exposed value", Text: "λy:(num → num). " +
				"    polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x)"},
			{Name: "absorb", Text: "λt i v p q z:num. λr:num → num. " +
				"    Σ_{y<2 ^ k} F(t, i, y, div(r(p), 2 ^ u((v, p))), div(r(q), 2 ^ u((v, q)))) * " +
				"    «exposed»(y, y, y, y, v, z, λj:num. COND(j = p ∨ j = q, rem(r(j), 2 ^ u((v, j))), r(j)))"},
			{Name: "absorbed", Text: "λt v z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        «absorb»(t, 0, a, d, b, z, r), " +
				"        COND(v = b, " +
				"            «absorb»(t, 1, b, a, c, z, r), " +
				"            COND(v = c, " +
				"                «absorb»(t, 2, c, b, d, z, r), " +
				"                COND(v = d, «absorb»(t, 3, d, c, a, z, r), g(v, z, r)))))"},
		},
	},
		func(
			arg *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			C, a, b, c, d, k, m, h, H *Expr[Nat],
			α, β *Arrow[Nat, Nat],
			F *Arrow[Nat, Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
			x *Arrow[Nat, Nat],
			web, ab, bc, cd, dN, kAC, kBD, digits, crossingRule, budget Fact,
		) {
			corners := arg.Have(
				"the corners are sites",
				"a < N ∧ b < N ∧ c < N",
				ByArith(ab, bc, cd, dN))
			rows := arg.Conjuncts(
				arg.Unfolded(web, PolygonWebDef),
				"there is a terminal",
				"the terminals are sites",
				"each site has load at most 32w, no loop, symmetric wires and tables dyadic at C·w")[2]
			symmetric := arg.Have(
				"the diagonals and the sides of the quadrilateral are symmetric wires",
				"u((a, c)) = u((c, a)) ∧ "+
					"u((b, d)) = u((d, b)) ∧ "+
					"u((a, b)) = u((b, a)) ∧ "+
					"u((b, c)) = u((c, b)) ∧ "+
					"u((c, d)) = u((d, c)) ∧ "+
					"u((d, a)) = u((a, d))",
				By(corners, dN, rows.At(a), rows.At(b), rows.At(c), rows.At(d)))
			exposure := arg.Have(
				"exposing k bits of each diagonal writes the value "+
					"as a sum over words against the crossing indicator",
				"polygon_value(N, s, w, u, g, x) = Σ_{y∈«words»} «exposed value»(y) * disk_cross(y)",
				By(ab, bc, cd, dN, kAC, kBD, symmetric, CrossingExposure.At(N, s, w, u, g, a, b, c, d, k, x)))
			four := arg.TermAs[Nat]("4")
			digit := arg.TermAs[Nat]("2 ^ k")
			positions := arg.TermAs[Set[Nat]]("{i:num | i < 4}")
			values := arg.TermAs[Set[Nat]]("{j:num | j < 2 ^ k}")
			segments := arg.Have(
				"four positions, 2^k digits",
				"finite({i:num | i < 4}) ∧ "+
					"finite({j:num | j < 2 ^ k}) ∧ "+
					"card({i:num | i < 4}) = 4 ∧ "+
					"card({j:num | j < 2 ^ k}) = 2 ^ k",
				By(
					num_segment.FiniteBelowStrict.At(four),
					num_segment.FiniteBelowStrict.At(digit),
					num_segment.CardBelowStrict.At(four),
					num_segment.CardBelowStrict.At(digit)))
			words := arg.Have(
				"so the words number 2^(4k)",
				"finite(«words») ∧ card(«words») ≤ 2 ^ (k * 4)",
				By(
					segments,
					indexed_functions.WordCount.At(positions, values, arg.TermAs[Nat]("0")),
					nat_arith.PowPow.At(arg.TermAs[Nat]("2"), k, four),
					nat_order.LessEqOfEq))
			wordDigits := arg.Have(
				"the four digits of a word are below 2^k",
				"∀y:(num → num). y ∈ «words» ⇒ (∀i:num. i < 4 ⇒ y(i) < 2 ^ k)",
				BySets(indexed_functions.IndexedFunctionsCoordinate))
			terms := arg.Have(
				"each exposed value is an integer at precision N·C·w and at "+
					"most 2^((C + 32)·N·w), and the crossing rule holds at each word",
				Statement{
					Binders: "∀y:(num → num).",
					Hypotheses: []string{
						"y ∈ «words»",
					},
					Conclusion: "integer(&2 ^ (N * C * w) * «exposed value»(y)) ∧ " +
						"|«exposed value»(y)| ≤ &2 ^ ((C + 32) * N * w) ∧ " +
						"disk_near(H, &1 / &2 ^ H, disk_cross(y), Σ_{j<m} disk_grid(α(j), β(j), F(j), y))",
				},
				Derive(func(p *Argument) {
					y := p.FixAs[Fun[Nat, Nat]]("y")
					inWords := p.Assume()
					exposedWeb := p.Have(
						"the narrowed web with the tables exposed at y is a web of cost C",
						"polygon_web(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), C)",
						By(web, At(ExposedWeb, N, s, w, u, g, C, a, b, c, d, k, y)))
					p.Show(
						"its value is dyadic, and the digits of y are below 2^k",
						By(crossingRule.At(y), wordDigits.At(y), inWords, exposedWeb, PolygonValueDyadic))
				}))
			precisions := arg.Have(
				"the precision h leaves room for both the dyadic precision and the size of the weights",
				"h + N * C * w ≤ H ∧ h + (C + 32) * N * w + k * 4 ≤ H",
				ByArith(budget))
			wordSet := arg.TermAs[Set[Fun[Nat, Nat]]]("«words»")
			weighted := arg.Have(
				"weighing the crossing indicator and the grid sums by the exposed values keeps them near",
				"disk_near(h, "+
					"    &1 / &2 ^ h, "+
					"    Σ_{y∈«words»} «exposed value»(y) * disk_cross(y), "+
					"    Σ_{y∈«words»} «exposed value»(y) * Σ_{j<m} disk_grid(α(j), β(j), F(j), y))",
				By(
					terms,
					words,
					precisions,
					At(
						DiskNearWeightedSum,
						h,
						H,
						arg.TermAs[Nat]("N * C * w"),
						arg.TermAs[Nat]("(C + 32) * N * w"),
						arg.TermAs[Nat]("k * 4"),
						wordSet)))
			absorbed := arg.Have(
				"against the exposed values each grid becomes one absorbed web",
				"∀j:num. "+
					"    Σ_{y∈«words»} «exposed value»(y) * disk_grid(α(j), β(j), F(j), y) = "+
					"    polygon_value(N, s, w, «paired»(j), «absorbed»(j), x)",
				arg.ForEach(func(j *Expr[Nat]) Action {
					return By(
						ab,
						bc,
						cd,
						dN,
						symmetric,
						digits,
						GridAbsorption.At(N, s, w, u, g, a, b, c, d, k, α.Apply(j), β.Apply(j), F.Apply(j), x))
				}))
			distributed := arg.Have(
				"each exposed value distributes over the m grids",
				"Σ_{y∈«words»} «exposed value»(y) * Σ_{j<m} disk_grid(α(j), β(j), F(j), y) = "+
					"Σ_{y∈«words»} Σ_{j<m} «exposed value»(y) * disk_grid(α(j), β(j), F(j), y)",
				By(real_sum.CongruenceEverywhere, real_sum.ScalarLeft))
			swapped := arg.Have(
				"and the two finite sums commute",
				"Σ_{y∈«words»} «exposed value»(y) * Σ_{j<m} disk_grid(α(j), β(j), F(j), y) = "+
					"Σ_{j<m} Σ_{y∈«words»} «exposed value»(y) * disk_grid(α(j), β(j), F(j), y)",
				By(
					distributed,
					words,
					num_segment.FiniteBelowStrict.At(m),
					real_sum.Swap.At(
						wordSet,
						arg.TermAs[Set[Nat]]("{j:num | j < m}"),
						arg.TermAs[Fun2[Fun[Nat, Nat], Nat, Real]](
							"λy:(num → num). λj:num. «exposed value»(y) * disk_grid(α(j), β(j), F(j), y)"))))
			arg.Show(
				"so the value is near the sum of the absorbed webs",
				By(absorbed, swapped, exposure, weighted, real_sum.CongruenceEverywhere))
		}),
})}

// PolygonCrossingStep — under the crossing rule, a web of cost C whose wires cross thickly is
// replaced, up to a small error, by at most 2^(k/D) webs of cost C + 4B + 4, each of lower
// energy by k and of no higher load, where k = w / (N² + 1). The rule is read at precision
// 2(N² + 1)(A + (C + 32)N + 4) and width k, which the bound M on w makes large enough; a crossing
// quadrilateral carries k bits on each diagonal; each grid of the rule pairs the diagonal bits onto
// the sides of the quadrilateral and absorbs its tables into the corners (AbsorbedWeb,
// PolygonSidePairing), and the value moves by less than the error (CrossingNear).
var PolygonCrossingStep = polygonCrossingStepThm{family.Add(registry.ProofEntry{
	Name: "PolygonCrossingStep",
	Key:  "prop_574a3523a8f4c9a3",
	Build: family.Theorem(Statement{
		Binders: "∀N C A D:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < A",
			"0 < D",
		},
		Conclusion: "∃M B:num. " +
			"∀w s k:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"    M ≤ w ∧ " +
			"    k = div(w, N ^ 2 + 1) ∧ " +
			"    polygon_web(N, s, w, u, g, C) ∧ " +
			"    ¬polygon_straight(N, k, u) ⇒ " +
			"    ∃m:num. ∃v:(num → prod(num, num) → num). ∃f:(num → num → num → (num → num) → real). " +
			"        m ^ D ≤ 2 ^ k ∧ " +
			"        (∀j:num. " +
			"            j < m ⇒ " +
			"            polygon_web(N, s, w, v(j), f(j), C + 4 * B + 4) ∧ " +
			"            polygon_energy(N, v(j)) + k ≤ polygon_energy(N, u) ∧ " +
			"            (∀i:num. i < N ⇒ polygon_load(N, v(j), i) ≤ polygon_load(N, u, i))) ∧ " +
			"        (∀x:(num → num). " +
			"            (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"            disk_near(A * w, " +
			"                &1 / &2 ^ (A * w), " +
			"                polygon_value(N, s, w, u, g, x), " +
			"                Σ_{j<m} polygon_value(N, s, w, v(j), f(j), x)))",
		Abbrev: Abbrev{
			{Name: "rule precision", Text: "2 * (N ^ 2 + 1) * (A + (C + 32) * N + 4)"},
			{Name: "paired", Text: "λt:num. λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), " +
				"        u(e) - k, " +
				"        COND(e = (a, b) ∨ e = (b, a) ∨ e = (c, d) ∨ e = (d, c), " +
				"            u(e) + α(t), " +
				"            COND(e = (b, c) ∨ e = (c, b) ∨ e = (a, d) ∨ e = (d, a), u(e) + β(t), u(e))))"},
			{Name: "exposed", Text: "λy₀ y₁ y₂ y₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        λj:num. " +
				"            COND((i, j) = (a, c), " +
				"                v(j) + 2 ^ (u((a, c)) - k) * y₀, " +
				"                COND((i, j) = (b, d), " +
				"                    v(j) + 2 ^ (u((b, d)) - k) * y₁, " +
				"                    COND((i, j) = (c, a), " +
				"                        v(j) + 2 ^ (u((a, c)) - k) * y₂, " +
				"                        COND((i, j) = (d, b), v(j) + 2 ^ (u((b, d)) - k) * y₃, v(j))))))"},
			{Name: "absorb", Text: "λt i v p q z:num. λr:num → num. " +
				"    Σ_{y<2 ^ k} F(t, i, y, div(r(p), 2 ^ u((v, p))), div(r(q), 2 ^ u((v, q)))) * " +
				"    «exposed»(y, y, y, y, v, z, λj:num. COND(j = p ∨ j = q, rem(r(j), 2 ^ u((v, j))), r(j)))"},
			{Name: "absorbed", Text: "λt v z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        «absorb»(t, 0, a, d, b, z, r), " +
				"        COND(v = b, " +
				"            «absorb»(t, 1, b, a, c, z, r), " +
				"            COND(v = c, " +
				"                «absorb»(t, 2, c, b, d, z, r), " +
				"                COND(v = d, «absorb»(t, 3, d, c, a, z, r), g(v, z, r)))))"},
		},
	},
		func(arg *Argument, N, C, A, D *Expr[Nat], crossingRule, positiveA, positiveD Fact) {
			rule := arg.Unfolded(crossingRule, DiskCrossingRuleDef)
			precision := arg.TermAs[Nat]("«rule precision»")
			positive := arg.Have(
				"the rule's precision is positive",
				"0 < «rule precision»",
				ByArith(positiveA))
			B, _, ruleAt := arg.Obtain2As[Nat, Nat](
				"the rule at its precision and at D, its C and N named B (table "+
					"precision per bit of width) and L (the width it holds from)",
				"∃B L:num. ∀w:num. "+
					"    L ≤ w ⇒ "+
					"    ∃m:num. ∃a b:(num → num). ∃f:(num → num → num → num → num → real). "+
					"        m ^ D ≤ 2 ^ w ∧ "+
					"        (∀j:num. "+
					"            j < m ⇒ a(j) + b(j) ≤ w ∧ (∀i x p q:num. disk_dyadic(B * w, f(j, i, x, p, q)))) ∧ "+
					"        (∀x:(num → num). "+
					"            (∀i:num. i < 4 ⇒ x(i) < 2 ^ w) ⇒ "+
					"            disk_near(«rule precision» * w, "+
					"                &1 / &2 ^ («rule precision» * w), "+
					"                disk_cross(x), "+
					"                Σ_{j<m} disk_grid(a(j), b(j), f(j), x)))",
				By(positive, positiveD, rule.At(precision, D)))
			square := arg.TermAs[Nat]("N ^ 2 + 1")
			arg.Take(arg.TermAs[Nat]("(N ^ 2 + 1) * (L + 1)"))
			arg.Take(B)
			w := arg.FixAs[Nat]("w")
			s := arg.FixAs[Nat]("s")
			k := arg.FixAs[Nat]("k")
			u := arg.FixAs[Fun[Prod[Nat, Nat], Nat]]("u")
			g := arg.FixAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g")
			given := arg.Conjuncts(
				arg.Assume(),
				"w is at least (N² + 1)(L + 1)",
				"k is w divided by N² + 1",
				"u and g form a web of cost C",
				"the wires of u cross with k bits")
			wide, quotient, web, crossing := given[0], given[1], given[2], given[3]
			widths := arg.Have(
				"so L < k ≤ w < (N² + 1)(k + 1)",
				"L ≤ k ∧ 0 < k ∧ k ≤ w ∧ w < (N ^ 2 + 1) * (k + 1)",
				ByArith(
					wide,
					quotient,
					At(nat_div_mod.LessEqRightDivEq, square, w, arg.TermAs[Nat]("L + 1")),
					nat_div_mod.DivLessEq.At(w, square),
					nat_div_mod.Division.At(w, square)))
			budgets := arg.Have(
				"the absorbed tables fit the cost C + 4B + 4, and the rule's precision leaves room for A·w",
				"B * k + C * w + k ≤ (C + 4 * B + 4) * w ∧ A * w + (C + 32) * N * w + 4 * k ≤ «rule precision» * k",
				ByArith(widths))
			m, α, β, F, local := arg.Unpack4As[Nat, Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Fun[Nat, Fun3[Nat, Nat, Nat, Real]]]](
				GroupPremises(widths, ruleAt.At(k)),
				"m",
				"α",
				"β",
				"F")
			rules := arg.Conjuncts(
				local,
				"there are m grids, m^D ≤ 2^k",
				"each grid has side widths adding to at most k and tables dyadic at B·k",
				"the crossing indicator of four k-bit digits is near the sum of the grids")
			_, _, _, _, corner := arg.Obtain4As[Nat, Nat, Nat, Nat](
				"some quadrilateral a < b < c < d has both diagonals at least k bits wide",
				"∃a b c d:num. a < b ∧ b < c ∧ c < d ∧ d < N ∧ k ≤ u((a, c)) ∧ k ≤ u((b, d))",
				By(crossing, PolygonStraightDef, nat_order.NotLessThan))
			quad := arg.Conjuncts(
				corner,
				"a < b",
				"b < c",
				"c < d",
				"d < N",
				"the diagonal (a, c) has at least k bits",
				"the diagonal (b, d) has at least k bits")
			ab, bc, cd, dN, kAC, kBD := quad[0], quad[1], quad[2], quad[3], quad[4], quad[5]
			rows := arg.Conjuncts(
				arg.Unfolded(web, PolygonWebDef),
				"there is a terminal",
				"the terminals are sites",
				"each site has load at most 32w, no loop, symmetric wires and tables dyadic at C·w")[2]
			sites := arg.Have(
				"the corners are sites",
				"a < N ∧ b < N ∧ c < N",
				ByArith(ab, bc, cd, dN))
			a := arg.TermAs[Nat]("a")
			b := arg.TermAs[Nat]("b")
			c := arg.TermAs[Nat]("c")
			d := arg.TermAs[Nat]("d")
			reversed := arg.Have(
				"the diagonals read backwards carry the same bits",
				"k ≤ u((c, a)) ∧ k ≤ u((d, b))",
				By(kAC, kBD, sites, dN, rows.At(a), rows.At(b)))
			arg.Take(m)
			arg.Take(arg.TermAs[Fun[Nat, Fun[Prod[Nat, Nat], Nat]]]("«paired»"))
			arg.Take(arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Fun[Nat, Nat], Real]]]("«absorbed»"))
			webs := arg.Have(
				"each grid gives a web of cost C + 4B + 4, lower in energy by k and no higher in load",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < m",
					},
					Conclusion: "polygon_web(N, s, w, «paired»(j), «absorbed»(j), C + 4 * B + 4) ∧ " +
						"polygon_energy(N, «paired»(j)) + k ≤ polygon_energy(N, u) ∧ " +
						"(∀i:num. i < N ⇒ polygon_load(N, «paired»(j), i) ≤ polygon_load(N, u, i))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					below := p.Assume()
					sides := p.TermAs[Nat]("α(j)")
					others := p.TermAs[Nat]("β(j)")
					p.Show(
						"pair the diagonal bits onto the sides and absorb the grid's tables into the corners",
						By(
							web,
							ab,
							bc,
							cd,
							dN,
							kAC,
							kBD,
							reversed,
							budgets,
							GroupPremises(below, rules[1].At(j)),
							At(
								AbsorbedWeb,
								N,
								s,
								w,
								u,
								g,
								C,
								a,
								b,
								c,
								d,
								k,
								sides,
								others,
								p.TermAs[Nat]("B * k"),
								p.TermAs[Nat]("C + 4 * B + 4"),
								p.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]]("F(j)")),
							PolygonSidePairing.At(N, a, b, c, d, k, sides, others, u)))
				}))
			near := arg.Have(
				"the value moves by less than the error at every boundary word",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"∀i:num. i < s ⇒ x(i) < 2 ^ w",
					},
					Conclusion: "disk_near(A * w, " +
						"    &1 / &2 ^ (A * w), " +
						"    polygon_value(N, s, w, u, g, x), " +
						"    Σ_{j<m} polygon_value(N, s, w, «paired»(j), «absorbed»(j), x))",
				},
				Derive(func(p *Argument) {
					x := p.FixAs[Fun[Nat, Nat]]("x")
					digits := p.Assume()
					p.Show(
						"the crossing rule at width k makes the absorbed webs near",
						By(
							web,
							ab,
							bc,
							cd,
							dN,
							kAC,
							kBD,
							digits,
							rules[2],
							budgets,
							At(
								CrossingNear,
								N,
								s,
								w,
								u,
								g,
								C,
								a,
								b,
								c,
								d,
								k,
								m,
								p.TermAs[Nat]("A * w"),
								p.TermAs[Nat]("«rule precision» * k"),
								α,
								β,
								F,
								x)))
				}))
			arg.Show(
				"the grids number m with m^D ≤ 2^k",
				By(rules[0], webs, near))
		}),
})}

// PolygonCrossingTrade — the two moves of the crossing step on the polygon of N sites, stated
// together: compiling a port map into a web, and trading a thick crossing for cheaper webs.
// A port map on at most K vertices compiles, when N is 4K, to a web of cost 8 whose value at every
// boundary word is the map's boundary value (PortMapPolygonWeb). And under the crossing rule, past
// a width M, one crossing step trades a web of cost C whose wires cross with k = w / (N² + 1) bits,
// a positive number, for m webs of cost C + 4B + 4 with m^D ≤ 2^k, each lower in energy by k and
// no higher in load, whose values sum to the web's value up to 2^-(A·w) modulo 2^(A·w)
// (PolygonCrossingStep, at a bound M large enough that k is positive).
var PolygonCrossingTrade = polygonCrossingTradeThm{family.Add(registry.ProofEntry{
	Name: "PolygonCrossingTrade",
	Key:  "prop_4347826b828b7b19",
	Build: family.Theorem(Statement{
		Binders: "∀N C A D:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < A",
			"0 < D",
		},
		Conclusion: "(∀K:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀w:num. " +
			"∀f:(num → (num → num) → int). " +
			"    N = 4 * K ∧ " +
			"    port_map_on(V, σ) ∧ " +
			"    card(V) ≤ K ∧ " +
			"    0 < s ∧ " +
			"    injective_on({i:num | i < s}, b) ∧ " +
			"    port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
			"    (∀v:num. ∀y:(num → num). v ∈ V ⇒ |real_of_int(f(v, y))| ≤ &2 ^ w) ⇒ " +
			"    ∃u:(prod(num, num) → num). ∃g:(num → num → (num → num) → real). " +
			"        polygon_web(N, s, w, u, g, 8) ∧ " +
			"        (∀x:(num → num). " +
			"            (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"            polygon_value(N, s, w, u, g, x) = " +
			"            real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)))) ∧ " +
			"(∃M B:num. ∀w:num. " +
			"    M ≤ w ⇒ " +
			"    0 < div(w, N ^ 2 + 1) ∧ " +
			"    (∀s k:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). " +
			"        k = div(w, N ^ 2 + 1) ∧ polygon_web(N, s, w, u, g, C) ∧ ¬polygon_straight(N, k, u) ⇒ " +
			"        ∃m:num. ∃v:(num → prod(num, num) → num). ∃f:(num → num → num → (num → num) → real). " +
			"            m ^ D ≤ 2 ^ k ∧ " +
			"            (∀j:num. " +
			"                j < m ⇒ " +
			"                polygon_web(N, s, w, v(j), f(j), C + 4 * B + 4) ∧ " +
			"                polygon_energy(N, v(j)) + k ≤ polygon_energy(N, u) ∧ " +
			"                (∀i:num. i < N ⇒ polygon_load(N, v(j), i) ≤ polygon_load(N, u, i))) ∧ " +
			"            (∀x:(num → num). " +
			"                (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"                disk_near(A * w, " +
			"                    &1 / &2 ^ (A * w), " +
			"                    polygon_value(N, s, w, u, g, x), " +
			"                    Σ_{j<m} polygon_value(N, s, w, v(j), f(j), x)))))",
	},
		func(arg *Argument, N, C, A, D *Expr[Nat], crossingRule, positiveA, positiveD Fact) {
			arg.Show(
				"port maps compile to webs, and thick crossings are traded",
				SplitConj(
					Case(
						"a bounded port map on K vertices compiles to a web of cost 8 on 4K sites",
						Derive(func(compile *Argument) {
							K := compile.FixAs[Nat]("K")
							V := compile.FixAs[Set[Nat]]("V")
							σ := compile.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
							s := compile.FixAs[Nat]("s")
							b := compile.FixAs[Fun[Nat, Prod[Nat, Nat]]]("b")
							w := compile.FixAs[Nat]("w")
							f := compile.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("f")
							bounded := compile.Assume()
							compile.Show(
								"N is 4K",
								By(bounded, At(PortMapPolygonWeb, K, V, σ, s, b, w, f)))
						})),
					Case(
						"past the width M + N² + 1 the step width is positive and a thick crossing is traded",
						Derive(func(trade *Argument) {
							_, B, step := trade.Unpack2As[Nat, Nat](
								GroupPremises(crossingRule, positiveA, positiveD, At(PolygonCrossingStep, N, C, A, D)),
								"M",
								"B")
							trade.Take(trade.TermAs[Nat]("M + N ^ 2 + 1"))
							trade.Take(B)
							w := trade.FixAs[Nat]("w")
							large := trade.Assume()
							trade.Show(
								"the step width is positive, and thick crossings are traded",
								SplitConj(
									Case(
										"w is at least N² + 1, so w / (N² + 1) is positive",
										ByArith(
											large,
											At(
												nat_div_mod.LessEqRightDivEq,
												trade.TermAs[Nat]("N ^ 2 + 1"),
												w,
												trade.TermAs[Nat]("1")))),
									Case(
										"a thick crossing is traded for webs of lower energy",
										Derive(func(crossing *Argument) {
											s := crossing.FixAs[Nat]("s")
											k := crossing.FixAs[Nat]("k")
											u := crossing.FixAs[Fun[Prod[Nat, Nat], Nat]]("u")
											g := crossing.FixAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g")
											thick := crossing.Assume()
											enough := crossing.Have(
												"w is at least M",
												"M ≤ w",
												ByArith(large))
											crossing.Show(
												"the crossing step at w",
												By(enough, thick, step.At(w, s, k, u, g)))
										}))))
						}))))
		}),
})}
