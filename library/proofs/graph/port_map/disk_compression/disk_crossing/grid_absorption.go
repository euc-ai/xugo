package disk_crossing

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/polygon_web"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// fourIndices — the indices below 4 are 0, 1, 2 and 3.
func fourIndices(ctx *Script) *GoalStackNode {
	return ctx.Lemma("{i:num | i < 4} = {0, 1, 2, 3}",
		func(a *Argument) {
			a.Do(
				Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInsert), Fwd(set_basic.NotInEmpty)),
				StripQuant(),
				ByArith(set_basic.InInsert))
		})
}

// freshIndices — each of the indices 0, 1, 2, 3 is new to the finitely many indices after it.
func freshIndices(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"finite({1, 2, 3}) ∧ "+
			"0 ∉ {1, 2, 3} ∧ "+
			"finite({2, 3}) ∧ "+
			"1 ∉ {2, 3} ∧ "+
			"finite({3}) ∧ "+
			"2 ∉ {3} ∧ "+
			"finite(∅⟨A:num⟩) ∧ "+
			"3 ∉ ∅⟨A:num⟩",
		func(a *Argument) {
			first := a.Have(
				"0 and 1 are new to the indices after them, finitely many",
				"finite({1, 2, 3}) ∧ 0 ∉ {1, 2, 3} ∧ finite({2, 3}) ∧ 1 ∉ {2, 3}",
				ByArith(finite_set.FiniteRules, set_basic.InInsert, set_basic.NotInEmpty))
			second := a.Have(
				"so is 2",
				"finite({3}) ∧ 2 ∉ {3}",
				ByArith(finite_set.FiniteRules, set_basic.InInsert, set_basic.NotInEmpty))
			last := a.Have(
				"and 3",
				"finite(∅⟨A:num⟩) ∧ 3 ∉ ∅⟨A:num⟩",
				ByArith(finite_set.FiniteRules, set_basic.InInsert, set_basic.NotInEmpty))
			a.Show(
				"the three facts together",
				By(first, second, last))
		})
}

// PolygonCornerSums — the polygon value is linear in the tables at four
// corners a < b < c < d taken together: when the table at the i-th corner is
// h(i, ·) at a digit y(i) drawn from S(i), and the polygon value is weighted
// by Π_i e(i, y(i)), the sum over the words y is the polygon value whose
// corner tables are the weighted sums Σ_q e(i, q) · h(i, q). For each labeling
// the product over the sites splits into the four corner factors and the
// rest, the sum over the words of a product of coordinate factors is the
// product of the coordinate sums, and the sums over words and labelings
// commute.
var PolygonCornerSums = polygonCornerSumsThm{family.Add(registry.ProofEntry{
	Name: "PolygonCornerSums",
	Key:  "prop_16775fc55448cea1",
	Build: family.Sections(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀a b c d:num. " +
			"∀S:(num → set(num)). " +
			"∀e:(num → num → real). " +
			"∀h:(num → num → num → (num → num) → real). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"∀i:num. i < 4 ⇒ finite(S(i))",
		},
		Conclusion: "Σ_{y∈«words»} polygon_value(N, s, w, u, «cornered»(h(0, y(0)), h(1, y(1)), h(2, y(2)), h(3, y(3))), x) * " +
			"(Π_{i<4} e(i, y(i))) = " +
			"polygon_value(N, s, w, u, «cornered»(«summed»(0), «summed»(1), «summed»(2), «summed»(3)), x)",
		Abbrev: Abbrev{
			{Name: "cornered", Text: "λt₀ t₁ t₂ t₃:num → (num → num) → real. λv z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        t₀(z, r), " +
				"        COND(v = b, t₁(z, r), COND(v = c, t₂(z, r), COND(v = d, t₃(z, r), g(v, z, r)))))"},
			{Name: "summed", Text: "λi z:num. λr:num → num. Σ_{q∈S(i)} e(i, q) * h(i, q, z, r)"},
			{Name: "words", Text: "indexed_functions({i:num | i < 4}, λi:num. 0, S)"},
			{Name: "labelings", Text: "{A:prod(num, num) → num | " +
				"    A ∈ " +
				"    indexed_functions(set_cross({i:num | i < N}, {i:num | i < N}), " +
				"        λp:prod(num, num). 0, " +
				"        λp:prod(num, num). {z:num | z < 2 ^ u(p)}) ∧ " +
				"    (∀i j:num. i < N ∧ j < N ⇒ A((i, j)) = A((j, i)))}"},
			{Name: "assignments", Text: "indexed_functions(set_cross({i:num | i < N}, {i:num | i < N}), " +
				"    λp:prod(num, num). 0, " +
				"    λp:prod(num, num). {z:num | z < 2 ^ u(p)})"},
			{Name: "rest", Text: "λA:prod(num, num) → num. " +
				"    Π_{i∈{i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d}} g(i, COND(i < s, x(i), 0), λj:num. A((i, j)))"},
			{Name: "corner", Text: "λi:num. COND(i = 0, a, COND(i = 1, b, COND(i = 2, c, d)))"},
			{Name: "weight", Text: "λA:prod(num, num) → num. λi t:num. " +
				"    e(i, t) * h(i, t, COND(«corner»(i) < s, x(«corner»(i)), 0), λj:num. A((«corner»(i), j)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			segment := fourIndices(ctx)
			fresh := freshIndices(ctx)

			fourFactors := ctx.Lemma("∀f:(num → real). Π_{i<4} f(i) = f(0) * f(1) * f(2) * f(3)",
				func(a *Argument, f *Arrow[Nat, Real]) {
					a.Do(Simp(Fwd(segment)))
					a.Show(
						"insert the four factors one at a time",
						Simp(Fwd(real_product.ProductClauses), Fwd(fresh)),
						ByArith())
				})

			// A product over the sites below N is the product of the four corner
			// factors and of the factors at the other sites.
			cornerSplit := ctx.Lemma(Statement{
				Binders:    "∀N a b c d:num. ∀f:(num → real).",
				Hypotheses: []string{"a < b", "b < c", "c < d", "d < N"},
				Conclusion: "Π_{i<N} f(i) = " +
					"f(a) * f(b) * f(c) * f(d) * Π_{i∈{i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d}} f(i)",
			},
				func(arg *Argument, N, a, b, c, d *Expr[Nat], f *Arrow[Nat, Real], ab, bc, cd, dN Fact) {
					sites := arg.Have(
						"the sites below N are the four corners and the others",
						"{i:num | i < N} = "+
							"insert(a, insert(b, insert(c, insert(d, {i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d}))))",
						Simp(Fwd(set_basic.Extension)),
						StripQuant(),
						Simp(Fwd(set_basic.InInsert)),
						ByArith(ab, bc, cd, dN))
					others := arg.Have(
						"the other sites are finitely many",
						"finite({i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d})",
						BySets(finite_set.FiniteSubset, num_segment.FiniteBelowStrict.At(N)))
					distinct := arg.Have(
						"each corner is new to the sites inserted after it",
						"d ∉ {i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d} ∧ "+
							"c ∉ insert(d, {i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d}) ∧ "+
							"b ∉ insert(c, insert(d, {i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d})) ∧ "+
							"a ∉ insert(b, insert(c, insert(d, {i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d})))",
						ByArith(ab, bc, cd, dN, set_basic.InInsert))
					arg.Show(
						"insert the four corners into the product over the others",
						Simp(Fwd(sites)),
						ByArith(others, distinct, real_product.ProductClauses, finite_set.FiniteInsert))
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					N, s, w *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
					a, b, c, d *Expr[Nat],
					S *Arrow[Nat, Set[Nat]],
					e *Arrow2[Nat, Nat, Real],
					h *Expr[Fun[Nat, Fun3[Nat, Nat, Fun[Nat, Nat], Real]]],
					x *Arrow[Nat, Nat],
					ab, bc, cd, dN, finiteS Fact,
				) {
					split := arg.Have(
						"for a labeling A, the cornered product is its four corner factors times the rest",
						"∀A:prod(num, num) → num. ∀t₀ t₁ t₂ t₃:num → (num → num) → real. "+
							"    Π_{i<N} «cornered»(t₀, t₁, t₂, t₃, i, COND(i < s, x(i), 0), λj:num. A((i, j))) = "+
							"    t₀(COND(a < s, x(a), 0), λj:num. A((a, j))) * "+
							"    t₁(COND(b < s, x(b), 0), λj:num. A((b, j))) * "+
							"    t₂(COND(c < s, x(c), 0), λj:num. A((c, j))) * "+
							"    t₃(COND(d < s, x(d), 0), λj:num. A((d, j))) * "+
							"    «rest»(A)",
						Derive(func(k *Argument) {
							k.FixAs[Fun[Prod[Nat, Nat], Nat]]("A")
							k.FixAs[Fun2[Nat, Fun[Nat, Nat], Real]]("t₀")
							k.FixAs[Fun2[Nat, Fun[Nat, Nat], Real]]("t₁")
							k.FixAs[Fun2[Nat, Fun[Nat, Nat], Real]]("t₂")
							k.FixAs[Fun2[Nat, Fun[Nat, Nat], Real]]("t₃")
							offCorners := k.Have(
								"away from the corners the cornered table is g",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i ∈ {i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d}"},
									Conclusion: "«cornered»(t₀, t₁, t₂, t₃, i, COND(i < s, x(i), 0), λj:num. A((i, j))) = " +
										"g(i, COND(i < s, x(i), 0), λj:num. A((i, j)))",
								},
								Derive(func(m *Argument) {
									m.FixAs[Nat]("i")
									other := m.Assume()
									m.Show(
										"i is none of the corners",
										ByArith(other, set_basic.InInsert))
								}))
							rest := k.Have(
								"so the product over the other sites is the rest",
								"Π_{i∈{i:num | i < N ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d}} «cornered»(t₀, t₁, t₂, t₃, i, COND(i < s, x(i), 0), λj:num. A((i, j))) = "+
									"«rest»(A)",
								By(offCorners, real_product.Congruence))
							k.Show(
								"split off the four corners, where the cornered table reads t₀, t₁, t₂, t₃",
								ByArith(
									ab,
									bc,
									cd,
									dN,
									rest,
									At(
										cornerSplit,
										N,
										a,
										b,
										c,
										d,
										k.TermAs[Fun[Nat, Real]](
											"λi:num. «cornered»(t₀, t₁, t₂, t₃, i, COND(i < s, x(i), 0), λj:num. A((i, j)))"))))
						}))
					regrouped := arg.Have(
						"weighted by the word, the product is the product of the corner weights times the rest",
						"∀A:prod(num, num) → num. ∀y:num → num. "+
							"    (Π_{i<N} «cornered»(h(0, y(0)), h(1, y(1)), h(2, y(2)), h(3, y(3)), i, COND(i < s, x(i), 0), λj:num. A((i, j)))) * "+
							"    (Π_{i<4} e(i, y(i))) = "+
							"    (Π_{i<4} «weight»(A, i, y(i))) * «rest»(A)",
						Derive(func(b *Argument) {
							A := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("A")
							b.FixAs[Fun[Nat, Nat]]("y")
							b.Show(
								"expand both products over the four corners",
								ByArith(
									split.At(
										A,
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("h(0, y(0))"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("h(1, y(1))"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("h(2, y(2))"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("h(3, y(3))")),
									At(fourFactors, b.TermAs[Fun[Nat, Real]]("λi:num. e(i, y(i))")),
									At(fourFactors, b.TermAs[Fun[Nat, Real]]("λi:num. «weight»(A, i, y(i))"))))
						}))
					summedOver := arg.Have(
						"summed over the words, a product of coordinate weights is the product of the coordinate sums",
						"∀A:prod(num, num) → num. "+
							"    Σ_{y∈«words»} (Π_{i<4} «weight»(A, i, y(i))) * «rest»(A) = "+
							"    (Π_{i<4} Σ_{t∈S(i)} «weight»(A, i, t)) * «rest»(A)",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Prod[Nat, Nat], Nat]]("A")
							b.Show(
								"take the rest out of the sum, and sum each coordinate on its own",
								By(
									finiteS,
									At(
										real_product.IndexedProductsSum.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
										b.TermAs[Set[Nat]]("{i:num | i < 4}"),
										S,
										b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
										b.TermAs[Fun2[Nat, Nat, Real]]("«weight»(A)")),
									At(
										real_sum.ScalarRight.Inst[Fun[Nat, Nat]](),
										b.TermAs[Real]("«rest»(A)"),
										b.TermAs[Fun[Fun[Nat, Nat], Real]]("λy:num → num. Π_{i<4} «weight»(A, i, y(i))"),
										b.TermAs[Set[Fun[Nat, Nat]]]("«words»")),
									num_segment.FiniteBelowStrict))
						}))
					absorbed := arg.Have(
						"and the product with the summed tables at the corners is the same",
						"∀A:prod(num, num) → num. "+
							"    Π_{i<N} «cornered»(«summed»(0), «summed»(1), «summed»(2), «summed»(3), i, COND(i < s, x(i), 0), λj:num. A((i, j))) = "+
							"    (Π_{i<4} Σ_{t∈S(i)} «weight»(A, i, t)) * «rest»(A)",
						Derive(func(b *Argument) {
							A := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("A")
							b.Show(
								"split off the corners and expand the product of the four sums",
								ByArith(
									split.At(
										A,
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("«summed»(0)"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("«summed»(1)"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("«summed»(2)"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("«summed»(3)")),
									At(fourFactors, b.TermAs[Fun[Nat, Real]]("λi:num. Σ_{t∈S(i)} «weight»(A, i, t)"))))
						}))
					sites := arg.TermAs[Set[Nat]]("{i:num | i < N}")
					grid := arg.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})")
					gridFinite := arg.Have(
						"the grid of pairs of sites is finite",
						"finite(set_cross({i:num | i < N}, {i:num | i < N}))",
						By(finite_set.FiniteProduct.At(sites, sites), num_segment.FiniteBelowStrict.At(N)))
					assignments := arg.Have(
						"so are the assignments of wire values",
						"finite(«assignments»)",
						By(
							gridFinite,
							num_segment.FiniteBelowStrict,
							indexed_functions.IndexedFunctionsFinite.At(
								grid,
								arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("λp:prod(num, num). 0"),
								arg.TermAs[Fun[Prod[Nat, Nat], Set[Nat]]]("λp:prod(num, num). {z:num | z < 2 ^ u(p)}"))))
					among := arg.Have(
						"the labelings are among them",
						"«labelings» ⊆ «assignments»",
						BySets())
					labelingsFinite := arg.Have(
						"so the labelings are finitely many",
						"finite(«labelings»)",
						By(assignments, among, finite_set.FiniteSubset))
					wordsFinite := arg.Have(
						"and so are the words",
						"finite(«words»)",
						BySets(finiteS, num_segment.FiniteBelowStrict, indexed_functions.IndexedFunctionsFinite))
					swapped := arg.Have(
						"the sums over the words and over the labelings commute",
						"Σ_{y∈«words»} Σ_{A∈«labelings»} (Π_{i<4} «weight»(A, i, y(i))) * «rest»(A) = "+
							"Σ_{A∈«labelings»} Σ_{y∈«words»} (Π_{i<4} «weight»(A, i, y(i))) * «rest»(A)",
						By(
							labelingsFinite,
							wordsFinite,
							At(
								real_sum.Swap.Inst(TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[Fun[Prod[Nat, Nat], Nat]]()),
								arg.TermAs[Set[Fun[Nat, Nat]]]("«words»"),
								arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labelings»"),
								arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Prod[Nat, Nat], Nat], Real]](
									"λy:num → num. λA:prod(num, num) → num. (Π_{i<4} «weight»(A, i, y(i))) * «rest»(A)"))))
					arg.Do(
						Unfold(polygon_web.PolygonValueDef),
						Simp(Fwd(real_sum.ScalarRight)),
						Simp(Fwd(regrouped)))
					arg.Show(
						"sum each labeling's corner weights over the words",
						By(arg.Simplified(swapped, Fwd(summedOver), Rev(absorbed))))
				})
		}),
})}

// PolygonSideWidenings — at a quadrilateral a < b < c < d whose four sides
// carry symmetric widths, the polygon value of the web with m bits added on
// the sides ab and cd and n bits on bc and da, over the web narrowed by k bits
// on both diagonals, is a fourfold sum over the new top digits t₀, t₁, t₂, t₃
// of those sides: each term is the value of the narrowed web, its corner
// tables reading the four digits placed above the old side values. The four
// sides are widened one at a time, each by the wire rule, from the web holding
// all four widenings down to the narrowed one.
var PolygonSideWidenings = polygonSideWideningsThm{family.Add(registry.ProofEntry{
	Name: "PolygonSideWidenings",
	Key:  "prop_7b40e00b059855b6",
	Reading: "A side digit is placed above the side's value in u, which the " +
		"narrowed web keeps: only the diagonals are narrowed. The digits are " +
		"independent, one for each side, and a corner reads the digits of its two sides.",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀a b c d k m n:num. " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"u((a, b)) = u((b, a))",
			"u((b, c)) = u((c, b))",
			"u((c, d)) = u((d, c))",
			"u((d, a)) = u((a, d))",
		},
		Conclusion: "polygon_value(N, s, w, «paired», g, x) = " +
			"Σ_{t₀<2 ^ m} Σ_{t₁<2 ^ n} Σ_{t₂<2 ^ m} Σ_{t₃<2 ^ n} polygon_value(N, s, w, «narrowed», «sided»(t₀, t₁, t₂, t₃), x)",
		Abbrev: Abbrev{
			{Name: "narrowed", Text: "λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), u(e) - k, u(e))"},
			{Name: "paired", Text: "λq:prod(num, num). " +
				"    COND(q = (a, c) ∨ q = (c, a) ∨ q = (b, d) ∨ q = (d, b), " +
				"        u(q) - k, " +
				"        COND(q = (a, b) ∨ q = (b, a) ∨ q = (c, d) ∨ q = (d, c), " +
				"            u(q) + m, " +
				"            COND(q = (b, c) ∨ q = (c, b) ∨ q = (a, d) ∨ q = (d, a), u(q) + n, u(q))))"},
			{Name: "placed", Text: "λp q t i:num. λv:num → num. λj:num. " +
				"    COND((i, j) = (p, q) ∨ (i, j) = (q, p), v(j) + 2 ^ u((p, q)) * t, v(j))"},
			{Name: "sided", Text: "λt₀ t₁ t₂ t₃:num. λi z:num. λv:num → num. " +
				"    g(i, " +
				"        z, " +
				"        «placed»(a, " +
				"            b, " +
				"            t₀, " +
				"            i, " +
				"            «placed»(b, c, t₁, i, «placed»(c, d, t₂, i, «placed»(d, a, t₃, i, v)))))"},
			{Name: "one side", Text: "λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), " +
				"        u(e) - k, " +
				"        COND(e = (d, a) ∨ e = (a, d), u(e) + n, u(e)))"},
			{Name: "two sides", Text: "λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), " +
				"        u(e) - k, " +
				"        COND(e = (c, d) ∨ e = (d, c), u(e) + m, COND(e = (d, a) ∨ e = (a, d), u(e) + n, u(e))))"},
			{Name: "three sides", Text: "λe:prod(num, num). " +
				"    COND(e = (a, c) ∨ e = (c, a) ∨ e = (b, d) ∨ e = (d, b), " +
				"        u(e) - k, " +
				"        COND(e = (c, d) ∨ e = (d, c), " +
				"            u(e) + m, " +
				"            COND(e = (b, c) ∨ e = (c, b) ∨ e = (d, a) ∨ e = (a, d), u(e) + n, u(e))))"},
		},
	},
		func(
			arg *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			a, b, c, d, k, m, n *Expr[Nat],
			x *Arrow[Nat, Nat],
			ab, bc, cd, dN, abSymmetric, bcSymmetric, cdSymmetric, daSymmetric Fact,
		) {
			// Each web widens the next one on a single side: read at a pair (i, j),
			// the two agree off that side and differ by its bits at either end.
			sidewise := func() Action {
				return Derive(func(p *Argument) {
					p.Do(Funext(), Simp(Fwd(pairs.ForallPair)))
					p.FixAs[Nat]("i")
					p.FixAs[Nat]("j")
					p.Show(
						"compare (i, j) with the sides and the diagonals of the quadrilateral",
						Simp(Fwd(pairs.PairEq)),
						ByArith(ab, bc, cd))
				})
			}
			pairedWidens := arg.Have(
				"«paired» widens the side (a, b) of «three sides» by m bits",
				"«paired» = "+
					"λe:prod(num, num). COND(e = (a, b) ∨ e = (b, a), «three sides»(e) + m, «three sides»(e))",
				sidewise())
			threeWidens := arg.Have(
				"«three sides» widens the side (b, c) of «two sides» by n bits",
				"«three sides» = "+
					"λe:prod(num, num). COND(e = (b, c) ∨ e = (c, b), «two sides»(e) + n, «two sides»(e))",
				sidewise())
			twoWidens := arg.Have(
				"«two sides» widens the side (c, d) of «one side» by m bits",
				"«two sides» = λe:prod(num, num). COND(e = (c, d) ∨ e = (d, c), «one side»(e) + m, «one side»(e))",
				sidewise())
			oneWidens := arg.Have(
				"«one side» widens the side (d, a) of «narrowed» by n bits",
				"«one side» = λe:prod(num, num). COND(e = (d, a) ∨ e = (a, d), «narrowed»(e) + n, «narrowed»(e))",
				sidewise())

			// Before its widening, each side still carries its width in u, the
			// same from both ends.
			abSide := arg.Have(
				"«three sides» carries u's width on the side (a, b)",
				"«three sides»((a, b)) = «three sides»((b, a)) ∧ «three sides»((a, b)) = u((a, b))",
				Simp(Fwd(pairs.PairEq)),
				ByArith(ab, bc, cd, abSymmetric))
			bcSide := arg.Have(
				"«two sides» carries u's width on the side (b, c)",
				"«two sides»((b, c)) = «two sides»((c, b)) ∧ «two sides»((b, c)) = u((b, c))",
				Simp(Fwd(pairs.PairEq)),
				ByArith(ab, bc, cd, bcSymmetric))
			cdSide := arg.Have(
				"«one side» carries u's width on the side (c, d)",
				"«one side»((c, d)) = «one side»((d, c)) ∧ «one side»((c, d)) = u((c, d))",
				Simp(Fwd(pairs.PairEq)),
				ByArith(ab, bc, cd, cdSymmetric))
			daSide := arg.Have(
				"«narrowed» carries u's width on the side (d, a)",
				"«narrowed»((d, a)) = «narrowed»((a, d)) ∧ «narrowed»((d, a)) = u((d, a))",
				Simp(Fwd(pairs.PairEq)),
				ByArith(ab, bc, cd, daSymmetric))
			sites := arg.Have(
				"the corners a, b, c are positions of the polygon",
				"a < N ∧ b < N ∧ c < N",
				ByArith(ab, bc, cd, dN))

			// Widen the sides one at a time: each splits a term over the new top
			// digit of its side.
			abWire := arg.Have(
				"widen the side (a, b): the value splits over its top digit t₀",
				"polygon_value(N, s, w, «paired», g, x) = "+
					"Σ_{t₀<2 ^ m} polygon_value(N, s, w, «three sides», λi z:num. λv:num → num. g(i, z, «placed»(a, b, t₀, i, v)), x)",
				By(
					pairedWidens,
					abSide,
					sites,
					At(
						polygon_web.PolygonValueWire,
						N,
						s,
						w,
						arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«three sides»"),
						g,
						a,
						b,
						m,
						x)))
			bcWire := arg.Have(
				"then the side (b, c): each term splits over its top digit t₁",
				"∀t₀:num. "+
					"    polygon_value(N, "+
					"        s, "+
					"        w, "+
					"        «three sides», "+
					"        λi z:num. λv:num → num. g(i, z, «placed»(a, b, t₀, i, v)), "+
					"        x) = "+
					"    Σ_{t₁<2 ^ n} polygon_value(N, s, w, «two sides», λi z:num. λv:num → num. g(i, z, «placed»(a, b, t₀, i, «placed»(b, c, t₁, i, v))), x)",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("t₀")
					p.Show(
						"the side (b, c) under the tables with t₀ placed on (a, b)",
						By(
							threeWidens,
							bcSide,
							sites,
							At(
								polygon_web.PolygonValueWire,
								N,
								s,
								w,
								p.TermAs[Fun[Prod[Nat, Nat], Nat]]("«two sides»"),
								p.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]](
									"λi z:num. λv:num → num. g(i, z, «placed»(a, b, t₀, i, v))"),
								b,
								c,
								n,
								x)))
				}))
			cdWire := arg.Have(
				"then the side (c, d): each term splits over its top digit t₂",
				"∀t₀ t₁:num. "+
					"    polygon_value(N, "+
					"        s, "+
					"        w, "+
					"        «two sides», "+
					"        λi z:num. λv:num → num. g(i, z, «placed»(a, b, t₀, i, «placed»(b, c, t₁, i, v))), "+
					"        x) = "+
					"    Σ_{t₂<2 ^ m} polygon_value(N, s, w, «one side», λi z:num. λv:num → num. g(i, z, «placed»(a, b, t₀, i, «placed»(b, c, t₁, i, «placed»(c, d, t₂, i, v)))), x)",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("t₀")
					p.FixAs[Nat]("t₁")
					p.Show(
						"the side (c, d) under the tables with t₀ and t₁ placed",
						By(
							twoWidens,
							cdSide,
							sites,
							dN,
							At(
								polygon_web.PolygonValueWire,
								N,
								s,
								w,
								p.TermAs[Fun[Prod[Nat, Nat], Nat]]("«one side»"),
								p.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]](
									"λi z:num. λv:num → num. g(i, z, «placed»(a, b, t₀, i, «placed»(b, c, t₁, i, v)))"),
								c,
								d,
								m,
								x)))
				}))
			daWire := arg.Have(
				"and last the side (d, a): each term splits over its top digit t₃",
				"∀t₀ t₁ t₂:num. "+
					"    polygon_value(N, "+
					"        s, "+
					"        w, "+
					"        «one side», "+
					"        λi z:num. λv:num → num. "+
					"            g(i, z, «placed»(a, b, t₀, i, «placed»(b, c, t₁, i, «placed»(c, d, t₂, i, v)))), "+
					"        x) = "+
					"    Σ_{t₃<2 ^ n} polygon_value(N, s, w, «narrowed», «sided»(t₀, t₁, t₂, t₃), x)",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("t₀")
					p.FixAs[Nat]("t₁")
					p.FixAs[Nat]("t₂")
					p.Show(
						"the side (d, a) under the tables with t₀, t₁ and t₂ placed",
						By(
							oneWidens,
							daSide,
							sites,
							dN,
							At(
								polygon_web.PolygonValueWire,
								N,
								s,
								w,
								p.TermAs[Fun[Prod[Nat, Nat], Nat]]("«narrowed»"),
								p.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]](
									"λi z:num. λv:num → num. "+
										"    g(i, z, «placed»(a, b, t₀, i, «placed»(b, c, t₁, i, «placed»(c, d, t₂, i, v))))"),
								d,
								a,
								n,
								x)))
				}))
			arg.Show(
				"nest the four splittings",
				Simp(Fwd(abWire), Fwd(bcWire), Fwd(cdWire), Fwd(daWire)),
				Refl())
		}),
})}

// GridCornerSums — weighting the exposed polygon values by the grid
// indicator disk_grid(m, n, F, y) and summing over the corner words y is a
// fourfold sum over the digits t₀, t₂ below 2^m on the sides ab, cd and t₁, t₃
// below 2^n on bc, da: each term is the polygon value whose table at a corner
// sums the corner's exposed table over its digit, weighted by F at the two
// side digits around it. The grid indicator is a sum over the side labelings
// of a product of four corner factors; for each labeling the corner sums
// absorb the factors, and the labelings are the words of four side digits.
var GridCornerSums = gridCornerSumsThm{family.Add(registry.ProofEntry{
	Name: "GridCornerSums",
	Key:  "prop_f579698c39b5d08a",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀a b c d k m n:num. " +
			"∀F:(num → num → num → num → real). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
		},
		Conclusion: "Σ_{y∈«words»} polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * " +
			"disk_grid(m, n, F, y) = " +
			"Σ_{t₀<2 ^ m} Σ_{t₁<2 ^ n} Σ_{t₂<2 ^ m} Σ_{t₃<2 ^ n} polygon_value(N, s, w, «narrowed», «gridded»(t₀, t₁, t₂, t₃), x)",
		Abbrev: Abbrev{
			{Name: "words", Text: "indexed_functions({i:num | i < 4}, λi:num. 0, λi:num. {j:num | j < 2 ^ k})"},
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
			{Name: "cornered", Text: "λt₀ t₁ t₂ t₃:num → (num → num) → real. λv z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        t₀(z, r), " +
				"        COND(v = b, t₁(z, r), COND(v = c, t₂(z, r), COND(v = d, t₃(z, r), g(v, z, r)))))"},
			{Name: "corner sum", Text: "λi v p q z:num. λr:num → num. " +
				"    Σ_{y<2 ^ k} F(i, y, p, q) * «exposed»(y, y, y, y, v, z, r)"},
			{Name: "gridded", Text: "λt₀ t₁ t₂ t₃:num. " +
				"    «cornered»(«corner sum»(0, a, t₃, t₀), " +
				"        «corner sum»(1, b, t₀, t₁), " +
				"        «corner sum»(2, c, t₁, t₂), " +
				"        «corner sum»(3, d, t₂, t₃))"},
			{Name: "corner", Text: "λi:num. COND(i = 0, a, COND(i = 1, b, COND(i = 2, c, d)))"},
			{Name: "sides", Text: "indexed_functions({i:num | i < 4}, " +
				"    λi:num. 0, " +
				"    λi:num. {j:num | j < 2 ^ COND(rem(i, 2) = 0, m, n)})"},
		},
	},
		func(
			arg *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			a, b, c, d, k, m, n *Expr[Nat],
			F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
			x *Arrow[Nat, Nat],
			ab, bc, cd, dN Fact,
		) {
			narrowed := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«narrowed»")
			cornerTables := arg.Have(
				"each exposed table is the cornered table of the four corners' own digits",
				"∀y:num → num. "+
					"    polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) = "+
					"    polygon_value(N, "+
					"        s, "+
					"        w, "+
					"        «narrowed», "+
					"        «cornered»(«exposed»(y(0), y(0), y(0), y(0), a), "+
					"            «exposed»(y(1), y(1), y(1), y(1), b), "+
					"            «exposed»(y(2), y(2), y(2), y(2), c), "+
					"            «exposed»(y(3), y(3), y(3), y(3), d)), "+
					"        x)",
				Derive(func(p *Argument) {
					p.FixAs[Fun[Nat, Nat]]("y")
					p.Show(
						"at each corner only the diagonal leaving it carries a digit",
						Simp(Fwd(ExposureCornerTables)),
						Refl())
				}))
			digitSets := arg.Have(
				"the corner digits range over finite sets",
				"∀i:num. i < 4 ⇒ finite({j:num | j < 2 ^ k})",
				By(num_segment.FiniteBelowStrict))
			readings := arg.Have(
				"the corners and the sides before them, read at the indices 0, 1, 2, 3",
				"«corner»(0) = a ∧ "+
					"«corner»(1) = b ∧ "+
					"«corner»(2) = c ∧ "+
					"«corner»(3) = d ∧ "+
					"rem(0 + 3, 4) = 3 ∧ "+
					"rem(1 + 3, 4) = 0 ∧ "+
					"rem(2 + 3, 4) = 1 ∧ "+
					"rem(3 + 3, 4) = 2",
				ByArith())
			perLabeling := arg.Have(
				"for a labeling t of the sides, the corner sums absorb the four corner factors",
				"∀t:num → num. "+
					"    Σ_{y∈«words»} polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * "+
					"    (Π_{i<4} F(i, y(i), t(rem(i + 3, 4)), t(i))) = "+
					"    polygon_value(N, s, w, «narrowed», «gridded»(t(0), t(1), t(2), t(3)), x)",
				Derive(func(p *Argument) {
					p.FixAs[Fun[Nat, Nat]]("t")
					summed := p.Simplified(
						GroupPremises(
							ab,
							bc,
							cd,
							dN,
							digitSets,
							At(
								PolygonCornerSums,
								N,
								s,
								w,
								narrowed,
								g,
								a,
								b,
								c,
								d,
								p.TermAs[Fun[Nat, Set[Nat]]]("λi:num. {j:num | j < 2 ^ k}"),
								p.TermAs[Fun2[Nat, Nat, Real]]("λi q:num. F(i, q, t(rem(i + 3, 4)), t(i))"),
								p.TermAs[Fun[Nat, Fun3[Nat, Nat, Fun[Nat, Nat], Real]]](
									"λi q:num. «exposed»(q, q, q, q, «corner»(i))"),
								x)),
						Fwd(readings))
					p.Show(
						"sum each corner's table against its factor",
						Simp(Fwd(cornerTables)),
						By(summed))
				}))
			arg.Do(Unfold(DiskGridDef), Simp(Fwd(real_sum.ScalarLeft)))
			finite := arg.Have(
				"the corner words and the side labelings are finitely many",
				"finite(«words») ∧ finite(«sides»)",
				By(indexed_functions.IndexedFunctionsFinite, num_segment.FiniteBelowStrict))
			swapped := arg.Have(
				"the sums over the corner words and over the side labelings commute",
				"Σ_{y∈«words»} Σ_{t∈«sides»} polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * "+
					"(Π_{i<4} F(i, y(i), t(rem(i + 3, 4)), t(i))) = "+
					"Σ_{t∈«sides»} Σ_{y∈«words»} polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * "+
					"(Π_{i<4} F(i, y(i), t(rem(i + 3, 4)), t(i)))",
				By(
					finite,
					At(
						real_sum.Swap.Inst(TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[Fun[Nat, Nat]]()),
						arg.TermAs[Set[Fun[Nat, Nat]]]("«words»"),
						arg.TermAs[Set[Fun[Nat, Nat]]]("«sides»"),
						arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Real]](
							"λy t:num → num. "+
								"    polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * "+
								"    (Π_{i<4} F(i, y(i), t(rem(i + 3, 4)), t(i)))"))))
			widths := arg.Have(
				"the sides ab and cd carry m digits, bc and da carry n",
				"COND(rem(0, 2) = 0, m, n) = m ∧ "+
					"COND(rem(1, 2) = 0, m, n) = n ∧ "+
					"COND(rem(2, 2) = 0, m, n) = m ∧ "+
					"COND(rem(3, 2) = 0, m, n) = n",
				ByArith())
			sideSets := arg.Have(
				"the side digits range over finite sets",
				"∀i:num. i < 4 ⇒ finite({j:num | j < 2 ^ COND(rem(i, 2) = 0, m, n)})",
				By(num_segment.FiniteBelowStrict))
			digits := arg.Simplified(
				GroupPremises(
					sideSets,
					At(
						real_sum.FourfoldSum,
						arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. {j:num | j < 2 ^ COND(rem(i, 2) = 0, m, n)}"),
						arg.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]](
							"λp q r v:num. polygon_value(N, s, w, «narrowed», «gridded»(p, q, r, v), x)"))),
				Fwd(widths))
			arg.Show(
				"commute the sums, absorb the corner factors, and spell the labelings digit by digit",
				Simp(Fwd(swapped), Fwd(perLabeling)),
				By(digits))
		}),
})}

// PlacedAbsorption — the absorbed corner tables, read on rows that carry the
// side digits t₀ on ab, t₁ on bc, t₂ on cd and t₃ on da, give the polygon
// value of the gridded tables at those digits: at each corner the two side
// digits around it are read back off the row as quotients, F is weighed at
// them, and the remainders are the row the narrowed web labels; away from
// the corners no digit is placed. The polygon value reads each table only on
// rows below the wire widths, where these readings hold.
var PlacedAbsorption = placedAbsorptionThm{family.Add(registry.ProofEntry{
	Name: "PlacedAbsorption",
	Key:  "prop_1ef7c32b79c96a5f",
	Build: family.Sections(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀a b c d k:num. " +
			"∀F:(num → num → num → num → real). " +
			"∀x:(num → num). " +
			"∀t₀ t₁ t₂ t₃:num.",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"u((a, b)) = u((b, a))",
			"u((b, c)) = u((c, b))",
			"u((c, d)) = u((d, c))",
			"u((d, a)) = u((a, d))",
			"∀i:num. i < s ⇒ x(i) < 2 ^ w",
		},
		Conclusion: "polygon_value(N, " +
			"    s, " +
			"    w, " +
			"    «narrowed», " +
			"    λi z:num. λv:num → num. «absorbed»(i, z, «row»(i, v)), " +
			"    x) = " +
			"polygon_value(N, s, w, «narrowed», «gridded»(t₀, t₁, t₂, t₃), x)",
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
			{Name: "cornered", Text: "λt₀ t₁ t₂ t₃:num → (num → num) → real. λv z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        t₀(z, r), " +
				"        COND(v = b, t₁(z, r), COND(v = c, t₂(z, r), COND(v = d, t₃(z, r), g(v, z, r)))))"},
			{Name: "corner sum", Text: "λi v p q z:num. λr:num → num. " +
				"    Σ_{y<2 ^ k} F(i, y, p, q) * «exposed»(y, y, y, y, v, z, r)"},
			{Name: "gridded", Text: "λt₀ t₁ t₂ t₃:num. " +
				"    «cornered»(«corner sum»(0, a, t₃, t₀), " +
				"        «corner sum»(1, b, t₀, t₁), " +
				"        «corner sum»(2, c, t₁, t₂), " +
				"        «corner sum»(3, d, t₂, t₃))"},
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
			{Name: "placed", Text: "λp q t i:num. λv:num → num. λj:num. " +
				"    COND((i, j) = (p, q) ∨ (i, j) = (q, p), v(j) + 2 ^ u((p, q)) * t, v(j))"},
			{Name: "row", Text: "λi:num. λv:num → num. " +
				"    «placed»(a, " +
				"        b, " +
				"        t₀, " +
				"        i, " +
				"        «placed»(b, c, t₁, i, «placed»(c, d, t₂, i, «placed»(d, a, t₃, i, v))))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// A corner table that reads its two side digits off a row as quotients
			// by the side widths, and the row back as remainders, reads digits y₀
			// and y₁ on a row carrying them above a row r below those widths.
			readCorner := ctx.Lemma(Statement{
				Binders: "∀u:(prod(num, num) → num). " +
					"∀g:(num → num → (num → num) → real). " +
					"∀a b c d k:num. " +
					"∀F:(num → num → num → num → real). " +
					"∀i v p q z y₀ y₁:num. " +
					"∀r r':(num → num).",
				Hypotheses: []string{
					"r(p) < 2 ^ u((v, p))",
					"r(q) < 2 ^ u((v, q))",
					"r'(p) = r(p) + 2 ^ u((v, p)) * y₀",
					"r'(q) = r(q) + 2 ^ u((v, q)) * y₁",
					"∀j:num. j ≠ p ∧ j ≠ q ⇒ r'(j) = r(j)",
				},
				Conclusion: "«absorb»(i, v, p, q, z, r') = «corner sum»(i, v, y₀, y₁, z, r)",
			},
				func(
					arg *Argument,
					u *Arrow[Prod[Nat, Nat], Nat],
					g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
					a, b, c, d, k *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
					i, v, p, q, z, y0, y1 *Expr[Nat],
					r, rPrime *Arrow[Nat, Nat],
					lowP, lowQ, atP, atQ, elsewhere Fact,
				) {
					readP := arg.Have(
						"dividing r'(p) by 2^u((v, p)) gives y₀, with remainder r(p)",
						"div(r'(p), 2 ^ u((v, p))) = y₀ ∧ rem(r'(p), 2 ^ u((v, p))) = r(p)",
						ByArith(
							lowP,
							atP,
							nat_div_mod.DivModUniq.At(
								arg.TermAs[Nat]("r'(p)"),
								arg.TermAs[Nat]("2 ^ u((v, p))"),
								y0,
								arg.TermAs[Nat]("r(p)"))))
					readQ := arg.Have(
						"dividing r'(q) by 2^u((v, q)) gives y₁, with remainder r(q)",
						"div(r'(q), 2 ^ u((v, q))) = y₁ ∧ rem(r'(q), 2 ^ u((v, q))) = r(q)",
						ByArith(
							lowQ,
							atQ,
							nat_div_mod.DivModUniq.At(
								arg.TermAs[Nat]("r'(q)"),
								arg.TermAs[Nat]("2 ^ u((v, q))"),
								y1,
								arg.TermAs[Nat]("r(q)"))))
					restored := arg.Have(
						"the remainders at p and q give back the row r",
						"(λj:num. COND(j = p ∨ j = q, rem(r'(j), 2 ^ u((v, j))), r'(j))) = r",
						Derive(func(e *Argument) {
							e.Do(Funext())
							j := e.FixAs[Nat]("j")
							offP := e.Unless(
								e.TermAs[Bool]("j = p"),
								"at p the remainder is r(p)",
								Given(func(f *Argument, atP Fact) {
									f.Show(
										"read the remainder at p",
										ByArith(atP, readP))
								}))
							offQ := e.Unless(
								e.TermAs[Bool]("j = q"),
								"at q the remainder is r(q)",
								Given(func(f *Argument, atQ Fact) {
									f.Show(
										"read the remainder at q",
										ByArith(atQ, readQ))
								}))
							e.Show(
								"elsewhere r' is r",
								ByArith(offP, offQ, elsewhere.At(j)))
						}))
					arg.Show(
						"the digits read off are y₀ and y₁, and the row read off is r",
						Simp(Fwd(restored), Fwd(readP), Fwd(readQ)),
						Refl())
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					N, s, w *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
					a, b, c, d, k *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
					x *Arrow[Nat, Nat],
					t0, t1, t2, t3 *Expr[Nat],
					ab, bc, cd, dN, abSymmetric, bcSymmetric, cdSymmetric, daSymmetric, digits Fact,
				) {
					distinct := arg.Have(
						"the four corners are distinct",
						"a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d",
						ByArith(ab, bc, cd))
					agree := arg.Have(
						"on every row below the narrowed widths the two tables agree",
						Statement{
							Binders: "∀i z:num. ∀v:num → num.",
							Hypotheses: []string{
								"i < N ∧ z < 2 ^ w ∧ (∀j:num. j < N ⇒ v(j) < 2 ^ «narrowed»((i, j))) ∧ (∀j:num. N ≤ j ⇒ v(j) = 0)",
							},
							Conclusion: "«absorbed»(i, z, «row»(i, v)) = «gridded»(t₀, t₁, t₂, t₃, i, z, v)",
						},
						Derive(func(row *Argument) {
							row.FixAs[Nat]("i")
							z := row.FixAs[Nat]("z")
							v := row.FixAs[Fun[Nat, Nat]]("v")
							given := row.Conjuncts(
								row.Assume(),
								"i is a position",
								"z is a digit",
								"the row v is below the narrowed widths",
								"the row v vanishes past N")
							rows := given[2]
							offA := row.Unless(
								row.TermAs[Bool]("i = a"),
								"at the corner a the digits t₃ of da and t₀ of ab are absorbed",
								Given(func(p *Argument, atA Fact) {
									rowsA := p.Simplified(rows, Fwd(atA), Fwd(pairs.PairEq), Fwd(distinct))
									bounds := p.Have(
										"the row v stays below the side widths at d and b",
										"v(d) < 2 ^ u((a, d)) ∧ v(b) < 2 ^ u((a, b))",
										ByArith(rowsA.At(d), rowsA.At(b), ab, bc, cd, dN))
									placedRow := p.Have(
										"the placed row at a carries t₃ above v(d) and t₀ above v(b), and is v elsewhere",
										"«row»(a, v, d) = v(d) + 2 ^ u((a, d)) * t₃ ∧ "+
											"«row»(a, v, b) = v(b) + 2 ^ u((a, b)) * t₀ ∧ "+
											"(∀j:num. j ≠ d ∧ j ≠ b ⇒ «row»(a, v, j) = v(j))",
										Simp(Fwd(pairs.PairEq), Fwd(distinct)),
										ByArith(daSymmetric))
									absorbed := p.Have(
										"the absorbed table at a reads the digits t₃, t₀ back off the placed row",
										"«absorb»(0, a, d, b, z, «row»(a, v)) = «corner sum»(0, a, t₃, t₀, z, v)",
										By(
											bounds,
											placedRow,
											At(
												readCorner,
												u,
												g,
												a,
												b,
												c,
												d,
												k,
												F,
												p.TermAs[Nat]("0"),
												a,
												d,
												b,
												z,
												t3,
												t0,
												v,
												p.TermAs[Fun[Nat, Nat]]("«row»(a, v)"))))
									p.Show(
										"the corner a reads its corner sum",
										Simp(Fwd(atA), Fwd(distinct)),
										By(absorbed))
								}))
							offB := row.Unless(
								row.TermAs[Bool]("i = b"),
								"at the corner b the digits t₀ of ab and t₁ of bc are absorbed",
								Given(func(p *Argument, atB Fact) {
									rowsB := p.Simplified(rows, Fwd(atB), Fwd(pairs.PairEq), Fwd(distinct))
									bounds := p.Have(
										"the row v stays below the side widths at a and c",
										"v(a) < 2 ^ u((b, a)) ∧ v(c) < 2 ^ u((b, c))",
										ByArith(rowsB.At(a), rowsB.At(c), ab, bc, cd, dN))
									placedRow := p.Have(
										"the placed row at b carries t₀ above v(a) and t₁ above v(c), and is v elsewhere",
										"«row»(b, v, a) = v(a) + 2 ^ u((b, a)) * t₀ ∧ "+
											"«row»(b, v, c) = v(c) + 2 ^ u((b, c)) * t₁ ∧ "+
											"(∀j:num. j ≠ a ∧ j ≠ c ⇒ «row»(b, v, j) = v(j))",
										Simp(Fwd(pairs.PairEq), Fwd(distinct)),
										ByArith(abSymmetric))
									absorbed := p.Have(
										"the absorbed table at b reads the digits t₀, t₁ back off the placed row",
										"«absorb»(1, b, a, c, z, «row»(b, v)) = «corner sum»(1, b, t₀, t₁, z, v)",
										By(
											bounds,
											placedRow,
											At(
												readCorner,
												u,
												g,
												a,
												b,
												c,
												d,
												k,
												F,
												p.TermAs[Nat]("1"),
												b,
												a,
												c,
												z,
												t0,
												t1,
												v,
												p.TermAs[Fun[Nat, Nat]]("«row»(b, v)"))))
									p.Show(
										"the corner b reads its corner sum",
										Simp(Fwd(atB), Fwd(distinct)),
										By(absorbed))
								}))
							offC := row.Unless(
								row.TermAs[Bool]("i = c"),
								"at the corner c the digits t₁ of bc and t₂ of cd are absorbed",
								Given(func(p *Argument, atC Fact) {
									rowsC := p.Simplified(rows, Fwd(atC), Fwd(pairs.PairEq), Fwd(distinct))
									bounds := p.Have(
										"the row v stays below the side widths at b and d",
										"v(b) < 2 ^ u((c, b)) ∧ v(d) < 2 ^ u((c, d))",
										ByArith(rowsC.At(b), rowsC.At(d), ab, bc, cd, dN))
									placedRow := p.Have(
										"the placed row at c carries t₁ above v(b) and t₂ above v(d), and is v elsewhere",
										"«row»(c, v, b) = v(b) + 2 ^ u((c, b)) * t₁ ∧ "+
											"«row»(c, v, d) = v(d) + 2 ^ u((c, d)) * t₂ ∧ "+
											"(∀j:num. j ≠ b ∧ j ≠ d ⇒ «row»(c, v, j) = v(j))",
										Simp(Fwd(pairs.PairEq), Fwd(distinct)),
										ByArith(bcSymmetric))
									absorbed := p.Have(
										"the absorbed table at c reads the digits t₁, t₂ back off the placed row",
										"«absorb»(2, c, b, d, z, «row»(c, v)) = «corner sum»(2, c, t₁, t₂, z, v)",
										By(
											bounds,
											placedRow,
											At(
												readCorner,
												u,
												g,
												a,
												b,
												c,
												d,
												k,
												F,
												p.TermAs[Nat]("2"),
												c,
												b,
												d,
												z,
												t1,
												t2,
												v,
												p.TermAs[Fun[Nat, Nat]]("«row»(c, v)"))))
									p.Show(
										"the corner c reads its corner sum",
										Simp(Fwd(atC), Fwd(distinct)),
										By(absorbed))
								}))
							offD := row.Unless(
								row.TermAs[Bool]("i = d"),
								"at the corner d the digits t₂ of cd and t₃ of da are absorbed",
								Given(func(p *Argument, atD Fact) {
									rowsD := p.Simplified(rows, Fwd(atD), Fwd(pairs.PairEq), Fwd(distinct))
									bounds := p.Have(
										"the row v stays below the side widths at c and a",
										"v(c) < 2 ^ u((d, c)) ∧ v(a) < 2 ^ u((d, a))",
										ByArith(rowsD.At(c), rowsD.At(a), ab, bc, cd, dN))
									placedRow := p.Have(
										"the placed row at d carries t₂ above v(c) and t₃ above v(a), and is v elsewhere",
										"«row»(d, v, c) = v(c) + 2 ^ u((d, c)) * t₂ ∧ "+
											"«row»(d, v, a) = v(a) + 2 ^ u((d, a)) * t₃ ∧ "+
											"(∀j:num. j ≠ c ∧ j ≠ a ⇒ «row»(d, v, j) = v(j))",
										Simp(Fwd(pairs.PairEq), Fwd(distinct)),
										ByArith(cdSymmetric))
									absorbed := p.Have(
										"the absorbed table at d reads the digits t₂, t₃ back off the placed row",
										"«absorb»(3, d, c, a, z, «row»(d, v)) = «corner sum»(3, d, t₂, t₃, z, v)",
										By(
											bounds,
											placedRow,
											At(
												readCorner,
												u,
												g,
												a,
												b,
												c,
												d,
												k,
												F,
												p.TermAs[Nat]("3"),
												d,
												c,
												a,
												z,
												t2,
												t3,
												v,
												p.TermAs[Fun[Nat, Nat]]("«row»(d, v)"))))
									p.Show(
										"the corner d reads its corner sum",
										Simp(Fwd(atD), Fwd(distinct)),
										By(absorbed))
								}))
							row.Show(
								"away from the corners no digit is placed, and both tables are g",
								Simp(Fwd(pairs.PairEq)),
								ByArith(offA, offB, offC, offD))
						}))
					arg.Show(
						"the polygon value reads the tables only on such rows",
						By(
							digits,
							agree,
							At(
								polygon_web.PolygonValueCongruence,
								N,
								s,
								w,
								arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«narrowed»"),
								arg.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]](
									"λi z:num. λv:num → num. «absorbed»(i, z, «row»(i, v))"),
								arg.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("«gridded»(t₀, t₁, t₂, t₃)"),
								x)))
				})
		}),
})}

// GridAbsorption — the grid of corner tables summed against the exposed
// polygon values is the value of one web: the web with the diagonal bits moved
// onto the sides, m on ab and cd and n on bc and da, whose table at each
// corner reads the digits of its two sides off the row as quotients, weighs F
// there, and sums the corner's exposed table over its digit. The grid sum is a
// fourfold sum over the side digits of the gridded values; each is the value of
// the absorbed tables with those digits placed on the sides, and widening the
// four sides gathers the fourfold sum into one polygon value.
var GridAbsorption = gridAbsorptionThm{family.Add(registry.ProofEntry{
	Name: "GridAbsorption",
	Key:  "prop_26ba6b166beadb83",
	Reading: "The four sides gain the bits the two diagonals lose, so the corner " +
		"tables of the absorbed web see the grid's side digits as the high parts of " +
		"their side wires, and the crossing rule's local tables become part of the web.",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀a b c d k m n:num. " +
			"∀F:(num → num → num → num → real). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"a < b",
			"b < c",
			"c < d",
			"d < N",
			"u((a, b)) = u((b, a))",
			"u((b, c)) = u((c, b))",
			"u((c, d)) = u((d, c))",
			"u((d, a)) = u((a, d))",
			"∀i:num. i < s ⇒ x(i) < 2 ^ w",
		},
		Conclusion: "Σ_{y∈«words»} polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * " +
			"disk_grid(m, n, F, y) = " +
			"polygon_value(N, s, w, «paired», «absorbed», x)",
		Abbrev: Abbrev{
			{Name: "words", Text: "indexed_functions({i:num | i < 4}, λi:num. 0, λi:num. {j:num | j < 2 ^ k})"},
			{Name: "paired", Text: "λq:prod(num, num). " +
				"    COND(q = (a, c) ∨ q = (c, a) ∨ q = (b, d) ∨ q = (d, b), " +
				"        u(q) - k, " +
				"        COND(q = (a, b) ∨ q = (b, a) ∨ q = (c, d) ∨ q = (d, c), " +
				"            u(q) + m, " +
				"            COND(q = (b, c) ∨ q = (c, b) ∨ q = (a, d) ∨ q = (d, a), u(q) + n, u(q))))"},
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
			{Name: "cornered", Text: "λt₀ t₁ t₂ t₃:num → (num → num) → real. λv z:num. λr:num → num. " +
				"    COND(v = a, " +
				"        t₀(z, r), " +
				"        COND(v = b, t₁(z, r), COND(v = c, t₂(z, r), COND(v = d, t₃(z, r), g(v, z, r)))))"},
			{Name: "corner sum", Text: "λi v p q z:num. λr:num → num. " +
				"    Σ_{y<2 ^ k} F(i, y, p, q) * «exposed»(y, y, y, y, v, z, r)"},
			{Name: "gridded", Text: "λt₀ t₁ t₂ t₃:num. " +
				"    «cornered»(«corner sum»(0, a, t₃, t₀), " +
				"        «corner sum»(1, b, t₀, t₁), " +
				"        «corner sum»(2, c, t₁, t₂), " +
				"        «corner sum»(3, d, t₂, t₃))"},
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
			{Name: "placed", Text: "λp q t i:num. λv:num → num. λj:num. " +
				"    COND((i, j) = (p, q) ∨ (i, j) = (q, p), v(j) + 2 ^ u((p, q)) * t, v(j))"},
			{Name: "absorbed sides", Text: "λt₀ t₁ t₂ t₃:num. λi z:num. λv:num → num. " +
				"    «absorbed»(i, " +
				"        z, " +
				"        «placed»(a, " +
				"            b, " +
				"            t₀, " +
				"            i, " +
				"            «placed»(b, c, t₁, i, «placed»(c, d, t₂, i, «placed»(d, a, t₃, i, v)))))"},
		},
	},
		func(
			arg *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			a, b, c, d, k, m, n *Expr[Nat],
			F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Real]]],
			x *Arrow[Nat, Nat],
			ab, bc, cd, dN, abSymmetric, bcSymmetric, cdSymmetric, daSymmetric, digits Fact,
		) {
			absorbed := arg.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("«absorbed»")
			grid := arg.Have(
				"the grid sum is a fourfold sum over the side digits of the gridded values",
				"Σ_{y∈«words»} polygon_value(N, s, w, «narrowed», «exposed»(y(0), y(1), y(2), y(3)), x) * "+
					"disk_grid(m, n, F, y) = "+
					"Σ_{t₀<2 ^ m} Σ_{t₁<2 ^ n} Σ_{t₂<2 ^ m} Σ_{t₃<2 ^ n} polygon_value(N, s, w, «narrowed», «gridded»(t₀, t₁, t₂, t₃), x)",
				By(ab, bc, cd, dN, At(GridCornerSums, N, s, w, u, g, a, b, c, d, k, m, n, F, x)))
			placed := arg.Have(
				"each gridded value is the value of the absorbed tables with the side digits placed",
				"∀t₀ t₁ t₂ t₃:num. "+
					"    polygon_value(N, s, w, «narrowed», «gridded»(t₀, t₁, t₂, t₃), x) = "+
					"    polygon_value(N, s, w, «narrowed», «absorbed sides»(t₀, t₁, t₂, t₃), x)",
				Derive(func(p *Argument) {
					t0 := p.FixAs[Nat]("t₀")
					t1 := p.FixAs[Nat]("t₁")
					t2 := p.FixAs[Nat]("t₂")
					t3 := p.FixAs[Nat]("t₃")
					p.Show(
						"read the corner sums off the placed rows",
						By(
							ab,
							bc,
							cd,
							dN,
							abSymmetric,
							bcSymmetric,
							cdSymmetric,
							daSymmetric,
							digits,
							At(PlacedAbsorption, N, s, w, u, g, a, b, c, d, k, F, x, t0, t1, t2, t3)))
				}))
			widened := arg.Have(
				"widening the four sides of the absorbed web splits its value over the side digits",
				"polygon_value(N, s, w, «paired», «absorbed», x) = "+
					"Σ_{t₀<2 ^ m} Σ_{t₁<2 ^ n} Σ_{t₂<2 ^ m} Σ_{t₃<2 ^ n} polygon_value(N, s, w, «narrowed», «absorbed sides»(t₀, t₁, t₂, t₃), x)",
				By(
					ab,
					bc,
					cd,
					dN,
					abSymmetric,
					bcSymmetric,
					cdSymmetric,
					daSymmetric,
					At(PolygonSideWidenings, N, s, w, u, absorbed, a, b, c, d, k, m, n, x)))
			arg.Show(
				"place the side digits into the gridded values and gather the sides",
				Simp(Fwd(grid), Fwd(placed), Rev(widened)),
				Refl())
		}),
})}
