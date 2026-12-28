package polygon_web

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PolygonValueDyadic — the value of a polygon web of cost C is an integer at precision N·C·w and
// at most 2^((C + 32)·N·w) in size, at every boundary word. The value sums, over the symmetric
// labelings of the grid, a product of N table values, each dyadic at C·w; the labelings number at
// most two to the total width of the grid, which sums the loads, each at most 32w.
var PolygonValueDyadic = polygonValueDyadicThm{family.Add(registry.ProofEntry{
	Name: "PolygonValueDyadic",
	Key:  "prop_956320c757ef0987",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀C:num. " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
		},
		Conclusion: "integer(&2 ^ (N * C * w) * polygon_value(N, s, w, u, g, x)) ∧ " +
			"|polygon_value(N, s, w, u, g, x)| ≤ &2 ^ ((C + 32) * N * w)",
		Abbrev: Abbrev{
			{Name: "grid", Text: "set_cross({i:num | i < N}, {i:num | i < N})"},
			{Name: "total width", Text: "nat_sum(set_cross({i:num | i < N}, {i:num | i < N}), u)"},
			{Name: "assignments", Text: "indexed_functions(«grid», " +
				"    λp:prod(num, num). 0, " +
				"    λp:prod(num, num). {v:num | v < 2 ^ u(p)})"},
			{Name: "labelings", Text: "{a:prod(num, num) → num | " +
				"    a ∈ «assignments» ∧ (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}"},
			{Name: "weight", Text: "λa:(prod(num, num) → num). " +
				"    Π_{i<N} g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"},
		},
	},
		func(
			a *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			C *Expr[Nat],
			x *Arrow[Nat, Nat],
			web Fact,
		) {
			sites := a.TermAs[Set[Nat]]("{i:num | i < N}")
			parts := a.Conjuncts(
				a.Unfolded(web, PolygonWebDef),
				"there is a terminal",
				"the terminals are sites",
				"each site has load at most 32w, no loop, symmetric wires and tables dyadic at C·w")
			rows := parts[2]
			loads := a.Have(
				"each load is at most 32w, read in the reals",
				"∀i:num. i ∈ {i:num | i < N} ⇒ &polygon_load(N, u, i) ≤ &(32 * w)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inSites := b.Assume()
					b.Show(
						"the embedding of the numbers keeps the order",
						By(
							rows.At(i),
							inSites,
							At(real_construction.OfNumLessEq, b.TermAs[Nat]("polygon_load(N, u, i)"), b.TermAs[Nat]("32 * w"))))
				}))
			loadSum := a.Have(
				"so the N loads sum to at most N · 32w",
				"&(Σ_{i<N} polygon_load(N, u, i)) ≤ &card({i:num | i < N}) * &(32 * w)",
				By(
					loads,
					real_sum.NatSumBound.At(
						sites, a.TermAs[Fun[Nat, Nat]]("polygon_load(N, u)"), a.TermAs[Real]("&(32 * w)")),
					num_segment.FiniteBelowStrict.At(N)))
			byRows := a.Have(
				"summed row by row, the total width of the grid is the sum of the loads",
				"«total width» = Σ_{i<N} polygon_load(N, u, i)",
				Simp(Fwd(PolygonLoadDef), Fwd(nat_sum.NatSumDef)),
				By(
					monoidal.Fubini.Read(nat_sum.MonoidalNatAdd).At(
						sites,
						a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. {j:num | j < N}"),
						a.TermAs[Op[Nat]]("λi:num. λj:num. u((i, j))")),
					num_segment.FiniteBelowStrict.At(N),
					At(set_product.SetCrossDef, sites, sites),
					At(pairs.PairedLambdaEta, u)))
			total := a.Have(
				"hence the total width is at most 32 · N · w",
				"«total width» ≤ 32 * N * w",
				ByArith(loadSum, byRows, num_segment.CardBelowStrict.At(N)))
			labelings := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labelings»")
			square := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«assignments»")
			sized := a.Have(
				"the labelings of the grid number two to its total width",
				"has_size(«assignments», 2 ^ «total width»)",
				By(
					int_bounds.BoundedAssignmentsSize.At(a.TermAs[Set[Prod[Nat, Nat]]]("«grid»"), u),
					At(finite_set.FiniteProduct, sites, sites),
					num_segment.FiniteBelowStrict.At(N)))
			among := a.Have(
				"the symmetric labelings are labelings",
				"«labelings» ⊆ «assignments»",
				BySets())
			count := a.Have(
				"so the symmetric labelings are finitely many, at most 2^(32·N·w)",
				"finite(«labelings») ∧ card(«labelings») ≤ 2 ^ (32 * N * w)",
				ByArith(
					total,
					sized,
					among,
					At(cardinality.HasSizeDef, square, a.TermAs[Nat]("2 ^ «total width»")),
					At(finite_set.FiniteSubset, labelings, square),
					At(cardinality.CardSubset, labelings, square),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("«total width»"), a.TermAs[Nat]("32 * N * w"))))
			terms := a.Have(
				"each term is a product of N table values, each dyadic at C·w",
				"∀a:(prod(num, num) → num). real_dyadic(C * w * N, «weight»(a))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("a")
					factors := b.Have(
						"each factor is a table value",
						"∀i:num. i ∈ {i:num | i < N} ⇒ real_dyadic(C * w, g(i, COND(i < s, x(i), 0), λj:num. a((i, j))))",
						By(rows))
					b.Show(
						"a product of N factors dyadic at C·w is dyadic at C·w·N",
						By(
							factors,
							At(
								real_dyadic.DyadicProduct,
								sites,
								b.TermAs[Fun[Nat, Real]]("λi:num. g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"),
								b.TermAs[Nat]("C * w")),
							num_segment.FiniteBelowStrict.At(N),
							num_segment.CardBelowStrict.At(N)))
				}))
			exponents := a.Have(
				"the exponents regroup",
				"N * C * w = C * w * N ∧ (C + 32) * N * w = C * w * N + 32 * N * w",
				ByArith())
			a.Show(
				"the polygon value sums the terms over the symmetric labelings",
				By(
					terms,
					count,
					exponents,
					At(PolygonValueDef, N, s, w, u, g, x),
					At(
						real_dyadic.DyadicSum,
						labelings,
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Real]]("«weight»"),
						a.TermAs[Nat]("C * w * N"),
						a.TermAs[Nat]("32 * N * w"))))
		}),
})}
