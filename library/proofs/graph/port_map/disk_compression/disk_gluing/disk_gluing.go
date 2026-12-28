package disk_gluing

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/polygon_web"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskGluing represents the polygon value by bounded disk contractions.
// The triangulation shares a code for the thin chords and uses two row codes at each interval boundary.
// A thin-chord word and a full site-row assignment pass the masks exactly
// when they encode a symmetric labeling. Signed binary digits give the bounded tables.
//
// The table is written over the statement's N, s, u and k, and over letters left unbound,
// which the lemmas reading an entry bind:
//   - M is the chord set of the triangulation («chords», «root chords», «packed», «pivot»,
//     «pivot coefficient»), and p(c) the pivot of its chord c («pivot», «pivot coefficient»).
//   - L(i, v) is the weight of site i at label v and X(i) the labels of site i («site weight»,
//     «interval weight»); J(q, d, e) is the weight of chord q at end labels d and e («chord
//     weight», «interval weight»).
//   - T and B are the widths of a thin word and of a row label, the codes lying below
//     2^(T + B + B) («codes», «triples»); D(k) is the triple (t, d, e) the code k decodes to,
//     F(t, i, v, x) the site table and J(t, q, d, e) the chord table at the thin word t
//     («weight», «packed», «interval value», «pivot coefficient»).
//   - h is the label width and Z(c, j, x) the value of the chord c at the code j and inputs x
//     («realized»), whose own binders H and B are budgets, E a vertex budget and p a walk.
//   - y is a row word, D(i, v, j) entry j of the row the code v decodes to at site i, t a thin
//     word and E(t, q) the label it gives the chord q («table», «site checks»). R and d are the
//     same row decoder and thin code in «accepted», R alone in «chord check» and «chord
//     indicator».
var DiskGluing = diskGluingThm{family.Add(registry.ProofEntry{
	Name: "DiskGluing",
	Key:  "prop_382b0fb919a9a819",
	Reading: "Each terminal polygon admits an exact sum of small disk contractions " +
		"with the prescribed terminal order. The total width of thin chords is at most w.",
	Build: family.Sections(Statement{
		Binders: "∀N s w:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). ∀k C:num.",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
			"k = div(w, N ^ 2 + 1)",
			"0 < k",
			"polygon_straight(N, k, u)",
		},
		Conclusion: "nat_sum(«thin chords», u) ≤ w ∧ " +
			"(∃m:num. ∃F:(num → (num → num) → int). ∃e:(num → int). " +
			"    m ≤ (2 * N * (C + 32) * w + 1) ^ (4 * N) ∧ " +
			"    (∀i:num. " +
			"        i < m ⇒ " +
			"        disk_bounded_piece(s, w, 1000 * w, F(i)) ∧ |e(i)| ≤ int_of_num(N * (C + 32) * w)) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"        polygon_value(N, s, w, u, g, x) = " +
			"        real_sum({i:num | i < m}, " +
			"            λi:num. real_zpow(real_of_num(2), e(i)) * real_of_int(F(i, x)))))",
		Abbrev: Abbrev{
			{Name: "chords", Text: "λl:num. λr:num. " +
				"    {q:prod(num, num) | q ∈ M ∧ l ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ r}"},
			{Name: "end labels", Text: "λl:num. λr:num. λd:num. λe:num. λy:(num → num). λk:num. " +
				"    COND(k = l, d, COND(k = r, e, y(k)))"},
			{Name: "site weight", Text: "λl:num. λr:num. λy:(num → num). " +
				"    Π_{i∈{i:num | l < i ∧ i < r}} L(i, y(i))"},
			{Name: "chord weight", Text: "λl:num. λr:num. λd:num. λe:num. λy:(num → num). " +
				"    Π_{q∈«chords»(l, r)} J(q, «end labels»(l, r, d, e, y, fst(q)), «end labels»(l, r, d, e, y, snd(q)))"},
			{Name: "interval weight", Text: "λl:num. λr:num. λd:num. λe:num. " +
				"    Σ_{y∈indexed_functions({i:num | l < i ∧ i < r}, λi:num. 0, X)} «site weight»(l, r, y) * " +
				"    «chord weight»(l, r, d, e, y)"},
			{Name: "vertex codes", Text: "λl:num. λr:num. " +
				"    {v:num | ∃i:num. l < i ∧ (i < r ∧ v = 2 * i ∨ (i ≤ r ∧ v = 2 * i + 1))}"},
			{Name: "count", Text: "λl:num. λr:num. COND(r < s, r, s) - suc(l)"},
			{Name: "realized", Text: "λl:num. " +
				"λr:num. " +
				"λH:num. " +
				"λB:num. " +
				"λW:(num → num → int). " +
				"∃V:set(num). " +
				"∃σ:(prod(num, num) → prod(num, num)). " +
				"∃p:(num → prod(num, num)). " +
				"∃E:(num → num). " +
				"∃f:(num → (num → num) → int). " +
				"    V ⊆ «vertex codes»(l, r) ∧ " +
				"    card(V) ≤ 2 * «count»(l, r) + 1 ∧ " +
				"    port_map_on(V, σ) ∧ " +
				"    port_disk(V, σ, 1 + «count»(l, r), p) ∧ " +
				"    injective_on({i:num | i < 1 + «count»(l, r)}, p) ∧ " +
				"    port_boundary(1 + «count»(l, r), p) ⊆ port_open(V, σ) ∧ " +
				"    sum(V, E) ≤ H + B * (r - l - 1) ∧ " +
				"    (∀v:num. ∀y:(num → num). v ∈ V ⇒ |f(v, y)| ≤ 2 ^ E(v)) ∧ " +
				"    (∀z:num. ∀x:(num → num). " +
				"        z < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ " +
				"        disk_boundary_value(V, " +
				"            σ, " +
				"            1 + «count»(l, r), " +
				"            p, " +
				"            h, " +
				"            f, " +
				"            λi:num. COND(i = 0, z, x(l + i))) = " +
				"        Σ_{j<2 ^ h} W(z, j) * Z((l, r), j, x))"},
			{Name: "terminal disk", Text: "λh e:num. " +
				"λP:((num → num) → int). " +
				"∃V:set(num). " +
				"∃σ:(prod(num, num) → prod(num, num)). " +
				"∃b:(num → prod(num, num)). " +
				"∃H:(num → num). " +
				"∃f:(num → (num → num) → int). " +
				"    card(V) ≤ 3 * s ∧ " +
				"    port_map_on(V, σ) ∧ " +
				"    port_disk(V, σ, s, b) ∧ " +
				"    injective_on({i:num | i < s}, b) ∧ " +
				"    port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
				"    sum(V, H) ≤ e ∧ " +
				"    (∀v:num. ∀y:(num → num). v ∈ V ⇒ |f(v, y)| ≤ 2 ^ H(v)) ∧ " +
				"    (∀x:(num → num). " +
				"        (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ disk_boundary_value(V, σ, s, b, h, f, x) = P(x))"},
			{Name: "codes", Text: "{i:num | i < 2 ^ (T + B + B)}"},
			{Name: "triples", Text: "set_cross({t:num | t < 2 ^ T}, " +
				"    set_cross({d:num | d < 2 ^ B}, {e:num | e < 2 ^ B}))"},
			{Name: "weight", Text: "λz:(num → num). λt:num. λl:num. λr:num. λd:num. λe:num. " +
				"    Σ_{y∈indexed_functions({i:num | l < i ∧ i < r}, λi:num. 0, λi:num. {v:num | v < 2 ^ B})} (Π_{i∈{i:num | l < i ∧ i < r}} F(t, i, y(i), COND(i < s, z(i), 0))) * " +
				"    Π_{q∈«chords»(l, r)} J(t, q, «end labels»(l, r, d, e, y, fst(q)), «end labels»(l, r, d, e, y, snd(q)))"},
			{Name: "packed", Text: "λz:(num → num). λl:num. λr:num. λk:num. " +
				"    COND(l < r ∧ r ≤ N ∧ (l, r) ∈ M ∧ k ∈ «codes», " +
				"        «weight»(z, fst(D(k)), l, r, fst(snd(D(k))), snd(snd(D(k)))), " +
				"        0)"},
			{Name: "interval value", Text: "λc:prod(num, num). λk:num. λz:(num → num). " +
				"    «packed»(z, fst(c), snd(c), k)"},
			{Name: "pivot", Text: "λc:prod(num, num). " +
				"    COND(fst(c) + 1 < snd(c) ∧ snd(c) ≤ N ∧ c ∈ M, p(c), fst(c) + 1)"},
			{Name: "pivot coefficient", Text: "λc:prod(num, num). λk:num. λr:num. λz:num. " +
				"    COND(fst(c) < snd(c) ∧ snd(c) ≤ N ∧ (fst(c), snd(c)) ∈ M ∧ k ∈ «codes», " +
				"        F(fst(D(k)), «pivot»(c), r, z) * " +
				"        J(fst(D(k)), (fst(c), snd(c)), fst(snd(D(k))), snd(snd(D(k)))), " +
				"        0)"},
			{Name: "thin chords", Text: "{q:prod(num, num) | fst(q) < snd(q) ∧ snd(q) < N ∧ u(q) < k}"},
			{Name: "row codes", Text: "λi:num. {v:num | v < 2 ^ polygon_load(N, u, i)}"},
			{Name: "row rectangle", Text: "λi:num. " +
				"    indexed_functions({j:num | j < N}, λj:num. 0, λj:num. {v:num | v < 2 ^ u((i, j))})"},
			{Name: "row words", Text: "indexed_functions({i:num | i < N}, λi:num. 0, «row codes»)"},
			{Name: "square", Text: "indexed_functions(set_cross({i:num | i < N}, {i:num | i < N}), " +
				"    λp:prod(num, num). 0, " +
				"    λp:prod(num, num). {v:num | v < 2 ^ u(p)})"},
			{Name: "symmetric labelings", Text: "{a:prod(num, num) → num | " +
				"    a ∈ «square» ∧ (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}"},
			{Name: "root chords", Text: "«chords»(0, N)"},
			{Name: "table", Text: "λp:prod(num, num). " +
				"    COND(fst(p) < N ∧ snd(p) < N, D(fst(p), y(fst(p)), snd(p)), 0)"},
			{Name: "site checks", Text: "λi:num. ∀edge:prod(num, num). " +
				"    edge ∈ «thin chords» ⇒ " +
				"    (fst(edge) = i ⇒ D(i, y(i), snd(edge)) = E(t, edge)) ∧ " +
				"    (snd(edge) = i ⇒ D(i, y(i), fst(edge)) = E(t, edge))"},
			{Name: "accepted", Text: "λt i v:num. " +
				"    i < N ∧ " +
				"    v ∈ «row codes»(i) ∧ " +
				"    (∀edge:prod(num, num). " +
				"        edge ∈ «thin chords» ⇒ " +
				"        (fst(edge) = i ⇒ R(i, v, snd(edge)) = d(t, edge)) ∧ " +
				"        (snd(edge) = i ⇒ R(i, v, fst(edge)) = d(t, edge)))"},
			{Name: "chord check", Text: "λq:prod(num, num). λl r:num. " +
				"    fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ R(fst(q), l, snd(q)) = R(snd(q), r, fst(q))"},
			{Name: "chord indicator", Text: "λt:num. λq:prod(num, num). λl r:num. " +
				"    COND(«chord check»(q, l, r), int_of_num(1), 0)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// The thin chords lie in the grid, so there are at most N² of them. Each is
			// narrower than the quotient k that defines thinness, so their widths
			// together stay below w.
			boundThinChordWidth := ctx.Lemma(Statement{
				Binders: "∀N k w:num. ∀u:(prod(num, num) → num).",
				Hypotheses: []string{
					"k = div(w, N ^ 2 + 1)",
				},
				Conclusion: "«thin chords» ⊆ set_cross({i:num | i < N}, {i:num | i < N}) ∧ " +
					"finite(«thin chords») ∧ " +
					"sum(«thin chords», u) ≤ w",
			},
				func(a *Argument, N, k, w *Expr[Nat], u *Arrow[Prod[Nat, Nat], Nat], quotient Fact) {
					inGrid := a.Have(
						"a thin chord joins two vertices of the N-gon",
						"«thin chords» ⊆ set_cross({i:num | i < N}, {i:num | i < N})",
						Unfold(set_basic.SubsetDef),
						Derive(func(b *Argument) {
							chord := b.Fix("chord")
							thin := b.Assume()
							ends := b.Have(
								"the chord increases, ends below N and is thin",
								"fst(chord) < snd(chord) ∧ snd(chord) < N ∧ u(chord) < k",
								BySets(thin))
							startBelow := b.Have(
								"its start lies below N",
								"fst(chord) < N",
								ByArith(ends))
							vertices := b.Have(
								"both ends are vertices",
								"fst(chord) ∈ {i:num | i < N} ∧ snd(chord) ∈ {i:num | i < N}",
								BySets(startBelow, ends))
							b.Show(
								"a pair of vertices lies in the grid",
								By(
									vertices,
									At(
										set_product.InCrossProjections.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
										b.TermAs[Set[Nat]]("{i:num | i < N}"),
										b.TermAs[Set[Nat]]("{i:num | i < N}"),
										chord)))
						}))
					finiteSide := a.Have(
						"the vertices form a finite set",
						"finite({i:num | i < N})",
						By(At(num_segment.FiniteBelowStrict, N)))
					finiteGrid := a.Have(
						"so does the grid of pairs of vertices",
						"finite(set_cross({i:num | i < N}, {i:num | i < N}))",
						By(
							finiteSide,
							At(
								finite_set.FiniteProduct.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								a.TermAs[Set[Nat]]("{i:num | i < N}"),
								a.TermAs[Set[Nat]]("{i:num | i < N}"))))
					countSide := a.Have(
						"there are N vertices",
						"card({i:num | i < N}) = N",
						By(At(num_segment.CardBelowStrict, N)))
					countGrid := a.Have(
						"and N · N pairs of vertices",
						"card(set_cross({i:num | i < N}, {i:num | i < N})) = N * N",
						By(
							finiteSide,
							countSide,
							At(
								cardinality.CardProduct.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								a.TermAs[Set[Nat]]("{i:num | i < N}"),
								a.TermAs[Set[Nat]]("{i:num | i < N}"))))
					gridBound := a.Have(
						"the grid has at most N · N pairs",
						"card(set_cross({i:num | i < N}, {i:num | i < N})) ≤ N * N",
						ByArith(countGrid))
					fewThin := a.Have(
						"the thin chords are finitely many, at most N · N",
						"finite(«thin chords») ∧ card(«thin chords») ≤ N * N",
						By(
							finiteGrid,
							gridBound,
							inGrid,
							At(
								cardinality.BoundedCountOfSubset.Inst[Prod[Nat, Nat]](),
								a.TermAs[Set[Prod[Nat, Nat]]]("«thin chords»"),
								a.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})"),
								a.TermAs[Nat]("N * N"))))
					realWidths := a.Have(
						"each thin chord is narrower than k, read in the reals",
						"∀q:prod(num, num). q ∈ «thin chords» ⇒ &u(q) ≤ &k",
						Derive(func(b *Argument) {
							b.FixAs[Prod[Nat, Nat]]("q")
							thin := b.Assume()
							narrow := b.Have(
								"its width is below k",
								"u(q) < k",
								BySets(thin))
							b.Show(
								"the embedding of the naturals keeps the order",
								ByArith(narrow))
						}))
					realTotal := a.Have(
						"so the total width is at most k for each thin chord, read in the reals",
						"&sum(«thin chords», u) ≤ &card(«thin chords») * &k",
						By(
							fewThin,
							realWidths,
							real_sum.NatSumBound.At(a.TermAs[Set[Prod[Nat, Nat]]]("«thin chords»"), u, a.TermAs[Real]("&k"))))
					square := a.Have(
						"N² is N · N",
						"N ^ 2 = N * N",
						By(At(nat_arith.PowTwo, N)))
					fewerThanQuotient := a.Have(
						"there are at most N² + 1 thin chords",
						"card(«thin chords») ≤ N ^ 2 + 1",
						ByArith(fewThin, square))
					scaled := a.Have(
						"so their count times k is at most (N² + 1) · k",
						"card(«thin chords») * k ≤ (N ^ 2 + 1) * k",
						By(
							fewerThanQuotient,
							At(
								nat_order.LessEqMul2,
								a.TermAs[Nat]("card(«thin chords»)"),
								a.TermAs[Nat]("N ^ 2 + 1"),
								k,
								k),
							nat_order.LessEqRefl))
					quotientBound := a.Have(
						"and (N² + 1) · k is at most w, k being the quotient",
						"(N ^ 2 + 1) * k ≤ w",
						By(quotient, At(nat_div_mod.DivMulLessEq, w, a.TermAs[Nat]("N ^ 2 + 1"))))
					total := a.Have(
						"so the total width is at most w",
						"sum(«thin chords», u) ≤ w",
						ByArith(realTotal, scaled, quotientBound))
					a.Show(
						"the thin chords lie in the grid, are finitely many, and have total width at most w",
						By(inGrid, fewThin, total))
				})

			// Clear dyadic denominators to work with integer vertex tables and retain
			// one common power of two for the final sum.
			scaleDyadicNumerator := ctx.Lemma(Statement{
				Binders: "∀h:num. ∀x:real.",
				Hypotheses: []string{
					"real_dyadic(h, x)",
				},
				Conclusion: "∃a:int. real_of_int(a) = &2 ^ h * x ∧ |a| ≤ 2 ^ (h + h)",
			},
				func(a *Argument, h *Expr[Nat], x *Expr[Real], dyadic Fact) {
					scaled := a.Unfolded(dyadic, real_dyadic.RealDyadicDef)
					numerator := a.Have(
						"the scaled value is an integer, so it is the real image of its integer part",
						"real_of_int(int_of_real(&2 ^ h * x)) = &2 ^ h * x",
						By(scaled, At(real_int.IntOfRealMembership, a.TermAs[Real]("&2 ^ h * x"))))
					cast := a.Have(
						"2^h is the image of a natural number",
						"&2 ^ h = &(2 ^ h)",
						By(At(real_pow.OfNumPow, a.TermAs[Nat]("2"), h)))
					absPower := a.Have(
						"so 2^h is its own absolute value",
						"|&2 ^ h| = &2 ^ h",
						By(Normalized, cast, At(real_sgn_abs.AbsOfNum, a.TermAs[Nat]("2 ^ h"))))
					absScaled := a.Have(
						"the absolute value of the scaled value is 2^h · |x|",
						"|&2 ^ h * x| = &2 ^ h * |x|",
						By(absPower, At(real_sgn_abs.AbsMul, a.TermAs[Real]("&2 ^ h"), x)))
					nonneg := a.Have(
						"2^h is nonnegative",
						"&0 ≤ &2 ^ h",
						ByArith(At(real_pow.PowNonneg, a.TermAs[Real]("&2"), h)))
					bounded := a.Have(
						"since |x| ≤ 2^h, the scaled value is at most 2^h · 2^h in absolute value",
						"&2 ^ h * |x| ≤ &2 ^ h * &2 ^ h",
						By(
							nonneg,
							scaled,
							At(
								real_order_ring.LessEqMulLeft,
								a.TermAs[Real]("&2 ^ h"),
								a.TermAs[Real]("|x|"),
								a.TermAs[Real]("&2 ^ h"))))
					absCast := a.Have(
						"the numerator has the absolute value of the scaled value",
						"real_of_int(|int_of_real(&2 ^ h * x)|) = |&2 ^ h * x|",
						By(numerator, At(real_int.AbsBridge, a.TermAs[Int]("int_of_real(&2 ^ h * x)"))))
					powerCast := a.Have(
						"2^(h + h) is 2^h · 2^h as a real",
						"real_of_int(2 ^ (h + h)) = &2 ^ h * &2 ^ h",
						By(
							At(real_int.OfNumBridge, a.TermAs[Nat]("2 ^ (h + h)")),
							At(real_pow.OfNumPow, a.TermAs[Nat]("2"), a.TermAs[Nat]("h + h")),
							At(real_pow.PowAdd, a.TermAs[Real]("&2"), h, h)))
					realBound := a.Have(
						"so the numerator is at most 2^(h + h) in absolute value, read in the reals",
						"real_of_int(|int_of_real(&2 ^ h * x)|) ≤ real_of_int(2 ^ (h + h))",
						ByArith(absScaled, absCast, powerCast, bounded))
					a.Take(a.TermAs[Int]("int_of_real(&2 ^ h * x)"))
					a.Show(
						"the integer part of the scaled value is the numerator",
						SplitConj(
							Case(
								"its real image is 2^h · x",
								By(numerator)),
							Case(
								"its absolute value is at most 2^(h + h)",
								By(
									realBound,
									At(
										real_int.LessEqBridge,
										a.TermAs[Int]("|int_of_real(&2 ^ h * x)|"),
										a.TermAs[Int]("2 ^ (h + h)"))))))
				})

			// Scale a sum of products of dyadic values by their common denominator:
			// the integer numerators multiply to the scaled products.
			castAndScalePolygonSum := ctx.Lemma(Statement{
				Binders: "∀S:set(A). ∀I:set(B). ∀g:(A → B → real). ∀f:(A → B → int). ∀h:num.",
				Hypotheses: []string{
					"finite(S)",
					"finite(I)",
					"∀a:A. ∀i:B. a ∈ S ∧ i ∈ I ⇒ real_of_int(f(a, i)) = &2 ^ h * g(a, i)",
				},
				Conclusion: "real_of_int(Σ_{a∈S} product(I, f(a))) = " +
					"&2 ^ (h * card(I)) * (Σ_{a∈S} product(I, g(a)))",
			},
				func(
					a *Argument,
					S *Expr[Set[A]],
					I *Expr[Set[B]],
					g *Arrow2[A, B, Real],
					f *Arrow2[A, B, Int],
					h *Expr[Nat],
					finiteS, finiteI, numerators Fact,
				) {
					scaledProducts := a.Have(
						"each product of numerators is the scaled product of the values",
						"∀a:A. a ∈ S ⇒ real_of_int(product(I, f(a))) = &2 ^ (h * card(I)) * product(I, g(a))",
						Derive(func(b *Argument) {
							t := b.FixAs[A]("a")
							inS := b.Assume()
							factors := b.Have(
								"each numerator is its value scaled by 2^h",
								"∀i:B. i ∈ I ⇒ real_of_int(f(a, i)) = &2 ^ h * g(a, i)",
								Derive(func(c *Argument) {
									i := c.FixAs[B]("i")
									inI := c.Assume()
									c.Show(
										"read the numerator at (a, i)",
										By(At(numerators, t, i), inS, inI))
								}))
							cast := b.Have(
								"the real image of the product is the product of the real images",
								"real_of_int(product(I, f(a))) = Π_{i∈I} real_of_int(f(a, i))",
								By(finiteI, real_int_product.IntProductBridge.At(I, b.TermAs[Fun[B, Int]]("f(a)"))))
							scaled := b.Have(
								"each factor is a scaled value",
								"Π_{i∈I} real_of_int(f(a, i)) = Π_{i∈I} &2 ^ h * g(a, i)",
								By(
									factors,
									At(
										real_product.Congruence.Inst[B](),
										I,
										b.TermAs[Fun[B, Real]]("λi:B. real_of_int(f(a, i))"),
										b.TermAs[Fun[B, Real]]("λi:B. &2 ^ h * g(a, i)"))))
							pulled := b.Have(
								"the scale factors come out of the product",
								"Π_{i∈I} &2 ^ h * g(a, i) = (Π_{i∈I} &2 ^ h) * product(I, g(a))",
								By(
									finiteI,
									At(
										real_product.Pointwise.Inst[B](),
										I,
										b.TermAs[Fun[B, Real]]("λi:B. &2 ^ h"),
										b.TermAs[Fun[B, Real]]("g(a)"))))
							power := b.Have(
								"one factor 2^h for each index of I",
								"Π_{i∈I} &2 ^ h = &2 ^ (h * card(I))",
								By(
									finiteI,
									At(real_product.ProductConst.Inst[B](), I, b.TermAs[Real]("&2 ^ h")),
									At(real_pow.PowPow, b.TermAs[Real]("&2"), h, b.TermAs[Nat]("card(I)"))))
							b.Show(
								"chain the four equations",
								By(cast, scaled, pulled, power))
						}))
					sumCast := a.Have(
						"the real image of the sum is the sum of the real images",
						"real_of_int(Σ_{a∈S} product(I, f(a))) = Σ_{a∈S} real_of_int(product(I, f(a)))",
						By(
							finiteS,
							At(real_int.IntSumBridge.Inst[A](), S, a.TermAs[Fun[A, Int]]("λa:A. product(I, f(a))"))))
					sumScaled := a.Have(
						"each term is a scaled product",
						"Σ_{a∈S} real_of_int(product(I, f(a))) = Σ_{a∈S} &2 ^ (h * card(I)) * product(I, g(a))",
						By(
							scaledProducts,
							At(
								real_sum.Congruence.Inst[A](),
								S,
								a.TermAs[Fun[A, Real]]("λa:A. real_of_int(product(I, f(a)))"),
								a.TermAs[Fun[A, Real]]("λa:A. &2 ^ (h * card(I)) * product(I, g(a))"))))
					a.Show(
						"the real image of the integer sum is the scaled sum of products",
						By(
							sumCast,
							sumScaled,
							At(
								real_sum.ScalarLeft.Inst[A](),
								a.TermAs[Real]("&2 ^ (h * card(I))"),
								a.TermAs[Fun[A, Real]]("λa:A. product(I, g(a))"),
								S)))
				})
			// The symmetric labelings of the grid by values of the prescribed widths
			// are finitely many: they are among the labelings, which number two to the
			// total width.
			finiteSymmetricLabelings := ctx.Lemma(Statement{
				Binders:    "∀N:num. ∀u:(prod(num, num) → num).",
				Conclusion: "finite(«symmetric labelings»)",
			},
				func(a *Argument, N *Expr[Nat], u *Arrow[Prod[Nat, Nat], Nat]) {
					finiteSites := a.Have(
						"the sites form a finite set",
						"finite({i:num | i < N})",
						By(At(num_segment.FiniteBelowStrict, N)))
					finiteGrid := a.Have(
						"so does the grid of pairs of sites",
						"finite(set_cross({i:num | i < N}, {i:num | i < N}))",
						By(
							finiteSites,
							At(
								finite_set.FiniteProduct.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								a.TermAs[Set[Nat]]("{i:num | i < N}"),
								a.TermAs[Set[Nat]]("{i:num | i < N}"))))
					sized := a.Have(
						"the labelings number two to the total width",
						"has_size(«square», 2 ^ sum(set_cross({i:num | i < N}, {i:num | i < N}), u))",
						By(
							finiteGrid,
							int_bounds.BoundedAssignmentsSize.At(
								a.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})"),
								u)))
					finiteAll := a.Have(
						"so they form a finite set",
						"finite(«square»)",
						By(
							sized,
							At(
								cardinality.HasSizeDef.Inst[Fun[Prod[Nat, Nat], Nat]](),
								a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«square»"),
								a.TermAs[Nat]("2 ^ sum(set_cross({i:num | i < N}, {i:num | i < N}), u)"))))
					symmetricAmong := a.Have(
						"the symmetric labelings are labelings",
						"«symmetric labelings» ⊆ «square»",
						BySets())
					a.Show(
						"so the symmetric labelings are finitely many",
						By(
							finiteAll,
							symmetricAmong,
							At(
								finite_set.FiniteSubset.Inst[Fun[Prod[Nat, Nat], Nat]](),
								a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«symmetric labelings»"),
								a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«square»"))))
				})

			// The terminals strictly inside an interval (l, r) are its indices below
			// s: their count splits at a pivot c into the counts on the two sides,
			// with one more when c is itself a terminal.
			terminalCountAcrossPivot := ctx.Lemma(Statement{
				Binders: "∀s l c r:num.",
				Hypotheses: []string{
					"l < c",
					"c < r",
				},
				Conclusion: "«count»(l, r) = «count»(l, c) + «count»(c, r) + COND(c < s, 1, 0) ∧ " +
					"(¬(c < s) ⇒ «count»(c, r) = 0) ∧ " +
					"(0 < «count»(l, r) ∧ ¬(c < s) ⇒ 0 < «count»(l, c))",
			},
				func(a *Argument, s, l, c, r *Expr[Nat], beforePivot, afterPivot Fact) {
					a.Show(
						"count the terminals on either side of the pivot and at it",
						ByArith(beforePivot, afterPivot))
				})
			// Each row of a chord table has its own code: the row's labels, below
			// 2 to the widths of its chords, are listed by the numbers below 2 to the
			// row's load.
			chooseRowCodes := ctx.Lemma("∀N:num. "+
				"∀u:(prod(num, num) → num). "+
				"∃d:(num → num → num → num). "+
				"∀v:num. "+
				"    v ∈ {i:num | i < N} ⇒ "+
				"    (∀q:num. "+
				"        q ∈ {q:num | q < 2 ^ polygon_load(N, u, v)} ⇒ "+
				"        d(v, q) ∈ "+
				"        indexed_functions({i:num | i < N}, λj:num. 0, λj:num. {a:num | a < 2 ^ u((v, j))})) ∧ "+
				"    (∀a:(num → num). "+
				"        a ∈ "+
				"        indexed_functions({i:num | i < N}, λj:num. 0, λj:num. {a:num | a < 2 ^ u((v, j))}) ⇒ "+
				"        ∃q:num. q ∈ {q:num | q < 2 ^ polygon_load(N, u, v)} ∧ d(v, q) = a) ∧ "+
				"    injective_on({q:num | q < 2 ^ polygon_load(N, u, v)}, d(v))",
				func(a *Argument, N *Expr[Nat], u *Arrow[Prod[Nat, Nat], Nat]) {
					vertices := a.TermAs[Set[Nat]]("{i:num | i < N}")
					rows := a.Have(
						"each row is coded by the numbers below 2 to its load",
						Statement{
							Binders: "∀v:num.",
							Hypotheses: []string{
								"v ∈ {i:num | i < N}",
							},
							Conclusion: "∃d:(num → num → num). " +
								"    (∀q:num. " +
								"        q ∈ {q:num | q < 2 ^ polygon_load(N, u, v)} ⇒ " +
								"        d(q) ∈ " +
								"        indexed_functions({i:num | i < N}, λj:num. 0, λj:num. {a:num | a < 2 ^ u((v, j))})) ∧ " +
								"    (∀a:(num → num). " +
								"        a ∈ " +
								"        indexed_functions({i:num | i < N}, λj:num. 0, λj:num. {a:num | a < 2 ^ u((v, j))}) ⇒ " +
								"        ∃q:num. q ∈ {q:num | q < 2 ^ polygon_load(N, u, v)} ∧ d(q) = a) ∧ " +
								"    injective_on({q:num | q < 2 ^ polygon_load(N, u, v)}, d)",
						},
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("v")
							sub.Assume()
							finiteRow := sub.Have(
								"a row has finitely many entries",
								"finite({i:num | i < N})",
								By(num_segment.FiniteBelowStrict.At(N)))
							sub.Show(
								"the load of the row is the total width of its entries, which codes its labels",
								Unfold(polygon_web.PolygonLoadDef),
								By(
									finiteRow,
									int_bounds.BoundedAssignmentsCode.At(vertices, sub.TermAs[Fun[Nat, Nat]]("λj:num. u((v, j))"))))
						}))
					a.Show(
						"choose one code for every row",
						By(
							rows,
							At(
								functions.ChooseOn.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Op[Nat]]()),
								a.TermAs[Fun2[Nat, Op[Nat], Bool]](
									"λv:num. λd:(num → num → num). "+
										"    (∀q:num. "+
										"        q ∈ {q:num | q < 2 ^ polygon_load(N, u, v)} ⇒ "+
										"        d(q) ∈ "+
										"        indexed_functions({i:num | i < N}, λj:num. 0, λj:num. {a:num | a < 2 ^ u((v, j))})) ∧ "+
										"    (∀a:(num → num). "+
										"        a ∈ "+
										"        indexed_functions({i:num | i < N}, λj:num. 0, λj:num. {a:num | a < 2 ^ u((v, j))}) ⇒ "+
										"        ∃q:num. q ∈ {q:num | q < 2 ^ polygon_load(N, u, v)} ∧ d(q) = a) ∧ "+
										"    injective_on({q:num | q < 2 ^ polygon_load(N, u, v)}, d)"),
								vertices)))
				})

			// Splitting the interval at its pivot splits the product of the site
			// weights: the pivot carries its label k, and away from the pivot each
			// child interval reads the restriction of y to itself.
			splitSiteWeightProduct := ctx.Lemma(Statement{
				Binders: "∀a c b k:num. ∀y:(num → num). ∀L:(num → num → int).",
				Hypotheses: []string{
					"a < c",
					"c < b",
				},
				Conclusion: "Π_{i∈{i:num | a < i ∧ i < b}} L(i, COND(i = c, k, y(i))) = " +
					"L(c, k) * " +
					"(Π_{i∈{i:num | a < i ∧ i < c}} L(i, normalize_on({i:num | a < i ∧ i < c}, 0, y, i))) * " +
					"Π_{i∈{i:num | c < i ∧ i < b}} L(i, normalize_on({i:num | c < i ∧ i < b}, 0, y, i))",
			},
				func(
					arg *Argument,
					a, c, b, k *Expr[Nat],
					y *Arrow[Nat, Nat],
					L *Arrow2[Nat, Nat, Int],
					below, above Fact,
				) {
					left := arg.TermAs[Set[Nat]]("{i:num | a < i ∧ i < c}")
					right := arg.TermAs[Set[Nat]]("{i:num | c < i ∧ i < b}")
					multiplication := arg.TermAs[Op[Int]]("int_mul")
					zero := arg.TermAs[Nat]("0")
					pivot := arg.Conjuncts(
						GroupPremises(below, above, At(int_bounds.OpenIntervalPivot, a, c, b)),
						"the interval (a, b) is c together with (a, c) and (c, b)",
						"the intervals (a, c) and (c, b) are disjoint",
						"c lies in neither",
						"the interval (a, c) is finite",
						"the interval (c, b) is finite")
					split := arg.Have(
						"the product over (a, b) splits off the factor at c",
						"Π_{i∈{i:num | a < i ∧ i < b}} L(i, COND(i = c, k, y(i))) = "+
							"L(c, k) * "+
							"(Π_{i∈{i:num | a < i ∧ i < c}} L(i, COND(i = c, k, y(i)))) * "+
							"Π_{i∈{i:num | c < i ∧ i < b}} L(i, COND(i = c, k, y(i)))",
						By(
							pivot[0],
							pivot[1],
							pivot[2],
							pivot[3],
							pivot[4],
							int_bounds.IntProductPivotSplit.At(
								left,
								right,
								c,
								arg.TermAs[Fun[Nat, Int]]("λi:num. L(i, COND(i = c, k, y(i)))"))))
					leftLabels := arg.Have(
						"on (a, c) the labels are those of y restricted to (a, c)",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | a < i ∧ i < c}",
							},
							Conclusion: "L(i, COND(i = c, k, y(i))) = L(i, normalize_on({i:num | a < i ∧ i < c}, 0, y, i))",
						},
						Derive(func(sub *Argument) {
							i := sub.FixAs[Nat]("i")
							inLeft := sub.Assume()
							offPivot := sub.Have(
								"i is not the pivot",
								"i ≠ c",
								BySets(pivot[2], inLeft))
							sub.Show(
								"restricting y to (a, c) keeps its value at i",
								By(offPivot, inLeft, functions.NormalizeOnIn.At(left, zero, y, i)))
						}))
					leftProduct := arg.Have(
						"so the products over (a, c) agree",
						"Π_{i∈{i:num | a < i ∧ i < c}} L(i, COND(i = c, k, y(i))) = "+
							"Π_{i∈{i:num | a < i ∧ i < c}} L(i, normalize_on({i:num | a < i ∧ i < c}, 0, y, i))",
						By(
							leftLabels,
							monoidal.Congruence.At(
								multiplication,
								left,
								arg.TermAs[Fun[Nat, Int]]("λi:num. L(i, normalize_on({i:num | a < i ∧ i < c}, 0, y, i))"),
								arg.TermAs[Fun[Nat, Int]]("λi:num. L(i, COND(i = c, k, y(i)))")),
							int_ring.MonoidalMul,
							int_product.IntProductDef))
					rightLabels := arg.Have(
						"on (c, b) the labels are those of y restricted to (c, b)",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | c < i ∧ i < b}",
							},
							Conclusion: "L(i, COND(i = c, k, y(i))) = L(i, normalize_on({i:num | c < i ∧ i < b}, 0, y, i))",
						},
						Derive(func(sub *Argument) {
							i := sub.FixAs[Nat]("i")
							inRight := sub.Assume()
							offPivot := sub.Have(
								"i is not the pivot",
								"i ≠ c",
								BySets(pivot[2], inRight))
							sub.Show(
								"restricting y to (c, b) keeps its value at i",
								By(offPivot, inRight, functions.NormalizeOnIn.At(right, zero, y, i)))
						}))
					rightProduct := arg.Have(
						"so the products over (c, b) agree",
						"Π_{i∈{i:num | c < i ∧ i < b}} L(i, COND(i = c, k, y(i))) = "+
							"Π_{i∈{i:num | c < i ∧ i < b}} L(i, normalize_on({i:num | c < i ∧ i < b}, 0, y, i))",
						By(
							rightLabels,
							monoidal.Congruence.At(
								multiplication,
								right,
								arg.TermAs[Fun[Nat, Int]]("λi:num. L(i, normalize_on({i:num | c < i ∧ i < b}, 0, y, i))"),
								arg.TermAs[Fun[Nat, Int]]("λi:num. L(i, COND(i = c, k, y(i)))")),
							int_ring.MonoidalMul,
							int_product.IntProductDef))
					arg.Show(
						"put the restricted products into the split",
						By(split, leftProduct, rightProduct))
				})
			// On each child interval the outer endpoint labelling, with the label k
			// at the pivot, reads the child's own endpoint labels and the restriction
			// of y to the child's interior.
			restrictChildEndpointLabels := ctx.Lemma(Statement{
				Binders: "∀a c b d e k i:num. ∀y:(num → num).",
				Hypotheses: []string{
					"a < c",
					"c < b",
				},
				Conclusion: "(a ≤ i ∧ i ≤ c ⇒ " +
					"    COND(i = a, d, COND(i = b, e, COND(i = c, k, y(i)))) = " +
					"    COND(i = a, d, COND(i = c, k, normalize_on({j:num | a < j ∧ j < c}, 0, y, i)))) ∧ " +
					"(c ≤ i ∧ i ≤ b ⇒ " +
					"    COND(i = a, d, COND(i = b, e, COND(i = c, k, y(i)))) = " +
					"    COND(i = c, k, COND(i = b, e, normalize_on({j:num | c < j ∧ j < b}, 0, y, i))))",
			},
				func(arg *Argument, a, c, b, d, e, k, i *Expr[Nat], y *Arrow[Nat, Nat], below, above Fact) {
					arg.Show(
						"on each child the outer labels are the child's endpoint labels and y inside",
						SplitConj(
							Case(
								"on [a, c] the labels are d at a, k at c and y strictly between",
								Derive(func(sub *Argument) {
									onLeft := sub.Assume()
									labels := sub.Have(
										"b lies past c, so the outer label on [a, c] never reads e",
										"COND(i = a, d, COND(i = b, e, COND(i = c, k, y(i)))) = "+
											"COND(i = a, d, COND(i = c, k, COND(a < i ∧ i < c, y(i), 0)))",
										ByArith(below, above, onLeft))
									sub.Show(
										"strictly between a and c, y is its restriction to (a, c)",
										Unfold(functions.NormalizeOnDef),
										BySets(labels))
								})),
							Case(
								"on [c, b] the labels are k at c, e at b and y strictly between",
								Derive(func(sub *Argument) {
									onRight := sub.Assume()
									labels := sub.Have(
										"a lies before c, so the outer label on [c, b] never reads d",
										"COND(i = a, d, COND(i = b, e, COND(i = c, k, y(i)))) = "+
											"COND(i = c, k, COND(i = b, e, COND(c < i ∧ i < b, y(i), 0)))",
										ByArith(below, above, onRight))
									sub.Show(
										"strictly between c and b, y is its restriction to (c, b)",
										Unfold(functions.NormalizeOnDef),
										BySets(labels))
								}))))
				})
			// Splitting the interval at its pivot splits the product of the chord
			// weights: the chord (a, b) carries the end labels d and e, and each
			// chord of a child reads the child's end labels and the restriction of
			// y to the child's interior.
			splitChordWeightProduct := ctx.Lemma(Statement{
				Binders: "∀a c b d e k:num. " +
					"∀M:set(prod(num, num)). " +
					"∀J:(prod(num, num) → num → num → int). " +
					"∀y:(num → num).",
				Hypotheses: []string{
					"finite(M)",
					"a < c",
					"c < b",
					"«chords»(a, b) = insert((a, b), «chords»(a, c) ∪ «chords»(c, b))",
				},
				Conclusion: "«chord weight»(a, b, d, e, λi:num. COND(i = c, k, y(i))) = " +
					"J((a, b), d, e) * " +
					"«chord weight»(a, c, d, k, normalize_on({i:num | a < i ∧ i < c}, 0, y)) * " +
					"«chord weight»(c, b, k, e, normalize_on({i:num | c < i ∧ i < b}, 0, y))",
			},
				func(
					arg *Argument,
					a, c, b, d, e, k *Expr[Nat],
					M *Expr[Set[Prod[Nat, Nat]]],
					J *Expr[Fun3[Prod[Nat, Nat], Nat, Nat, Int]],
					y *Arrow[Nat, Nat],
					finiteM, below, above, chordSplit Fact,
				) {
					leftChords := arg.TermAs[Set[Prod[Nat, Nat]]]("«chords»(a, c)")
					rightChords := arg.TermAs[Set[Prod[Nat, Nat]]]("«chords»(c, b)")
					multiplication := arg.TermAs[Op[Int]]("int_mul")
					separate := arg.Have(
						"(a, b) is a chord of neither child, and the children share no chord",
						"(a, b) ∉ «chords»(a, c) ∧ (a, b) ∉ «chords»(c, b) ∧ «chords»(a, c) ∩ «chords»(c, b) = ∅",
						By(below, above, polygon_web.ChildIntervalChordsDisjoint.At(M, a, c, b)))
					children := arg.Have(
						"the chords of the children are finitely many, disjoint, and other than (a, b)",
						"finite(«chords»(a, c)) ∧ "+
							"finite(«chords»(c, b)) ∧ "+
							"disjoint(«chords»(a, c), «chords»(c, b)) ∧ "+
							"(a, b) ∉ «chords»(a, c) ∪ «chords»(c, b)",
						BySets(
							separate,
							finiteM,
							finite_set.FiniteSubset.At(leftChords, M),
							finite_set.FiniteSubset.At(rightChords, M)))
					topChord := arg.Have(
						"the chord (a, b) carries the end labels d and e",
						"J((a, b), "+
							"    «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst((a, b))), "+
							"    «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd((a, b)))) = "+
							"J((a, b), d, e)",
						ByArith(below, above, pairs.Fst.At(a, b), pairs.Snd.At(a, b)))
					split := arg.Have(
						"the product over the chords of (a, b) splits off (a, b) and splits over the children",
						"«chord weight»(a, b, d, e, λi:num. COND(i = c, k, y(i))) = "+
							"J((a, b), d, e) * "+
							"(Π_{q∈«chords»(a, c)} J(q, «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q)))) * "+
							"Π_{q∈«chords»(c, b)} J(q, «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q)))",
						By(
							topChord,
							chordSplit,
							children,
							int_bounds.IntProductPivotSplit.At(
								leftChords,
								rightChords,
								arg.TermAs[Prod[Nat, Nat]]("(a, b)"),
								arg.TermAs[Fun[Prod[Nat, Nat], Int]](
									"λq:prod(num, num). "+
										"    J(q, "+
										"        «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), "+
										"        «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q)))"))))
					leftLabels := arg.Have(
						"on a chord of (a, c) the outer end labels are those of the child (a, c)",
						Statement{
							Binders: "∀q:prod(num, num).",
							Hypotheses: []string{
								"q ∈ «chords»(a, c)",
							},
							Conclusion: "J(q, " +
								"    «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), " +
								"    «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q))) = " +
								"J(q, " +
								"    «end labels»(a, c, d, k, normalize_on({i:num | a < i ∧ i < c}, 0, y), fst(q)), " +
								"    «end labels»(a, c, d, k, normalize_on({i:num | a < i ∧ i < c}, 0, y), snd(q)))",
						},
						Derive(func(sub *Argument) {
							sub.FixAs[Prod[Nat, Nat]]("q")
							onChord := sub.Assume()
							span := sub.Have(
								"q runs inside [a, c]",
								"a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ c",
								BySets(onChord))
							ends := sub.Have(
								"so both its ends lie in [a, c]",
								"a ≤ fst(q) ∧ fst(q) ≤ c ∧ a ≤ snd(q) ∧ snd(q) ≤ c",
								ByArith(span))
							sub.Show(
								"the outer labels restrict to the child's at both ends",
								By(
									ends,
									below,
									above,
									At(restrictChildEndpointLabels, a, c, b, d, e, k, sub.TermAs[Nat]("fst(q)"), y),
									At(restrictChildEndpointLabels, a, c, b, d, e, k, sub.TermAs[Nat]("snd(q)"), y)))
						}))
					leftProduct := arg.Have(
						"so the products over the chords of (a, c) agree",
						"Π_{q∈«chords»(a, c)} J(q, «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q))) = "+
							"«chord weight»(a, c, d, k, normalize_on({i:num | a < i ∧ i < c}, 0, y))",
						By(
							leftLabels,
							monoidal.Congruence.At(
								multiplication,
								leftChords,
								arg.TermAs[Fun[Prod[Nat, Nat], Int]](
									"λq:prod(num, num). "+
										"    J(q, "+
										"        «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), "+
										"        «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q)))"),
								arg.TermAs[Fun[Prod[Nat, Nat], Int]](
									"λq:prod(num, num). "+
										"    J(q, "+
										"        «end labels»(a, c, d, k, normalize_on({i:num | a < i ∧ i < c}, 0, y), fst(q)), "+
										"        «end labels»(a, c, d, k, normalize_on({i:num | a < i ∧ i < c}, 0, y), snd(q)))")),
							int_product.IntProductDef,
							int_ring.MonoidalMul))
					rightLabels := arg.Have(
						"on a chord of (c, b) the outer end labels are those of the child (c, b)",
						Statement{
							Binders: "∀q:prod(num, num).",
							Hypotheses: []string{
								"q ∈ «chords»(c, b)",
							},
							Conclusion: "J(q, " +
								"    «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), " +
								"    «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q))) = " +
								"J(q, " +
								"    «end labels»(c, b, k, e, normalize_on({i:num | c < i ∧ i < b}, 0, y), fst(q)), " +
								"    «end labels»(c, b, k, e, normalize_on({i:num | c < i ∧ i < b}, 0, y), snd(q)))",
						},
						Derive(func(sub *Argument) {
							sub.FixAs[Prod[Nat, Nat]]("q")
							onChord := sub.Assume()
							span := sub.Have(
								"q runs inside [c, b]",
								"c ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b",
								BySets(onChord))
							ends := sub.Have(
								"so both its ends lie in [c, b]",
								"c ≤ fst(q) ∧ fst(q) ≤ b ∧ c ≤ snd(q) ∧ snd(q) ≤ b",
								ByArith(span))
							sub.Show(
								"the outer labels restrict to the child's at both ends",
								By(
									ends,
									below,
									above,
									At(restrictChildEndpointLabels, a, c, b, d, e, k, sub.TermAs[Nat]("fst(q)"), y),
									At(restrictChildEndpointLabels, a, c, b, d, e, k, sub.TermAs[Nat]("snd(q)"), y)))
						}))
					rightProduct := arg.Have(
						"so the products over the chords of (c, b) agree",
						"Π_{q∈«chords»(c, b)} J(q, «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q))) = "+
							"«chord weight»(c, b, k, e, normalize_on({i:num | c < i ∧ i < b}, 0, y))",
						By(
							rightLabels,
							monoidal.Congruence.At(
								multiplication,
								rightChords,
								arg.TermAs[Fun[Prod[Nat, Nat], Int]](
									"λq:prod(num, num). "+
										"    J(q, "+
										"        «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), fst(q)), "+
										"        «end labels»(a, b, d, e, λi:num. COND(i = c, k, y(i)), snd(q)))"),
								arg.TermAs[Fun[Prod[Nat, Nat], Int]](
									"λq:prod(num, num). "+
										"    J(q, "+
										"        «end labels»(c, b, k, e, normalize_on({i:num | c < i ∧ i < b}, 0, y), fst(q)), "+
										"        «end labels»(c, b, k, e, normalize_on({i:num | c < i ∧ i < b}, 0, y), snd(q)))")),
							int_product.IntProductDef,
							int_ring.MonoidalMul))
					arg.Show(
						"put the children's products into the split",
						By(split, leftProduct, rightProduct))
				})
			// The weight of an interval factors at a pivot c: it is the sum over
			// the labels v at c of the site weight at c, the weight of the chord
			// (a, b), and the weights of the two child intervals, which share v as
			// their common end label.
			factorIntervalWeightSum := ctx.Lemma(Statement{
				Binders: "∀a c b d e:num. " +
					"∀M:set(prod(num, num)). " +
					"∀X:(num → set(num)). " +
					"∀L:(num → num → int). " +
					"∀J:(prod(num, num) → num → num → int).",
				Hypotheses: []string{
					"finite(M)",
					"a < c",
					"c < b",
					"∀i:num. finite(X(i))",
					"«chords»(a, b) = insert((a, b), «chords»(a, c) ∪ «chords»(c, b))",
				},
				Conclusion: "«interval weight»(a, b, d, e) = " +
					"Σ_{v∈X(c)} L(c, v) * " +
					"J((a, b), d, e) * " +
					"«interval weight»(a, c, d, v) * " +
					"«interval weight»(c, b, v, e)",
			},
				func(
					arg *Argument,
					a, c, b, d, e *Expr[Nat],
					M *Expr[Set[Prod[Nat, Nat]]],
					X *Arrow[Nat, Set[Nat]],
					L *Arrow2[Nat, Nat, Int],
					J *Expr[Fun3[Prod[Nat, Nat], Nat, Nat, Int]],
					finiteM, below, above, finiteValues, chordSplit Fact,
				) {
					pivot := arg.Conjuncts(
						GroupPremises(below, above, At(int_bounds.OpenIntervalPivot, a, c, b)),
						"the interval (a, b) is c together with (a, c) and (c, b)",
						"the intervals (a, c) and (c, b) are disjoint",
						"c lies in neither",
						"the interval (a, c) is finite",
						"the interval (c, b) is finite")
					factorization := arg.Have(
						"at each label v of c, each term factors into the weights at c and a term of each child",
						Statement{
							Binders: "∀v:num. ∀y:(num → num).",
							Hypotheses: []string{
								"v ∈ X(c)",
								"y ∈ indexed_functions({i:num | a < i ∧ i < c} ∪ {i:num | c < i ∧ i < b}, λi:num. 0, X)",
							},
							Conclusion: "«site weight»(a, b, λi:num. COND(i = c, v, y(i))) * " +
								"«chord weight»(a, b, d, e, λi:num. COND(i = c, v, y(i))) = " +
								"L(c, v) * " +
								"J((a, b), d, e) * " +
								"(«site weight»(a, c, normalize_on({i:num | a < i ∧ i < c}, 0, y)) * " +
								"    «chord weight»(a, c, d, v, normalize_on({i:num | a < i ∧ i < c}, 0, y))) * " +
								"(«site weight»(c, b, normalize_on({i:num | c < i ∧ i < b}, 0, y)) * " +
								"    «chord weight»(c, b, v, e, normalize_on({i:num | c < i ∧ i < b}, 0, y)))",
						},
						Derive(func(sub *Argument) {
							v := sub.FixAs[Nat]("v")
							y := sub.FixAs[Fun[Nat, Nat]]("y")
							sub.Assume()
							sub.Show(
								"split the site weights and the chord weights at c",
								ByArith(
									below,
									above,
									finiteM,
									chordSplit,
									At(splitSiteWeightProduct, a, c, b, v, y, L),
									At(splitChordWeightProduct, a, c, b, d, e, v, M, J, y)))
						}))
					valuesFinite := arg.Have(
						"every point of the interval has finitely many labels",
						"∀i:num. i ∈ insert(c, {i:num | a < i ∧ i < c} ∪ {i:num | c < i ∧ i < b}) ⇒ finite(X(i))",
						By(finiteValues))
					arg.Show(
						"sum over the label at c, each child factoring out",
						By(
							factorization,
							pivot[0],
							pivot[1],
							pivot[2],
							pivot[3],
							pivot[4],
							valuesFinite,
							At(
								int_bounds.AssignmentSumAtPivot.Inst[Nat](),
								arg.TermAs[Set[Nat]]("{i:num | a < i ∧ i < c}"),
								arg.TermAs[Set[Nat]]("{i:num | c < i ∧ i < b}"),
								c,
								X,
								arg.TermAs[Fun[Fun[Nat, Nat], Int]](
									"λy:(num → num). «site weight»(a, b, y) * «chord weight»(a, b, d, e, y)"),
								arg.TermAs[Fun[Nat, Int]]("λv:num. L(c, v) * J((a, b), d, e)"),
								arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]](
									"λv:num. λy:(num → num). «site weight»(a, c, y) * «chord weight»(a, c, d, v, y)"),
								arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]](
									"λv:num. λy:(num → num). «site weight»(c, b, y) * «chord weight»(c, b, v, e, y)"))))
				})
			// An interval of two adjacent points has no interior: its weight is the
			// weight of its single chord at the end labels d and e.
			adjacentIntervalWeight := ctx.Lemma(Statement{
				Binders: "∀a b d e:num. " +
					"∀M:set(prod(num, num)). " +
					"∀X:(num → set(num)). " +
					"∀L:(num → num → int). " +
					"∀J:(prod(num, num) → num → num → int).",
				Hypotheses: []string{
					"a + 1 = b",
					"(a, b) ∈ M",
				},
				Conclusion: "«interval weight»(a, b, d, e) = J((a, b), d, e)",
			},
				func(
					arg *Argument,
					a, b, d, e *Expr[Nat],
					M *Expr[Set[Prod[Nat, Nat]]],
					X *Arrow2[Nat, Nat, Bool],
					L *Arrow2[Nat, Nat, Int],
					J *Expr[Fun3[Prod[Nat, Nat], Nat, Nat, Int]],
					adjacent, onM Fact,
				) {
					onlyChord := arg.Have(
						"the only chord from a to b is (a, b) itself",
						"«chords»(a, b) = {(a, b)}",
						By(adjacent, onM, polygon_web.SideIntervalChords.At(M, a, b)))
					between := arg.Have(
						"no index lies strictly between a and a + 1",
						"∀i:num. ¬(a < i ∧ i < b)",
						arg.ForEach(func(i *Expr[Nat]) Action { return ByArith(adjacent) }))
					noSites := arg.Have(
						"so the interval has no interior sites",
						"{i:num | a < i ∧ i < b} = ∅",
						BySets(between))
					oneAssignment := arg.Have(
						"and its only assignment is zero",
						"indexed_functions({i:num | a < i ∧ i < b}, λi:num. 0, X) = {λi:num. 0}",
						Unfold(indexed_functions.IndexedFunctionsDef),
						BySets(noSites, set_basic.Extension))
					single := arg.Have(
						"the sum over the single assignment is its term",
						"«interval weight»(a, b, d, e) = "+
							"«site weight»(a, b, λi:num. 0) * «chord weight»(a, b, d, e, λi:num. 0)",
						ByArith(
							oneAssignment,
							int_sum.IntSumClauses,
							finite_set.FiniteRules,
							set_basic.NotInEmpty.At(arg.TermAs[Fun[Nat, Nat]]("λi:num. 0"))))
					chordProduct := arg.Have(
						"the product over the single chord is its factor",
						"«chord weight»(a, b, d, e, λi:num. 0) = "+
							"J((a, b), "+
							"    «end labels»(a, b, d, e, λi:num. 0, fst((a, b))), "+
							"    «end labels»(a, b, d, e, λi:num. 0, snd((a, b))))",
						ByArith(
							onlyChord,
							int_product.IntProductClauses,
							finite_set.FiniteRules,
							set_basic.NotInEmpty.At(arg.TermAs[Prod[Nat, Nat]]("(a, b)"))))
					endLabels := arg.Have(
						"its end labels are d and e",
						"J((a, b), "+
							"    «end labels»(a, b, d, e, λi:num. 0, fst((a, b))), "+
							"    «end labels»(a, b, d, e, λi:num. 0, snd((a, b)))) = "+
							"J((a, b), d, e)",
						ByArith(adjacent, pairs.Fst.At(a, b), pairs.Snd.At(a, b)))
					emptySites := arg.Have(
						"the empty product of site weights is one",
						"«site weight»(a, b, λi:num. 0) = 1",
						By(noSites, int_product.IntProductClauses))
					arg.Show(
						"so the interval weight is the weight of its chord",
						ByArith(endLabels, chordProduct, emptySites, single))
				})

			// The vertex codes of an interval (l, r) are 2i for the points i inside it
			// and 2i + 1 for the points i up to r: the two children of a pivot c use
			// codes of the parent, distinct from each other, and leave the code 2c of
			// the pivot free, so sewing them keeps each child's local tables.
			childIntervalVertexSubset := ctx.Lemma(Statement{
				Binders: "∀a c b:num.",
				Hypotheses: []string{
					"a < c",
					"c < b",
				},
				Conclusion: "«vertex codes»(a, c) ⊆ «vertex codes»(a, b) ∧ " +
					"«vertex codes»(c, b) ⊆ «vertex codes»(a, b) ∧ " +
					"«vertex codes»(a, c) ∩ «vertex codes»(c, b) = ∅ ∧ " +
					"2 * c ∈ «vertex codes»(a, b) ∧ " +
					"2 * c ∉ «vertex codes»(a, c) ∧ " +
					"2 * c ∉ «vertex codes»(c, b)",
			},
				func(arg *Argument, a, c, b *Expr[Nat], below, above Fact) {
					arg.Show(
						"read each part on the indices that carry the codes",
						SplitConjAll(
							Case(
								"the codes of (a, c) are codes of (a, b)",
								Derive(func(sub *Argument) {
									wider := sub.Have(
										"an index below c, or up to c, is below b, or up to b",
										"∀i:num. (i < c ⇒ i < b) ∧ (i ≤ c ⇒ i ≤ b)",
										sub.ForEach(func(i *Expr[Nat]) Action { return ByArith(above) }))
									sub.Show(
										"so each code of (a, c) is a code of (a, b)",
										BySets(wider))
								})),
							Case(
								"the codes of (c, b) are codes of (a, b)",
								Derive(func(sub *Argument) {
									wider := sub.Have(
										"an index past c is past a",
										"∀i:num. c < i ⇒ a < i",
										sub.ForEach(func(i *Expr[Nat]) Action { return ByArith(below) }))
									sub.Show(
										"so each code of (c, b) is a code of (a, b)",
										BySets(wider))
								})),
							Case(
								"the two children share no code",
								Derive(func(sub *Argument) {
									weaker := sub.Have(
										"an index below a bound is up to it",
										"∀i:num. (i < c ⇒ i ≤ c) ∧ (i < b ⇒ i ≤ b)",
										sub.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
									apart := sub.Have(
										"an index up to c and an index past c have different codes",
										Statement{
											Binders: "∀i j:num.",
											Hypotheses: []string{
												"i ≤ c",
												"c < j",
											},
											Conclusion: "2 * i ≠ 2 * j ∧ 2 * i + 1 ≠ 2 * j ∧ 2 * i ≠ 2 * j + 1 ∧ 2 * i + 1 ≠ 2 * j + 1",
										},
										Derive(func(inner *Argument) {
											inner.FixAs[Nat]("i")
											inner.FixAs[Nat]("j")
											sides := inner.Assume()
											inner.Show(
												"the indices differ, and so do their codes",
												ByArith(sides))
										}))
									sub.Show(
										"so no code is a code of both children",
										BySets(weaker, apart))
								})),
							Case(
								"the pivot's code 2c is a code of (a, b)",
								Derive(func(sub *Argument) {
									index := sub.Have(
										"c is an index of (a, b) with code 2c",
										"∃i:num. a < i ∧ (i < b ∧ 2 * c = 2 * i ∨ (i ≤ b ∧ 2 * c = 2 * i + 1))",
										Witness(c),
										ByArith(below, above))
									sub.Show(
										"so 2c is a code of (a, b)",
										BySets(index))
								})),
							Case(
								"2c is no code of (a, c)",
								Derive(func(sub *Argument) {
									distinct := sub.Have(
										"no index below c has the code 2c, and 2c is even",
										"∀i:num. (i < c ⇒ 2 * c ≠ 2 * i) ∧ 2 * c ≠ 2 * i + 1",
										sub.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
									sub.Show(
										"so 2c is no code of (a, c)",
										BySets(distinct))
								})),
							Case(
								"2c is no code of (c, b)",
								Derive(func(sub *Argument) {
									distinct := sub.Have(
										"no index past c has the code 2c, and 2c is even",
										"∀i:num. (c < i ⇒ 2 * c ≠ 2 * i) ∧ 2 * c ≠ 2 * i + 1",
										sub.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
									sub.Show(
										"so 2c is no code of (c, b)",
										BySets(distinct))
								}))))
				})
			// Assembling the pivot's table G with the table f of the left disk and g
			// of the right disk, the joined disk's value is PivotDiskValue's double
			// sum, with G at the pivot, f on the left and g on the right.
			composeVertexTables := ctx.Lemma(Statement{
				Binders: "∀c l r h:num. " +
					"∀V W:set(num). " +
					"∀σ τ:(prod(num, num) → prod(num, num)). " +
					"∀p q:(num → prod(num, num)). " +
					"∀G:((num → num) → int). " +
					"∀f g:(num → (num → num) → int). " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"port_map_on(V, σ)",
					"port_disk(V, σ, 1 + l, p)",
					"injective_on({i:num | i < 1 + l}, p)",
					"port_boundary(1 + l, p) ⊆ port_open(V, σ)",
					"port_map_on(W, τ)",
					"port_disk(W, τ, 1 + r, q)",
					"injective_on({i:num | i < 1 + r}, q)",
					"port_boundary(1 + r, q) ⊆ port_open(W, τ)",
					"V ∩ W = ∅",
					"c ∉ V",
					"c ∉ W",
					"∀i:num. i < l + r + 2 ⇒ x(i) < 2 ^ h",
				},
				Conclusion: "disk_boundary_value({c} ∪ V ∪ W, " +
					"    «joined map», " +
					"    l + r + 2, " +
					"    «joined walk», " +
					"    h, " +
					"    «tables», " +
					"    x) = " +
					"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} G(«pivot labels»(k, j)) * «left value»(f, k)) * «right value»(g, j)",
				Abbrev: Abbrev{
					{Name: "left map", Text: "λd:prod(num, num). " +
						"    COND(d = (c, 1), " +
						"        p(0), " +
						"        COND(d = p(0), (c, 1), COND(fst(d) ∈ {c}, (λd:prod(num, num). d)(d), σ(d))))"},
					{Name: "joined map", Text: "λd:prod(num, num). " +
						"    COND(d = (c, 3), q(0), COND(d = q(0), (c, 3), COND(fst(d) ∈ {c} ∪ V, «left map»(d), τ(d))))"},
					{Name: "joined walk", Text: "λi:num. " +
						"    COND(i = 0, (c, 0), COND(i ≤ l, p(i), COND(i = l + 1, (c, 2), q(i - (l + 1)))))"},
					{Name: "pivot labels", Text: "λk:num. λj:num. λi:num. " +
						"    COND(i = 0, x(0), COND(i = 1, k, COND(i = 2, x(l + 1), COND(i = 3, j, 0))))"},
					{Name: "tables", Text: "λv:num. λz:(num → num). COND(v = c, G(z), COND(v ∈ V, f(v, z), g(v, z)))"},
					{Name: "left value", Text: "λF:(num → (num → num) → int). λk:num. " +
						"    disk_boundary_value(V, σ, 1 + l, p, h, F, λi:num. COND(i = 0, k, x(i)))"},
					{Name: "right value", Text: "λF:(num → (num → num) → int). λj:num. " +
						"    disk_boundary_value(W, τ, 1 + r, q, h, F, λi:num. COND(i = 0, j, x(l + 1 + i)))"},
				},
			},
				func(
					a *Argument,
					c, l, r, h *Expr[Nat],
					V, W *Expr[Set[Nat]],
					σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
					p, q *Arrow[Nat, Prod[Nat, Nat]],
					G *Arrow[Fun[Nat, Nat], Int],
					f, g *Arrow2[Nat, Fun[Nat, Nat], Int],
					x *Arrow[Nat, Nat],
					leftMap, leftDisk, leftInjective, leftOpen, rightMap, rightDisk, rightInjective, rightOpen Fact,
					apart, pivotOffLeft, pivotOffRight, small Fact,
				) {
					tables := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«tables»")
					joined := a.Have(
						"under the assembled tables, the joined disk's value is the double sum of the pivot's join",
						"disk_boundary_value({c} ∪ V ∪ W, «joined map», l + r + 2, «joined walk», h, «tables», x) = "+
							"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} «tables»(c, «pivot labels»(k, j)) * «left value»(«tables», k)) * "+
							"«right value»(«tables», j)",
						By(
							leftMap,
							leftDisk,
							leftInjective,
							leftOpen,
							rightMap,
							rightDisk,
							rightInjective,
							rightOpen,
							apart,
							pivotOffLeft,
							pivotOffRight,
							small,
							At(disk_value.PivotDiskValue, c, l, r, h, V, W, σ, τ, p, q, tables, x)))
					onLeft := a.Have(
						"on the left disk the assembled tables are f",
						"∀v:num. ∀z:(num → num). v ∈ V ⇒ «tables»(v, z) = f(v, z)",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("v")
							sub.FixAs[Fun[Nat, Nat]]("z")
							onDisk := sub.Assume()
							offPivot := sub.Have(
								"v is not the pivot",
								"v ≠ c",
								BySets(onDisk, pivotOffLeft))
							sub.Show(
								"so the tables read f at v",
								By(offPivot, onDisk))
						}))
					onRight := a.Have(
						"on the right disk they are g",
						"∀v:num. ∀z:(num → num). v ∈ W ⇒ «tables»(v, z) = g(v, z)",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("v")
							sub.FixAs[Fun[Nat, Nat]]("z")
							onDisk := sub.Assume()
							offOthers := sub.Have(
								"v is neither the pivot nor a vertex of the left disk",
								"v ≠ c ∧ v ∉ V",
								BySets(onDisk, pivotOffRight, apart))
							sub.Show(
								"so the tables read g at v",
								By(offOthers, onDisk))
						}))
					leftValues := a.Have(
						"so the left disk's values are its values under f",
						"∀k:num. «left value»(«tables», k) = «left value»(f, k)",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("k")
							labels := sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, x(i))")
							sub.Show(
								"the value reads the tables only at the vertices of V",
								By(
									onLeft,
									disk_value.DiskBoundaryValueCongruence.At(
										V, σ, sub.TermAs[Nat]("1 + l"), h, p, tables, f, labels, labels)))
						}))
					rightValues := a.Have(
						"and the right disk's values are its values under g",
						"∀j:num. «right value»(«tables», j) = «right value»(g, j)",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("j")
							labels := sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, j, x(l + 1 + i))")
							sub.Show(
								"the value reads the tables only at the vertices of W",
								By(
									onRight,
									disk_value.DiskBoundaryValueCongruence.At(
										W, τ, sub.TermAs[Nat]("1 + r"), h, q, tables, g, labels, labels)))
						}))
					innerSums := a.Have(
						"at the pivot the tables are G, so the sums over k are those under G and f",
						"∀j:num. "+
							"    Σ_{k<2 ^ h} «tables»(c, «pivot labels»(k, j)) * «left value»(«tables», k) = "+
							"    Σ_{k<2 ^ h} G(«pivot labels»(k, j)) * «left value»(f, k)",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("j")
							termwise := sub.Have(
								"term by term, the tables read G at the pivot and f on V",
								"∀k:num. "+
									"    «tables»(c, «pivot labels»(k, j)) * «left value»(«tables», k) = "+
									"    G(«pivot labels»(k, j)) * «left value»(f, k)",
								sub.ForEach(func(k *Expr[Nat]) Action { return By(leftValues.At(k)) }))
							sub.Show(
								"so the sums agree",
								By(
									termwise,
									int_sum.Congruence.At(
										a.TermAs[Set[Nat]]("{k:num | k < 2 ^ h}"),
										sub.TermAs[Fun[Nat, Int]]("λk:num. «tables»(c, «pivot labels»(k, j)) * «left value»(«tables», k)"),
										sub.TermAs[Fun[Nat, Int]]("λk:num. G(«pivot labels»(k, j)) * «left value»(f, k)"))))
						}))
					termwise := a.Have(
						"so each term of the sum over j is the term under G, f and g",
						"∀j:num. "+
							"    (Σ_{k<2 ^ h} «tables»(c, «pivot labels»(k, j)) * «left value»(«tables», k)) * "+
							"    «right value»(«tables», j) = "+
							"    (Σ_{k<2 ^ h} G(«pivot labels»(k, j)) * «left value»(f, k)) * «right value»(g, j)",
						a.ForEach(func(j *Expr[Nat]) Action { return By(innerSums.At(j), rightValues.At(j)) }))
					sums := a.Have(
						"hence the sums over j agree",
						"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} «tables»(c, «pivot labels»(k, j)) * «left value»(«tables», k)) * "+
							"«right value»(«tables», j) = "+
							"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} G(«pivot labels»(k, j)) * «left value»(f, k)) * «right value»(g, j)",
						By(
							termwise,
							int_sum.Congruence.At(
								a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}"),
								a.TermAs[Fun[Nat, Int]](
									"λj:num. "+
										"    (Σ_{k<2 ^ h} «tables»(c, «pivot labels»(k, j)) * «left value»(«tables», k)) * "+
										"    «right value»(«tables», j)"),
								a.TermAs[Fun[Nat, Int]](
									"λj:num. (Σ_{k<2 ^ h} G(«pivot labels»(k, j)) * «left value»(f, k)) * «right value»(g, j)"))))
					a.Show(
						"so the joined disk's value under the assembled tables is the double sum under G, f and g",
						By(joined, sums))
				})
			// The joined disk's vertices are the pivot and the two children's; its
			// exponent budget is the pivot's A plus the budgets H and K of the children.
			composeVertexBudgets := ctx.Lemma(Statement{
				Binders: "∀c A:num. ∀V W:set(num). ∀H K:(num → num).",
				Hypotheses: []string{
					"finite(V)",
					"finite(W)",
					"V ∩ W = ∅",
					"c ∉ V",
					"c ∉ W",
				},
				Conclusion: "card({c} ∪ V ∪ W) = 1 + card(V) + card(W) ∧ " +
					"Σ_{v∈{c} ∪ V ∪ W} «budget»(v) = A + sum(V, H) + sum(W, K)",
				Abbrev: Abbrev{
					{Name: "budget", Text: "λv:num. COND(v = c, A, COND(v ∈ V, H(v), K(v)))"},
				},
			},
				func(
					a *Argument,
					c, A *Expr[Nat],
					V, W *Expr[Set[Nat]],
					H, K *Arrow[Nat, Nat],
					finiteV, finiteW, apart, pivotOffV, pivotOffW Fact,
				) {
					pivot := a.TermAs[Set[Nat]]("{c}")
					budget := a.TermAs[Fun[Nat, Nat]]("«budget»")
					pieces := a.Have(
						"the pivot and V are finite, and the three pieces are pairwise disjoint",
						"finite({c} ∪ V) ∧ finite({c}) ∧ {c} ∩ V = ∅ ∧ ({c} ∪ V) ∩ W = ∅",
						BySets(finiteV, apart, pivotOffV, pivotOffW, finite_set.FiniteUnion, finite_set.FiniteSing))
					sizes := a.Have(
						"the size of a disjoint union is the sum of the sizes",
						"card({c} ∪ V) = card({c}) + card(V) ∧ card({c} ∪ V ∪ W) = card({c} ∪ V) + card(W)",
						By(
							pieces,
							finiteV,
							finiteW,
							At(cardinality.CardUnion.Inst[Nat](), pivot, V),
							At(cardinality.CardUnion.Inst[Nat](), a.TermAs[Set[Nat]]("{c} ∪ V"), W)))
					size := a.Have(
						"so the union has 1 + card(V) + card(W) elements",
						"card({c} ∪ V ∪ W) = 1 + card(V) + card(W)",
						By(cardinality.CardSing, sizes))
					disjoint := a.Have(
						"the pieces are disjoint",
						"disjoint({c}, V) ∧ disjoint({c} ∪ V, W)",
						BySets(pieces))
					split := a.Have(
						"the sum over the union splits over the pieces",
						"Σ_{v∈{c} ∪ V ∪ W} «budget»(v) = Σ_{v∈{c} ∪ V} «budget»(v) + (Σ_{v∈W} «budget»(v)) ∧ "+
							"Σ_{v∈{c} ∪ V} «budget»(v) = Σ_{v∈{c}} «budget»(v) + Σ_{v∈V} «budget»(v)",
						By(
							pieces,
							finiteV,
							finiteW,
							disjoint,
							At(nat_sum.Union.Inst[Nat](), a.TermAs[Set[Nat]]("{c} ∪ V"), W, budget),
							At(nat_sum.Union.Inst[Nat](), pivot, V, budget)))
					onV := a.Have(
						"on V the budget is H",
						"∀v:num. v ∈ V ⇒ «budget»(v) = H(v)",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("v")
							inV := sub.Assume()
							offPivot := sub.Have(
								"v is not the pivot",
								"v ≠ c",
								BySets(inV, pivotOffV))
							sub.Show(
								"so the budget reads H at v",
								By(offPivot, inV))
						}))
					sumV := a.Have(
						"so its sum over V is that of H",
						"Σ_{v∈V} «budget»(v) = sum(V, H)",
						By(onV, At(nat_sum.Congruence.Inst[Nat](), V, budget, H)))
					onW := a.Have(
						"on W the budget is K",
						"∀v:num. v ∈ W ⇒ «budget»(v) = K(v)",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("v")
							inW := sub.Assume()
							offOthers := sub.Have(
								"v is neither the pivot nor in V",
								"v ≠ c ∧ v ∉ V",
								BySets(inW, pivotOffW, apart))
							sub.Show(
								"so the budget reads K at v",
								By(offOthers, inW))
						}))
					sumW := a.Have(
						"so its sum over W is that of K",
						"Σ_{v∈W} «budget»(v) = sum(W, K)",
						By(onW, At(nat_sum.Congruence.Inst[Nat](), W, budget, K)))
					atPivot := a.Have(
						"its sum over the pivot alone is A",
						"Σ_{v∈{c}} «budget»(v) = A",
						Unfold(nat_sum.NatSumDef),
						By(
							At(
								monoidal.Sing.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								a.TermAs[Op[Nat]]("+"),
								budget,
								c),
							nat_sum.MonoidalNatAdd))
					a.Show(
						"so the union has 1 + card(V) + card(W) vertices and budget A + sum(V, H) + sum(W, K)",
						ByArith(size, sumV, sumW, atPivot, split))
				})
			// The assembled tables are bounded vertex by vertex by the assembled
			// budget: G at the pivot by 2^A, f on V by 2^H and g on W by 2^K.
			composeLocalBounds := ctx.Lemma(Statement{
				Binders: "∀c A:num. " +
					"∀V W:set(num). " +
					"∀H K:(num → num). " +
					"∀G:((num → num) → int). " +
					"∀f g:(num → (num → num) → int). " +
					"∀v:num. " +
					"∀z:(num → num).",
				Hypotheses: []string{
					"∀z:(num → num). |G(z)| ≤ 2 ^ A",
					"∀v:num. ∀z:(num → num). v ∈ V ⇒ |f(v, z)| ≤ 2 ^ H(v)",
					"∀v:num. ∀z:(num → num). v ∈ W ⇒ |g(v, z)| ≤ 2 ^ K(v)",
					"v ∈ {c} ∪ V ∪ W",
				},
				Conclusion: "|COND(v = c, G(z), COND(v ∈ V, f(v, z), g(v, z)))| ≤ " +
					"2 ^ COND(v = c, A, COND(v ∈ V, H(v), K(v)))",
			},
				func(
					a *Argument,
					c, A *Expr[Nat],
					V, W *Expr[Set[Nat]],
					H, K *Arrow[Nat, Nat],
					G *Arrow[Fun[Nat, Nat], Int],
					f, g *Arrow2[Nat, Fun[Nat, Nat], Int],
					pivotBound, leftBound, rightBound Fact,
					v *Expr[Nat],
					z *Arrow[Nat, Nat],
					onJoined Fact,
				) {
					offPivot := a.Unless(
						a.TermAs[Bool]("v = c"),
						"at the pivot the table is G, bounded by 2^A",
						Given(func(b *Argument, atPivot Fact) {
							b.Show(
								"G is bounded by 2^A",
								By(Normalized, atPivot, pivotBound))
						}))
					offLeft := a.Unless(
						a.TermAs[Bool]("v ∈ V"),
						"on V the table is f, bounded by 2^H(v)",
						Given(func(b *Argument, inV Fact) {
							b.Show(
								"f is bounded by 2^H(v) on V",
								By(offPivot, inV, leftBound.At(v, z)))
						}))
					inW := a.Have(
						"otherwise v lies in W",
						"v ∈ W",
						BySets(offPivot, offLeft, onJoined))
					a.Show(
						"where the table is g, bounded by 2^K(v)",
						By(offPivot, offLeft, inW, rightBound.At(v, z)))
				})

			// Recursion on interval length keeps the incoming kernel as a boundary label.
			// A zero-terminal interval contracts its exterior-independent value against
			// that kernel. The root starts with the identity kernel.
			zeroTerminalDisk := ctx.Lemma(Statement{
				Binders: "∀a b s h B H:num. " +
					"∀K:(num → num → int). " +
					"∀Z:(prod(num, num) → num → (num → num) → int).",
				Hypotheses: []string{
					"a < b",
					"«count»(a, b) = 0",
					"∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |K(z, j)| ≤ 2 ^ H",
					"∀j:num. j < 2 ^ h ⇒ |Z((a, b), j, λi:num. 0)| ≤ 2 ^ (B * (b - a - 1))",
					"∀j:num. ∀x:(num → num). j < 2 ^ h ⇒ Z((a, b), j, x) = Z((a, b), j, λi:num. 0)",
				},
				Conclusion: "«realized»(a, b, H, B, K)",
			},
				func(
					arg *Argument,
					a, b, s, h, B, H *Expr[Nat],
					K *Arrow2[Nat, Nat, Int],
					Z *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]],
					ordered, noTerminals, rows, bounded, independent Fact,
				) {
					vertex := arg.TermAs[Nat]("2 * b + 1")
					applied := arg.Have(
						"K applied to the interval's values at the zero labelling is bounded by 2^(H + B(b - a - 1))",
						"∀z:num. z < 2 ^ h ⇒ |Σ_{j<2 ^ h} K(z, j) * Z((a, b), j, λi:num. 0)| ≤ 2 ^ (H + B * (b - a - 1))",
						By(
							rows,
							bounded,
							At(
								int_bounds.RowKernelApply,
								h,
								H,
								arg.TermAs[Nat]("B * (b - a - 1)"),
								K,
								arg.TermAs[Fun[Nat, Int]]("λj:num. Z((a, b), j, λi:num. 0)"))))
					f, table := arg.ObtainAs[Fun2[Nat, Fun[Nat, Nat], Int]](
						"a one-vertex disk at the code 2b + 1 realizes that function of its label",
						"∃f:(num → (num → num) → int). "+
							"    (∀y:(num → num). |f(2 * b + 1, y)| ≤ 2 ^ (H + B * (b - a - 1))) ∧ "+
							"    (∀x:(num → num). "+
							"        x(0) < 2 ^ h ⇒ "+
							"        disk_boundary_value({2 * b + 1}, "+
							"            λd:prod(num, num). d, "+
							"            1, "+
							"            λi:num. (2 * b + 1, i), "+
							"            h, "+
							"            f, "+
							"            x) = "+
							"        Σ_{j<2 ^ h} K(x(0), j) * Z((a, b), j, λi:num. 0))",
						By(
							applied,
							At(
								disk_value.OneVertexDiskTable,
								vertex,
								h,
								arg.TermAs[Nat]("H + B * (b - a - 1)"),
								arg.TermAs[Fun[Nat, Int]]("λz:num. Σ_{j<2 ^ h} K(z, j) * Z((a, b), j, λi:num. 0)"))))
					onePort := arg.Have(
						"with no terminal inside, the interval has one marked port",
						"1 + «count»(a, b) = 1",
						ByArith(noTerminals))
					oneVertexDisk := disk_value.OneVertexDisk.At(vertex, arg.TermAs[Nat]("1"))
					arg.Show(
						"the one-vertex disk at 2b + 1 with this table realizes the interval",
						Witness(arg.TermAs[Set[Nat]]("{2 * b + 1}")),
						Witness(arg.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d")),
						Witness(arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (2 * b + 1, i)")),
						Witness(arg.TermAs[Fun[Nat, Nat]]("λv:num. H + B * (b - a - 1)")),
						Witness(f),
						SplitConjAll(
							Case(
								"its code 2b + 1 is a code of the interval",
								Derive(func(sub *Argument) {
									index := sub.Have(
										"b is an index of the interval with code 2b + 1",
										"∃i:num. a < i ∧ (i < b ∧ 2 * b + 1 = 2 * i ∨ (i ≤ b ∧ 2 * b + 1 = 2 * i + 1))",
										Witness(b),
										ByArith(ordered))
									sub.Show(
										"so 2b + 1 is a code of the interval",
										BySets(index))
								})),
							Case(
								"a single vertex is within the size bound",
								ByArith(cardinality.CardSing)),
							Case(
								"the identity is a port map on the vertex",
								By(oneVertexDisk)),
							Case(
								"its one marked port bounds a disk",
								By(onePort, oneVertexDisk)),
							Case(
								"its one marked port is visited once",
								By(onePort, oneVertexDisk)),
							Case(
								"its one marked port is open",
								By(onePort, oneVertexDisk)),
							Case(
								"its budget is H + B(b - a - 1)",
								Unfold(nat_sum.NatSumDef),
								ByArith(
									At(
										monoidal.Sing.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
										arg.TermAs[Op[Nat]]("+"),
										arg.TermAs[Fun[Nat, Nat]]("λi:num. H + B * (b - a - 1)"),
										vertex),
									nat_sum.MonoidalNatAdd)),
							Case(
								"its table is bounded by its budget",
								Derive(func(sub *Argument) {
									sub.FixAs[Nat]("v")
									sub.FixAs[Fun[Nat, Nat]]("y")
									onVertex := sub.Assume()
									sub.Show(
										"the vertex is 2b + 1, where the table is bounded by 2^(H + B(b - a - 1))",
										BySets(onVertex, table))
								})),
							Case(
								"its value is K applied to the interval's values",
								Derive(func(sub *Argument) {
									sub.FixAs[Nat]("z")
									x := sub.FixAs[Fun[Nat, Nat]]("x")
									labels := sub.Assume()
									port := sub.Have(
										"its one port reads the incoming label z",
										"COND(0 = 0, z, x(a + 0)) = z",
										ByArith())
									value := sub.Have(
										"so its value is K applied at z to the values at the zero labelling",
										"disk_boundary_value({2 * b + 1}, "+
											"    λd:prod(num, num). d, "+
											"    1, "+
											"    λi:num. (2 * b + 1, i), "+
											"    h, "+
											"    f, "+
											"    λi:num. COND(i = 0, z, x(a + i))) = "+
											"Σ_{j<2 ^ h} K(z, j) * Z((a, b), j, λi:num. 0)",
										By(port, labels, table))
									termwise := sub.Have(
										"the interval's values do not depend on the labelling",
										"∀j:num. j < 2 ^ h ⇒ K(z, j) * Z((a, b), j, λi:num. 0) = K(z, j) * Z((a, b), j, x)",
										Derive(func(inner *Argument) {
											j := inner.FixAs[Nat]("j")
											label := inner.Assume()
											inner.Show(
												"Z is independent of the labelling",
												By(Normalized, label, independent.At(j, x)))
										}))
									sums := sub.Have(
										"so K applied to them is the same at x",
										"Σ_{j<2 ^ h} K(z, j) * Z((a, b), j, λi:num. 0) = Σ_{j<2 ^ h} K(z, j) * Z((a, b), j, x)",
										BySets(
											termwise,
											int_sum.Congruence.At(
												sub.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}"),
												sub.TermAs[Fun[Nat, Int]]("λj:num. K(z, j) * Z((a, b), j, λi:num. 0)"),
												sub.TermAs[Fun[Nat, Int]]("λj:num. K(z, j) * Z((a, b), j, x)"))))
									sub.Show(
										"so the disk's value is K applied at z to the values at x",
										By(onePort, value, sums))
								}))))
				})
			// A pivot with no terminal past it keeps no vertex: the disk of the child
			// (a, c), realized against the composite kernel K · R, realizes (a, b)
			// against K, since the values on (a, b) are R applied to those on (a, c).
			eliminateInactivePivot := ctx.Lemma(Statement{
				Binders: "∀a c b s h B H:num. " +
					"∀K R:(num → num → int). " +
					"∀Z:(prod(num, num) → num → (num → num) → int).",
				Hypotheses: []string{
					"a < c",
					"c < b",
					"«count»(a, c) = «count»(a, b)",
					"∀j:num. ∀x:(num → num). " +
						"    j < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ " +
						"    Z((a, b), j, x) = Σ_{i<2 ^ h} R(j, i) * Z((a, c), i, x)",
					"«realized»(a, c, H + B * (b - c), B, λz:num. λj:num. Σ_{i<2 ^ h} K(z, i) * R(i, j))",
				},
				Conclusion: "«realized»(a, b, H, B, K)",
			},
				func(
					arg *Argument,
					a, c, b, s, h, B, H *Expr[Nat],
					K, R *Arrow2[Nat, Nat, Int],
					Z *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]],
					below, above, noTerminals, recurrence, child Fact,
				) {
					V, σ, p, E, f, disk := arg.Unpack5As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun[Nat, Nat], Fun2[Nat, Fun[Nat, Nat], Int]](
						child, "V", "σ", "p", "E", "f")
					lengths := arg.Have(
						"the lengths of (a, c) and of (c, b] add up to the length of (a, b)",
						"b - c + (c - a - 1) = b - a - 1",
						ByArith(below, above))
					budget := arg.Have(
						"so the child's budget is the budget of (a, b)",
						"H + B * (b - c) + B * (c - a - 1) = H + B * (b - a - 1)",
						ByArith(lengths))
					codes := arg.Have(
						"the codes of (a, c) are codes of (a, b)",
						"«vertex codes»(a, c) ⊆ «vertex codes»(a, b)",
						By(below, above, At(childIntervalVertexSubset, a, c, b)))
					arg.Show(
						"the child's disk realizes (a, b)",
						Witness(V),
						Witness(σ),
						Witness(p),
						Witness(E),
						Witness(f),
						SplitConjAll(
							Case(
								"its vertex codes are codes of (a, b)",
								BySets(disk, codes)),
							Case(
								"(a, c) and (a, b) hold the same terminals, so its size bound is that of (a, b)",
								By(noTerminals, disk)),
							Case(
								"its map is a port map",
								By(disk)),
							Case(
								"its walk bounds a disk with the ports of (a, b)",
								By(noTerminals, disk)),
							Case(
								"its walk visits each of them once",
								By(noTerminals, disk)),
							Case(
								"and they are open",
								By(noTerminals, disk)),
							Case(
								"its budget is that of (a, b)",
								By(budget, disk)),
							Case(
								"its table is bounded by its budget",
								By(disk)),
							Case(
								"its value is K applied to the values on (a, b)",
								Derive(func(sub *Argument) {
									z := sub.FixAs[Nat]("z")
									sub.FixAs[Fun[Nat, Nat]]("x")
									labels := sub.Assume()
									stepped := sub.Have(
										"the values on (a, b) are R applied to those on (a, c)",
										"∀j:num. j < 2 ^ h ⇒ Z((a, b), j, x) = Σ_{i<2 ^ h} R(j, i) * Z((a, c), i, x)",
										Derive(func(inner *Argument) {
											inner.FixAs[Nat]("j")
											label := inner.Assume()
											inner.Show(
												"by the recurrence at j",
												By(label, labels, recurrence))
										}))
									composed := sub.Have(
										"so K applied to them is K · R applied to the values on (a, c)",
										"Σ_{j<2 ^ h} K(z, j) * Z((a, b), j, x) = "+
											"Σ_{j<2 ^ h} (Σ_{i<2 ^ h} K(z, i) * R(i, j)) * Z((a, c), j, x)",
										By(
											stepped,
											At(
												int_bounds.RowKernelProductApply,
												h,
												z,
												K,
												R,
												sub.TermAs[Fun[Nat, Int]]("λj:num. Z((a, b), j, x)"),
												sub.TermAs[Fun[Nat, Int]]("λj:num. Z((a, c), j, x)"))))
									childValue := sub.Have(
										"which is the child disk's value",
										"disk_boundary_value(V, σ, 1 + «count»(a, c), p, h, f, λi:num. COND(i = 0, z, x(a + i))) = "+
											"Σ_{j<2 ^ h} (Σ_{i<2 ^ h} K(z, i) * R(i, j)) * Z((a, c), j, x)",
										By(labels, disk))
									sub.Show(
										"and so the value of the disk with the ports of (a, b)",
										By(noTerminals, composed, childValue))
								}))))
				})
			// Sets inside two disjoint parts A and B of C, with a point p of C in
			// neither part, are disjoint, miss p, and lie in C together with p.
			separateChildrenAndPivot := ctx.Lemma(Statement{
				Binders: "∀A B C V W:set(num). ∀p:num.",
				Hypotheses: []string{
					"A ⊆ C",
					"B ⊆ C",
					"A ∩ B = ∅",
					"p ∈ C",
					"p ∉ A",
					"p ∉ B",
					"V ⊆ A",
					"W ⊆ B",
				},
				Conclusion: "V ∩ W = ∅ ∧ p ∉ V ∧ p ∉ W ∧ {p} ∪ V ∪ W ⊆ C",
			},
				func(
					a *Argument,
					A, B, C, V, W *Expr[Set[Nat]],
					p *Expr[Nat],
					leftInside, rightInside, apart, pivotInside, pivotOffLeft, pivotOffRight, leftPart, rightPart Fact,
				) {
					a.Show(
						"V and W lie in the disjoint parts A and B, which miss p and lie in C",
						BySets(
							leftInside,
							rightInside,
							apart,
							pivotInside,
							pivotOffLeft,
							pivotOffRight,
							leftPart,
							rightPart))
				})
			// The disk of an interval (a, b) reads the incoming label z at its port 0
			// and the terminal label x(a + i) at its port i: all lie in the alphabet.
			intervalLabelsInAlphabet := ctx.Lemma(Statement{
				Binders: "∀a b s h z:num. ∀x:(num → num). ∀i:num.",
				Hypotheses: []string{
					"z < 2 ^ h",
					"∀i:num. i < s ⇒ x(i) < 2 ^ h",
					"i < 1 + «count»(a, b)",
				},
				Conclusion: "COND(i = 0, z, x(a + i)) < 2 ^ h",
			},
				func(
					arg *Argument,
					a, b, s, h, z *Expr[Nat],
					x *Arrow[Nat, Nat],
					incoming, outer Fact,
					i *Expr[Nat],
					onWalk Fact,
				) {
					pastFirst := arg.Unless(
						arg.TermAs[Bool]("i = 0"),
						"port 0 reads the incoming label z",
						Given(func(side *Argument, first Fact) {
							side.Show(
								"z is below 2^h",
								By(first, incoming))
						}))
					inside := arg.Have(
						"any other port reads a terminal of the interval",
						"a + i < s",
						ByArith(pastFirst, onWalk))
					arg.Show(
						"whose label is below 2^h",
						By(pastFirst, inside, outer.At(arg.TermAs[Nat]("a + i"))))
				})
			// With the pivot c at port l + 1 of the parent, each child's boundary word is
			// the parent's read in the child's coordinates, the joint label replacing z.
			childLabelCoordinates := ctx.Lemma(Statement{
				Binders: "∀a c l z k j:num. ∀x:(num → num).",
				Hypotheses: []string{
					"a + (l + 1) = c",
				},
				Conclusion: "COND(0 = 0, z, x(a + 0)) = z ∧ " +
					"COND(l + 1 = 0, z, x(a + (l + 1))) = x(c) ∧ " +
					"(∀i:num. COND(i = 0, k, COND(i = 0, z, x(a + i))) = COND(i = 0, k, x(a + i))) ∧ " +
					"(∀i:num. COND(i = 0, j, COND(l + 1 + i = 0, z, x(a + (l + 1 + i)))) = COND(i = 0, j, x(c + i)))",
			},
				func(arg *Argument, a, c, l, z, k, j *Expr[Nat], x *Arrow[Nat, Nat], pivotPosition Fact) {
					arg.Show(
						"read the labels of each child in the coordinates of the parent",
						SplitConjAll(
							Case(
								"the parent's port 0 reads z",
								ByArith()),
							Case(
								"the parent's port l + 1 sits at the pivot c",
								ByArith(pivotPosition)),
							Case(
								"the left child reads k at its joint and the parent's labels elsewhere",
								Derive(func(sub *Argument) {
									sub.FixAs[Nat]("i")
									pastJoint := sub.Unless(
										sub.TermAs[Bool]("i = 0"),
										"the joint reads k",
										Given(func(side *Argument, joint Fact) {
											side.Show(
												"both read k",
												ByArith(joint))
										}))
									sub.Show(
										"past the joint the port is not port 0 of the parent",
										ByArith(pastJoint))
								})),
							Case(
								"the right child reads j at its joint and the labels past c elsewhere",
								Derive(func(sub *Argument) {
									sub.FixAs[Nat]("i")
									pastJoint := sub.Unless(
										sub.TermAs[Bool]("i = 0"),
										"the joint reads j",
										Given(func(side *Argument, joint Fact) {
											side.Show(
												"both read j",
												ByArith(joint, pivotPosition))
										}))
									sub.Show(
										"past the joint a + (l + 1 + i) is c + i",
										ByArith(pastJoint, pivotPosition))
								}))))
				})
			// A kernel folded between two columns is unchanged when the kernel and the
			// columns are replaced by ones agreeing with them on the labels below 2^h,
			// each column written as the left factor of its sum's terms.
			kernelFoldCongruence := ctx.Lemma(Statement{
				Binders: "∀h:num. ∀L M R S:(num → int). ∀G F:(num → num → int).",
				Hypotheses: []string{
					"∀k:num. k < 2 ^ h ⇒ L(k) = M(k)",
					"∀j:num. j < 2 ^ h ⇒ R(j) = S(j)",
					"∀k j:num. k < 2 ^ h ∧ j < 2 ^ h ⇒ G(k, j) = F(k, j)",
				},
				Conclusion: "Σ_{j<2 ^ h} (Σ_{k<2 ^ h} G(k, j) * L(k)) * R(j) = " +
					"Σ_{j<2 ^ h} S(j) * Σ_{k<2 ^ h} M(k) * F(k, j)",
			},
				func(
					a *Argument,
					h *Expr[Nat],
					L, M, R, S *Arrow[Nat, Int],
					G, F *Arrow2[Nat, Nat, Int],
					sameLeft, sameRight, sameKernel Fact,
				) {
					labels := a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}")
					termwise := a.Have(
						"at each label j the inner sums agree, and so do the right factors",
						"∀j:num. j < 2 ^ h ⇒ (Σ_{k<2 ^ h} G(k, j) * L(k)) * R(j) = S(j) * Σ_{k<2 ^ h} M(k) * F(k, j)",
						Derive(func(sub *Argument) {
							j := sub.FixAs[Nat]("j")
							label := sub.Assume()
							inner := sub.Have(
								"the terms of the inner sums agree",
								"∀k:num. k < 2 ^ h ⇒ G(k, j) * L(k) = M(k) * F(k, j)",
								Derive(func(c *Argument) {
									k := c.FixAs[Nat]("k")
									innerLabel := c.Assume()
									c.Show(
										"G and L agree with F and M below 2^h",
										By(
											label,
											innerLabel,
											sameLeft.At(k),
											sameKernel.At(k, j),
											int_ring.MulSym.At(c.TermAs[Int]("F(k, j)"), c.TermAs[Int]("M(k)"))))
								}))
							innerSums := sub.Have(
								"so the inner sums agree",
								"Σ_{k<2 ^ h} G(k, j) * L(k) = Σ_{k<2 ^ h} M(k) * F(k, j)",
								BySets(
									inner,
									int_sum.Congruence.At(
										labels,
										sub.TermAs[Fun[Nat, Int]]("λk:num. G(k, j) * L(k)"),
										sub.TermAs[Fun[Nat, Int]]("λk:num. M(k) * F(k, j)"))))
							sub.Show(
								"and R agrees with S at j",
								By(
									innerSums,
									label,
									sameRight.At(j),
									int_ring.MulSym.At(sub.TermAs[Int]("Σ_{k<2 ^ h} M(k) * F(k, j)"), sub.TermAs[Int]("S(j)"))))
						}))
					a.Show(
						"hence the outer sums agree",
						BySets(
							termwise,
							int_sum.Congruence.At(
								labels,
								a.TermAs[Fun[Nat, Int]]("λj:num. (Σ_{k<2 ^ h} G(k, j) * L(k)) * R(j)"),
								a.TermAs[Fun[Nat, Int]]("λj:num. S(j) * Σ_{k<2 ^ h} M(k) * F(k, j)"))))
				})
			// A child disk realizing its interval (l, r) against the identity kernel, read
			// at a joint label k in the alphabet with labels that agree past the joint
			// with x shifted by l, takes the value of (l, r) at k.
			childValueAtJoint := ctx.Lemma(Statement{
				Binders: "∀V:set(num). " +
					"∀σ:(prod(num, num) → prod(num, num)). " +
					"∀n h:num. " +
					"∀p:(num → prod(num, num)). " +
					"∀f:(num → (num → num) → int). " +
					"∀Z:(prod(num, num) → num → (num → num) → int). " +
					"∀s l r k:num. " +
					"∀x y:(num → num).",
				Hypotheses: []string{
					"∀z:num. ∀w:(num → num). " +
						"    z < 2 ^ h ∧ (∀i:num. i < s ⇒ w(i) < 2 ^ h) ⇒ " +
						"    disk_boundary_value(V, σ, n, p, h, f, λi:num. COND(i = 0, z, w(l + i))) = " +
						"    Σ_{j<2 ^ h} COND(j = z, int_of_num(1), 0) * Z((l, r), j, w)",
					"∀i:num. i < s ⇒ x(i) < 2 ^ h",
					"k < 2 ^ h",
					"∀i:num. COND(i = 0, k, y(i)) = COND(i = 0, k, x(l + i))",
				},
				Conclusion: "disk_boundary_value(V, σ, n, p, h, f, λi:num. COND(i = 0, k, y(i))) = Z((l, r), k, x)",
			},
				func(
					arg *Argument,
					V *Expr[Set[Nat]],
					σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
					n, h *Expr[Nat],
					p *Arrow[Nat, Prod[Nat, Nat]],
					f *Arrow2[Nat, Fun[Nat, Nat], Int],
					Z *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]],
					s, l, r, k *Expr[Nat],
					x, y *Arrow[Nat, Nat],
					realizes, inAlphabet, label, relabelled Fact,
				) {
					congruent := arg.Have(
						"the labels agree with x shifted by l, so the value is the value at k and x",
						"disk_boundary_value(V, σ, n, p, h, f, λi:num. COND(i = 0, k, y(i))) = "+
							"disk_boundary_value(V, σ, n, p, h, f, λi:num. COND(i = 0, k, x(l + i)))",
						By(
							relabelled,
							disk_value.DiskBoundaryValueCongruence.At(
								V,
								σ,
								n,
								h,
								p,
								f,
								f,
								arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, y(i))"),
								arg.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, x(l + i))"))))
					arg.Show(
						"which the child realizes against the identity kernel, reading the value of (l, r) at k",
						By(
							label,
							inAlphabet,
							congruent,
							realizes.At(k, x),
							int_bounds.RowKernelIdentityApply.At(h, k, arg.TermAs[Fun[Nat, Int]]("λi:num. Z((l, r), i, x)"))))
				})
			// An active pivot c, a terminal inside (a, b), joins the disks of the two
			// children, each realized against the identity kernel, at a one-vertex disk
			// with code 2c whose table applies the incoming kernel K to the pivot table A:
			// the joined disk realizes (a, b) against K, by the recurrence for Z.
			attachActivePivot := ctx.Lemma(Statement{
				Binders: "∀a c b s h B H:num. " +
					"∀K:(num → num → int). " +
					"∀Z:(prod(num, num) → num → (num → num) → int). " +
					"∀A:(num → num → num → num → int).",
				Hypotheses: []string{
					"a < c",
					"c < b",
					"c < s",
					"∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |K(z, j)| ≤ 2 ^ H",
					"∀u k j y:num. u < 2 ^ h ∧ k < 2 ^ h ∧ j < 2 ^ h ⇒ |A(u, k, j, y)| ≤ 2 ^ B",
					"∀u:num. ∀x:(num → num). " +
						"    u < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ " +
						"    Z((a, b), u, x) = " +
						"    Σ_{k<2 ^ h} Z((a, c), k, x) * Σ_{j<2 ^ h} Z((c, b), j, x) * A(u, k, j, x(c))",
					"«realized»(a, c, 0, B, λz:num. λj:num. COND(j = z, int_of_num(1), 0))",
					"«realized»(c, b, 0, B, λz:num. λj:num. COND(j = z, int_of_num(1), 0))",
				},
				Conclusion: "«realized»(a, b, H, B, K)",
				Abbrev: Abbrev{
					{Name: "pivot table", Text: "λy:(num → num). " +
						"    COND(y(0) < 2 ^ h ∧ y(1) < 2 ^ h ∧ y(3) < 2 ^ h, " +
						"        Σ_{i<2 ^ h} K(y(0), i) * A(i, y(1), y(3), y(2)), " +
						"        0)"},
					{Name: "left map", Text: "λd:prod(num, num). " +
						"    COND(d = (2 * c, 1), " +
						"        p(0), " +
						"        COND(d = p(0), (2 * c, 1), COND(fst(d) ∈ {2 * c}, (λd:prod(num, num). d)(d), σ(d))))"},
					{Name: "joined map", Text: "λd:prod(num, num). " +
						"    COND(d = (2 * c, 3), " +
						"        q(0), " +
						"        COND(d = q(0), (2 * c, 3), COND(fst(d) ∈ {2 * c} ∪ V, «left map»(d), τ(d))))"},
					{Name: "joined walk", Text: "λi:num. " +
						"    COND(i = 0, " +
						"        (2 * c, 0), " +
						"        COND(i ≤ «count»(a, c), " +
						"            p(i), " +
						"            COND(i = «count»(a, c) + 1, (2 * c, 2), q(i - («count»(a, c) + 1)))))"},
					{Name: "budget", Text: "λv:num. COND(v = 2 * c, H + B, COND(v ∈ V, E(v), F(v)))"},
					{Name: "tables", Text: "λv:num. λy:(num → num). " +
						"    COND(v = 2 * c, «pivot table»(y), COND(v ∈ V, f(v, y), g(v, y)))"},
					{Name: "labels", Text: "λi:num. COND(i = 0, z, x(a + i))"},
					{Name: "pivot labels", Text: "λk:num. λj:num. λi:num. " +
						"    COND(i = 0, " +
						"        «labels»(0), " +
						"        COND(i = 1, k, COND(i = 2, «labels»(«count»(a, c) + 1), COND(i = 3, j, 0))))"},
					{Name: "left value", Text: "λk:num. " +
						"    disk_boundary_value(V, σ, 1 + «count»(a, c), p, h, f, λi:num. COND(i = 0, k, «labels»(i)))"},
					{Name: "right value", Text: "λj:num. " +
						"    disk_boundary_value(W, " +
						"        τ, " +
						"        1 + «count»(c, b), " +
						"        q, " +
						"        h, " +
						"        g, " +
						"        λi:num. COND(i = 0, j, «labels»(«count»(a, c) + 1 + i)))"},
				},
			},
				func(
					arg *Argument,
					a, c, b, s, h, B, H *Expr[Nat],
					K *Arrow2[Nat, Nat, Int],
					Z *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]],
					A *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					below, above, active, kRows, tableBound, recurrence, leftChild, rightChild Fact,
				) {
					V, σ, p, E, f, left := arg.Unpack5As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun[Nat, Nat], Fun2[Nat, Fun[Nat, Nat], Int]](
						leftChild, "V", "σ", "p", "E", "f")
					W, τ, q, F, g, right := arg.Unpack5As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun[Nat, Nat], Fun2[Nat, Fun[Nat, Nat], Int]](
						rightChild, "W", "τ", "q", "F", "g")
					pivotCode := arg.TermAs[Nat]("2 * c")
					leftCount := arg.TermAs[Nat]("«count»(a, c)")
					rightCount := arg.TermAs[Nat]("«count»(c, b)")
					pivotTable := arg.TermAs[Fun[Fun[Nat, Nat], Int]]("«pivot table»")
					labels := arg.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}")
					codes := arg.Have(
						"the children's codes are codes of the parent, apart from each other and from the pivot's code 2c",
						"«vertex codes»(a, c) ⊆ «vertex codes»(a, b) ∧ "+
							"«vertex codes»(c, b) ⊆ «vertex codes»(a, b) ∧ "+
							"«vertex codes»(a, c) ∩ «vertex codes»(c, b) = ∅ ∧ "+
							"2 * c ∈ «vertex codes»(a, b) ∧ "+
							"2 * c ∉ «vertex codes»(a, c) ∧ "+
							"2 * c ∉ «vertex codes»(c, b)",
						By(below, above, At(childIntervalVertexSubset, a, c, b)))
					ranges := arg.Have(
						"the children's vertices have codes of their own intervals, "+
							"and are finitely many as their maps are port maps",
						"V ⊆ «vertex codes»(a, c) ∧ W ⊆ «vertex codes»(c, b) ∧ finite(V) ∧ finite(W)",
						By(left, right, port_map.PortMapOnDef.At(V, σ), port_map.PortMapOnDef.At(W, τ)))
					apart := arg.Have(
						"so the children's vertices and the pivot's code are pairwise apart, all codes of (a, b)",
						"V ∩ W = ∅ ∧ 2 * c ∉ V ∧ 2 * c ∉ W ∧ {2 * c} ∪ V ∪ W ⊆ «vertex codes»(a, b)",
						By(
							codes,
							ranges,
							At(
								separateChildrenAndPivot,
								arg.TermAs[Set[Nat]]("«vertex codes»(a, c)"),
								arg.TermAs[Set[Nat]]("«vertex codes»(c, b)"),
								arg.TermAs[Set[Nat]]("«vertex codes»(a, b)"),
								V,
								W,
								pivotCode)))
					counts := arg.Have(
						"the terminals inside (a, b) are those inside the children and the active pivot",
						"«count»(a, b) = «count»(a, c) + «count»(c, b) + 1",
						By(below, above, active, At(terminalCountAcrossPivot, s, a, c, b)))
					joined := arg.Have(
						"joining the children at the pivot's code gives a disk",
						"port_map_on({2 * c} ∪ V ∪ W, «joined map») ∧ "+
							"port_disk({2 * c} ∪ V ∪ W, «joined map», «count»(a, c) + «count»(c, b) + 2, «joined walk») ∧ "+
							"injective_on({i:num | i < «count»(a, c) + «count»(c, b) + 2}, «joined walk») ∧ "+
							"port_boundary(«count»(a, c) + «count»(c, b) + 2, «joined walk») ⊆ "+
							"port_open({2 * c} ∪ V ∪ W, «joined map»)",
						By(
							left,
							right,
							apart,
							At(disk_value.PivotDiskJoin, pivotCode, leftCount, rightCount, V, W, σ, τ, p, q)))
					ports := arg.Have(
						"so it has the ports of (a, b), the pivot at the port after the left child's",
						"1 + «count»(a, b) = «count»(a, c) + «count»(c, b) + 2 ∧ a + («count»(a, c) + 1) = c",
						ByArith(below, above, active, counts))
					interiors := arg.Have(
						"the interior of (a, b) is the pivot and the children's interiors",
						"b - a - 1 = c - a - 1 + 1 + (b - c - 1)",
						ByArith(below, above))
					pivotBound := arg.Have(
						"the pivot's table is bounded by 2^(H + B)",
						"∀y:(num → num). |«pivot table»(y)| ≤ 2 ^ (H + B)",
						Derive(func(sub *Argument) {
							sub.FixAs[Fun[Nat, Nat]]("y")
							inAlphabet := sub.Assuming(
								sub.TermAs[Bool]("y(0) < 2 ^ h ∧ y(1) < 2 ^ h ∧ y(3) < 2 ^ h"),
								"off the alphabet the table is zero",
								Given(func(side *Argument, outside Fact) {
									side.Show(
										"zero is bounded by 2^(H + B)",
										ByArith(outside))
								}))
							entries := sub.Have(
								"every entry of A it reads is bounded by 2^B",
								"∀i:num. i < 2 ^ h ⇒ |A(i, y(1), y(3), y(2))| ≤ 2 ^ B",
								Derive(func(inner *Argument) {
									inner.FixAs[Nat]("i")
									label := inner.Assume()
									inner.Show(
										"its arguments lie in the alphabet",
										By(label, inAlphabet, tableBound))
								}))
							applied := sub.Have(
								"so K applies to them within 2^(H + B)",
								"|Σ_{i<2 ^ h} K(y(0), i) * A(i, y(1), y(3), y(2))| ≤ 2 ^ (H + B)",
								By(
									entries,
									inAlphabet,
									kRows,
									At(
										int_bounds.RowKernelApply,
										h,
										H,
										B,
										K,
										sub.TermAs[Fun[Nat, Int]]("λi:num. A(i, y(1), y(3), y(2))"),
										sub.TermAs[Nat]("y(0)"))))
							sub.Show(
								"which is the table in the alphabet",
								By(applied, inAlphabet))
						}))
					sizes := arg.Have(
						"the joined disk has 1 + card(V) + card(W) vertices and budget H + B + sum(V, E) + sum(W, F)",
						"card({2 * c} ∪ V ∪ W) = 1 + card(V) + card(W) ∧ "+
							"Σ_{v∈{2 * c} ∪ V ∪ W} «budget»(v) = H + B + sum(V, E) + sum(W, F)",
						By(ranges, apart, At(composeVertexBudgets, pivotCode, arg.TermAs[Nat]("H + B"), V, W, E, F)))
					budget := arg.Have(
						"which is the budget of (a, b)",
						"H + B + B * (c - a - 1) + B * (b - c - 1) = H + B * (b - a - 1)",
						ByArith(interiors))
					arg.Show(
						"the joined disk with the pivot's and the children's tables realizes (a, b)",
						Witness(arg.TermAs[Set[Nat]]("{2 * c} ∪ V ∪ W")),
						Witness(arg.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«joined map»")),
						Witness(arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«joined walk»")),
						Witness(arg.TermAs[Fun[Nat, Nat]]("«budget»")),
						Witness(arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«tables»")),
						SplitConjAll(
							Case(
								"its vertex codes are codes of (a, b)",
								By(apart)),
							Case(
								"its size is within the bound of (a, b)",
								ByArith(counts, sizes, left, right)),
							Case(
								"its map is a port map",
								By(joined)),
							Case(
								"its walk bounds a disk with the ports of (a, b)",
								By(ports, joined)),
							Case(
								"its walk visits each port once",
								By(ports, joined)),
							Case(
								"its ports are open",
								By(ports, joined)),
							Case(
								"its budget is that of (a, b)",
								ByArith(budget, sizes, left, right)),
							Case(
								"its tables are bounded by its budget",
								By(
									pivotBound,
									left,
									right,
									At(composeLocalBounds, pivotCode, arg.TermAs[Nat]("H + B"), V, W, E, F, pivotTable, f, g))),
							Case(
								"its value is K applied to the values on (a, b)",
								Derive(func(sub *Argument) {
									z := sub.FixAs[Nat]("z")
									x := sub.FixAs[Fun[Nat, Nat]]("x")
									inAlphabet := sub.Assume()
									onPorts := sub.Have(
										"its labels lie in the alphabet",
										"∀i:num. i < «count»(a, c) + «count»(c, b) + 2 ⇒ «labels»(i) < 2 ^ h",
										Derive(func(inner *Argument) {
											onInterval := inner.Have(
												"the labels of the ports of (a, b) lie in the alphabet",
												"∀i:num. i < 1 + «count»(a, b) ⇒ «labels»(i) < 2 ^ h",
												By(inAlphabet, At(intervalLabelsInAlphabet, a, b, s, h, z, x)))
											inner.Show(
												"and these are its ports",
												By(Normalized, onInterval, ports))
										}))
									assembled := sub.Have(
										"its value is the double sum over the joint labels of the pivot's join",
										"disk_boundary_value({2 * c} ∪ V ∪ W, "+
											"    «joined map», "+
											"    «count»(a, c) + «count»(c, b) + 2, "+
											"    «joined walk», "+
											"    h, "+
											"    «tables», "+
											"    «labels») = "+
											"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} «pivot table»(«pivot labels»(k, j)) * «left value»(k)) * "+
											"«right value»(j)",
										By(
											onPorts,
											apart,
											left,
											right,
											At(
												composeVertexTables,
												pivotCode,
												leftCount,
												rightCount,
												h,
												V,
												W,
												σ,
												τ,
												p,
												q,
												pivotTable,
												f,
												g,
												sub.TermAs[Fun[Nat, Nat]]("«labels»"))))
									leftValues := sub.Have(
										"the left child's value at the joint label k is the value of (a, c) at k",
										"∀k:num. k < 2 ^ h ⇒ «left value»(k) = Z((a, c), k, x)",
										Derive(func(inner *Argument) {
											k := inner.FixAs[Nat]("k")
											label := inner.Assume()
											inner.Show(
												"it reads k at its joint and the labels of (a, b) elsewhere, so the value of (a, c) at k",
												By(
													label,
													inAlphabet,
													left,
													ports,
													At(childLabelCoordinates, a, c, leftCount, z, k, inner.TermAs[Nat]("0"), x),
													At(
														childValueAtJoint,
														V,
														σ,
														inner.TermAs[Nat]("1 + «count»(a, c)"),
														h,
														p,
														f,
														Z,
														s,
														a,
														c,
														k,
														x,
														inner.TermAs[Fun[Nat, Nat]]("«labels»"))))
										}))
									pivotValues := sub.Have(
										"at joint labels k and j the pivot's table reads K applied at z to A at k, j and x(c)",
										Statement{
											Binders: "∀k j:num.",
											Hypotheses: []string{
												"k < 2 ^ h",
												"j < 2 ^ h",
											},
											Conclusion: "«pivot table»(«pivot labels»(k, j)) = Σ_{i<2 ^ h} K(z, i) * A(i, k, j, x(c))",
										},
										Derive(func(inner *Argument) {
											k := inner.FixAs[Nat]("k")
											j := inner.FixAs[Nat]("j")
											jointLabels := inner.Assume()
											outerPorts := inner.Have(
												"the pivot's outer ports read z and x(c)",
												"«labels»(0) = z ∧ «labels»(«count»(a, c) + 1) = x(c)",
												By(ports, At(childLabelCoordinates, a, c, leftCount, z, k, j, x)))
											reading := inner.Have(
												"the pivot's table reads its labels at ports 0, 1, 3 and 2",
												"«pivot table»(«pivot labels»(k, j)) = "+
													"COND(«labels»(0) < 2 ^ h ∧ k < 2 ^ h ∧ j < 2 ^ h, "+
													"    Σ_{i<2 ^ h} K(«labels»(0), i) * A(i, k, j, «labels»(«count»(a, c) + 1)), "+
													"    0)",
												ByArith())
											inner.Show(
												"which, all three in the alphabet, is K applied at z to A at k, j and x(c)",
												By(reading, jointLabels, inAlphabet, outerPorts))
										}))
									rightValues := sub.Have(
										"the right child's value at the joint label j is the value of (c, b) at j",
										"∀j:num. j < 2 ^ h ⇒ «right value»(j) = Z((c, b), j, x)",
										Derive(func(inner *Argument) {
											j := inner.FixAs[Nat]("j")
											label := inner.Assume()
											inner.Show(
												"it reads j at its joint and the labels past c elsewhere, so the value of (c, b) at j",
												By(
													label,
													inAlphabet,
													right,
													ports,
													At(childLabelCoordinates, a, c, leftCount, z, inner.TermAs[Nat]("0"), j, x),
													At(
														childValueAtJoint,
														W,
														τ,
														inner.TermAs[Nat]("1 + «count»(c, b)"),
														h,
														q,
														g,
														Z,
														s,
														c,
														b,
														j,
														x,
														inner.TermAs[Fun[Nat, Nat]]("λi:num. «labels»(«count»(a, c) + 1 + i)"))))
										}))
									folded := sub.Have(
										"so the double sum sums the values of the children against K applied to A at the pivot",
										"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} «pivot table»(«pivot labels»(k, j)) * «left value»(k)) * "+
											"«right value»(j) = "+
											"Σ_{j<2 ^ h} Z((c, b), j, x) * "+
											"Σ_{k<2 ^ h} Z((a, c), k, x) * "+
											"Σ_{i<2 ^ h} K(z, i) * "+
											"A(i, k, j, x(c))",
										By(
											rightValues,
											leftValues,
											pivotValues,
											At(
												kernelFoldCongruence,
												h,
												sub.TermAs[Fun[Nat, Int]]("«left value»"),
												sub.TermAs[Fun[Nat, Int]]("λk:num. Z((a, c), k, x)"),
												sub.TermAs[Fun[Nat, Int]]("«right value»"),
												sub.TermAs[Fun[Nat, Int]]("λj:num. Z((c, b), j, x)"),
												sub.TermAs[Fun2[Nat, Nat, Int]]("λk:num. λj:num. «pivot table»(«pivot labels»(k, j))"),
												sub.TermAs[Fun2[Nat, Nat, Int]]("λk:num. λj:num. Σ_{i<2 ^ h} K(z, i) * A(i, k, j, x(c))"))))
									reversed := sub.Have(
										"the three sums of K applied to the recurrence may be taken in reverse order",
										"Σ_{i<2 ^ h} K(z, i) * "+
											"(Σ_{k<2 ^ h} Z((a, c), k, x) * Σ_{j<2 ^ h} Z((c, b), j, x) * A(i, k, j, x(c))) = "+
											"Σ_{j<2 ^ h} Z((c, b), j, x) * "+
											"Σ_{k<2 ^ h} Z((a, c), k, x) * "+
											"Σ_{i<2 ^ h} K(z, i) * "+
											"A(i, k, j, x(c))",
										By(
											int_bounds.IntSumNestingReversed.At(
												labels,
												labels,
												labels,
												sub.TermAs[Fun[Nat, Int]]("λi:num. K(z, i)"),
												sub.TermAs[Fun[Nat, Int]]("λk:num. Z((a, c), k, x)"),
												sub.TermAs[Fun[Nat, Int]]("λj:num. Z((c, b), j, x)"),
												sub.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi:num. λk:num. λj:num. A(i, k, j, x(c))")),
											num_segment.FiniteBelowStrict.At(sub.TermAs[Nat]("2 ^ h"))))
									recurrent := sub.Have(
										"K applied to the values on (a, b) is K applied to the recurrence",
										"Σ_{i<2 ^ h} K(z, i) * Z((a, b), i, x) = "+
											"Σ_{i<2 ^ h} K(z, i) * "+
											"Σ_{k<2 ^ h} Z((a, c), k, x) * "+
											"Σ_{j<2 ^ h} Z((c, b), j, x) * "+
											"A(i, k, j, x(c))",
										Derive(func(inner *Argument) {
											termwise := inner.Have(
												"term by term, by the recurrence",
												Statement{
													Binders: "∀i:num.",
													Hypotheses: []string{
														"i < 2 ^ h",
													},
													Conclusion: "K(z, i) * Z((a, b), i, x) = " +
														"K(z, i) * Σ_{k<2 ^ h} Z((a, c), k, x) * Σ_{j<2 ^ h} Z((c, b), j, x) * A(i, k, j, x(c))",
												},
												Derive(func(d *Argument) {
													i := d.FixAs[Nat]("i")
													label := d.Assume()
													d.Show(
														"the recurrence at i",
														By(inAlphabet, label, recurrence.At(i, x)))
												}))
											inner.Show(
												"so the sums agree",
												BySets(
													termwise,
													int_sum.Congruence.At(
														labels,
														inner.TermAs[Fun[Nat, Int]]("λi:num. K(z, i) * Z((a, b), i, x)"),
														inner.TermAs[Fun[Nat, Int]](
															"λi:num. K(z, i) * Σ_{k<2 ^ h} Z((a, c), k, x) * Σ_{j<2 ^ h} Z((c, b), j, x) * A(i, k, j, x(c))"))))
										}))
									sub.Show(
										"so the joined disk's value is K applied at z to the values on (a, b)",
										By(reversed, recurrent, folded, assembled, ports))
								}))))
				})
			// An interval (a, b) with a terminal inside is split at its pivot S(a, b). An
			// active pivot, itself a terminal, joins the two halves, each realized against
			// the identity row, at a one-vertex disk; an inactive pivot is absorbed into the
			// incoming row, composed with the recurrence row R, and the left half realized
			// against the composite. By strong induction on the length, every interval is
			// realized against every bounded incoming row T.
			realizeIntervalWithIncomingRow := ctx.Lemma(Statement{
				Binders: "∀s h B:num. " +
					"∀S:(prod(num, num) → num). " +
					"∀Z:(prod(num, num) → num → (num → num) → int). " +
					"∀A:(prod(num, num) → num → num → num → num → int). " +
					"∀R:(prod(num, num) → num → num → int). " +
					"∀a b D:num. " +
					"∀T:(num → num → int).",
				Hypotheses: []string{
					"∀c d:num. " +
						"    c < d ∧ «count»(c, d) = 0 ⇒ " +
						"    (∀j:num. j < 2 ^ h ⇒ |Z((c, d), j, λi:num. 0)| ≤ 2 ^ (B * (d - c - 1))) ∧ " +
						"    (∀j:num. ∀x:(num → num). j < 2 ^ h ⇒ Z((c, d), j, x) = Z((c, d), j, λi:num. 0))",
					"∀c d:num. c < d ∧ 0 < «count»(c, d) ⇒ c < S((c, d)) ∧ S((c, d)) < d",
					"∀c d:num. " +
						"    c < d ∧ 0 < «count»(c, d) ∧ S((c, d)) < s ⇒ " +
						"    (∀u k j y:num. u < 2 ^ h ∧ k < 2 ^ h ∧ j < 2 ^ h ⇒ |A((c, d), u, k, j, y)| ≤ 2 ^ B) ∧ " +
						"    (∀u:num. ∀x:(num → num). " +
						"        u < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ " +
						"        Z((c, d), u, x) = " +
						"        Σ_{k<2 ^ h} Z((c, S((c, d))), k, x) * " +
						"        Σ_{j<2 ^ h} Z((S((c, d)), d), j, x) * " +
						"        A((c, d), u, k, j, x(S((c, d)))))",
					"∀c d:num. " +
						"    c < d ∧ 0 < «count»(c, d) ∧ ¬(S((c, d)) < s) ⇒ " +
						"    (∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |R((c, d), z, j)| ≤ 2 ^ (B * (d - S((c, d))))) ∧ " +
						"    (∀j:num. ∀x:(num → num). " +
						"        j < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ " +
						"        Z((c, d), j, x) = Σ_{i<2 ^ h} R((c, d), j, i) * Z((c, S((c, d))), i, x))",
					"a < b",
					"∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |T(z, j)| ≤ 2 ^ D",
				},
				Conclusion: "«realized»(a, b, D, B, T)",
			},
				func(
					arg *Argument,
					s, h, B *Expr[Nat],
					S *Arrow[Prod[Nat, Nat], Nat],
					Z *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]],
					A *Expr[Fun2[Prod[Nat, Nat], Nat, Fun3[Nat, Nat, Nat, Int]]],
					R *Expr[Fun3[Prod[Nat, Nat], Nat, Nat, Int]],
					noTerminals, pivotInside, active, inactive Fact,
				) {
					arg.Show(
						"by strong induction on the length of (a, b)",
						ByInduction(int_bounds.IntervalLengthInduction,
							Case(
								"(a, b) is realized against every bounded row once every shorter interval is",
								Derive(func(d *Argument) {
									lo := d.FixAs[Nat]("a")
									hi := d.FixAs[Nat]("b")
									shorter := d.Assume()
									D := d.FixAs[Nat]("D")
									T := d.FixAs[Fun2[Nat, Nat, Int]]("T")
									given := d.Assume()
									hasTerminal := d.Assuming(
										d.TermAs[Bool]("0 < «count»(a, b)"),
										"an interval with no terminal inside is realized by a one-vertex disk",
										Given(func(side *Argument, none Fact) {
											empty := side.Have(
												"no terminal lies inside (a, b)",
												"«count»(a, b) = 0",
												ByArith(none))
											values := side.Have(
												"so Z on (a, b) is bounded and does not read the labels",
												"(∀j:num. j < 2 ^ h ⇒ |Z((a, b), j, λi:num. 0)| ≤ 2 ^ (B * (b - a - 1))) ∧ "+
													"(∀j:num. ∀x:(num → num). j < 2 ^ h ⇒ Z((a, b), j, x) = Z((a, b), j, λi:num. 0))",
												By(noTerminals.At(lo, hi), given, empty))
											side.Show(
												"and its one vertex carries T applied to the values",
												By(given, empty, values, At(zeroTerminalDisk, lo, hi, s, h, B, D, T, Z)))
										}))
									inside := d.Have(
										"the pivot S(a, b) lies inside (a, b)",
										"a < S((a, b)) ∧ S((a, b)) < b",
										By(pivotInside.At(lo, hi), given, hasTerminal))
									pivot := d.TermAs[Nat]("S((a, b))")
									halves := d.Have(
										"both halves are shorter than (a, b)",
										"S((a, b)) - a < b - a ∧ b - S((a, b)) < b - a",
										ByArith(inside))
									leftHalf := d.Have(
										"the left half is realized against every bounded row",
										Statement{
											Binders: "∀H:num. ∀W:(num → num → int).",
											Hypotheses: []string{
												"∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |W(z, j)| ≤ 2 ^ H",
											},
											Conclusion: "«realized»(a, S((a, b)), H, B, W)",
										},
										By(shorter.At(lo, pivot), halves, inside))
									d.Cases(d.TermAs[Bool]("S((a, b)) < s"))
									d.When(
										"an active pivot joins the two halves, each realized against the identity row",
										func(e *Argument, isTerminal Fact) {
											rightHalf := e.Have(
												"the right half is realized against every bounded row",
												Statement{
													Binders: "∀H:num. ∀W:(num → num → int).",
													Hypotheses: []string{
														"∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |W(z, j)| ≤ 2 ^ H",
													},
													Conclusion: "«realized»(S((a, b)), b, H, B, W)",
												},
												By(shorter.At(pivot, hi), halves, inside))
											identity := e.Have(
												"the identity row has total weight 1 = 2^0",
												"∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |COND(j = z, int_of_num(1), 0)| ≤ 2 ^ 0",
												By(At(int_bounds.RowKernelIdentityBound, h)))
											leftDisk := e.Have(
												"so the left half is realized against the identity row",
												"«realized»(a, S((a, b)), 0, B, λz:num. λj:num. COND(j = z, int_of_num(1), 0))",
												By(leftHalf, identity))
											rightDisk := e.Have(
												"and so is the right half",
												"«realized»(S((a, b)), b, 0, B, λz:num. λj:num. COND(j = z, int_of_num(1), 0))",
												By(rightHalf, identity))
											recurrence := e.Have(
												"Z on (a, b) is the active recurrence over the pivot, with a bounded pivot table",
												"(∀u k j y:num. u < 2 ^ h ∧ k < 2 ^ h ∧ j < 2 ^ h ⇒ |A((a, b), u, k, j, y)| ≤ 2 ^ B) ∧ "+
													"(∀u:num. ∀x:(num → num). "+
													"    u < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ "+
													"    Z((a, b), u, x) = "+
													"    Σ_{k<2 ^ h} Z((a, S((a, b))), k, x) * "+
													"    Σ_{j<2 ^ h} Z((S((a, b)), b), j, x) * "+
													"    A((a, b), u, k, j, x(S((a, b)))))",
												By(active.At(lo, hi), given, hasTerminal, isTerminal))
											e.Show(
												"joining the halves at the pivot realizes (a, b) against T",
												By(
													inside,
													isTerminal,
													given,
													recurrence,
													leftDisk,
													rightDisk,
													At(
														attachActivePivot,
														lo,
														pivot,
														hi,
														s,
														h,
														B,
														D,
														T,
														Z,
														e.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]](
															"λu:num. λk:num. λj:num. λy:num. A((a, b), u, k, j, y)"))))
										})
									d.Otherwise(
										"an inactive pivot is absorbed into the incoming row",
										func(e *Argument, notTerminal Fact) {
											row := e.Have(
												"Z on (a, b) is the recurrence row R, of bounded weight, applied to the values on the left half",
												"(∀z:num. z < 2 ^ h ⇒ Σ_{j<2 ^ h} |R((a, b), z, j)| ≤ 2 ^ (B * (b - S((a, b))))) ∧ "+
													"(∀j:num. ∀x:(num → num). "+
													"    j < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ "+
													"    Z((a, b), j, x) = Σ_{i<2 ^ h} R((a, b), j, i) * Z((a, S((a, b))), i, x))",
												By(inactive.At(lo, hi), given, hasTerminal, notTerminal))
											recurrenceRow := e.TermAs[Fun2[Nat, Nat, Int]]("λu:num. λj:num. R((a, b), u, j)")
											composed := e.Have(
												"T composed with R has rows of total weight at most 2^(D + B(b - S(a, b)))",
												Statement{
													Binders: "∀z:num.",
													Hypotheses: []string{
														"z < 2 ^ h",
													},
													Conclusion: "Σ_{j<2 ^ h} |Σ_{i<2 ^ h} T(z, i) * R((a, b), i, j)| ≤ 2 ^ (D + B * (b - S((a, b))))",
												},
												By(
													given,
													row,
													At(int_bounds.RowKernelProductBound, h, D, e.TermAs[Nat]("B * (b - S((a, b)))"), T, recurrenceRow)))
											leftDisk := e.Have(
												"so the left half is realized against T composed with R",
												"«realized»(a, "+
													"    S((a, b)), "+
													"    D + B * (b - S((a, b))), "+
													"    B, "+
													"    λz:num. λj:num. Σ_{i<2 ^ h} T(z, i) * R((a, b), i, j))",
												By(leftHalf, composed))
											sameTerminals := e.Have(
												"the left half has the terminals of (a, b), the pivot being none",
												"«count»(a, S((a, b))) = «count»(a, b)",
												ByArith(notTerminal, inside))
											e.Show(
												"the left half's disk realizes (a, b) against T",
												By(
													inside,
													sameTerminals,
													row,
													leftDisk,
													At(eliminateInactivePivot, lo, pivot, hi, s, h, B, D, T, recurrenceRow, Z)))
										})
								}))))
				})
			// The disk realizing (0, N) against the identity row has the ports of the s
			// terminals but reads the incoming label at its port 0. A root adapter at the
			// unused code 0, with table F, sewn to that port, reads x(0) and applies F:
			// the joined disk has s ports and carries F applied to the values on (0, N).
			completeDiskFromInterval := ctx.Lemma(Statement{
				Binders: "∀s N h B:num. ∀Z:(prod(num, num) → num → (num → num) → int). ∀F:(num → num → int).",
				Hypotheses: []string{
					"0 < s",
					"s ≤ N",
					"∀z j:num. |F(z, j)| ≤ 2 ^ B",
					"«realized»(0, N, 0, B, λz:num. λj:num. COND(j = z, int_of_num(1), 0))",
				},
				Conclusion: "«terminal disk»(h, N * B, λx:(num → num). Σ_{j<2 ^ h} F(x(0), j) * Z((0, N), j, x))",
				Abbrev: Abbrev{
					{Name: "root map", Text: "λd:prod(num, num). " +
						"    COND(d = (0, 1), p(0), COND(d = p(0), (0, 1), COND(fst(d) = 0, d, σ(d))))"},
					{Name: "root walk", Text: "λi:num. COND(i = 0, (0, 0), p(i))"},
					{Name: "root budget", Text: "λv:num. COND(v = 0, B, E(v))"},
					{Name: "root tables", Text: "λu:num. λy:(num → num). COND(u = 0, F(y(0), y(1)), f(u, y))"},
				},
			},
				func(
					arg *Argument,
					s, N, h, B *Expr[Nat],
					Z *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]],
					F *Arrow2[Nat, Nat, Int],
					positive, withinN, entries, interval Fact,
				) {
					V, σ, p, E, f, disk := arg.Unpack5As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun[Nat, Nat], Fun2[Nat, Fun[Nat, Nat], Int]](
						interval, "V", "σ", "p", "E", "f")
					root := arg.TermAs[Nat]("0")
					count := arg.TermAs[Nat]("«count»(0, N)")
					unused := arg.Have(
						"0 is no vertex of the disk, the codes of (0, N) being 2i and 2i + 1 for i > 0",
						"0 ∉ V",
						Derive(func(b *Argument) {
							inV := b.SupposeNot()
							_, code := b.ObtainAs[Nat](
								"so 0 would be 2i or 2i + 1 for some i > 0",
								"∃i:num. 0 < i ∧ (i < N ∧ 0 = 2 * i ∨ (i ≤ N ∧ 0 = 2 * i + 1))",
								BySets(inV, disk))
							b.Show(
								"which no i > 0 is",
								ByArith(code))
						}))
					ports := arg.Have(
						"the disk of (0, N) has s ports, s - 1 of them past its port 0",
						"1 + (s - 1) = s ∧ «count»(0, N) = s - 1",
						ByArith(positive, withinN))
					oneMore := arg.Have(
						"N is one more than N - 1",
						"1 + (N - 1) = N",
						ByArith(positive, withinN))
					scaled := arg.Have(
						"so B(1 + (N - 1)) is BN",
						"B * (1 + (N - 1)) = B * N",
						By(Normalized, oneMore))
					budget := arg.Have(
						"and the adapter's budget B and the budget B(N - 1) of (0, N) add up to NB",
						"B + B * (N - 1) = N * B",
						ByArith(scaled))
					joined := arg.Have(
						"the root adapter at 0 sewn to the disk of (0, N) is a disk with the same ports",
						"port_map_on({0} ∪ V, «root map») ∧ "+
							"port_disk({0} ∪ V, «root map», 1 + «count»(0, N), «root walk») ∧ "+
							"injective_on({i:num | i < 1 + «count»(0, N)}, «root walk») ∧ "+
							"port_boundary(1 + «count»(0, N), «root walk») ⊆ port_open({0} ∪ V, «root map»)",
						By(unused, disk, At(disk_value.AdapterDiskJoin, root, count, V, σ, p)))
					finiteV := arg.Have(
						"the disk of (0, N) has finitely many vertices, its map being a port map",
						"finite(V)",
						By(disk, port_map.PortMapOnDef.At(V, σ)))
					asInsert := arg.Have(
						"{0} ∪ V is V with 0 inserted",
						"insert(0, V) = {0} ∪ V",
						BySets())
					vertices := arg.Have(
						"so the joined disk has one vertex more than the disk of (0, N)",
						"card({0} ∪ V) = suc(card(V))",
						By(Normalized, asInsert, unused, finiteV, cardinality.InsertCountsOneMore.At(V, root)))
					budgetSum := arg.Have(
						"its budget is B at the adapter and E elsewhere",
						"Σ_{v∈{0} ∪ V} «root budget»(v) = B + sum(V, E)",
						CalcEq(
							Leg(
								arg.TermAs[Nat]("B + Σ_{v∈V} «root budget»(v)"),
								"the sum over V with 0 inserted adds the adapter's budget B",
								By(asInsert, unused, finiteV, nat_sum.Clauses)),
							FinalLeg(
								"away from the adapter the budget is E",
								By(unused, nat_sum.Congruence.At(V, arg.TermAs[Fun[Nat, Nat]]("«root budget»"), E)))))
					arg.Show(
						"the root adapter joined to the disk of (0, N) is the disk",
						Witness(arg.TermAs[Set[Nat]]("{0} ∪ V")),
						Witness(arg.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«root map»")),
						Witness(arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«root walk»")),
						Witness(arg.TermAs[Fun[Nat, Nat]]("«root budget»")),
						Witness(arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«root tables»")),
						SplitConjAll(
							Case(
								"it has at most 2(s - 1) + 2 ≤ 3s vertices",
								ByArith(vertices, ports, disk, positive)),
							Case(
								"its map is a port map",
								By(joined)),
							Case(
								"its walk bounds a disk with s ports",
								By(ports, joined)),
							Case(
								"its walk visits each port once",
								By(ports, joined)),
							Case(
								"its ports are open",
								By(ports, joined)),
							Case(
								"its budget is at most NB",
								ByArith(budgetSum, budget, disk)),
							Case(
								"its tables are bounded by its budget",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("v")
									b.FixAs[Fun[Nat, Nat]]("y")
									vertex := b.Assume()
									away := b.Unless(
										b.TermAs[Bool]("v = 0"),
										"the adapter's table reads F, at most 2^B",
										Given(func(side *Argument, atRoot Fact) {
											side.Show(
												"F is bounded by 2^B",
												By(Normalized, atRoot, entries))
										}))
									b.Show(
										"elsewhere the table is f, bounded by E",
										BySets(away, vertex, disk))
								})),
							Case(
								"its value is F applied at x(0) to the values on (0, N)",
								Derive(func(b *Argument) {
									x := b.FixAs[Fun[Nat, Nat]]("x")
									labels := b.Assume()
									contracted := b.Have(
										"the adapter contracts F at x(0) with the disk's values",
										"disk_boundary_value({0} ∪ V, «root map», 1 + «count»(0, N), «root walk», h, «root tables», x) = "+
											"Σ_{k<2 ^ h} F(x(0), k) * "+
											"disk_boundary_value(V, σ, 1 + «count»(0, N), p, h, f, λi:num. COND(i = 0, k, x(i)))",
										By(unused, ports, labels, disk, At(disk_value.AdapterDiskValue, root, count, V, σ, p, h, f, F, x)))
									values := b.Have(
										"with k at its port 0 the disk of (0, N) carries the value of (0, N) at k",
										Statement{
											Binders: "∀k:num.",
											Hypotheses: []string{
												"k < 2 ^ h",
											},
											Conclusion: "disk_boundary_value(V, " +
												"    σ, " +
												"    1 + «count»(0, N), " +
												"    p, " +
												"    h, " +
												"    f, " +
												"    λi:num. COND(i = 0, k, x(i))) = " +
												"Z((0, N), k, x)",
										},
										Derive(func(c *Argument) {
											k := c.FixAs[Nat]("k")
											label := c.Assume()
											identity := c.Have(
												"the disk realizes (0, N) against the identity row",
												"disk_boundary_value(V, σ, 1 + «count»(0, N), p, h, f, λi:num. COND(i = 0, k, x(i))) = "+
													"Σ_{j<2 ^ h} COND(j = k, int_of_num(1), 0) * Z((0, N), j, x)",
												By(label, labels, disk, nat_arith.AddLeftZeroClause))
											c.Show(
												"and the identity row reads the value at k",
												By(
													identity,
													label,
													At(int_bounds.RowKernelIdentityApply, h, k, c.TermAs[Fun[Nat, Int]]("λj:num. Z((0, N), j, x)"))))
										}))
									summed := b.Have(
										"so the contraction is F at x(0) applied to the values on (0, N)",
										"Σ_{k<2 ^ h} F(x(0), k) * "+
											"disk_boundary_value(V, σ, 1 + «count»(0, N), p, h, f, λi:num. COND(i = 0, k, x(i))) = "+
											"Σ_{k<2 ^ h} F(x(0), k) * Z((0, N), k, x)",
										By(
											values,
											int_sum.Congruence.At(
												b.TermAs[Set[Nat]]("{k:num | k < 2 ^ h}"),
												b.TermAs[Fun[Nat, Int]](
													"λk:num. "+
														"    F(x(0), k) * "+
														"    disk_boundary_value(V, σ, 1 + «count»(0, N), p, h, f, λi:num. COND(i = 0, k, x(i)))"),
												b.TermAs[Fun[Nat, Int]]("λk:num. F(x(0), k) * Z((0, N), k, x)"))))
									b.Show(
										"on its s ports",
										By(summed, contracted, ports))
								}))))
				})
			// The packed value of an interval (a, b) at the code of a triple (t, d, e) is
			// the weight of the interval at the thin label t and the end labels d and e:
			// the code decodes back to the triple.
			intervalRecurrenceCoefficients := ctx.Lemma(Statement{
				Binders: "∀M:set(prod(num, num)). " +
					"∀N T B s:num. " +
					"∀F:(num → num → num → num → int). " +
					"∀J:(num → prod(num, num) → num → num → int). " +
					"∀D:(num → prod(num, prod(num, num))). " +
					"∀E:(prod(num, prod(num, num)) → num). " +
					"∀a b t d e:num. " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"∀q:prod(num, prod(num, num)). q ∈ «triples» ⇒ E(q) ∈ «codes» ∧ D(E(q)) = q",
					"a < b",
					"b ≤ N",
					"(a, b) ∈ M",
					"(t, d, e) ∈ «triples»",
				},
				Conclusion: "«packed»(x, a, b, E((t, d, e))) = «weight»(x, t, a, b, d, e)",
			},
				func(
					arg *Argument,
					M *Expr[Set[Prod[Nat, Nat]]],
					N, T, B, s *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					J *Expr[Fun[Nat, Fun3[Prod[Nat, Nat], Nat, Nat, Int]]],
					D *Expr[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]],
					E *Expr[Fun[Prod[Nat, Prod[Nat, Nat]], Nat]],
					a, b, t, d, e *Expr[Nat],
					x *Arrow[Nat, Nat],
					encodes, below, withinN, chord, triple Fact,
				) {
					inner := arg.TermAs[Prod[Nat, Nat]]("(d, e)")
					encoded := arg.Have(
						"the code of (t, d, e) is a code which decodes back to (t, d, e)",
						"E((t, d, e)) ∈ «codes» ∧ D(E((t, d, e))) = (t, d, e)",
						By(triple, encodes.At(arg.TermAs[Prod[Nat, Prod[Nat, Nat]]]("(t, d, e)"))))
					arg.Show(
						"so the packed value at the code is the weight at t, d and e",
						By(
							encoded,
							below,
							withinN,
							chord,
							pairs.Fst.At(t, inner),
							pairs.Snd.At(t, inner),
							pairs.Fst.At(d, e),
							pairs.Snd.At(d, e)))
				})
			// The packed value of (a, b) at a code j factors at a pivot c of the
			// triangulation: it sums over the labels v at c of the site weight at c, the
			// weight of the chord (a, b), and the packed values of the two halves at the
			// codes of the triples that put v at their shared end.
			replacePackedPivotLabel := ctx.Lemma(Statement{
				Binders: "∀M:set(prod(num, num)). " +
					"∀N T B s:num. " +
					"∀F:(num → num → num → num → int). " +
					"∀J:(num → prod(num, num) → num → num → int). " +
					"∀D:(num → prod(num, prod(num, num))). " +
					"∀E:(prod(num, prod(num, num)) → num). " +
					"∀a b c j:num. " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"∀i:num. i ∈ «codes» ⇒ D(i) ∈ «triples» ∧ E(D(i)) = i",
					"∀q:prod(num, prod(num, num)). q ∈ «triples» ⇒ E(q) ∈ «codes» ∧ D(E(q)) = q",
					"finite(M)",
					"a < c",
					"c < b",
					"b ≤ N",
					"(a, b) ∈ M",
					"(a, c) ∈ M",
					"(c, b) ∈ M",
					"j ∈ «codes»",
					"«chords»(a, b) = insert((a, b), «chords»(a, c) ∪ «chords»(c, b))",
				},
				Conclusion: "«packed»(x, a, b, j) = " +
					"Σ_{v<2 ^ B} F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * " +
					"J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * " +
					"«packed»(x, a, c, E((fst(D(j)), fst(snd(D(j))), v))) * " +
					"«packed»(x, c, b, E((fst(D(j)), v, snd(snd(D(j))))))",
			},
				func(
					arg *Argument,
					M *Expr[Set[Prod[Nat, Nat]]],
					N, T, B, s *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					J *Expr[Fun[Nat, Fun3[Prod[Nat, Nat], Nat, Nat, Int]]],
					D *Expr[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]],
					E *Expr[Fun[Prod[Nat, Prod[Nat, Nat]], Nat]],
					a, b, c, j *Expr[Nat],
					x *Arrow[Nat, Nat],
					decodes, encodes, finiteM, below, above, withinN, chord, leftChord, rightChord, code, chordSplit Fact,
				) {
					thin := arg.TermAs[Nat]("fst(D(j))")
					leftEnd := arg.TermAs[Nat]("fst(snd(D(j)))")
					rightEnd := arg.TermAs[Nat]("snd(snd(D(j)))")
					rows := arg.TermAs[Set[Nat]]("{v:num | v < 2 ^ B}")
					decoded := arg.Have(
						"j decodes to a triple",
						"D(j) ∈ «triples»",
						By(code, decodes.At(j)))
					coordinates := arg.Have(
						"whose coordinates lie below 2^T, 2^B and 2^B",
						"fst(D(j)) < 2 ^ T ∧ fst(snd(D(j))) < 2 ^ B ∧ snd(snd(D(j))) < 2 ^ B",
						BySets(
							decoded,
							set_product.InCrossProjections.At(
								arg.TermAs[Set[Nat]]("{t:num | t < 2 ^ T}"),
								arg.TermAs[Set[Prod[Nat, Nat]]]("set_cross({v:num | v < 2 ^ B}, {v:num | v < 2 ^ B})"),
								arg.TermAs[Prod[Nat, Prod[Nat, Nat]]]("D(j)")),
							set_product.InCrossProjections.At(rows, rows, arg.TermAs[Prod[Nat, Nat]]("snd(D(j))"))))
					active := arg.Have(
						"(a, b) is a chord and j a code, so the packed value is the weight",
						"«packed»(x, a, b, j) = «weight»(x, fst(D(j)), a, b, fst(snd(D(j))), snd(snd(D(j))))",
						ByArith(below, above, withinN, chord, code))
					factored := arg.Have(
						"the weight factors at the pivot c over the label v at c",
						"«weight»(x, fst(D(j)), a, b, fst(snd(D(j))), snd(snd(D(j)))) = "+
							"Σ_{v<2 ^ B} F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * "+
							"J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * "+
							"«weight»(x, fst(D(j)), a, c, fst(snd(D(j))), v) * "+
							"«weight»(x, fst(D(j)), c, b, v, snd(snd(D(j))))",
						By(
							finiteM,
							below,
							above,
							chordSplit,
							num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("2 ^ B")),
							At(
								factorIntervalWeightSum,
								a,
								c,
								b,
								leftEnd,
								rightEnd,
								M,
								arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. {v:num | v < 2 ^ B}"),
								arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λr:num. F(fst(D(j)), i, r, COND(i < s, x(i), 0))"),
								arg.TermAs[Fun3[Prod[Nat, Nat], Nat, Nat, Int]](
									"λq:prod(num, num). λl:num. λr:num. J(fst(D(j)), q, l, r)"))))
					pivotWithin := arg.Have(
						"the pivot lies within N",
						"c ≤ N",
						ByArith(above, withinN))
					halves := arg.Have(
						"at each label v of c the weights of the halves are their "+
							"packed values at the codes putting v at their shared end",
						Statement{
							Binders: "∀v:num.",
							Hypotheses: []string{
								"v < 2 ^ B",
							},
							Conclusion: "F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * " +
								"J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * " +
								"«weight»(x, fst(D(j)), a, c, fst(snd(D(j))), v) * " +
								"«weight»(x, fst(D(j)), c, b, v, snd(snd(D(j)))) = " +
								"F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * " +
								"J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * " +
								"«packed»(x, a, c, E((fst(D(j)), fst(snd(D(j))), v))) * " +
								"«packed»(x, c, b, E((fst(D(j)), v, snd(snd(D(j))))))",
						},
						Derive(func(g *Argument) {
							v := g.FixAs[Nat]("v")
							label := g.Assume()
							leftTriple := g.Have(
								"(t, d, v) is a triple",
								"(fst(D(j)), fst(snd(D(j))), v) ∈ «triples»",
								BySets(
									coordinates,
									label,
									set_product.InCross.At(
										g.TermAs[Set[Nat]]("{t:num | t < 2 ^ T}"),
										g.TermAs[Set[Prod[Nat, Nat]]]("set_cross({v:num | v < 2 ^ B}, {v:num | v < 2 ^ B})"),
										thin,
										g.TermAs[Prod[Nat, Nat]]("(fst(snd(D(j))), v)")),
									set_product.InCross.At(rows, rows, leftEnd, v)))
							rightTriple := g.Have(
								"and so is (t, v, e)",
								"(fst(D(j)), v, snd(snd(D(j)))) ∈ «triples»",
								BySets(
									coordinates,
									label,
									set_product.InCross.At(
										g.TermAs[Set[Nat]]("{t:num | t < 2 ^ T}"),
										g.TermAs[Set[Prod[Nat, Nat]]]("set_cross({v:num | v < 2 ^ B}, {v:num | v < 2 ^ B})"),
										thin,
										g.TermAs[Prod[Nat, Nat]]("(v, snd(snd(D(j))))")),
									set_product.InCross.At(rows, rows, v, rightEnd)))
							leftHalf := g.Have(
								"the left half (a, c) has its weight as packed value at the code of (t, d, v)",
								"«weight»(x, fst(D(j)), a, c, fst(snd(D(j))), v) = "+
									"«packed»(x, a, c, E((fst(D(j)), fst(snd(D(j))), v)))",
								By(
									leftTriple,
									encodes,
									pivotWithin,
									leftChord,
									below,
									At(intervalRecurrenceCoefficients, M, N, T, B, s, F, J, D, E, a, c, thin, leftEnd, v, x)))
							rightHalf := g.Have(
								"the right half (c, b) has its weight as packed value at the code of (t, v, e)",
								"«weight»(x, fst(D(j)), c, b, v, snd(snd(D(j)))) = "+
									"«packed»(x, c, b, E((fst(D(j)), v, snd(snd(D(j))))))",
								By(
									rightTriple,
									encodes,
									withinN,
									rightChord,
									above,
									At(intervalRecurrenceCoefficients, M, N, T, B, s, F, J, D, E, c, b, thin, v, rightEnd, x)))
							g.Show(
								"so the terms at v agree",
								By(leftHalf, rightHalf))
						}))
					summed := arg.Have(
						"so the sum over v reads the packed values of the halves",
						"Σ_{v<2 ^ B} F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * "+
							"J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * "+
							"«weight»(x, fst(D(j)), a, c, fst(snd(D(j))), v) * "+
							"«weight»(x, fst(D(j)), c, b, v, snd(snd(D(j)))) = "+
							"Σ_{v<2 ^ B} F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * "+
							"J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * "+
							"«packed»(x, a, c, E((fst(D(j)), fst(snd(D(j))), v))) * "+
							"«packed»(x, c, b, E((fst(D(j)), v, snd(snd(D(j))))))",
						By(
							halves,
							int_sum.Congruence.At(
								rows,
								arg.TermAs[Fun[Nat, Int]](
									"λv:num. "+
										"    F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * "+
										"    J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * "+
										"    «weight»(x, fst(D(j)), a, c, fst(snd(D(j))), v) * "+
										"    «weight»(x, fst(D(j)), c, b, v, snd(snd(D(j))))"),
								arg.TermAs[Fun[Nat, Int]](
									"λv:num. "+
										"    F(fst(D(j)), c, v, COND(c < s, x(c), 0)) * "+
										"    J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j)))) * "+
										"    «packed»(x, a, c, E((fst(D(j)), fst(snd(D(j))), v))) * "+
										"    «packed»(x, c, b, E((fst(D(j)), v, snd(snd(D(j))))))"))))
					arg.Show(
						"hence the packed value of (a, b) factors at c",
						By(active, factored, summed))
				})
			// The labels of an interval with no terminal inside are never read: its packed
			// value at any labelling is its packed value at the zero labelling.
			inactiveLabelInvariance := ctx.Lemma(Statement{
				Binders: "∀M:set(prod(num, num)). " +
					"∀N T B s:num. " +
					"∀F:(num → num → num → num → int). " +
					"∀J:(num → prod(num, num) → num → num → int). " +
					"∀D:(num → prod(num, prod(num, num))). " +
					"∀E:(prod(num, prod(num, num)) → num). " +
					"∀a b j:num. " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"∀i:num. a < i ∧ i < b ⇒ ¬(i < s)",
				},
				Conclusion: "«packed»(x, a, b, j) = «packed»(λi:num. 0, a, b, j)",
			},
				func(
					arg *Argument,
					M *Expr[Set[Prod[Nat, Nat]]],
					N, T, B, s *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					J *Expr[Fun[Nat, Fun3[Prod[Nat, Nat], Nat, Nat, Int]]],
					D *Expr[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]],
					E *Expr[Fun[Prod[Nat, Prod[Nat, Nat]], Nat]],
					a, b, j *Expr[Nat],
					x *Arrow[Nat, Nat],
					noTerminals Fact,
				) {
					interior := arg.TermAs[Set[Nat]]("{i:num | a < i ∧ i < b}")
					sites := arg.Have(
						"at every assignment y the site weights read no label of x",
						"∀y:(num → num). "+
							"    Π_{i∈{i:num | a < i ∧ i < b}} F(fst(D(j)), i, y(i), COND(i < s, x(i), 0)) = "+
							"    Π_{i∈{i:num | a < i ∧ i < b}} F(fst(D(j)), i, y(i), COND(i < s, 0, 0))",
						Derive(func(g *Argument) {
							g.FixAs[Fun[Nat, Nat]]("y")
							termwise := g.Have(
								"no point of the interior is a terminal",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i ∈ {i:num | a < i ∧ i < b}",
									},
									Conclusion: "F(fst(D(j)), i, y(i), COND(i < s, x(i), 0)) = " +
										"F(fst(D(j)), i, y(i), COND(i < s, 0, 0))",
								},
								Derive(func(h *Argument) {
									h.FixAs[Nat]("i")
									inside := h.Assume()
									h.Show(
										"so the label is read as 0 either way",
										BySets(inside, noTerminals))
								}))
							folded := g.Have(
								"so the products agree termwise",
								"iterated_op(int_mul, "+
									"    {i:num | a < i ∧ i < b}, "+
									"    λi:num. F(fst(D(j)), i, y(i), COND(i < s, x(i), 0))) = "+
									"iterated_op(int_mul, {i:num | a < i ∧ i < b}, λi:num. F(fst(D(j)), i, y(i), COND(i < s, 0, 0)))",
								By(
									termwise,
									int_ring.MonoidalMul,
									monoidal.Congruence.At(
										g.TermAs[Op[Int]]("int_mul"),
										interior,
										g.TermAs[Fun[Nat, Int]]("λi:num. F(fst(D(j)), i, y(i), COND(i < s, x(i), 0))"),
										g.TermAs[Fun[Nat, Int]]("λi:num. F(fst(D(j)), i, y(i), COND(i < s, 0, 0))"))))
							g.Show(
								"which are the site weights",
								By(folded, int_product.IntProductDef))
						}))
					arg.Show(
						"so the weights, and the packed values, at x and at the zero labelling agree",
						By(
							sites,
							int_sum.Congruence.At(
								arg.TermAs[Set[Fun[Nat, Nat]]](
									"indexed_functions({i:num | a < i ∧ i < b}, λi:num. 0, λi:num. {v:num | v < 2 ^ B})"),
								arg.TermAs[Fun[Fun[Nat, Nat], Int]](
									"λy:(num → num). "+
										"    (Π_{i∈{i:num | a < i ∧ i < b}} F(fst(D(j)), i, y(i), COND(i < s, x(i), 0))) * "+
										"    Π_{q∈«chords»(a, b)} J(fst(D(j)), q, «end labels»(a, b, fst(snd(D(j))), snd(snd(D(j))), y, fst(q)), «end labels»(a, b, fst(snd(D(j))), snd(snd(D(j))), y, snd(q)))"),
								arg.TermAs[Fun[Fun[Nat, Nat], Int]](
									"λy:(num → num). "+
										"    (Π_{i∈{i:num | a < i ∧ i < b}} F(fst(D(j)), i, y(i), COND(i < s, 0, 0))) * "+
										"    Π_{q∈«chords»(a, b)} J(fst(D(j)), q, «end labels»(a, b, fst(snd(D(j))), snd(snd(D(j))), y, fst(q)), «end labels»(a, b, fst(snd(D(j))), snd(snd(D(j))), y, snd(q)))"))))
				})
			// Values Z on the intervals with a recurrence over 2^m packets are realized by a
			// disk. At an active pivot the packets make the pivot table: a kernel on the
			// two halves' labels. At an inactive one, whose right half has no terminal, they
			// make with the right half's values at the zero labelling a row, one-to-one
			// along P. So (0, N) is realized against the identity row, and the root
			// adapter with table F completes the disk.
			diskFromBoundedRecurrence := ctx.Lemma(Statement{
				Binders: "∀s N h m A:num. " +
					"∀Z:(prod(num, num) → num → (num → num) → int). " +
					"∀S:(prod(num, num) → num). " +
					"∀P Q:(prod(num, num) → num → num → num). " +
					"∀C:(prod(num, num) → num → num → num → int). " +
					"∀F:(num → num → int).",
				Hypotheses: []string{
					"0 < s",
					"s ≤ N",
					"∀z j:num. |F(z, j)| ≤ 2 ^ (m + A)",
					"∀a b u v y:num. " +
						"    v < 2 ^ m ∧ u < 2 ^ h ⇒ " +
						"    |C((a, b), u, v, y)| ≤ 2 ^ A ∧ P((a, b), u, v) < 2 ^ h ∧ Q((a, b), u, v) < 2 ^ h",
					"∀a b u v w:num. u < 2 ^ h ∧ v < 2 ^ m ∧ w < 2 ^ m ∧ P((a, b), u, v) = P((a, b), u, w) ⇒ v = w",
					"∀a b:num. a < b ∧ 0 < «count»(a, b) ⇒ a < S((a, b)) ∧ S((a, b)) < b",
					"∀a b:num. " +
						"    a < b ⇒ " +
						"    (∀j:num. |Z((a, b), j, λi:num. 0)| ≤ 2 ^ ((m + A) * (b - a - 1))) ∧ " +
						"    («count»(a, b) = 0 ⇒ ∀j:num. ∀x:(num → num). Z((a, b), j, x) = Z((a, b), j, λi:num. 0))",
					"∀a b u:num. ∀x:(num → num). " +
						"    a < b ∧ 0 < «count»(a, b) ∧ u < 2 ^ h ⇒ " +
						"    Z((a, b), u, x) = " +
						"    Σ_{v<2 ^ m} C((a, b), u, v, COND(S((a, b)) < s, x(S((a, b))), 0)) * " +
						"    Z((a, S((a, b))), P((a, b), u, v), x) * " +
						"    Z((S((a, b)), b), Q((a, b), u, v), x)",
				},
				Conclusion: "«terminal disk»(h, " +
					"    N * (m + A), " +
					"    λx:(num → num). Σ_{j<2 ^ h} F(x(0), j) * Z((0, N), j, x))",
				Abbrev: Abbrev{
					{Name: "pivot table", Text: "λc:prod(num, num). λu:num. λk:num. λj:num. λy:num. " +
						"    Σ_{v<2 ^ m} COND(j = Q(c, u, v), COND(k = P(c, u, v), C(c, u, v, y), 0), 0)"},
					{Name: "pivot row", Text: "λc:prod(num, num). λu:num. λk:num. " +
						"    Σ_{v<2 ^ m} COND(k = P(c, u, v), C(c, u, v, 0) * Z((S(c), snd(c)), Q(c, u, v), λi:num. 0), 0)"},
				},
			},
				func(
					arg *Argument,
					s, N, h, m, A *Expr[Nat],
					Z *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]],
					S *Arrow[Prod[Nat, Nat], Nat],
					P, Q *Expr[Fun3[Prod[Nat, Nat], Nat, Nat, Nat]],
					C *Expr[Fun[Prod[Nat, Nat], Fun3[Nat, Nat, Nat, Int]]],
					F *Arrow2[Nat, Nat, Int],
					positive, withinN, entries, packets, distinct, pivotInside, sizes, recurrence Fact,
				) {
					noTerminalValues := arg.Have(
						"on an interval with no terminal inside, Z is bounded and does not read the labels",
						Statement{
							Binders: "∀c d:num.",
							Hypotheses: []string{
								"c < d",
								"«count»(c, d) = 0",
							},
							Conclusion: "(∀j:num. j < 2 ^ h ⇒ |Z((c, d), j, λi:num. 0)| ≤ 2 ^ ((m + A) * (d - c - 1))) ∧ " +
								"(∀j:num. ∀x:(num → num). j < 2 ^ h ⇒ Z((c, d), j, x) = Z((c, d), j, λi:num. 0))",
						},
						Derive(func(b *Argument) {
							lo := b.FixAs[Nat]("c")
							hi := b.FixAs[Nat]("d")
							noTerminal := b.Assume()
							b.Show(
								"by the sizes of Z on (c, d)",
								By(sizes.At(lo, hi), noTerminal))
						}))
					activeTable := arg.Have(
						"at an active pivot the packets make a bounded "+
							"pivot table, and Z on the interval is its recurrence",
						Statement{
							Binders: "∀c d:num.",
							Hypotheses: []string{
								"c < d",
								"0 < «count»(c, d)",
								"S((c, d)) < s",
							},
							Conclusion: "(∀u k j y:num. " +
								"    u < 2 ^ h ∧ k < 2 ^ h ∧ j < 2 ^ h ⇒ |«pivot table»((c, d), u, k, j, y)| ≤ 2 ^ (m + A)) ∧ " +
								"(∀u:num. ∀x:(num → num). " +
								"    u < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ " +
								"    Z((c, d), u, x) = " +
								"    Σ_{k<2 ^ h} Z((c, S((c, d))), k, x) * " +
								"    Σ_{j<2 ^ h} Z((S((c, d)), d), j, x) * " +
								"    «pivot table»((c, d), u, k, j, x(S((c, d)))))",
						},
						Derive(func(b *Argument) {
							lo := b.FixAs[Nat]("c")
							hi := b.FixAs[Nat]("d")
							activeCase := b.Assume()
							bounded := b.Have(
								"each packet has a coefficient at most 2^A and labels below 2^h",
								Statement{
									Binders: "∀u y v:num.",
									Hypotheses: []string{
										"u < 2 ^ h",
										"v < 2 ^ m",
									},
									Conclusion: "|C((c, d), u, v, y)| ≤ 2 ^ A ∧ P((c, d), u, v) < 2 ^ h ∧ Q((c, d), u, v) < 2 ^ h",
								},
								Derive(func(e *Argument) {
									u := e.FixAs[Nat]("u")
									y := e.FixAs[Nat]("y")
									v := e.FixAs[Nat]("v")
									labels := e.Assume()
									e.Show(
										"by the bounds on the packets",
										By(packets.At(lo, hi, u, v, y), labels))
								}))
							b.Show(
								"the pivot table is a packet kernel",
								SplitConj(
									Case(
										"its entries are at most 2^(m + A)",
										Derive(func(e *Argument) {
											u := e.FixAs[Nat]("u")
											e.FixAs[Nat]("k")
											e.FixAs[Nat]("j")
											y := e.FixAs[Nat]("y")
											labels := e.Assume()
											e.Show(
												"so the kernel's entries are at most 2^(m + A)",
												By(
													bounded.At(u, y),
													labels,
													At(
														int_bounds.PacketKernelFold,
														m,
														h,
														A,
														e.TermAs[Fun[Nat, Nat]]("λv:num. P((c, d), u, v)"),
														e.TermAs[Fun[Nat, Nat]]("λv:num. Q((c, d), u, v)"),
														e.TermAs[Fun[Nat, Int]]("λv:num. C((c, d), u, v, y)"))))
										})),
									Case(
										"it folds the values on the two halves to the recurrence",
										Derive(func(e *Argument) {
											u := e.FixAs[Nat]("u")
											x := e.FixAs[Fun[Nat, Nat]]("x")
											labels := e.Assume()
											folded := e.Have(
												"folding the values on the halves against the kernel gives the sum over the packets",
												"Σ_{k<2 ^ h} Z((c, S((c, d))), k, x) * "+
													"(Σ_{j<2 ^ h} Z((S((c, d)), d), j, x) * "+
													"    Σ_{v<2 ^ m} COND(j = Q((c, d), u, v), COND(k = P((c, d), u, v), C((c, d), u, v, x(S((c, d)))), 0), 0)) = "+
													"Σ_{v<2 ^ m} C((c, d), u, v, x(S((c, d)))) * "+
													"Z((c, S((c, d))), P((c, d), u, v), x) * "+
													"Z((S((c, d)), d), Q((c, d), u, v), x)",
												By(
													bounded.At(u, e.TermAs[Nat]("x(S((c, d)))")),
													labels,
													At(
														int_bounds.PacketKernelFold,
														m,
														h,
														A,
														e.TermAs[Fun[Nat, Nat]]("λv:num. P((c, d), u, v)"),
														e.TermAs[Fun[Nat, Nat]]("λv:num. Q((c, d), u, v)"),
														e.TermAs[Fun[Nat, Int]]("λv:num. C((c, d), u, v, x(S((c, d))))"),
														e.TermAs[Fun[Nat, Int]]("λk:num. Z((c, S((c, d))), k, x)"),
														e.TermAs[Fun[Nat, Int]]("λj:num. Z((S((c, d)), d), j, x)"))))
											e.Show(
												"which is the recurrence, the active pivot reading its label",
												By(folded, activeCase, labels, recurrence.At(lo, hi, u, x)))
										}))))
						}))
					inactiveRow := arg.Have(
						"at an inactive pivot the packets and the right half's values make "+
							"a bounded row, which Z on the interval applies to the left half",
						Statement{
							Binders: "∀c d:num.",
							Hypotheses: []string{
								"c < d",
								"0 < «count»(c, d)",
								"¬(S((c, d)) < s)",
							},
							Conclusion: "(∀z:num. " +
								"    z < 2 ^ h ⇒ Σ_{j<2 ^ h} |«pivot row»((c, d), z, j)| ≤ 2 ^ ((m + A) * (d - S((c, d))))) ∧ " +
								"(∀j:num. ∀x:(num → num). " +
								"    j < 2 ^ h ∧ (∀i:num. i < s ⇒ x(i) < 2 ^ h) ⇒ " +
								"    Z((c, d), j, x) = Σ_{i<2 ^ h} «pivot row»((c, d), j, i) * Z((c, S((c, d))), i, x))",
						},
						Derive(func(b *Argument) {
							lo := b.FixAs[Nat]("c")
							hi := b.FixAs[Nat]("d")
							inactiveCase := b.Assume()
							inside := b.Have(
								"the pivot lies inside (c, d)",
								"c < S((c, d)) ∧ S((c, d)) < d",
								By(pivotInside.At(lo, hi), inactiveCase))
							pivot := b.TermAs[Nat]("S((c, d))")
							rightHalf := b.Have(
								"the values on the right half at the zero labelling are at most 2^((m + A)(d - S(c, d) - 1))",
								"∀k:num. |Z((S((c, d)), d), k, λi:num. 0)| ≤ 2 ^ ((m + A) * (d - S((c, d)) - 1))",
								By(sizes.At(pivot, hi), inside))
							rightExponent := b.TermAs[Nat]("(m + A) * (d - S((c, d)) - 1)")
							rightZero := b.TermAs[Fun[Nat, Int]]("λk:num. Z((S((c, d)), d), k, λi:num. 0)")
							endpoint := pairs.Snd.At(lo, hi)
							bounded := b.Have(
								"each packet has a coefficient at most 2^A, a right value at "+
									"most 2^((m + A)(d - S(c, d) - 1)) and a label below 2^h along P",
								Statement{
									Binders: "∀u v:num.",
									Hypotheses: []string{
										"u < 2 ^ h",
										"v < 2 ^ m",
									},
									Conclusion: "|C((c, d), u, v, 0)| ≤ 2 ^ A ∧ " +
										"|Z((S((c, d)), d), Q((c, d), u, v), λi:num. 0)| ≤ 2 ^ ((m + A) * (d - S((c, d)) - 1)) ∧ " +
										"P((c, d), u, v) < 2 ^ h",
								},
								Derive(func(e *Argument) {
									u := e.FixAs[Nat]("u")
									v := e.FixAs[Nat]("v")
									labels := e.Assume()
									e.Show(
										"by the bounds on the packets and on the right half",
										By(
											packets.At(lo, hi, u, v, e.TermAs[Nat]("0")),
											rightHalf.At(e.TermAs[Nat]("Q((c, d), u, v)")),
											labels))
								}))
							oneToOne := b.Have(
								"distinct packets lie at distinct labels along P",
								"∀u:num. u < 2 ^ h ⇒ injective_on({v:num | v < 2 ^ m}, λv:num. P((c, d), u, v))",
								Derive(func(e *Argument) {
									u := e.FixAs[Nat]("u")
									label := e.Assume()
									e.Show(
										"by the distinct packets at (c, d)",
										By(
											label,
											distinct.At(lo, hi, u),
											functions.InjectiveOnDef.At(
												e.TermAs[Set[Nat]]("{v:num | v < 2 ^ m}"),
												e.TermAs[Fun[Nat, Nat]]("λv:num. P((c, d), u, v)"))))
								}))
							b.Show(
								"the row is a one-to-one packet row",
								SplitConj(
									Case(
										"its total weight is at most 2^((m + A)(d - S(c, d)))",
										Derive(func(e *Argument) {
											z := e.FixAs[Nat]("z")
											label := e.Assume()
											row := e.Have(
												"so the row has total weight at most 2^(m + A + (m + A)(d - S(c, d) - 1))",
												"Σ_{i<2 ^ h} |Σ_{v<2 ^ m} COND(i = P((c, d), z, v), C((c, d), z, v, 0) * Z((S((c, d)), d), Q((c, d), z, v), λi:num. 0), 0)| ≤ "+
													"2 ^ (m + A + (m + A) * (d - S((c, d)) - 1))",
												By(
													bounded.At(z),
													oneToOne.At(z),
													label,
													At(
														int_bounds.InjectivePacketRowFold,
														m,
														h,
														A,
														rightExponent,
														e.TermAs[Fun[Nat, Nat]]("λv:num. P((c, d), z, v)"),
														e.TermAs[Fun[Nat, Nat]]("λv:num. Q((c, d), z, v)"),
														e.TermAs[Fun[Nat, Int]]("λv:num. C((c, d), z, v, 0)"),
														rightZero,
														rightZero)))
											gap := e.Have(
												"the right half is one longer than its interior",
												"1 + (d - S((c, d)) - 1) = d - S((c, d))",
												ByArith(inside))
											scaled := e.Have(
												"so (m + A)(d - S(c, d)) is (m + A)(1 + (d - S(c, d) - 1))",
												"(m + A) * (d - S((c, d))) = (m + A) * (1 + (d - S((c, d)) - 1))",
												By(gap))
											exponent := e.Have(
												"and the pivot adds m + A to the exponent of the right half",
												"m + A + (m + A) * (d - S((c, d)) - 1) = (m + A) * (d - S((c, d)))",
												ByArith(scaled))
											e.Show(
												"which is 2^((m + A)(d - S(c, d)))",
												By(row, exponent, endpoint))
										})),
									Case(
										"it folds the values on the left half to the recurrence",
										Derive(func(e *Argument) {
											j := e.FixAs[Nat]("j")
											x := e.FixAs[Fun[Nat, Nat]]("x")
											labels := e.Assume()
											folded := e.Have(
												"folding the values on the left half against the row gives the sum over the packets",
												"Σ_{i<2 ^ h} (Σ_{v<2 ^ m} COND(i = P((c, d), j, v), C((c, d), j, v, 0) * Z((S((c, d)), d), Q((c, d), j, v), λi:num. 0), 0)) * "+
													"Z((c, S((c, d))), i, x) = "+
													"Σ_{v<2 ^ m} C((c, d), j, v, 0) * "+
													"Z((c, S((c, d))), P((c, d), j, v), x) * "+
													"Z((S((c, d)), d), Q((c, d), j, v), λi:num. 0)",
												By(
													bounded.At(j),
													oneToOne.At(j),
													labels,
													At(
														int_bounds.InjectivePacketRowFold,
														m,
														h,
														A,
														rightExponent,
														e.TermAs[Fun[Nat, Nat]]("λv:num. P((c, d), j, v)"),
														e.TermAs[Fun[Nat, Nat]]("λv:num. Q((c, d), j, v)"),
														e.TermAs[Fun[Nat, Int]]("λv:num. C((c, d), j, v, 0)"),
														e.TermAs[Fun[Nat, Int]]("λk:num. Z((c, S((c, d))), k, x)"),
														rightZero)))
											noTerminal := e.Have(
												"the right half has no terminal inside, the pivot being none",
												"«count»(S((c, d)), d) = 0",
												ByArith(inactiveCase, inside))
											independent := e.Have(
												"so the values on the right half do not read the labels",
												"∀k:num. Z((S((c, d)), d), k, x) = Z((S((c, d)), d), k, λi:num. 0)",
												By(sizes.At(pivot, hi), inside, noTerminal))
											recurrent := e.Have(
												"Z on (c, d) is the recurrence, with the coefficients at the label 0 of the inactive pivot",
												"Z((c, d), j, x) = "+
													"Σ_{v<2 ^ m} C((c, d), j, v, 0) * "+
													"Z((c, S((c, d))), P((c, d), j, v), x) * "+
													"Z((S((c, d)), d), Q((c, d), j, v), x)",
												By(recurrence.At(lo, hi, j, x), inactiveCase, labels))
											zeroLabels := e.Have(
												"whose right factors read the zero labelling",
												"Σ_{v<2 ^ m} C((c, d), j, v, 0) * "+
													"Z((c, S((c, d))), P((c, d), j, v), x) * "+
													"Z((S((c, d)), d), Q((c, d), j, v), x) = "+
													"Σ_{v<2 ^ m} C((c, d), j, v, 0) * "+
													"Z((c, S((c, d))), P((c, d), j, v), x) * "+
													"Z((S((c, d)), d), Q((c, d), j, v), λi:num. 0)",
												By(
													independent,
													int_sum.Congruence.At(
														e.TermAs[Set[Nat]]("{v:num | v < 2 ^ m}"),
														e.TermAs[Fun[Nat, Int]](
															"λv:num. "+
																"    C((c, d), j, v, 0) * "+
																"    Z((c, S((c, d))), P((c, d), j, v), x) * "+
																"    Z((S((c, d)), d), Q((c, d), j, v), x)"),
														e.TermAs[Fun[Nat, Int]](
															"λv:num. "+
																"    C((c, d), j, v, 0) * "+
																"    Z((c, S((c, d))), P((c, d), j, v), x) * "+
																"    Z((S((c, d)), d), Q((c, d), j, v), λi:num. 0)"))))
											e.Show(
												"hence Z on (c, d) is the row applied to the values on the left half",
												By(folded, zeroLabels, recurrent, endpoint))
										}))))
						}))
					nonEmpty := arg.Have(
						"(0, N) is an interval",
						"0 < N",
						ByArith(positive, withinN))
					rootInterval := arg.Have(
						"so (0, N) is realized against the identity row",
						"«realized»(0, N, 0, m + A, λz:num. λj:num. COND(j = z, int_of_num(1), 0))",
						By(
							nonEmpty,
							At(int_bounds.RowKernelIdentityBound, h),
							noTerminalValues,
							pivotInside,
							activeTable,
							inactiveRow,
							At(
								realizeIntervalWithIncomingRow,
								s,
								h,
								arg.TermAs[Nat]("m + A"),
								S,
								Z,
								arg.TermAs[Fun2[Prod[Nat, Nat], Nat, Fun3[Nat, Nat, Nat, Int]]]("«pivot table»"),
								arg.TermAs[Fun3[Prod[Nat, Nat], Nat, Nat, Int]]("«pivot row»"),
								arg.TermAs[Nat]("0"),
								N,
								arg.TermAs[Nat]("0"),
								arg.TermAs[Fun2[Nat, Nat, Int]]("λz:num. λj:num. COND(j = z, int_of_num(1), 0)"))))
					arg.Show(
						"the root adapter with table F completes the disk",
						By(
							positive,
							withinN,
							entries,
							rootInterval,
							At(completeDiskFromInterval, s, N, h, arg.TermAs[Nat]("m + A"), Z, F)))
				})
			// Replacing the right end label of the triple a code u decodes to by a row label
			// v below 2^B gives a code below 2^h which determines v, as it decodes back to
			// the triple; replacing the left end gives a code below 2^h too. A label u off
			// the codes is kept as it is.
			packingPreservesCoordinates := ctx.Lemma(Statement{
				Binders: "∀T B h:num. " +
					"∀D:(num → prod(num, prod(num, num))). " +
					"∀E:(prod(num, prod(num, num)) → num). " +
					"∀u v w:num.",
				Hypotheses: []string{
					"∀i:num. i ∈ «codes» ⇒ D(i) ∈ «triples» ∧ E(D(i)) = i",
					"∀q:prod(num, prod(num, num)). q ∈ «triples» ⇒ E(q) ∈ «codes» ∧ D(E(q)) = q",
					"T + B + B ≤ h",
					"v < 2 ^ B",
					"w < 2 ^ B",
				},
				Conclusion: "«left code»(u, v) < 2 ^ h ∧ " +
					"«right code»(u, v) < 2 ^ h ∧ " +
					"(«left code»(u, v) = «left code»(u, w) ⇒ v = w)",
				Abbrev: Abbrev{
					{Name: "left code", Text: "λk:num. λr:num. " +
						"    COND(k ∈ «codes», E((fst(D(k)), fst(snd(D(k))), r)), r)"},
					{Name: "right code", Text: "λk:num. λr:num. " +
						"    COND(k ∈ «codes», E((fst(D(k)), r, snd(snd(D(k))))), r)"},
				},
			},
				func(
					arg *Argument,
					T, B, h *Expr[Nat],
					D *Expr[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]],
					E *Expr[Fun[Prod[Nat, Prod[Nat, Nat]], Nat]],
					u, v, w *Expr[Nat],
					decodes, encodes, fits, rowV, rowW Fact,
				) {
					rows := arg.TermAs[Set[Nat]]("{v:num | v < 2 ^ B}")
					arg.Cases(arg.TermAs[Bool]("u ∈ «codes»"))
					arg.When(
						"a code u has an end label of its triple replaced",
						func(b *Argument, code Fact) {
							thinSet := b.TermAs[Set[Nat]]("{t:num | t < 2 ^ T}")
							rowPairs := b.TermAs[Set[Prod[Nat, Nat]]]("set_cross({v:num | v < 2 ^ B}, {v:num | v < 2 ^ B})")
							thin := b.TermAs[Nat]("fst(D(u))")
							leftEnd := b.TermAs[Nat]("fst(snd(D(u)))")
							rightEnd := b.TermAs[Nat]("snd(snd(D(u)))")
							powers := b.Have(
								"the codes lie below 2^h",
								"2 ^ (T + B + B) ≤ 2 ^ h",
								By(fits, nat_order.PowTwoMonotone.At(b.TermAs[Nat]("T + B + B"), h)))
							decoded := b.Have(
								"u decodes to a triple",
								"D(u) ∈ «triples»",
								By(code, decodes.At(u)))
							coordinates := b.Have(
								"whose coordinates lie below 2^T, 2^B and 2^B",
								"fst(D(u)) < 2 ^ T ∧ fst(snd(D(u))) < 2 ^ B ∧ snd(snd(D(u))) < 2 ^ B",
								BySets(
									decoded,
									set_product.InCrossProjections.At(thinSet, rowPairs, b.TermAs[Prod[Nat, Prod[Nat, Nat]]]("D(u)")),
									set_product.InCrossProjections.At(rows, rows, b.TermAs[Prod[Nat, Nat]]("snd(D(u))"))))
							leftTriple := b.Have(
								"with v as its right end it is a triple",
								"(fst(D(u)), fst(snd(D(u))), v) ∈ «triples»",
								BySets(
									coordinates,
									rowV,
									set_product.InCross.At(thinSet, rowPairs, thin, b.TermAs[Prod[Nat, Nat]]("(fst(snd(D(u))), v)")),
									set_product.InCross.At(rows, rows, leftEnd, v)))
							leftCode := b.Have(
								"whose code is a code decoding back to it",
								"E((fst(D(u)), fst(snd(D(u))), v)) ∈ «codes» ∧ "+
									"D(E((fst(D(u)), fst(snd(D(u))), v))) = (fst(D(u)), fst(snd(D(u))), v)",
								By(leftTriple, encodes.At(b.TermAs[Prod[Nat, Prod[Nat, Nat]]]("(fst(D(u)), fst(snd(D(u))), v)"))))
							leftBelow := b.Have(
								"so it lies below 2^(T + B + B)",
								"E((fst(D(u)), fst(snd(D(u))), v)) < 2 ^ (T + B + B)",
								BySets(leftCode))
							rightTriple := b.Have(
								"with v as its left end it is a triple",
								"(fst(D(u)), v, snd(snd(D(u)))) ∈ «triples»",
								BySets(
									coordinates,
									rowV,
									set_product.InCross.At(thinSet, rowPairs, thin, b.TermAs[Prod[Nat, Nat]]("(v, snd(snd(D(u))))")),
									set_product.InCross.At(rows, rows, v, rightEnd)))
							rightBelow := b.Have(
								"whose code lies below 2^(T + B + B)",
								"E((fst(D(u)), v, snd(snd(D(u))))) < 2 ^ (T + B + B)",
								BySets(
									rightTriple,
									encodes.At(b.TermAs[Prod[Nat, Prod[Nat, Nat]]]("(fst(D(u)), v, snd(snd(D(u))))"))))
							otherTriple := b.Have(
								"with w as its right end it is a triple",
								"(fst(D(u)), fst(snd(D(u))), w) ∈ «triples»",
								BySets(
									coordinates,
									rowW,
									set_product.InCross.At(thinSet, rowPairs, thin, b.TermAs[Prod[Nat, Nat]]("(fst(snd(D(u))), w)")),
									set_product.InCross.At(rows, rows, leftEnd, w)))
							otherCode := b.Have(
								"whose code decodes back to it",
								"D(E((fst(D(u)), fst(snd(D(u))), w))) = (fst(D(u)), fst(snd(D(u))), w)",
								By(otherTriple, encodes.At(b.TermAs[Prod[Nat, Prod[Nat, Nat]]]("(fst(D(u)), fst(snd(D(u))), w)"))))
							b.Show(
								"both codes lie below 2^h, and the right end is read back off the code",
								SplitConjAll(
									Case(
										"the code with v as right end lies below 2^(T + B + B) ≤ 2^h",
										ByArith(code, powers, leftBelow)),
									Case(
										"the code with v as left end lies below 2^(T + B + B) ≤ 2^h",
										ByArith(code, powers, rightBelow)),
									Case(
										"two codes with right ends v and w agree only if v = w",
										Derive(func(g *Argument) {
											same := g.Assume()
											codesAgree := g.Have(
												"the codes of the two triples agree",
												"E((fst(D(u)), fst(snd(D(u))), v)) = E((fst(D(u)), fst(snd(D(u))), w))",
												By(code, same))
											triplesAgree := g.Have(
												"so do the triples they decode to",
												"(fst(D(u)), fst(snd(D(u))), v) = (fst(D(u)), fst(snd(D(u))), w)",
												By(codesAgree, leftCode, otherCode))
											g.Show(
												"whose right ends are v and w",
												By(
													triplesAgree,
													pairs.PairEq.At(
														thin,
														g.TermAs[Prod[Nat, Nat]]("(fst(snd(D(u))), v)"),
														thin,
														g.TermAs[Prod[Nat, Nat]]("(fst(snd(D(u))), w)")),
													pairs.PairEq.At(leftEnd, v, leftEnd, w)))
										}))))
						})
					arg.Otherwise(
						"a label u off the codes is kept as it is",
						func(b *Argument, offCode Fact) {
							rowWidth := b.Have(
								"the width B of a row label is at most h",
								"B ≤ h",
								ByArith(fits))
							rowsBelow := b.Have(
								"so the row labels lie below 2^h",
								"2 ^ B ≤ 2 ^ h",
								By(rowWidth, nat_order.PowTwoMonotone.At(B, h)))
							b.Show(
								"so both codes are v, below 2^h, and v is read back off them",
								ByArith(offCode, rowsBelow, rowV))
						})
				})
			// An interval of two adjacent points has no interior, so its packed value is
			// the weight of its one chord, at most 1 in absolute value.
			adjacentChordKernelBound := ctx.Lemma(Statement{
				Binders: "∀M:set(prod(num, num)). " +
					"∀N T B s:num. " +
					"∀F:(num → num → num → num → int). " +
					"∀J:(num → prod(num, num) → num → num → int). " +
					"∀D:(num → prod(num, prod(num, num))). " +
					"∀a b j:num. " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"∀t:num. ∀q:prod(num, num). ∀d e:num. |J(t, q, d, e)| ≤ 1",
					"a + 1 = b",
				},
				Conclusion: "|«packed»(x, a, b, j)| ≤ 1",
			},
				func(
					arg *Argument,
					M *Expr[Set[Prod[Nat, Nat]]],
					N, T, B, s *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					J *Expr[Fun[Nat, Fun3[Prod[Nat, Nat], Nat, Nat, Int]]],
					D *Expr[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]],
					a, b, j *Expr[Nat],
					x *Arrow[Nat, Nat],
					chordsBounded, adjacent Fact,
				) {
					thin := arg.TermAs[Nat]("fst(D(j))")
					leftEnd := arg.TermAs[Nat]("fst(snd(D(j)))")
					rightEnd := arg.TermAs[Nat]("snd(snd(D(j)))")
					active := arg.Assuming(
						arg.TermAs[Bool]("a < b ∧ b ≤ N ∧ (a, b) ∈ M ∧ j ∈ «codes»"),
						"off an active chord or code the packed value is 0",
						Given(func(side *Argument, inactive Fact) {
							side.Show(
								"|0| ≤ 1",
								ByArith(inactive, int_ring.AbsOfZero))
						}))
					weight := arg.Have(
						"with no interior, the weight of (a, b) is the weight of its one chord",
						"«weight»(x, fst(D(j)), a, b, fst(snd(D(j))), snd(snd(D(j)))) = "+
							"J(fst(D(j)), (a, b), fst(snd(D(j))), snd(snd(D(j))))",
						By(
							adjacent,
							active,
							At(
								adjacentIntervalWeight,
								a,
								b,
								leftEnd,
								rightEnd,
								M,
								arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. {v:num | v < 2 ^ B}"),
								arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λr:num. F(fst(D(j)), i, r, COND(i < s, x(i), 0))"),
								arg.TermAs[Fun3[Prod[Nat, Nat], Nat, Nat, Int]](
									"λq:prod(num, num). λl:num. λr:num. J(fst(D(j)), q, l, r)"))))
					arg.Show(
						"which is at most 1",
						By(active, weight, chordsBounded.At(thin, arg.TermAs[Prod[Nat, Nat]]("(a, b)"), leftEnd, rightEnd)))
				})

			// The root weight sums over the labellings of all the sites below N. Taken
			// apart at the site 0, it sums over the label d at 0 of the factor of F at 0
			// times the weight of (0, N) with end labels d and 0: in the chords' end
			// labels the vertex N reads 0, and 0 reads d.
			collectRootRows := ctx.Lemma(Statement{
				Binders: "∀M:set(prod(num, num)). " +
					"∀N B s:num. " +
					"∀F:(num → num → num → num → int). " +
					"∀J:(num → prod(num, num) → num → num → int). " +
					"∀t:num. " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"0 < N",
				},
				Conclusion: "Σ_{d<2 ^ B} F(t, 0, d, COND(0 < s, x(0), 0)) * «weight»(x, t, 0, N, d, 0) = " +
					"Σ_{y∈indexed_functions({i:num | i < N}, λi:num. 0, λi:num. {v:num | v < 2 ^ B})} «root weight»(y)",
				Abbrev: Abbrev{
					{Name: "root weight", Text: "λy:(num → num). " +
						"    (Π_{i<N} F(t, i, y(i), COND(i < s, x(i), 0))) * " +
						"    Π_{q∈«chords»(0, N)} J(t, q, COND(fst(q) = N, 0, y(fst(q))), COND(snd(q) = N, 0, y(snd(q))))"},
					{Name: "interior", Text: "{i:num | 0 < i ∧ i < N}"},
					{Name: "labels", Text: "indexed_functions(«interior», λi:num. 0, λi:num. {v:num | v < 2 ^ B})"},
					{Name: "interior weight", Text: "λd:num. λy:(num → num). " +
						"    (Π_{i∈«interior»} F(t, i, y(i), COND(i < s, x(i), 0))) * " +
						"    Π_{q∈«chords»(0, N)} J(t, q, «end labels»(0, N, d, 0, y, fst(q)), «end labels»(0, N, d, 0, y, snd(q)))"},
				},
			},
				func(
					arg *Argument,
					M *Expr[Set[Prod[Nat, Nat]]],
					N, B, s *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					J *Expr[Fun[Nat, Fun3[Prod[Nat, Nat], Nat, Nat, Int]]],
					t *Expr[Nat],
					x *Arrow[Nat, Nat],
					positive Fact,
				) {
					multiplication := arg.TermAs[Op[Int]]("int_mul")
					interior := arg.TermAs[Set[Nat]]("«interior»")
					labels := arg.TermAs[Set[Fun[Nat, Nat]]]("«labels»")
					membership := arg.Have(
						"a site is 0 or an interior site, as 0 < N",
						"∀i:num. i < N ⇔ i = 0 ∨ (0 < i ∧ i < N)",
						ByArith(positive))
					sites := arg.Have(
						"so the sites are 0 and the interior ones",
						"{i:num | i < N} = insert(0, «interior»)",
						BySets(membership))
					interiorFinite := arg.Have(
						"the interior sites form a finite set without 0, and each set of labels is finite",
						"finite(«interior») ∧ 0 ∉ «interior» ∧ (∀i:num. finite({v:num | v < 2 ^ B}))",
						SplitConjAll(
							Case(
								"the interior sites are among the finitely many sites",
								Derive(func(b *Argument) {
									sitesSet := b.TermAs[Set[Nat]]("{i:num | i < N}")
									within := b.Have(
										"the interior sites are sites",
										"«interior» ⊆ {i:num | i < N}",
										BySets())
									b.Show(
										"a subset of a finite set is finite",
										By(within, num_segment.FiniteBelowStrict.At(N), finite_set.FiniteSubset.At(interior, sitesSet)))
								})),
							Case(
								"0 is not an interior site",
								Derive(func(b *Argument) {
									irreflexive := b.Have(
										"0 is not positive",
										"¬(0 < 0)",
										ByArith())
									b.Show(
										"so 0 is not interior",
										BySets(irreflexive))
								})),
							Case(
								"the labels below 2^B are finitely many",
								By(num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("2 ^ B"))))))
					inserted := arg.Have(
						"over the interior sites with 0 added, the labellings split at the label d of 0",
						"Σ_{y∈indexed_functions(insert(0, «interior»), λi:num. 0, λi:num. {v:num | v < 2 ^ B})} «root weight»(y) = "+
							"Σ_{d<2 ^ B} Σ_{y∈«labels»} «root weight»(λi:num. COND(i = 0, d, y(i)))",
						By(
							interiorFinite,
							int_bounds.AssignmentSumInsert.At(
								interior,
								arg.TermAs[Nat]("0"),
								arg.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. {v:num | v < 2 ^ B}"),
								arg.TermAs[Fun[Fun[Nat, Nat], Int]]("«root weight»"))))
					split := arg.Have(
						"so the sum over the labellings of the sites splits at the label d of 0",
						"Σ_{y∈indexed_functions({i:num | i < N}, λi:num. 0, λi:num. {v:num | v < 2 ^ B})} «root weight»(y) = "+
							"Σ_{d<2 ^ B} Σ_{y∈«labels»} «root weight»(λi:num. COND(i = 0, d, y(i)))",
						By(sites, inserted))
					peeled := arg.Have(
						"with d at 0, the site product is the factor at 0 times the product over the interior",
						"∀d:num. ∀y:(num → num). "+
							"    Π_{i<N} F(t, i, COND(i = 0, d, y(i)), COND(i < s, x(i), 0)) = "+
							"    F(t, 0, d, COND(0 < s, x(0), 0)) * Π_{i∈«interior»} F(t, i, y(i), COND(i < s, x(i), 0))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("d")
							b.FixAs[Fun[Nat, Nat]]("y")
							atZero := b.Have(
								"the product over the interior with 0 added is the factor at 0 times the rest",
								"Π_{i∈insert(0, «interior»)} F(t, i, COND(i = 0, d, y(i)), COND(i < s, x(i), 0)) = "+
									"F(t, 0, COND(0 = 0, d, y(0)), COND(0 < s, x(0), 0)) * "+
									"Π_{i∈«interior»} F(t, i, COND(i = 0, d, y(i)), COND(i < s, x(i), 0))",
								By(interiorFinite, int_product.IntProductClauses))
							offZero := b.Have(
								"at an interior site the label is y(i)",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i ∈ «interior»",
									},
									Conclusion: "F(t, i, COND(i = 0, d, y(i)), COND(i < s, x(i), 0)) = " +
										"F(t, i, y(i), COND(i < s, x(i), 0))",
								},
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									inside := c.Assume()
									above := c.Have(
										"an interior site is positive",
										"0 < i",
										BySets(inside))
									nonzero := c.Have(
										"so it is not 0",
										"i ≠ 0",
										ByArith(above))
									c.Show(
										"and the label there is y(i)",
										By(nonzero))
								}))
							interiorProduct := b.Have(
								"so the products over the interior agree",
								"Π_{i∈«interior»} F(t, i, COND(i = 0, d, y(i)), COND(i < s, x(i), 0)) = "+
									"Π_{i∈«interior»} F(t, i, y(i), COND(i < s, x(i), 0))",
								By(
									offZero,
									monoidal.Congruence.At(
										multiplication,
										interior,
										b.TermAs[Fun[Nat, Int]]("λi:num. F(t, i, COND(i = 0, d, y(i)), COND(i < s, x(i), 0))"),
										b.TermAs[Fun[Nat, Int]]("λi:num. F(t, i, y(i), COND(i < s, x(i), 0))")),
									int_ring.MonoidalMul,
									int_product.IntProductDef))
							b.Show(
								"the sites being 0 and the interior ones, the site product splits off the factor at 0",
								By(Normalized, sites, interiorProduct, atZero))
						}))
					ordered := arg.Have(
						"an end label reads 0 at N and d at 0 in either order, as 0 ≠ N",
						"∀z d:num. ∀y:(num → num). "+
							"    COND(z = N, 0, COND(z = 0, d, y(z))) = COND(z = 0, d, COND(z = N, 0, y(z)))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("z")
							b.FixAs[Nat]("d")
							b.FixAs[Fun[Nat, Nat]]("y")
							b.Cases(b.TermAs[Bool]("z = 0"))
							b.When(
								"at z = 0 both read d",
								func(c *Argument, atZero Fact) {
									c.Show(
										"z is not N",
										ByArith(atZero, positive))
								})
							b.Otherwise(
								"elsewhere both read the label at N or y(z)",
								func(c *Argument, offZero Fact) {
									c.Show(
										"the test for 0 fails",
										ByArith(offZero, positive))
								})
						}))
					factored := arg.Have(
						"with d at 0, the root weight is the factor at 0 times the interior weight with end labels d and 0",
						"∀d:num. ∀y:(num → num). "+
							"    «root weight»(λi:num. COND(i = 0, d, y(i))) = "+
							"    F(t, 0, d, COND(0 < s, x(0), 0)) * «interior weight»(d, y)",
						Derive(func(b *Argument) {
							d := b.FixAs[Nat]("d")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							endLabels := b.Have(
								"at each chord the end labels agree in the two orders",
								Statement{
									Binders: "∀q:prod(num, num).",
									Hypotheses: []string{
										"q ∈ «chords»(0, N)",
									},
									Conclusion: "J(t, " +
										"    q, " +
										"    COND(fst(q) = N, 0, COND(fst(q) = 0, d, y(fst(q)))), " +
										"    COND(snd(q) = N, 0, COND(snd(q) = 0, d, y(snd(q))))) = " +
										"J(t, q, «end labels»(0, N, d, 0, y, fst(q)), «end labels»(0, N, d, 0, y, snd(q)))",
								},
								Derive(func(c *Argument) {
									c.FixAs[Prod[Nat, Nat]]("q")
									c.Assume()
									c.Show(
										"read both ends of q in either order",
										By(ordered.At(c.TermAs[Nat]("fst(q)"), d, y), ordered.At(c.TermAs[Nat]("snd(q)"), d, y)))
								}))
							chordProduct := b.Have(
								"so the chord products agree",
								"Π_{q∈«chords»(0, N)} J(t, q, COND(fst(q) = N, 0, COND(fst(q) = 0, d, y(fst(q)))), COND(snd(q) = N, 0, COND(snd(q) = 0, d, y(snd(q))))) = "+
									"Π_{q∈«chords»(0, N)} J(t, q, «end labels»(0, N, d, 0, y, fst(q)), «end labels»(0, N, d, 0, y, snd(q)))",
								By(
									endLabels,
									monoidal.Congruence.At(
										multiplication,
										b.TermAs[Set[Prod[Nat, Nat]]]("«chords»(0, N)"),
										b.TermAs[Fun[Prod[Nat, Nat], Int]](
											"λq:prod(num, num). "+
												"    J(t, "+
												"        q, "+
												"        COND(fst(q) = N, 0, COND(fst(q) = 0, d, y(fst(q)))), "+
												"        COND(snd(q) = N, 0, COND(snd(q) = 0, d, y(snd(q)))))"),
										b.TermAs[Fun[Prod[Nat, Nat], Int]](
											"λq:prod(num, num). "+
												"    J(t, q, «end labels»(0, N, d, 0, y, fst(q)), «end labels»(0, N, d, 0, y, snd(q)))")),
									int_ring.MonoidalMul,
									int_product.IntProductDef))
							regrouped := b.Have(
								"the factor at 0 times the two products regroups",
								"F(t, 0, d, COND(0 < s, x(0), 0)) * "+
									"(Π_{i∈«interior»} F(t, i, y(i), COND(i < s, x(i), 0))) * "+
									"(Π_{q∈«chords»(0, N)} J(t, q, «end labels»(0, N, d, 0, y, fst(q)), «end labels»(0, N, d, 0, y, snd(q)))) = "+
									"F(t, 0, d, COND(0 < s, x(0), 0)) * «interior weight»(d, y)",
								By(int_ring.MulAssoc))
							b.Show(
								"so the root weight splits off the factor at 0",
								By(peeled.At(d, y), regrouped, chordProduct))
						}))
					finiteLabels := arg.Have(
						"the labellings of the interior are finitely many",
						"finite(«labels»)",
						By(
							interiorFinite,
							indexed_functions.IndexedFunctionsFinite.At(
								interior,
								arg.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
								arg.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. {v:num | v < 2 ^ B}"))))
					inner := arg.Have(
						"for each d, the sum over the labellings of the interior factors out the factor at 0",
						"∀d:num. "+
							"    Σ_{y∈«labels»} «root weight»(λi:num. COND(i = 0, d, y(i))) = "+
							"    F(t, 0, d, COND(0 < s, x(0), 0)) * Σ_{y∈«labels»} «interior weight»(d, y)",
						Derive(func(b *Argument) {
							d := b.FixAs[Nat]("d")
							termwise := b.Have(
								"term by term, the root weight is the factor at 0 times the interior weight",
								"Σ_{y∈«labels»} «root weight»(λi:num. COND(i = 0, d, y(i))) = "+
									"Σ_{y∈«labels»} F(t, 0, d, COND(0 < s, x(0), 0)) * «interior weight»(d, y)",
								By(
									factored.At(d),
									int_sum.Congruence.At(
										labels,
										b.TermAs[Fun[Fun[Nat, Nat], Int]]("λy:(num → num). «root weight»(λi:num. COND(i = 0, d, y(i)))"),
										b.TermAs[Fun[Fun[Nat, Nat], Int]](
											"λy:(num → num). F(t, 0, d, COND(0 < s, x(0), 0)) * «interior weight»(d, y)"))))
							scaled := b.Have(
								"the constant factor comes out of the sum",
								"Σ_{y∈«labels»} F(t, 0, d, COND(0 < s, x(0), 0)) * «interior weight»(d, y) = "+
									"F(t, 0, d, COND(0 < s, x(0), 0)) * Σ_{y∈«labels»} «interior weight»(d, y)",
								By(
									finiteLabels,
									int_sum.ScalarLeft.At(
										b.TermAs[Int]("F(t, 0, d, COND(0 < s, x(0), 0))"),
										labels,
										b.TermAs[Fun[Fun[Nat, Nat], Int]]("λy:(num → num). «interior weight»(d, y)"))))
							b.Show(
								"hence the sum is the factor at 0 times the interior sum",
								By(scaled, termwise))
						}))
					outer := arg.Have(
						"so summing over d gives the split sum",
						"Σ_{d<2 ^ B} F(t, 0, d, COND(0 < s, x(0), 0)) * Σ_{y∈«labels»} «interior weight»(d, y) = "+
							"Σ_{d<2 ^ B} Σ_{y∈«labels»} «root weight»(λi:num. COND(i = 0, d, y(i)))",
						By(
							inner,
							int_sum.Congruence.At(
								arg.TermAs[Set[Nat]]("{v:num | v < 2 ^ B}"),
								arg.TermAs[Fun[Nat, Int]](
									"λd:num. F(t, 0, d, COND(0 < s, x(0), 0)) * Σ_{y∈«labels»} «interior weight»(d, y)"),
								arg.TermAs[Fun[Nat, Int]]("λd:num. Σ_{y∈«labels»} «root weight»(λi:num. COND(i = 0, d, y(i)))"))))
					arg.Show(
						"hence the root weight collects the label at 0",
						By(split, outer))
				})
			// Where each D(i) carries the row codes of site i one-to-one onto its row
			// rectangle, the rows D(i, y(i)) decoded from a labelling y of the sites by
			// row codes assemble into a labelling of the square below the widths u.
			rowsDecodeIntoRectangle := ctx.Lemma(Statement{
				Binders: "∀N:num. ∀u:(prod(num, num) → num). ∀D:(num → num → num → num). ∀y:(num → num).",
				Hypotheses: []string{
					"∀i:num. " +
						"    i < N ⇒ " +
						"    (∀v:num. v ∈ «row codes»(i) ⇒ D(i, v) ∈ «row rectangle»(i)) ∧ " +
						"    (∀a:(num → num). a ∈ «row rectangle»(i) ⇒ ∃v:num. v ∈ «row codes»(i) ∧ D(i, v) = a) ∧ " +
						"    injective_on(«row codes»(i), D(i))",
					"y ∈ «row words»",
				},
				Conclusion: "«table» ∈ «square»",
			},
				func(
					a *Argument,
					N *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					y *Arrow[Nat, Nat],
					rowCodes, labelled Fact,
				) {
					sites := a.TermAs[Set[Nat]]("{i:num | i < N}")
					rows := a.Have(
						"each row D(i, y(i)) lies in the row rectangle of i",
						"∀i:num. i ∈ {i:num | i < N} ⇒ D(i, y(i)) ∈ «row rectangle»(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							site := b.Assume()
							code := b.Have(
								"the label y(i) is a row code of i",
								"y(i) ∈ «row codes»(i)",
								By(
									site,
									labelled,
									indexed_functions.IndexedFunctionsCoordinate.At(
										sites,
										b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
										b.TermAs[Fun2[Nat, Nat, Bool]]("«row codes»"),
										i,
										y)))
							b.Show(
								"so D(i) decodes it into the row rectangle",
								By(code, site, rowCodes.At(i)))
						}))
					assembled := a.Have(
						"so the rows assemble into a labelling of the square",
						"(λp:prod(num, num). "+
							"    COND(fst(p) ∈ {i:num | i < N} ∧ snd(p) ∈ {i:num | i < N}, "+
							"        D(fst(p), y(fst(p)), snd(p)), "+
							"        0)) ∈ "+
							"«square»",
						By(
							rows,
							int_bounds.IndexedFunctionsFromRows.At(
								sites,
								a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λp:prod(num, num). {v:num | v < 2 ^ u(p)}"),
								a.TermAs[Op[Nat]]("λi:num. λj:num. D(i, y(i), j)"))))
					a.Show(
						"which is the table",
						BySets(assembled))
				})
			// Where f carries S one-to-one onto T, f and its inverse on S undo each other
			// on both sides.
			inverseOnBothSides := ctx.Lemma(Statement{
				Binders: "∀S:set(A). ∀T:set(B). ∀f:(A → B).",
				Hypotheses: []string{
					"∀a:A. a ∈ S ⇒ f(a) ∈ T",
					"∀b:B. b ∈ T ⇒ ∃a:A. a ∈ S ∧ f(a) = b",
					"injective_on(S, f)",
				},
				Conclusion: "(∀a:A. a ∈ S ⇒ f(a) ∈ T ∧ inverse_on(S, f, f(a)) = a) ∧ " +
					"(∀b:B. b ∈ T ⇒ inverse_on(S, f, b) ∈ S ∧ f(inverse_on(S, f, b)) = b)",
			},
				func(
					arg *Argument,
					S *Expr[Set[A]],
					T *Expr[Set[B]],
					f *Arrow[A, B],
					into, onto, injective Fact,
				) {
					arg.Show(
						"the inverse of f on S undoes it on both sides",
						SplitConj(
							Case(
								"the inverse undoes f on S, f being one-to-one there",
								Derive(func(b *Argument) {
									x := b.FixAs[A]("a")
									inS := b.Assume()
									b.Show(
										"by the left inverse",
										By(inS, into, injective, functions.InverseOnLeft.At(S, f, x)))
								})),
							Case(
								"f maps the inverse of a point of T back to it, f being onto T",
								Derive(func(b *Argument) {
									y := b.FixAs[B]("b")
									inT := b.Assume()
									image := b.Have(
										"b is f of a point of S",
										"b ∈ image(f, S)",
										BySets(inT, onto))
									b.Show(
										"so the inverse picks such a point",
										By(image, functions.InverseOnIn.At(S, f, y), functions.InverseOnRight.At(S, f, y)))
								}))))
				})
			// With f and g inverse between S and W, d and e inverse between T and J,
			// and n sending R ⊆ W into J, the pairs (c, a) whose code d(c) is n(f(a))
			// for f(a) in R are carried one-to-one onto R by q ↦ f(snd(q)), whose
			// inverse is b ↦ (e(n(b)), g(b)).
			matchThinCodeToRows := ctx.Lemma(Statement{
				Binders: "∀S:set(A). " +
					"∀R W:set(B). " +
					"∀T:set(C). " +
					"∀J:set(D). " +
					"∀f:(A → B). " +
					"∀g:(B → A). " +
					"∀d:(C → D). " +
					"∀e:(D → C). " +
					"∀n:(B → D).",
				Hypotheses: []string{
					"R ⊆ W",
					"∀a:A. a ∈ S ⇒ f(a) ∈ W ∧ g(f(a)) = a",
					"∀b:B. b ∈ W ⇒ g(b) ∈ S ∧ f(g(b)) = b",
					"∀c:C. c ∈ T ⇒ d(c) ∈ J ∧ e(d(c)) = c",
					"∀j:D. j ∈ J ⇒ e(j) ∈ T ∧ d(e(j)) = j",
					"∀b:B. b ∈ R ⇒ n(b) ∈ J",
				},
				Conclusion: "injective_on(«matched», λq:prod(C, A). f(snd(q))) ∧ " +
					"image(λq:prod(C, A). f(snd(q)), «matched») = R",
				Abbrev: Abbrev{
					{Name: "matched", Text: "{q:prod(C, A) | " +
						"    fst(q) ∈ T ∧ snd(q) ∈ S ∧ f(snd(q)) ∈ R ∧ d(fst(q)) = n(f(snd(q)))}"},
				},
			},
				func(
					a *Argument,
					S *Expr[Set[A]],
					R, W *Expr[Set[B]],
					T *Expr[Set[C]],
					J *Expr[Set[D]],
					f *Arrow[A, B],
					g *Arrow[B, A],
					d *Arrow[C, D],
					e *Arrow[D, C],
					n *Arrow[B, D],
					inside, gUndoesF, fUndoesG, eUndoesD, dUndoesE, nIntoJ Fact,
				) {
					inverse := a.Have(
						"q ↦ f(snd(q)) and b ↦ (e(n(b)), g(b)) undo each other between the matched pairs and R",
						"(∀q:prod(C, A). q ∈ «matched» ⇒ f(snd(q)) ∈ R ∧ (e(n(f(snd(q)))), g(f(snd(q)))) = q) ∧ "+
							"(∀b:B. b ∈ R ⇒ (e(n(b)), g(b)) ∈ «matched» ∧ f(snd((e(n(b)), g(b)))) = b)",
						SplitConj(
							Case(
								"a matched pair is rebuilt from the image of its second coordinate",
								Derive(func(b *Argument) {
									q := b.FixAs[Prod[C, A]]("q")
									matched := b.Assume()
									coordinates := b.Have(
										"its coordinates are matched",
										"fst(q) ∈ T ∧ snd(q) ∈ S ∧ f(snd(q)) ∈ R ∧ d(fst(q)) = n(f(snd(q)))",
										BySets(matched))
									b.Show(
										"g recovers snd(q) and e recovers fst(q) from its code",
										By(
											Normalized,
											gUndoesF.At(b.TermAs[A]("snd(q)")),
											eUndoesD.At(b.TermAs[C]("fst(q)")),
											coordinates,
											pairs.PairEta.At(q)))
								})),
							Case(
								"a point b of R is the image of the matched pair (e(n(b)), g(b))",
								Derive(func(b *Argument) {
									point := b.FixAs[B]("b")
									inR := b.Assume()
									inW := b.Have(
										"b is in W",
										"b ∈ W",
										BySets(inR, inside))
									coded := b.Have(
										"e(n(b)) is in T with code n(b), and g(b) is in S with image b",
										"e(n(b)) ∈ T ∧ d(e(n(b))) = n(b) ∧ g(b) ∈ S ∧ f(g(b)) = b",
										By(dUndoesE.At(b.TermAs[D]("n(b)")), nIntoJ.At(point), fUndoesG.At(point), inR, inW))
									first := b.TermAs[C]("e(n(b))")
									second := b.TermAs[A]("g(b)")
									b.Show(
										"so the pair is matched and maps to b",
										SplitConj(
											Case(
												"the pair is matched",
												BySets(coded, inR, pairs.Fst.At(first, second), pairs.Snd.At(first, second))),
											Case(
												"it maps to b",
												By(Normalized, coded, pairs.Fst.At(first, second), pairs.Snd.At(first, second)))))
								}))))
					a.Show(
						"maps undoing each other are bijections",
						By(
							inverse,
							functions.TwoSidedInverseBijection.At(
								a.TermAs[Set[Prod[C, A]]]("«matched»"),
								R,
								a.TermAs[Fun[Prod[C, A], B]]("λq:prod(C, A). f(snd(q))"),
								a.TermAs[Fun[B, Prod[C, A]]]("λb:B. (e(n(b)), g(b))"))))
				})

			// The local tables of the padded recurrence are bounded: a site entry is G
			// at an accepted site, or 0, and a chord entry is an indicator.
			boundLocalNumeratorTables := ctx.Lemma(Statement{
				Binders: "∀N k:num. " +
					"∀u:(prod(num, num) → num). " +
					"∀R:(num → num → num → num). " +
					"∀d:(num → prod(num, num) → num). " +
					"∀G:(num → num → (num → num) → int). " +
					"∀A:num.",
				Hypotheses: []string{
					"∀i z:num. ∀v:(num → num). i < N ⇒ |G(i, z, v)| ≤ 2 ^ A",
				},
				Conclusion: "(∀t i v z:num. |«site table»(t, i, v, z)| ≤ 2 ^ A) ∧ " +
					"(∀t:num. ∀q:prod(num, num). ∀l r:num. |«chord indicator»(t, q, l, r)| ≤ 1)",
				Abbrev: Abbrev{
					{Name: "site table", Text: "λt i v z:num. COND(«accepted»(t, i, v), G(i, z, R(i, v)), 0)"},
				},
			},
				func(
					a *Argument,
					N, k *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					R *Expr[Fun3[Nat, Nat, Nat, Nat]],
					d *Expr[Fun2[Nat, Prod[Nat, Nat], Nat]],
					G *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Int]],
					A *Expr[Nat],
					bounded Fact,
				) {
					a.Show(
						"each entry is a bounded value or 0",
						SplitConj(
							Case(
								"a site entry is G at an accepted site, and 0 elsewhere",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("t")
									b.FixAs[Nat]("i")
									b.FixAs[Nat]("v")
									b.FixAs[Nat]("z")
									b.Cases(b.TermAs[Bool]("«accepted»(t, i, v)"))
									b.When(
										"at an accepted site the entry is G there, at most 2^A",
										func(c *Argument, accepted Fact) {
											c.Show(
												"by the bound on G at the site i < N",
												ByArith(bounded, accepted, int_ring.AbsOfZero))
										})
									b.Otherwise(
										"elsewhere the entry is 0",
										func(c *Argument, rejected Fact) {
											zero := c.Have(
												"the entry is 0",
												"«site table»(t, i, v, z) = 0",
												By(rejected))
											c.Show(
												"which is at most 2^A",
												ByArith(zero, int_ring.AbsOfZero))
										})
								})),
							Case(
								"a chord entry is 1 or 0",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("t")
									b.FixAs[Prod[Nat, Nat]]("q")
									b.FixAs[Nat]("l")
									b.FixAs[Nat]("r")
									b.Cases(b.TermAs[Bool]("«chord check»(q, l, r)"))
									b.When(
										"where the chord's two rows agree the indicator is 1",
										func(c *Argument, agree Fact) {
											one := c.Have(
												"the indicator is 1",
												"«chord indicator»(t, q, l, r) = 1",
												By(agree))
											c.Show(
												"and |1| = 1",
												ByArith(one, int_ring.AbsOfOne))
										})
									b.Otherwise(
										"elsewhere the indicator is 0",
										func(c *Argument, disagree Fact) {
											zero := c.Have(
												"the indicator is 0",
												"«chord indicator»(t, q, l, r) = 0",
												By(disagree))
											c.Show(
												"and |0| = 0",
												ByArith(zero, int_ring.AbsOfZero))
										})
								}))))
				})
			// The interval value of (a, b) at a code u — its packed value, indexed by the
			// chord — satisfies the pivot recurrence: on an active chord and code it
			// factors at the pivot p((a, b)), the halves read at the codes that put the
			// pivot's label v at their shared end; elsewhere both sides are 0.
			packedTriangulationRecurrence := ctx.Lemma(Statement{
				Binders: "∀M:set(prod(num, num)). " +
					"∀N T B s:num. " +
					"∀F:(num → num → num → num → int). " +
					"∀J:(num → prod(num, num) → num → num → int). " +
					"∀D:(num → prod(num, prod(num, num))). " +
					"∀E:(prod(num, prod(num, num)) → num). " +
					"∀p:(prod(num, num) → num). " +
					"∀a b u:num. " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"finite(M)",
					"∀l r:num. " +
						"    l + 1 < r ∧ r ≤ N ∧ (l, r) ∈ M ⇒ " +
						"    l < p((l, r)) ∧ " +
						"    p((l, r)) < r ∧ " +
						"    (l, p((l, r))) ∈ M ∧ " +
						"    (p((l, r)), r) ∈ M ∧ " +
						"    «chords»(l, r) = insert((l, r), «chords»(l, p((l, r))) ∪ «chords»(p((l, r)), r))",
					"∀i:num. i ∈ «codes» ⇒ D(i) ∈ «triples» ∧ E(D(i)) = i",
					"∀q:prod(num, prod(num, num)). q ∈ «triples» ⇒ E(q) ∈ «codes» ∧ D(E(q)) = q",
					"a + 1 < b",
				},
				Conclusion: "«interval value»((a, b), u, x) = " +
					"Σ_{v<2 ^ B} «pivot coefficient»((a, b), u, v, COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) * " +
					"«interval value»((a, «pivot»((a, b))), «left code»((a, b), u, v), x) * " +
					"«interval value»((«pivot»((a, b)), b), «right code»((a, b), u, v), x)",
				Abbrev: Abbrev{
					{Name: "left code", Text: "λc:prod(num, num). λk:num. λr:num. " +
						"    COND(k ∈ «codes», E((fst(D(k)), fst(snd(D(k))), r)), r)"},
					{Name: "right code", Text: "λc:prod(num, num). λk:num. λr:num. " +
						"    COND(k ∈ «codes», E((fst(D(k)), r, snd(snd(D(k))))), r)"},
				},
			},
				func(
					arg *Argument,
					M *Expr[Set[Prod[Nat, Nat]]],
					N, T, B, s *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					J *Expr[Fun[Nat, Fun3[Prod[Nat, Nat], Nat, Nat, Int]]],
					D *Expr[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]],
					E *Expr[Fun[Prod[Nat, Prod[Nat, Nat]], Nat]],
					p *Arrow[Prod[Nat, Nat], Nat],
					a, b, u *Expr[Nat],
					x *Arrow[Nat, Nat],
					finiteM, pivots, decodes, encodes, long Fact,
				) {
					labels := arg.TermAs[Set[Nat]]("{v:num | v < 2 ^ B}")
					recurrenceTerm := arg.TermAs[Fun[Nat, Int]](
						"λv:num. " +
							"    «pivot coefficient»((a, b), u, v, COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) * " +
							"    «interval value»((a, «pivot»((a, b))), «left code»((a, b), u, v), x) * " +
							"    «interval value»((«pivot»((a, b)), b), «right code»((a, b), u, v), x)")
					arg.Cases(arg.TermAs[Bool]("a < b ∧ b ≤ N ∧ (a, b) ∈ M ∧ u ∈ «codes»"))
					arg.When(
						"on an active chord and code, the packed value factors at the pivot",
						func(c *Argument, active Fact) {
							split := c.Have(
								"p((a, b)) splits (a, b) into two chords of M",
								"a < p((a, b)) ∧ "+
									"p((a, b)) < b ∧ "+
									"(a, p((a, b))) ∈ M ∧ "+
									"(p((a, b)), b) ∈ M ∧ "+
									"«chords»(a, b) = insert((a, b), «chords»(a, p((a, b))) ∪ «chords»(p((a, b)), b))",
								By(pivots.At(a, b), long, active))
							factored := c.Have(
								"so the packed value of (a, b) factors at p((a, b))",
								"«packed»(x, a, b, u) = "+
									"Σ_{v<2 ^ B} F(fst(D(u)), p((a, b)), v, COND(p((a, b)) < s, x(p((a, b))), 0)) * "+
									"J(fst(D(u)), (a, b), fst(snd(D(u))), snd(snd(D(u)))) * "+
									"«packed»(x, a, p((a, b)), E((fst(D(u)), fst(snd(D(u))), v))) * "+
									"«packed»(x, p((a, b)), b, E((fst(D(u)), v, snd(snd(D(u))))))",
								By(
									decodes,
									encodes,
									finiteM,
									split,
									active,
									At(replacePackedPivotLabel, M, N, T, B, s, F, J, D, E, a, b, c.TermAs[Nat]("p((a, b))"), u, x)))
							atPivot := c.Have(
								"the pivot of the long chord (a, b) is p((a, b))",
								"«pivot»((a, b)) = p((a, b))",
								By(Normalized, long, active, pairs.Fst.At(a, b), pairs.Snd.At(a, b)))
							summands := c.Have(
								"label by label, the factored summand is the recurrence summand",
								Statement{
									Binders: "∀v:num.",
									Hypotheses: []string{
										"v < 2 ^ B",
									},
									Conclusion: "F(fst(D(u)), p((a, b)), v, COND(p((a, b)) < s, x(p((a, b))), 0)) * " +
										"J(fst(D(u)), (a, b), fst(snd(D(u))), snd(snd(D(u)))) * " +
										"«packed»(x, a, p((a, b)), E((fst(D(u)), fst(snd(D(u))), v))) * " +
										"«packed»(x, p((a, b)), b, E((fst(D(u)), v, snd(snd(D(u)))))) = " +
										"«pivot coefficient»((a, b), u, v, COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) * " +
										"«interval value»((a, «pivot»((a, b))), «left code»((a, b), u, v), x) * " +
										"«interval value»((«pivot»((a, b)), b), «right code»((a, b), u, v), x)",
								},
								Derive(func(d *Argument) {
									d.FixAs[Nat]("v")
									d.Assume()
									d.Do(atPivot.Rw())
									leftCode := d.Have(
										"u is a code, so the left code is the code of (t, d, v)",
										"«left code»((a, b), u, v) = E((fst(D(u)), fst(snd(D(u))), v))",
										By(active))
									d.Do(leftCode.Rw())
									rightCode := d.Have(
										"and the right code is the code of (t, v, e)",
										"«right code»((a, b), u, v) = E((fst(D(u)), v, snd(snd(D(u)))))",
										By(active))
									d.Show(
										"the coefficient is F at the pivot times J at (a, b), and the halves are read at their codes",
										rightCode.Rw(),
										Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
										By(active, long))
								}))
							sums := c.Have(
								"so the two sums over the labels agree",
								"Σ_{v<2 ^ B} F(fst(D(u)), p((a, b)), v, COND(p((a, b)) < s, x(p((a, b))), 0)) * "+
									"J(fst(D(u)), (a, b), fst(snd(D(u))), snd(snd(D(u)))) * "+
									"«packed»(x, a, p((a, b)), E((fst(D(u)), fst(snd(D(u))), v))) * "+
									"«packed»(x, p((a, b)), b, E((fst(D(u)), v, snd(snd(D(u)))))) = "+
									"Σ_{v<2 ^ B} «pivot coefficient»((a, b), u, v, COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) * "+
									"«interval value»((a, «pivot»((a, b))), «left code»((a, b), u, v), x) * "+
									"«interval value»((«pivot»((a, b)), b), «right code»((a, b), u, v), x)",
								By(
									summands,
									int_sum.Congruence.At(
										labels,
										c.TermAs[Fun[Nat, Int]](
											"λv:num. "+
												"    F(fst(D(u)), p((a, b)), v, COND(p((a, b)) < s, x(p((a, b))), 0)) * "+
												"    J(fst(D(u)), (a, b), fst(snd(D(u))), snd(snd(D(u)))) * "+
												"    «packed»(x, a, p((a, b)), E((fst(D(u)), fst(snd(D(u))), v))) * "+
												"    «packed»(x, p((a, b)), b, E((fst(D(u)), v, snd(snd(D(u))))))"),
										recurrenceTerm)))
							reduced := c.Simplified(sums, Fwd(pairs.Fst), Fwd(pairs.Snd))
							c.Show(
								"hence the interval value of (a, b) is the recurrence sum",
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(factored, reduced, active))
						})
					arg.Otherwise(
						"off an active chord or code, both sides are 0",
						func(c *Argument, inactive Fact) {
							vanishing := c.Have(
								"every recurrence summand has the coefficient 0",
								Statement{
									Binders: "∀v:num.",
									Hypotheses: []string{
										"v ∈ {v:num | v < 2 ^ B}",
									},
									Conclusion: "«pivot coefficient»((a, b), " +
										"    u, " +
										"    v, " +
										"    COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) * " +
										"«interval value»((a, «pivot»((a, b))), «left code»((a, b), u, v), x) * " +
										"«interval value»((«pivot»((a, b)), b), «right code»((a, b), u, v), x) = " +
										"0",
								},
								Derive(func(d *Argument) {
									d.FixAs[Nat]("v")
									d.Assume()
									coefficient := d.Have(
										"the coefficient of the inactive chord (a, b) is 0",
										"«pivot coefficient»((a, b), u, v, COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) = 0",
										By(inactive, pairs.Fst.At(a, b), pairs.Snd.At(a, b)))
									d.Show(
										"so the summand is 0",
										ByArith(coefficient))
								}))
							zero := c.Have(
								"so the recurrence sum is 0",
								"Σ_{v<2 ^ B} «pivot coefficient»((a, b), u, v, COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) * "+
									"«interval value»((a, «pivot»((a, b))), «left code»((a, b), u, v), x) * "+
									"«interval value»((«pivot»((a, b)), b), «right code»((a, b), u, v), x) = "+
									"0",
								By(vanishing, int_sum.Vanish.At(labels, recurrenceTerm)))
							reduced := c.Simplified(zero, Fwd(pairs.Fst), Fwd(pairs.Snd))
							c.Show(
								"as the interval value of the inactive chord is",
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(inactive, reduced))
						})
				})
			// The interval values at the codes satisfy every hypothesis of the disk of
			// a bounded recurrence, with the pivot as split point, the pivot coefficient
			// as table and the codes of the two halves; the root table F at 0 completes
			// the disk.
			diskFromPackedRows := ctx.Lemma(Statement{
				Binders: "∀M:set(prod(num, num)). " +
					"∀N T B s:num. " +
					"∀F:(num → num → num → num → int). " +
					"∀J:(num → prod(num, num) → num → num → int). " +
					"∀D:(num → prod(num, prod(num, num))). " +
					"∀E:(prod(num, prod(num, num)) → num). " +
					"∀A h:num. " +
					"∀p:(prod(num, num) → num).",
				Hypotheses: []string{
					"0 < s",
					"s ≤ N",
					"T + B + B ≤ h",
					"finite(M)",
					"∀a b:num. " +
						"    a + 1 < b ∧ b ≤ N ∧ (a, b) ∈ M ⇒ " +
						"    a < p((a, b)) ∧ " +
						"    p((a, b)) < b ∧ " +
						"    (a, p((a, b))) ∈ M ∧ " +
						"    (p((a, b)), b) ∈ M ∧ " +
						"    «chords»(a, b) = insert((a, b), «chords»(a, p((a, b))) ∪ «chords»(p((a, b)), b))",
					"∀t i v z:num. |F(t, i, v, z)| ≤ 2 ^ A",
					"∀t:num. ∀q:prod(num, num). ∀d e:num. |J(t, q, d, e)| ≤ 1",
					"∀i:num. i ∈ «codes» ⇒ D(i) ∈ «triples» ∧ E(D(i)) = i",
					"∀j:prod(num, prod(num, num)). j ∈ «triples» ⇒ E(j) ∈ «codes» ∧ D(E(j)) = j",
				},
				Conclusion: "«terminal disk»(h, " +
					"    N * (B + A), " +
					"    λx:(num → num). Σ_{j<2 ^ h} «root table»(x(0), j) * «interval value»((0, N), j, x))",
				Abbrev: Abbrev{
					{Name: "left code", Text: "λc:prod(num, num). λk:num. λr:num. " +
						"    COND(k ∈ «codes», E((fst(D(k)), fst(snd(D(k))), r)), r)"},
					{Name: "right code", Text: "λc:prod(num, num). λk:num. λr:num. " +
						"    COND(k ∈ «codes», E((fst(D(k)), r, snd(snd(D(k))))), r)"},
					{Name: "root table", Text: "λz:num. λk:num. " +
						"    COND(k ∈ «codes» ∧ snd(snd(D(k))) = 0, F(fst(D(k)), 0, fst(snd(D(k))), z), 0)"},
				},
			},
				func(
					arg *Argument,
					M *Expr[Set[Prod[Nat, Nat]]],
					N, T, B, s *Expr[Nat],
					F *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Int]]],
					J *Expr[Fun[Nat, Fun3[Prod[Nat, Nat], Nat, Nat, Int]]],
					D *Expr[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]],
					E *Expr[Fun[Prod[Nat, Prod[Nat, Nat]], Nat]],
					A, h *Expr[Nat],
					p *Arrow[Prod[Nat, Nat], Nat],
					positive, withinN, fits, finiteM, pivots, siteBound, chordBound, decodes, encodes Fact,
				) {
					zeroLabels := arg.TermAs[Fun[Nat, Nat]]("λi:num. 0")
					pivotOf := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«pivot»")
					leftCode := arg.TermAs[Fun3[Prod[Nat, Nat], Nat, Nat, Nat]]("«left code»")
					rightCode := arg.TermAs[Fun3[Prod[Nat, Nat], Nat, Nat, Nat]]("«right code»")
					exponents := arg.Have(
						"A is at most B + A",
						"A ≤ B + A",
						ByArith())
					widened := arg.Have(
						"so 2^A ≤ 2^(B + A)",
						"int_of_num(2 ^ A) ≤ 2 ^ (B + A)",
						By(exponents, nat_order.PowTwoMonotone.At(A, arg.TermAs[Nat]("B + A")), int_embed.OfNumLe))
					rootBound := arg.Have(
						"an entry of the root table is F at the root or 0, at most 2^(B + A)",
						"∀z j:num. |«root table»(z, j)| ≤ 2 ^ (B + A)",
						Derive(func(c *Argument) {
							external := c.FixAs[Nat]("z")
							c.FixAs[Nat]("j")
							c.Cases(c.TermAs[Bool]("j ∈ «codes» ∧ snd(snd(D(j))) = 0"))
							c.When(
								"at the code of a triple (t, d, 0) the entry is F(t, 0, d, z)",
								func(d *Argument, rootCode Fact) {
									d.Show(
										"which is at most 2^A",
										ByArith(
											siteBound.At(
												d.TermAs[Nat]("fst(D(j))"),
												d.TermAs[Nat]("0"),
												d.TermAs[Nat]("fst(snd(D(j)))"),
												external),
											widened,
											rootCode,
											int_ring.AbsOfZero))
								})
							c.Otherwise(
								"elsewhere the entry is 0",
								func(d *Argument, other Fact) {
									d.Show(
										"and |0| = 0",
										ByArith(other, widened, int_ring.AbsOfZero))
								})
						}))
					coefficientBound := arg.Have(
						"a pivot coefficient is F times J on an active chord and code, at most 2^A, and 0 elsewhere",
						"∀a b u v y:num. |«pivot coefficient»((a, b), u, v, y)| ≤ 2 ^ A",
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							c.FixAs[Nat]("u")
							label := c.FixAs[Nat]("v")
							external := c.FixAs[Nat]("y")
							c.Cases(c.TermAs[Bool]("a < b ∧ b ≤ N ∧ (a, b) ∈ M ∧ u ∈ «codes»"))
							c.When(
								"on an active chord and code it is F at the pivot times J at (a, b)",
								func(d *Argument, active Fact) {
									thin := d.TermAs[Nat]("fst(D(u))")
									product := d.Have(
										"which is at most 2^A · 2^0",
										"|F(fst(D(u)), «pivot»((a, b)), v, y) * J(fst(D(u)), (a, b), fst(snd(D(u))), snd(snd(D(u))))| ≤ "+
											"2 ^ (A + 0)",
										ByArith(
											siteBound.At(thin, d.TermAs[Nat]("«pivot»((a, b))"), label, external),
											chordBound.At(
												thin,
												d.TermAs[Prod[Nat, Nat]]("(a, b)"),
												d.TermAs[Nat]("fst(snd(D(u)))"),
												d.TermAs[Nat]("snd(snd(D(u)))")),
											int_bounds.IntProductDyadicBound.At(
												A,
												d.TermAs[Nat]("0"),
												d.TermAs[Int]("F(fst(D(u)), «pivot»((a, b)), v, y)"),
												d.TermAs[Int]("J(fst(D(u)), (a, b), fst(snd(D(u))), snd(snd(D(u))))"))))
									d.Show(
										"so at most 2^A",
										ByArith(product, active, pairs.Fst.At(start, end), pairs.Snd.At(start, end)))
								})
							c.Otherwise(
								"elsewhere it is 0",
								func(d *Argument, inactive Fact) {
									d.Show(
										"and |0| = 0",
										ByArith(inactive, pairs.Fst.At(start, end), pairs.Snd.At(start, end), int_ring.AbsOfZero))
								})
						}))
					packets := arg.Have(
						"the pivot coefficients are at most 2^A, and the codes of the two halves stay below 2^h",
						Statement{
							Binders: "∀a b u v y:num.",
							Hypotheses: []string{
								"v < 2 ^ B",
								"u < 2 ^ h",
							},
							Conclusion: "|«pivot coefficient»((a, b), u, v, y)| ≤ 2 ^ A ∧ " +
								"«left code»((a, b), u, v) < 2 ^ h ∧ " +
								"«right code»((a, b), u, v) < 2 ^ h",
						},
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							code := c.FixAs[Nat]("u")
							label := c.FixAs[Nat]("v")
							external := c.FixAs[Nat]("y")
							ranges := c.Assume()
							c.Show(
								"replacing an end label of a code by a label below 2^B gives a code below 2^h",
								By(
									coefficientBound.At(start, end, code, label, external),
									decodes,
									encodes,
									fits,
									ranges,
									At(packingPreservesCoordinates, T, B, h, D, E, code, label, label)))
						}))
					distinct := arg.Have(
						"distinct labels give distinct left codes",
						Statement{
							Binders: "∀a b u v w:num.",
							Hypotheses: []string{
								"u < 2 ^ h",
								"v < 2 ^ B",
								"w < 2 ^ B",
								"«left code»((a, b), u, v) = «left code»((a, b), u, w)",
							},
							Conclusion: "v = w",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("a")
							c.FixAs[Nat]("b")
							code := c.FixAs[Nat]("u")
							first := c.FixAs[Nat]("v")
							second := c.FixAs[Nat]("w")
							same := c.Assume()
							c.Show(
								"the left code determines the label it puts at the right end",
								By(
									decodes,
									encodes,
									fits,
									same,
									At(packingPreservesCoordinates, T, B, h, D, E, code, first, second)))
						}))
					inside := arg.Have(
						"the pivot of an interval longer than one lies strictly inside it",
						"∀a b:num. a + 1 < b ⇒ a < «pivot»((a, b)) ∧ «pivot»((a, b)) < b",
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							long := c.Assume()
							c.Cases(c.TermAs[Bool]("a + 1 < b ∧ b ≤ N ∧ (a, b) ∈ M"))
							c.When(
								"on a long chord of M the pivot is p((a, b))",
								func(d *Argument, chord Fact) {
									d.Show(
										"which the triangulation puts inside",
										By(pivots.At(start, end), chord, pairs.Fst.At(start, end), pairs.Snd.At(start, end)))
								})
							c.Otherwise(
								"elsewhere the pivot is a + 1",
								func(d *Argument, other Fact) {
									d.Show(
										"which is inside as a + 1 < b",
										ByArith(other, long, pairs.Fst.At(start, end), pairs.Snd.At(start, end)))
								})
						}))
					pivotInside := arg.Have(
						"so the pivot of an interval with a terminal inside lies strictly inside it",
						"∀a b:num. a < b ∧ 0 < «count»(a, b) ⇒ a < «pivot»((a, b)) ∧ «pivot»((a, b)) < b",
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							terminal := c.Assume()
							long := c.Have(
								"such an interval is longer than one",
								"a + 1 < b",
								ByArith(terminal))
							c.Show(
								"so its pivot lies inside",
								By(inside.At(start, end), long))
						}))
					adjacent := arg.Have(
						"at the zero labelling an interval of length one has value at most 1",
						"∀a b j:num. a + 1 = b ∧ b ≤ N ⇒ |«interval value»((a, b), j, λi:num. 0)| ≤ 1",
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							code := c.FixAs[Nat]("j")
							side := c.Assume()
							c.Show(
								"by the kernel bound on a chord with no interior",
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(
									chordBound,
									side,
									At(adjacentChordKernelBound, M, N, T, B, s, F, J, D, start, end, code, zeroLabels)))
						}))
					zeroRecurrence := arg.Have(
						"at the zero labelling the interval values satisfy the pivot recurrence",
						Statement{
							Binders: "∀a b j:num.",
							Hypotheses: []string{
								"a + 1 < b",
								"b ≤ N",
							},
							Conclusion: "«interval value»((a, b), j, λi:num. 0) = " +
								"Σ_{v<2 ^ B} «pivot coefficient»((a, b), j, v, 0) * " +
								"«interval value»((a, «pivot»((a, b))), «left code»((a, b), j, v), λi:num. 0) * " +
								"«interval value»((«pivot»((a, b)), b), «right code»((a, b), j, v), λi:num. 0)",
						},
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							code := c.FixAs[Nat]("j")
							long := c.Assume()
							c.Show(
								"by the packed recurrence at the zero labelling",
								By(
									finiteM,
									pivots,
									decodes,
									encodes,
									long,
									At(packedTriangulationRecurrence, M, N, T, B, s, F, J, D, E, p, start, end, code, zeroLabels)))
						}))
					sizes := arg.Have(
						"the interval values are bounded at the zero labelling, "+
							"and without a terminal inside do not read the labels",
						Statement{
							Binders: "∀a b:num.",
							Hypotheses: []string{
								"a < b",
							},
							Conclusion: "(∀j:num. |«interval value»((a, b), j, λi:num. 0)| ≤ 2 ^ ((B + A) * (b - a - 1))) ∧ " +
								"(«count»(a, b) = 0 ⇒ " +
								"    ∀j:num. ∀x:(num → num). " +
								"        «interval value»((a, b), j, x) = «interval value»((a, b), j, λi:num. 0))",
						},
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							ordered := c.Assume()
							c.Show(
								"by the recurrence bound, and by the invariance off the terminals",
								SplitConj(
									Case(
										"at the zero labelling the value of (a, b) is at most 2^((B + A)(b − a − 1))",
										Derive(func(d *Argument) {
											code := d.FixAs[Nat]("j")
											d.Cases(d.TermAs[Bool]("b ≤ N"))
											d.When(
												"within the polygon, by the bound on values with a pivot recurrence",
												func(e *Argument, within Fact) {
													bound := e.Have(
														"the recurrence bounds the value by 2^((A + B)(b − a − 1))",
														"|«interval value»((a, b), j, λi:num. 0)| ≤ 2 ^ ((A + B) * (b - a - 1))",
														By(
															ordered,
															within,
															adjacent,
															inside,
															coefficientBound,
															zeroRecurrence,
															int_bounds.IntervalRecurrenceBound.At(
																N,
																A,
																B,
																e.TermAs[Fun2[Prod[Nat, Nat], Nat, Int]](
																	"λc:prod(num, num). λk:num. «interval value»(c, k, λi:num. 0)"),
																pivotOf,
																e.TermAs[Fun3[Prod[Nat, Nat], Nat, Nat, Int]](
																	"λc:prod(num, num). λk:num. λv:num. «pivot coefficient»(c, k, v, 0)"),
																leftCode,
																rightCode,
																start,
																end,
																code)))
													swapped := e.Have(
														"the exponent's sum commutes",
														"A + B = B + A",
														ByArith())
													e.Show(
														"which is the stated bound",
														By(swapped, bound))
												})
											d.Otherwise(
												"past N the value is 0",
												func(e *Argument, past Fact) {
													zero := e.Have(
														"(a, b) is no chord of the polygon",
														"«interval value»((a, b), j, λi:num. 0) = 0",
														By(past, pairs.Fst.At(start, end), pairs.Snd.At(start, end)))
													e.Show(
														"and |0| = 0",
														ByArith(zero, int_ring.AbsOfZero))
												})
										})),
									Case(
										"without a terminal inside, the value of (a, b) does not read the labels",
										Derive(func(d *Argument) {
											noTerminal := d.Assume()
											code := d.FixAs[Nat]("j")
											labelling := d.FixAs[Fun[Nat, Nat]]("x")
											unread := d.Have(
												"no site strictly inside (a, b) is a terminal",
												"∀i:num. a < i ∧ i < b ⇒ ¬(i < s)",
												Derive(func(e *Argument) {
													e.FixAs[Nat]("i")
													interior := e.Assume()
													e.Show(
														"the terminals end by a + 1",
														ByArith(noTerminal, interior))
												}))
											d.Show(
												"so the packed value of (a, b) is that at the zero labelling",
												Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
												By(unread, At(inactiveLabelInvariance, M, N, T, B, s, F, J, D, E, start, end, code, labelling)))
										}))))
						}))
					recurrence := arg.Have(
						"with a terminal inside, the interval value satisfies the pivot recurrence",
						Statement{
							Binders: "∀a b u:num. ∀x:(num → num).",
							Hypotheses: []string{
								"a < b",
								"0 < «count»(a, b)",
								"u < 2 ^ h",
							},
							Conclusion: "«interval value»((a, b), u, x) = " +
								"Σ_{v<2 ^ B} «pivot coefficient»((a, b), u, v, COND(«pivot»((a, b)) < s, x(«pivot»((a, b))), 0)) * " +
								"«interval value»((a, «pivot»((a, b))), «left code»((a, b), u, v), x) * " +
								"«interval value»((«pivot»((a, b)), b), «right code»((a, b), u, v), x)",
						},
						Derive(func(c *Argument) {
							start := c.FixAs[Nat]("a")
							end := c.FixAs[Nat]("b")
							code := c.FixAs[Nat]("u")
							labelling := c.FixAs[Fun[Nat, Nat]]("x")
							terminal := c.Assume()
							long := c.Have(
								"such an interval is longer than one",
								"a + 1 < b",
								ByArith(terminal))
							c.Show(
								"by the packed recurrence",
								By(
									finiteM,
									pivots,
									decodes,
									encodes,
									long,
									At(packedTriangulationRecurrence, M, N, T, B, s, F, J, D, E, p, start, end, code, labelling)))
						}))
					arg.Show(
						"so the disk of the bounded recurrence, completed by the root table, realizes the packed rows",
						By(
							positive,
							withinN,
							rootBound,
							packets,
							distinct,
							pivotInside,
							sizes,
							recurrence,
							At(
								diskFromBoundedRecurrence,
								s,
								N,
								h,
								B,
								A,
								arg.TermAs[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Int]]("«interval value»"),
								pivotOf,
								leftCode,
								rightCode,
								arg.TermAs[Fun[Prod[Nat, Nat], Fun3[Nat, Nat, Nat, Int]]]("«pivot coefficient»"),
								arg.TermAs[Fun2[Nat, Nat, Int]]("«root table»"))))
				})

			// A labelling a is symmetric and agrees with z on the thin chords exactly
			// when it agrees with z at both ends of each thin chord and is symmetric on
			// the thick ones: a thin chord's two ends then carry the same label.
			partitionSymmetryChecks := ctx.Lemma(Statement{
				Binders: "∀N k:num. ∀u a z:(prod(num, num) → num).",
				Conclusion: "(∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i))) ∧ " +
					"(∀q:prod(num, num). q ∈ «thin chords» ⇒ a(q) = z(q)) ⇔ " +
					"(∀q:prod(num, num). q ∈ «thin chords» ⇒ a(q) = z(q) ∧ a((snd(q), fst(q))) = z(q)) ∧ " +
					"(∀i j:num. i < j ∧ j < N ∧ k ≤ u((i, j)) ⇒ a((i, j)) = a((j, i)))",
			},
				func(arg *Argument, N, k *Expr[Nat], u, a, z *Arrow[Prod[Nat, Nat], Nat]) {
					arg.Iff()
					arg.Forward(
						"a symmetric labelling that agrees with z on the thin chords passes both checks",
						func(b *Argument, symmetricAgreeing Fact) {
							parts := b.Conjuncts(
								symmetricAgreeing,
								"a is symmetric on the square",
								"a agrees with z on the thin chords")
							symmetric, agrees := parts[0], parts[1]
							b.Show(
								"it agrees with z at both ends of a thin chord, and is symmetric on the thick ones",
								SplitConj(
									Case(
										"at the far end of a thin chord q, a reads a(q) by symmetry",
										Derive(func(c *Argument) {
											q := c.FixAs[Prod[Nat, Nat]]("q")
											thin := c.Assume()
											ends := c.Have(
												"both ends of a thin chord are below N",
												"fst(q) < N ∧ snd(q) < N",
												ByArith(thin))
											c.Show(
												"so a agrees with z at both ends",
												By(
													Normalized,
													symmetric.At(c.TermAs[Nat]("fst(q)"), c.TermAs[Nat]("snd(q)")),
													agrees.At(q),
													thin,
													ends,
													pairs.PairEta.At(q)))
										})),
									Case(
										"a is symmetric on a thick chord, which lies in the square",
										Derive(func(c *Argument) {
											i := c.FixAs[Nat]("i")
											j := c.FixAs[Nat]("j")
											thick := c.Assume()
											c.Show(
												"by the symmetry of a",
												ByArith(symmetric.At(i, j), thick))
										}))))
						})
					arg.Backward(
						"a labelling that passes both checks is symmetric and agrees with z on the thin chords",
						func(b *Argument, checks Fact) {
							parts := b.Conjuncts(
								checks,
								"a agrees with z at both ends of each thin chord",
								"a is symmetric on the thick chords")
							thinEnds, thickSymmetric := parts[0], parts[1]
							increasing := b.Have(
								"a is symmetric at every increasing pair of the square",
								"∀i j:num. i < j ∧ j < N ⇒ a((i, j)) = a((j, i))",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									j := c.FixAs[Nat]("j")
									increasing := c.Assume()
									c.Cases(c.TermAs[Bool]("u((i, j)) < k"))
									c.When(
										"a thin chord (i, j) carries z((i, j)) at both ends",
										func(d *Argument, narrow Fact) {
											thin := d.Have(
												"(i, j) is a thin chord",
												"(i, j) ∈ «thin chords»",
												BySets(increasing, narrow, pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
											d.Show(
												"so a agrees at its two ends",
												By(thinEnds.At(d.TermAs[Prod[Nat, Nat]]("(i, j)")), thin, pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
										})
									c.Otherwise(
										"a thick chord (i, j) is symmetric by the second check",
										func(d *Argument, wide Fact) {
											d.Show(
												"by the symmetry on the thick chords",
												ByArith(thickSymmetric.At(i, j), increasing, wide))
										})
								}))
							b.Show(
								"so a is symmetric on the square, and agrees with z on the thin chords",
								SplitConj(
									Case(
										"two points of the square are equal or ordered one way or the other",
										Derive(func(c *Argument) {
											i := c.FixAs[Nat]("i")
											j := c.FixAs[Nat]("j")
											inSquare := c.Assume()
											ordered := c.Have(
												"i = j, or i < j < N, or j < i < N",
												"i = j ∨ (i < j ∧ j < N) ∨ (j < i ∧ i < N)",
												ByArith(inSquare))
											c.Show(
												"in each case a((i, j)) = a((j, i))",
												By(increasing.At(i, j), increasing.At(j, i), ordered))
										})),
									Case(
										"a agrees with z on each thin chord, by the first check",
										Derive(func(c *Argument) {
											q := c.FixAs[Prod[Nat, Nat]]("q")
											thin := c.Assume()
											c.Show(
												"by the first check at q",
												By(thinEnds.At(q), thin))
										}))))
						})
				})
			// Agreement with z at each site's ends of the thin chords is agreement at
			// both ends of each thin chord: the sites are the chords' ends.
			readThinEndpoints := ctx.Lemma(Statement{
				Binders: "∀N k:num. ∀u a z:(prod(num, num) → num).",
				Conclusion: "(∀i:num. " +
					"    i < N ⇒ " +
					"    ∀q:prod(num, num). " +
					"        q ∈ «thin chords» ⇒ " +
					"        (fst(q) = i ⇒ a((i, snd(q))) = z(q)) ∧ (snd(q) = i ⇒ a((i, fst(q))) = z(q))) ⇔ " +
					"∀q:prod(num, num). q ∈ «thin chords» ⇒ a(q) = z(q) ∧ a((snd(q), fst(q))) = z(q)",
			},
				func(arg *Argument, N, k *Expr[Nat], u, a, z *Arrow[Prod[Nat, Nat], Nat]) {
					arg.Iff()
					arg.Forward(
						"agreement at every site gives agreement at both ends of a thin chord",
						func(b *Argument, atSites Fact) {
							q := b.FixAs[Prod[Nat, Nat]]("q")
							thin := b.Assume()
							left := b.TermAs[Nat]("fst(q)")
							right := b.TermAs[Nat]("snd(q)")
							ends := b.Have(
								"both ends of a thin chord are sites",
								"fst(q) < N ∧ snd(q) < N",
								ByArith(thin))
							b.Show(
								"read the checks at its two ends",
								By(atSites.At(left, q), atSites.At(right, q), ends, thin, pairs.PairEta.At(q)))
						})
					arg.Backward(
						"agreement at both ends of each thin chord gives it at every site",
						func(b *Argument, atEnds Fact) {
							b.FixAs[Nat]("i")
							b.Assume()
							q := b.FixAs[Prod[Nat, Nat]]("q")
							thin := b.Assume()
							b.Show(
								"a site that ends q reads z(q)",
								By(Normalized, atEnds.At(q), thin, pairs.PairEta.At(q)))
						})
				})
			// Where every thick chord lies in S, agreement on the thick chords of S is
			// agreement on every thick chord.
			readThickChordAgreement := ctx.Lemma(Statement{
				Binders: "∀N k:num. ∀u a:(prod(num, num) → num). ∀S:set(prod(num, num)).",
				Hypotheses: []string{
					"∀q:prod(num, num). fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ q ∈ S",
				},
				Conclusion: "(∀q:prod(num, num). " +
					"    q ∈ S ⇒ " +
					"    (fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ a((fst(q), snd(q))) = a((snd(q), fst(q))))) ⇔ " +
					"∀i j:num. i < j ∧ j < N ∧ k ≤ u((i, j)) ⇒ a((i, j)) = a((j, i))",
			},
				func(
					arg *Argument,
					N, k *Expr[Nat],
					u, a *Arrow[Prod[Nat, Nat], Nat],
					S *Expr[Set[Prod[Nat, Nat]]],
					thickInS Fact,
				) {
					arg.Iff()
					arg.Forward(
						"agreement on the thick chords of S gives it on every thick chord",
						func(b *Argument, onS Fact) {
							i := b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							thick := b.Assume()
							chord := b.TermAs[Prod[Nat, Nat]]("(i, j)")
							inS := b.Have(
								"the thick chord (i, j) is in S",
								"(i, j) ∈ S",
								By(Normalized, thickInS.At(chord), thick, pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
							b.Show(
								"so a agrees at its two ends",
								By(Normalized, onS.At(chord), inS, thick, pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
						})
					arg.Backward(
						"agreement on every thick chord gives it on the thick chords of S",
						func(b *Argument, onThick Fact) {
							q := b.FixAs[Prod[Nat, Nat]]("q")
							b.Assume()
							thick := b.Assume()
							b.Show(
								"a agrees at the two ends of q",
								By(onThick.At(b.TermAs[Nat]("fst(q)"), b.TermAs[Nat]("snd(q)")), thick, pairs.PairEta.At(q)))
						})
				})
			// A labelling below 2^B, 0 off the sites, lies in the rectangle of the
			// row-code widths exactly when each of its labels is below its width.
			readRowCodeWidth := ctx.Lemma(Statement{
				Binders: "∀N B:num. ∀u:(prod(num, num) → num). ∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions({i:num | i < N}, λi:num. 0, λi:num. {v:num | v < 2 ^ B})",
				},
				Conclusion: "y ∈ «row words» ⇔ ∀i:num. i < N ⇒ y(i) ∈ «row codes»(i)",
			},
				func(
					a *Argument,
					N, B *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					y *Arrow[Nat, Nat],
					labelled Fact,
				) {
					sites := a.TermAs[Set[Nat]]("{i:num | i < N}")
					zero := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
					a.Iff()
					a.Forward(
						"a labelling in the rectangle has each label below its width",
						func(b *Argument, inRectangle Fact) {
							i := b.FixAs[Nat]("i")
							site := b.Assume()
							b.Show(
								"by the coordinate of y at the site i",
								By(
									site,
									inRectangle,
									indexed_functions.IndexedFunctionsCoordinate.At(
										sites,
										zero,
										b.TermAs[Fun2[Nat, Nat, Bool]]("«row codes»"),
										i,
										y)))
						})
					a.Backward(
						"a labelling with each label below its width lies in the rectangle",
						func(b *Argument, belowWidths Fact) {
							offSites := b.Have(
								"y is 0 off the sites, as a labelling below 2^B is",
								"∀i:num. i ∉ {i:num | i < N} ⇒ y(i) = 0",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									off := c.Assume()
									c.Show(
										"by the coordinate of y at the inactive index i",
										By(
											off,
											labelled,
											indexed_functions.IndexedFunctionsInactive.At(
												sites,
												zero,
												c.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. {v:num | v < 2 ^ B}"),
												i,
												y)))
								}))
							b.Show(
								"so y is in the rectangle of the widths",
								Unfold(indexed_functions.IndexedFunctionsDef),
								BySets(offSites, belowWidths))
						})
				})
			// Row i of the table assembled from the rows D(i, y(i)) is the row
			// D(i, y(i)) itself: inside the square the table reads the row, and past
			// the square both are 0.
			readDecodedRows := ctx.Lemma(Statement{
				Binders: "∀N:num. " +
					"∀u:(prod(num, num) → num). " +
					"∀D:(num → num → num → num). " +
					"∀y:(num → num). " +
					"∀i:num.",
				Hypotheses: []string{
					"i < N",
					"D(i, y(i)) ∈ «row rectangle»(i)",
				},
				Conclusion: "(λj:num. «table»((i, j))) = D(i, y(i))",
			},
				func(
					a *Argument,
					N *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					y *Arrow[Nat, Nat],
					i *Expr[Nat],
					row, rowCode Fact,
				) {
					a.Show(
						"the two rows agree at every column j",
						Funext(),
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							b.Cases(b.TermAs[Bool]("j < N"))
							b.When(
								"at a column of the square the table reads D(i, y(i)) there",
								func(c *Argument, column Fact) {
									c.Show(
										"both ends of (i, j) lie in the square",
										By(Normalized, row, column, pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
								})
							b.Otherwise(
								"past the square both rows are 0",
								func(c *Argument, past Fact) {
									zero := c.Have(
										"the row D(i, y(i)) is 0 at the inactive column j",
										"D(i, y(i), j) = 0",
										By(
											past,
											rowCode,
											indexed_functions.IndexedFunctionsInactive.At(
												c.TermAs[Set[Nat]]("{i:num | i < N}"),
												c.TermAs[Fun[Nat, Nat]]("λj:num. 0"),
												c.TermAs[Fun2[Nat, Nat, Bool]]("λl:num. {v:num | v < 2 ^ u((i, l))}"),
												j,
												c.TermAs[Fun[Nat, Nat]]("D(i, y(i))"))))
									c.Show(
										"as the table is",
										By(Normalized, zero, past, pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
								})
						}))
				})
			// Where D(i) decodes the row codes of site i into its row rectangle and E(i)
			// undoes it on both sides, encoding each row of a labelling of the square by
			// E and decoding the codes back by D are inverse to each other.
			rowsEncodeAndDecode := ctx.Lemma(Statement{
				Binders: "∀N:num. " +
					"∀u:(prod(num, num) → num). " +
					"∀D:(num → num → num → num). " +
					"∀E:(num → (num → num) → num).",
				Hypotheses: []string{
					"∀i:num. " +
						"    i < N ⇒ " +
						"    (∀v:num. v ∈ «row codes»(i) ⇒ D(i, v) ∈ «row rectangle»(i)) ∧ " +
						"    (∀a:(num → num). a ∈ «row rectangle»(i) ⇒ ∃v:num. v ∈ «row codes»(i) ∧ D(i, v) = a) ∧ " +
						"    injective_on(«row codes»(i), D(i))",
					"∀i:num. " +
						"    i < N ⇒ " +
						"    (∀a:(num → num). a ∈ «row rectangle»(i) ⇒ E(i, a) ∈ «row codes»(i) ∧ D(i, E(i, a)) = a) ∧ " +
						"    (∀v:num. v ∈ «row codes»(i) ⇒ E(i, D(i, v)) = v)",
				},
				Conclusion: "(∀a:(prod(num, num) → num). " +
					"    a ∈ «square» ⇒ «encode»(a) ∈ «row words» ∧ «decode»(«encode»(a)) = a) ∧ " +
					"(∀y:(num → num). y ∈ «row words» ⇒ «decode»(y) ∈ «square» ∧ «encode»(«decode»(y)) = y)",
				Abbrev: Abbrev{
					{Name: "encode", Text: "λa:(prod(num, num) → num). λi:num. " +
						"    COND(i < N, E(i, λj:num. a((i, j))), 0)"},
					{Name: "decode", Text: "λy:(num → num). λp:prod(num, num). " +
						"    COND(fst(p) < N ∧ snd(p) < N, D(fst(p), y(fst(p)), snd(p)), 0)"},
				},
			},
				func(
					arg *Argument,
					N *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					E *Expr[Fun2[Nat, Fun[Nat, Nat], Nat]],
					rowCodes, inverses Fact,
				) {
					sites := arg.TermAs[Set[Nat]]("{i:num | i < N}")
					square := arg.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})")
					widths := arg.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λp:prod(num, num). {v:num | v < 2 ^ u(p)}")
					zero := arg.TermAs[Fun[Nat, Nat]]("λi:num. 0")
					codes := arg.TermAs[Fun2[Nat, Nat, Bool]]("«row codes»")
					arg.Show(
						"encoding and decoding undo each other on both sides",
						SplitConj(
							Case(
								"a labelling of the square encodes into a row word that decodes back to it",
								Derive(func(a *Argument) {
									labelling := a.FixAs[Fun[Prod[Nat, Nat], Nat]]("a")
									inSquare := a.Assume()
									rows := a.Have(
										"each row of a lies in its row rectangle",
										"∀i:num. i < N ⇒ (λj:num. a((i, j))) ∈ «row rectangle»(i)",
										Derive(func(b *Argument) {
											i := b.FixAs[Nat]("i")
											site := b.Assume()
											b.Show(
												"a row of a labelling of the square",
												By(inSquare, site, int_bounds.IndexedFunctionsRow.At(sites, widths, labelling, i)))
										}))
									encoded := a.Have(
										"E encodes the row of a at each site by a row code of the site",
										"∀i:num. i < N ⇒ «encode»(a, i) ∈ «row codes»(i)",
										Derive(func(b *Argument) {
											i := b.FixAs[Nat]("i")
											site := b.Assume()
											b.Show(
												"E(i) sends the row rectangle of i into the row codes of i",
												By(site, rows.At(i), inverses.At(i)))
										}))
									a.Show(
										"so the encoding is a row word, and its decoding is a",
										SplitConj(
											Case(
												"the encoding is a row word, 0 off the sites",
												Unfold(indexed_functions.IndexedFunctionsDef),
												BySets(encoded)),
											Case(
												"the decoding agrees with a at every point p of the square and off it",
												Funext(),
												Derive(func(b *Argument) {
													p := b.FixAs[Prod[Nat, Nat]]("p")
													b.Cases(b.TermAs[Bool]("fst(p) < N ∧ snd(p) < N"))
													b.When(
														"at a point of the square, D decodes the code of the row of a at fst(p)",
														func(c *Argument, inside Fact) {
															first := c.TermAs[Nat]("fst(p)")
															decoded := c.Have(
																"D(fst(p)) decodes the code of the row of a at fst(p) back to that row",
																"D(fst(p), E(fst(p), λj:num. a((fst(p), j)))) = λj:num. a((fst(p), j))",
																By(inside, rows.At(first), inverses.At(first)))
															c.Show(
																"so the decoding reads a at p",
																By(Normalized, decoded, inside, pairs.PairEta.At(p)))
														})
													b.Otherwise(
														"off the square both are 0",
														func(c *Argument, outside Fact) {
															offSquare := c.Have(
																"p is not a pair of sites",
																"p ∉ set_cross({i:num | i < N}, {i:num | i < N})",
																BySets(outside, set_product.InCrossProjections.At(sites, sites, p)))
															vanishes := c.Have(
																"a labelling of the square is 0 there",
																"a(p) = 0",
																By(
																	inSquare,
																	offSquare,
																	indexed_functions.IndexedFunctionsInactive.At(
																		square,
																		c.TermAs[Fun[Prod[Nat, Nat], Nat]]("λq:prod(num, num). 0"),
																		widths,
																		p,
																		labelling)))
															c.Show(
																"as the decoding is",
																By(vanishes, outside))
														})
												}))))
								})),
							Case(
								"a row word decodes into a labelling of the square that encodes back to it",
								Derive(func(a *Argument) {
									y := a.FixAs[Fun[Nat, Nat]]("y")
									word := a.Assume()
									a.Show(
										"so the decoding is a labelling of the square, and its encoding is y",
										SplitConj(
											Case(
												"the rows D(i, y(i)) assemble into a labelling of the square",
												By(rowCodes, word, At(rowsDecodeIntoRectangle, N, u, D, y))),
											Case(
												"the encoding agrees with y at every index i",
												Funext(),
												Derive(func(b *Argument) {
													i := b.FixAs[Nat]("i")
													b.Cases(b.TermAs[Bool]("i < N"))
													b.When(
														"at a site, E recovers y(i) from the decoded row D(i, y(i))",
														func(c *Argument, site Fact) {
															inSites := c.Have(
																"i is a site",
																"i ∈ {i:num | i < N}",
																BySets(site))
															code := c.Have(
																"the label y(i) is a row code of i",
																"y(i) ∈ «row codes»(i)",
																By(inSites, word, indexed_functions.IndexedFunctionsCoordinate.At(sites, zero, codes, i, y)))
															decoded := c.Have(
																"so D(i, y(i)) lies in the row rectangle of i",
																"D(i, y(i)) ∈ «row rectangle»(i)",
																By(rowCodes.At(i), site, code))
															row := c.Have(
																"the row of the decoding at i is D(i, y(i))",
																"(λj:num. «decode»(y, (i, j))) = D(i, y(i))",
																By(site, decoded, At(readDecodedRows, N, u, D, y, i)))
															recovered := c.Have(
																"E(i) undoes D(i) on the row codes of i",
																"E(i, D(i, y(i))) = y(i)",
																By(inverses.At(i), site, code))
															c.Show(
																"so the encoding reads y(i)",
																By(recovered, row, site))
														})
													b.Otherwise(
														"off the sites both are 0",
														func(c *Argument, outside Fact) {
															offSites := c.Have(
																"i is not a site",
																"i ∉ {i:num | i < N}",
																BySets(outside))
															vanishes := c.Have(
																"a row word is 0 there",
																"y(i) = 0",
																By(offSites, word, indexed_functions.IndexedFunctionsInactive.At(sites, zero, codes, i, y)))
															c.Show(
																"as the encoding is",
																By(vanishes, outside))
														})
												}))))
								}))))
				})
			// For a labelling y below 2^B, every site is accepted exactly when y is a
			// legal row word and every site passes its thin-chord checks: a legal row
			// word is one whose labels are row codes of their sites.
			readSiteAcceptance := ctx.Lemma(Statement{
				Binders: "∀N k B:num. " +
					"∀u:(prod(num, num) → num). " +
					"∀D:(num → num → num → num). " +
					"∀E:(num → prod(num, num) → num). " +
					"∀t:num. " +
					"∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions({i:num | i < N}, λi:num. 0, λi:num. {v:num | v < 2 ^ B})",
				},
				Conclusion: "(∀i:num. i < N ⇒ y(i) ∈ «row codes»(i) ∧ «site checks»(i)) ⇔ " +
					"y ∈ «row words» ∧ (∀i:num. i < N ⇒ «site checks»(i))",
			},
				func(
					arg *Argument,
					N, k, B *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					E *Expr[Fun2[Nat, Prod[Nat, Nat], Nat]],
					t *Expr[Nat],
					y *Arrow[Nat, Nat],
					labelled Fact,
				) {
					legal := arg.Have(
						"y is a legal row word exactly when each of its labels is a row code of its site",
						"y ∈ «row words» ⇔ ∀i:num. i < N ⇒ y(i) ∈ «row codes»(i)",
						By(labelled, At(readRowCodeWidth, N, B, u, y)))
					arg.Iff()
					arg.Forward(
						"where every site is accepted, y is a legal row word passing the site checks",
						func(a *Argument, accepted Fact) {
							codes := a.Have(
								"each label of y is a row code of its site",
								"∀i:num. i < N ⇒ y(i) ∈ «row codes»(i)",
								Derive(func(b *Argument) {
									i := b.FixAs[Nat]("i")
									site := b.Assume()
									b.Show(
										"as the site i is accepted",
										By(accepted.At(i), site))
								}))
							a.Show(
								"so y is a legal row word, and every site passes its checks",
								SplitConj(
									Case(
										"y is a legal row word",
										By(legal, codes)),
									Case(
										"every site passes its checks",
										Derive(func(b *Argument) {
											i := b.FixAs[Nat]("i")
											site := b.Assume()
											b.Show(
												"as the site i is accepted",
												By(Normalized, accepted.At(i), site))
										}))))
						})
					arg.Backward(
						"where y is a legal row word passing the site checks, every site is accepted",
						func(a *Argument, legalAndChecked Fact) {
							parts := a.Conjuncts(
								legalAndChecked,
								"y is a legal row word",
								"every site passes its checks")
							codes := a.Have(
								"each label of y is a row code of its site",
								"∀i:num. i < N ⇒ y(i) ∈ «row codes»(i)",
								By(legal, parts[0]))
							i := a.FixAs[Nat]("i")
							site := a.Assume()
							a.Show(
								"so the site i is accepted",
								By(codes.At(i), parts[1].At(i), site))
						})
				})
			// On a thick chord of the square, the padded labels are the labels, so the
			// padded chord checks along the triangulation are the decoded table's
			// symmetry checks there.
			readPaddedChordAcceptance := ctx.Lemma(Statement{
				Binders: "∀N k:num. " +
					"∀M:set(prod(num, num)). " +
					"∀u:(prod(num, num) → num). " +
					"∀D:(num → num → num → num). " +
					"∀y:(num → num).",
				Conclusion: "(∀q:prod(num, num). " +
					"    q ∈ «root chords» ⇒ " +
					"    fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ " +
					"    D(fst(q), «padded label»(fst(q)), snd(q)) = D(snd(q), «padded label»(snd(q)), fst(q))) ⇔ " +
					"(∀q:prod(num, num). " +
					"    q ∈ «root chords» ⇒ " +
					"    fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ " +
					"    «table»((fst(q), snd(q))) = «table»((snd(q), fst(q))))",
				Abbrev: Abbrev{
					{Name: "padded label", Text: "λi:num. COND(i = N, 0, y(i))"},
				},
			},
				func(
					arg *Argument,
					N, k *Expr[Nat],
					M *Expr[Set[Prod[Nat, Nat]]],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					y *Arrow[Nat, Nat],
				) {
					onThick := arg.Have(
						"on a thick chord of the square the two checks agree",
						Statement{
							Binders: "∀q:prod(num, num).",
							Hypotheses: []string{
								"fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q)",
							},
							Conclusion: "D(fst(q), «padded label»(fst(q)), snd(q)) = " +
								"D(snd(q), «padded label»(snd(q)), fst(q)) ⇔ " +
								"«table»((fst(q), snd(q))) = «table»((snd(q), fst(q)))",
						},
						Derive(func(a *Argument) {
							a.FixAs[Prod[Nat, Nat]]("q")
							thick := a.Assume()
							left := a.TermAs[Nat]("fst(q)")
							right := a.TermAs[Nat]("snd(q)")
							ends := a.Have(
								"both ends of q are sites, so neither is the padding index N",
								"fst(q) < N ∧ snd(q) < N ∧ fst(q) ≠ N ∧ snd(q) ≠ N",
								ByArith(thick))
							forward := a.Have(
								"the table at (fst(q), snd(q)) reads the row of fst(q)",
								"«table»((fst(q), snd(q))) = D(fst(q), y(fst(q)), snd(q))",
								By(Normalized, ends, pairs.Fst.At(left, right), pairs.Snd.At(left, right)))
							backward := a.Have(
								"and at (snd(q), fst(q)) the row of snd(q)",
								"«table»((snd(q), fst(q))) = D(snd(q), y(snd(q)), fst(q))",
								By(Normalized, ends, pairs.Fst.At(right, left), pairs.Snd.At(right, left)))
							a.Show(
								"so the padded check is the table's",
								By(forward, backward, ends))
						}))
					arg.Iff()
					arg.Forward(
						"the padded checks give the table's",
						func(a *Argument, padded Fact) {
							q := a.FixAs[Prod[Nat, Nat]]("q")
							root := a.Assume()
							a.Show(
								"the padded check at q is the table's check there",
								By(padded.At(q), onThick.At(q), root))
						})
					arg.Backward(
						"the table's checks give the padded ones",
						func(a *Argument, symmetric Fact) {
							q := a.FixAs[Prod[Nat, Nat]]("q")
							root := a.Assume()
							a.Show(
								"the table's check at q is the padded check there",
								By(symmetric.At(q), onThick.At(q), root))
						})
				})
			// The thin-chord checks at every site are the decoded table's agreement with
			// E(t) at both ends of each thin chord: at a site i the table reads the row
			// D(i, y(i)).
			compareThinSiteChecks := ctx.Lemma(Statement{
				Binders: "∀N k:num. " +
					"∀u:(prod(num, num) → num). " +
					"∀D:(num → num → num → num). " +
					"∀E:(num → prod(num, num) → num). " +
					"∀t:num. " +
					"∀y:(num → num).",
				Conclusion: "(∀i:num. i < N ⇒ «site checks»(i)) ⇔ " +
					"∀q:prod(num, num). q ∈ «thin chords» ⇒ «table»(q) = E(t, q) ∧ «table»((snd(q), fst(q))) = E(t, q)",
			},
				func(
					arg *Argument,
					N, k *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					E *Expr[Fun2[Nat, Prod[Nat, Nat], Nat]],
					t *Expr[Nat],
					y *Arrow[Nat, Nat],
				) {
					endpoints := arg.Have(
						"agreement at the sites' ends of the thin chords is agreement at both ends of each",
						"(∀i:num. "+
							"    i < N ⇒ "+
							"    ∀q:prod(num, num). "+
							"        q ∈ «thin chords» ⇒ "+
							"        (fst(q) = i ⇒ «table»((i, snd(q))) = E(t, q)) ∧ "+
							"        (snd(q) = i ⇒ «table»((i, fst(q))) = E(t, q))) ⇔ "+
							"∀q:prod(num, num). q ∈ «thin chords» ⇒ «table»(q) = E(t, q) ∧ «table»((snd(q), fst(q))) = E(t, q)",
						By(
							At(
								readThinEndpoints,
								N,
								k,
								u,
								arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«table»"),
								arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("E(t)"))))
					rows := arg.Have(
						"at a site i the table reads the row D(i, y(i)) at both ends of a thin chord",
						"∀i:num. "+
							"    i < N ⇒ "+
							"    ∀q:prod(num, num). "+
							"        q ∈ «thin chords» ⇒ "+
							"        «table»((i, fst(q))) = D(i, y(i), fst(q)) ∧ «table»((i, snd(q))) = D(i, y(i), snd(q))",
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							site := a.Assume()
							a.FixAs[Prod[Nat, Nat]]("q")
							thin := a.Assume()
							left := a.TermAs[Nat]("fst(q)")
							right := a.TermAs[Nat]("snd(q)")
							ends := a.Have(
								"both ends of a thin chord are sites",
								"fst(q) < N ∧ snd(q) < N",
								ByArith(thin))
							a.Show(
								"each entry lies in the square",
								By(
									Normalized,
									site,
									ends,
									pairs.Fst.At(i, left),
									pairs.Snd.At(i, left),
									pairs.Fst.At(i, right),
									pairs.Snd.At(i, right)))
						}))
					readings := arg.Have(
						"the site checks are the table's agreement with E(t) at the sites' ends",
						"(∀i:num. i < N ⇒ «site checks»(i)) ⇔ "+
							"(∀i:num. "+
							"    i < N ⇒ "+
							"    ∀q:prod(num, num). "+
							"        q ∈ «thin chords» ⇒ "+
							"        (fst(q) = i ⇒ «table»((i, snd(q))) = E(t, q)) ∧ "+
							"        (snd(q) = i ⇒ «table»((i, fst(q))) = E(t, q)))",
						Derive(func(a *Argument) {
							a.Iff()
							a.Forward(
								"a row passing its checks gives the table's agreement",
								func(b *Argument, checks Fact) {
									i := b.FixAs[Nat]("i")
									site := b.Assume()
									q := b.FixAs[Prod[Nat, Nat]]("q")
									thin := b.Assume()
									b.Show(
										"where the row of i agrees with E(t) at the ends of q, so does the table",
										By(checks.At(i, q), rows.At(i, q), site, thin))
								})
							a.Backward(
								"the table's agreement gives each row passing its checks",
								func(b *Argument, agrees Fact) {
									i := b.FixAs[Nat]("i")
									site := b.Assume()
									q := b.FixAs[Prod[Nat, Nat]]("q")
									thin := b.Assume()
									b.Show(
										"where the table agrees with E(t) at the ends of q, so does the row of i",
										By(agrees.At(i, q), rows.At(i, q), site, thin))
								})
						}))
					arg.Show(
						"so the site checks are the agreement at both ends of each thin chord",
						By(readings, endpoints))
				})
			// For a row word y with each D(i) decoding row codes into row rectangles,
			// the product of G at the decoded rows is the product of G at the rows of
			// the table they assemble into: at a site i, that row is D(i, y(i)).
			readNumeratorRowProduct := ctx.Lemma(Statement{
				Binders: "∀N s:num. " +
					"∀u:(prod(num, num) → num). " +
					"∀D:(num → num → num → num). " +
					"∀G:(num → num → (num → num) → int). " +
					"∀x y:(num → num).",
				Hypotheses: []string{
					"∀i:num. i < N ⇒ ∀v:num. v ∈ «row codes»(i) ⇒ D(i, v) ∈ «row rectangle»(i)",
					"y ∈ «row words»",
				},
				Conclusion: "Π_{i<N} G(i, COND(i < s, x(i), 0), D(i, y(i))) = " +
					"Π_{i<N} G(i, COND(i < s, x(i), 0), λj:num. «table»((i, j)))",
			},
				func(
					arg *Argument,
					N, s *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					G *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Int]],
					x, y *Arrow[Nat, Nat],
					decodes, word Fact,
				) {
					sites := arg.TermAs[Set[Nat]]("{i:num | i < N}")
					factors := arg.Have(
						"at each site the decoded row is the row of the table",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < N}",
							},
							Conclusion: "G(i, COND(i < s, x(i), 0), D(i, y(i))) = " +
								"G(i, COND(i < s, x(i), 0), λj:num. «table»((i, j)))",
						},
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							inSites := a.Assume()
							site := a.Have(
								"i is below N",
								"i < N",
								BySets(inSites))
							code := a.Have(
								"the label y(i) is a row code of i",
								"y(i) ∈ «row codes»(i)",
								By(
									inSites,
									word,
									indexed_functions.IndexedFunctionsCoordinate.At(
										sites,
										a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
										a.TermAs[Fun2[Nat, Nat, Bool]]("«row codes»"),
										i,
										y)))
							row := a.Have(
								"so D(i, y(i)) lies in the row rectangle of i",
								"D(i, y(i)) ∈ «row rectangle»(i)",
								By(decodes.At(i, a.TermAs[Nat]("y(i)")), site, code))
							decoded := a.Have(
								"the row of the table at i is D(i, y(i))",
								"(λj:num. «table»((i, j))) = D(i, y(i))",
								By(site, row, At(readDecodedRows, N, u, D, y, i)))
							a.Show(
								"so the two factors at i agree",
								By(decoded))
						}))
					arg.Show(
						"so the two products agree factor by factor",
						By(
							factors,
							int_ring.MonoidalMul,
							monoidal.Congruence.At(
								arg.TermAs[Op[Int]]("int_mul"),
								sites,
								arg.TermAs[Fun[Nat, Int]]("λi:num. G(i, COND(i < s, x(i), 0), D(i, y(i)))"),
								arg.TermAs[Fun[Nat, Int]]("λi:num. G(i, COND(i < s, x(i), 0), λj:num. «table»((i, j)))")),
							int_product.IntProductDef))
				})
			// The packed masks accept a thin word t and a row word y exactly when y is a
			// legal row word whose decoded table is symmetric and agrees with E(t) on
			// the thin chords, where E(t) vanishes: the site masks read the rows at the
			// chords' ends, and the chord masks the table's symmetry on the thick chords,
			// all of which lie in the triangulation.
			readPackedAcceptance := ctx.Lemma(Statement{
				Binders: "∀N k B:num. " +
					"∀M:set(prod(num, num)). " +
					"∀u:(prod(num, num) → num). " +
					"∀D:(num → num → num → num). " +
					"∀E:(num → prod(num, num) → num). " +
					"∀t:num. " +
					"∀y:(num → num).",
				Hypotheses: []string{
					"∀q:prod(num, num). fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ q ∈ «root chords»",
					"∀q:prod(num, num). q ∉ «thin chords» ⇒ E(t, q) = 0",
					"y ∈ indexed_functions({i:num | i < N}, λi:num. 0, λi:num. {v:num | v < 2 ^ B})",
				},
				Conclusion: "(∀i:num. i ∈ {i:num | i < N} ⇒ i < N ∧ y(i) ∈ «row codes»(i) ∧ «site checks»(i)) ∧ " +
					"(∀q:prod(num, num). q ∈ «root chords» ⇒ «padded check»(q)) ⇔ " +
					"y ∈ «row words» ∧ " +
					"(∀i j:num. i < N ∧ j < N ⇒ «table»((i, j)) = «table»((j, i))) ∧ " +
					"E(t) = normalize_on(«thin chords», 0, «table»)",
				Abbrev: Abbrev{
					{Name: "padded check", Text: "λq:prod(num, num). " +
						"    fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ " +
						"    D(fst(q), COND(fst(q) = N, 0, y(fst(q))), snd(q)) = " +
						"    D(snd(q), COND(snd(q) = N, 0, y(snd(q))), fst(q))"},
				},
			},
				func(
					arg *Argument,
					N, k, B *Expr[Nat],
					M *Expr[Set[Prod[Nat, Nat]]],
					u *Arrow[Prod[Nat, Nat], Nat],
					D *Expr[Fun3[Nat, Nat, Nat, Nat]],
					E *Expr[Fun2[Nat, Prod[Nat, Nat], Nat]],
					t *Expr[Nat],
					y *Arrow[Nat, Nat],
					thickInRoot, offThin, labelled Fact,
				) {
					table := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«table»")
					thinWord := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("E(t)")
					sitesRead := arg.Have(
						"the sites of {i | i < N} are the indices below N",
						"(∀i:num. i ∈ {i:num | i < N} ⇒ i < N ∧ y(i) ∈ «row codes»(i) ∧ «site checks»(i)) ⇔ "+
							"(∀i:num. i < N ⇒ y(i) ∈ «row codes»(i) ∧ «site checks»(i))",
						SplitIff(
							Forward(
								"the checks at the sites hold below N",
								Given(func(c *Argument, atSites Fact) {
									c.Show(
										"an index below N is a site",
										BySets(atSites))
								})),
							Backward(
								"the checks below N hold at the sites",
								Given(func(c *Argument, belowN Fact) {
									c.Show(
										"a site is an index below N",
										BySets(belowN))
								}))))
					sites := arg.Have(
						"every site is accepted exactly when y is a legal row word passing the site checks",
						"(∀i:num. i < N ⇒ y(i) ∈ «row codes»(i) ∧ «site checks»(i)) ⇔ "+
							"y ∈ «row words» ∧ (∀i:num. i < N ⇒ «site checks»(i))",
						By(labelled, At(readSiteAcceptance, N, k, B, u, D, E, t, y)))
					thinEnds := arg.Have(
						"the site checks are the table's agreement with E(t) at both ends of each thin chord",
						"(∀i:num. i < N ⇒ «site checks»(i)) ⇔ "+
							"∀q:prod(num, num). q ∈ «thin chords» ⇒ «table»(q) = E(t, q) ∧ «table»((snd(q), fst(q))) = E(t, q)",
						By(At(compareThinSiteChecks, N, k, u, D, E, t, y)))
					padded := arg.Have(
						"the padded chord checks are the table's symmetry on the thick chords of the triangulation",
						"(∀q:prod(num, num). q ∈ «root chords» ⇒ «padded check»(q)) ⇔ "+
							"(∀q:prod(num, num). "+
							"    q ∈ «root chords» ⇒ "+
							"    fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ "+
							"    «table»((fst(q), snd(q))) = «table»((snd(q), fst(q))))",
						By(At(readPaddedChordAcceptance, N, k, M, u, D, y)))
					thick := arg.Have(
						"every thick chord lying in the triangulation, that is the symmetry on every thick chord",
						"(∀q:prod(num, num). "+
							"    q ∈ «root chords» ⇒ "+
							"    fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ "+
							"    «table»((fst(q), snd(q))) = «table»((snd(q), fst(q)))) ⇔ "+
							"∀i j:num. i < j ∧ j < N ∧ k ≤ u((i, j)) ⇒ «table»((i, j)) = «table»((j, i))",
						By(
							thickInRoot,
							At(readThickChordAgreement, N, k, u, table, arg.TermAs[Set[Prod[Nat, Nat]]]("«root chords»"))))
					symmetric := arg.Have(
						"a symmetric table agreeing with E(t) on the thin chords is one passing both checks",
						"(∀i j:num. i < N ∧ j < N ⇒ «table»((i, j)) = «table»((j, i))) ∧ "+
							"(∀q:prod(num, num). q ∈ «thin chords» ⇒ «table»(q) = E(t, q)) ⇔ "+
							"(∀q:prod(num, num). "+
							"    q ∈ «thin chords» ⇒ «table»(q) = E(t, q) ∧ «table»((snd(q), fst(q))) = E(t, q)) ∧ "+
							"(∀i j:num. i < j ∧ j < N ∧ k ≤ u((i, j)) ⇒ «table»((i, j)) = «table»((j, i)))",
						By(At(partitionSymmetryChecks, N, k, u, table, thinWord)))
					normalized := arg.Have(
						"E(t) vanishing off the thin chords, it agrees with the "+
							"table there exactly when it is the table normalized to them",
						"(∀q:prod(num, num). q ∈ «thin chords» ⇒ «table»(q) = E(t, q)) ⇔ "+
							"E(t) = normalize_on(«thin chords», 0, «table»)",
						By(
							offThin,
							At(
								int_bounds.EqNormalizeOnIff,
								arg.TermAs[Set[Prod[Nat, Nat]]]("«thin chords»"),
								arg.TermAs[Nat]("0"),
								table,
								thinWord)))
					arg.Show(
						"chaining the readings",
						By(sitesRead, sites, thinEnds, padded, thick, symmetric, normalized))
				})
			// The polygon value, scaled by 2^(N C w), is the boundary value of one disk
			// with at most 3s vertices and bounded integer tables. Extend the thick chords
			// to a triangulation, code the thin chords by one word and the rows of each
			// site by row codes, and sew the interval disks into one disk whose boundary
			// value is a sum over thin words and row words of masked weights. The masks
			// accept exactly the pairs that decode to a symmetric labeling restricting to
			// the thin word, so reindexing along the decoding leaves the sum over the
			// symmetric labelings of the products of numerators: the scaled polygon value.
			realizePackedPolygon := ctx.Lemma(Statement{
				Binders: "∀N s w:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). ∀k C:num.",
				Hypotheses: []string{
					"polygon_web(N, s, w, u, g, C)",
					"k = div(w, N ^ 2 + 1)",
					"0 < k",
					"polygon_straight(N, k, u)",
				},
				Conclusion: "∃V:set(num). " +
					"∃σ:(prod(num, num) → prod(num, num)). " +
					"∃b:(num → prod(num, num)). " +
					"∃H:(num → num). " +
					"∃f:(num → (num → num) → int). " +
					"    finite(V) ∧ " +
					"    port_map_on(V, σ) ∧ " +
					"    card(V) ≤ 3 * s ∧ " +
					"    injective_on({i:num | i < s}, b) ∧ " +
					"    port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
					"    port_disk(V, σ, s, b) ∧ " +
					"    sum(V, H) ≤ N * (2 * C + 32) * w ∧ " +
					"    (∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ 2 ^ H(v)) ∧ " +
					"    (∀x:(num → num). " +
					"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
					"        real_of_int(disk_boundary_value(V, σ, s, b, 1000 * w, f, x)) = " +
					"        &2 ^ (N * C * w) * polygon_value(N, s, w, u, g, x))",
				Abbrev: Abbrev{
					{Name: "thin words", Text: "{t:num | t < 2 ^ sum(«thin chords», u)}"},
					{Name: "thin assignments", Text: "indexed_functions(«thin chords», " +
						"    λq:prod(num, num). 0, " +
						"    λq:prod(num, num). {a:num | a < 2 ^ u(q)})"},
					{Name: "uniform row words", Text: "indexed_functions({i:num | i < N}, " +
						"    λi:num. 0, " +
						"    λi:num. {v:num | v < 2 ^ (32 * w)})"},
					{Name: "packed codes", Text: "{i:num | i < 2 ^ (sum(«thin chords», u) + 32 * w + 32 * w)}"},
					{Name: "packed triples", Text: "set_cross(«thin words», " +
						"    set_cross({l:num | l < 2 ^ (32 * w)}, {r:num | r < 2 ^ (32 * w)}))"},
					{Name: "first rows", Text: "set_cross(«thin words», {r:num | r < 2 ^ (32 * w)})"},
					{Name: "root code", Text: "λq:prod(num, num). E((fst(q), snd(q), 0))"},
					{Name: "root codes", Text: "image(«root code», «first rows»)"},
					{Name: "numerator", Text: "λi z:num. λv:(num → num). int_of_real(&2 ^ (C * w) * g(i, z, v))"},
					{Name: "site table", Text: "λt i v z:num. " +
						"    COND(«accepted»(t, i, v), «numerator»(i, z, R(i, v)), 0)"},
					{Name: "masked interval weight", Text: "λx:(num → num). λt l r a e:num. " +
						"    Σ_{y∈indexed_functions({i:num | l < i ∧ i < r}, λi:num. 0, λi:num. {v:num | v < 2 ^ (32 * w)})} (Π_{i∈{i:num | l < i ∧ i < r}} «site table»(t, i, y(i), COND(i < s, x(i), 0))) * " +
						"    Π_{q∈«chords»(l, r)} «chord indicator»(t, q, «end labels»(l, r, a, e, y, fst(q)), «end labels»(l, r, a, e, y, snd(q)))"},
					{Name: "root table", Text: "λz j:num. " +
						"    COND(j ∈ «packed codes» ∧ snd(snd(D(j))) = 0, " +
						"        «site table»(fst(D(j)), 0, fst(snd(D(j))), z), " +
						"        0)"},
					{Name: "interval", Text: "λx:(num → num). λc:prod(num, num). λj:num. " +
						"    COND(fst(c) < snd(c) ∧ snd(c) ≤ N ∧ (fst(c), snd(c)) ∈ M ∧ j ∈ «packed codes», " +
						"        «masked interval weight»(x, fst(D(j)), fst(c), snd(c), fst(snd(D(j))), snd(snd(D(j)))), " +
						"        0)"},
					{Name: "packed root", Text: "λx:(num → num). λj:num. " +
						"    COND(0 < N ∧ (0, N) ∈ M ∧ j ∈ «packed codes», " +
						"        «masked interval weight»(x, fst(D(j)), 0, N, fst(snd(D(j))), snd(snd(D(j)))), " +
						"        0)"},
					{Name: "root term", Text: "λx:(num → num). λj:num. «root table»(x(0), j) * «packed root»(x, j)"},
					{Name: "first row term", Text: "λx:(num → num). λt r:num. " +
						"    «site table»(t, 0, r, x(0)) * «masked interval weight»(x, t, 0, N, r, 0)"},
					{Name: "masked weight", Text: "λx:(num → num). λt:num. λy:(num → num). " +
						"    (Π_{i<N} «site table»(t, i, y(i), COND(i < s, x(i), 0))) * " +
						"    Π_{q∈«root chords»} «chord indicator»(t, q, COND(fst(q) = N, 0, y(fst(q))), COND(snd(q) = N, 0, y(snd(q))))"},
					{Name: "accepts", Text: "λt:num. λy:(num → num). " +
						"    (∀i:num. i ∈ {i:num | i < N} ⇒ «accepted»(t, i, y(i))) ∧ " +
						"    (∀q:prod(num, num). " +
						"        q ∈ «root chords» ⇒ " +
						"        «chord check»(q, COND(fst(q) = N, 0, y(fst(q))), COND(snd(q) = N, 0, y(snd(q)))))"},
					{Name: "row numerator", Text: "λx y:(num → num). " +
						"    Π_{i<N} «numerator»(i, COND(i < s, x(i), 0), R(i, y(i)))"},
					{Name: "decode", Text: "λy:(num → num). λp:prod(num, num). " +
						"    COND(fst(p) < N ∧ snd(p) < N, R(fst(p), y(fst(p)), snd(p)), 0)"},
					{Name: "row inverse", Text: "λi:num. λa:(num → num). inverse_on(«row codes»(i), R(i), a)"},
					{Name: "encode", Text: "λa:(prod(num, num) → num). λi:num. " +
						"    COND(i < N, «row inverse»(i, λj:num. a((i, j))), 0)"},
					{Name: "thin inverse", Text: "λa:(prod(num, num) → num). inverse_on(«thin words», d, a)"},
					{Name: "accepted pairs", Text: "{q:prod(num, num → num) | " +
						"    fst(q) ∈ «thin words» ∧ " +
						"    snd(q) ∈ «row words» ∧ " +
						"    «decode»(snd(q)) ∈ «symmetric labelings» ∧ " +
						"    d(fst(q)) = normalize_on(«thin chords», 0, «decode»(snd(q)))}"},
					{Name: "labeling numerator", Text: "λx:(num → num). λa:(prod(num, num) → num). " +
						"    Π_{i<N} «numerator»(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"},
				},
			},
				func(
					arg *Argument,
					N, s, w *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
					k, C *Expr[Nat],
					web, kDef, kPositive, straight Fact,
				) {
					sites := arg.TermAs[Set[Nat]]("{i:num | i < N}")
					zero := arg.TermAs[Fun[Nat, Nat]]("λi:num. 0")
					thinChords := arg.TermAs[Set[Prod[Nat, Nat]]]("«thin chords»")
					thinWidth := arg.TermAs[Nat]("sum(«thin chords», u)")
					thinWords := arg.TermAs[Set[Nat]]("«thin words»")
					rowWidth := arg.TermAs[Nat]("32 * w")
					uniformWords := arg.TermAs[Set[Fun[Nat, Nat]]]("«uniform row words»")
					numerator := arg.TermAs[Fun3[Nat, Nat, Fun[Nat, Nat], Int]]("«numerator»")
					webData := arg.Have(
						"the web has a terminal, its terminals are sites, and each "+
							"site has load at most 32 w and weights dyadic at scale C w",
						"0 < s ∧ "+
							"s ≤ N ∧ "+
							"(∀i:num. "+
							"    i < N ⇒ "+
							"    polygon_load(N, u, i) ≤ 32 * w ∧ (∀z:num. ∀v:(num → num). real_dyadic(C * w, g(i, z, v))))",
						By(web, At(polygon_web.PolygonWebDef, N, s, w, u, g, C)))
					webParts := arg.Conjuncts(
						webData,
						"there is a terminal",
						"every terminal is a site",
						"each site has bounded load and dyadic weights")
					hasTerminal, terminalsAreSites, siteData := webParts[0], webParts[1], webParts[2]
					positive := arg.Have(
						"so there is a site",
						"0 < N",
						ByArith(hasTerminal, terminalsAreSites))
					loads := arg.Have(
						"the load at each site is at most 32 w",
						"∀i:num. i < N ⇒ polygon_load(N, u, i) ≤ 32 * w",
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							site := a.Assume()
							a.Show(
								"as the web bounds it",
								By(siteData.At(i), site))
						}))
					thinFacts := arg.Have(
						"the thin chords join two sites, are finitely many, and have total width at most w",
						"«thin chords» ⊆ set_cross({i:num | i < N}, {i:num | i < N}) ∧ "+
							"finite(«thin chords») ∧ "+
							"sum(«thin chords», u) ≤ w",
						By(kDef, At(boundThinChordWidth, N, k, w, u)))
					thinParts := arg.Conjuncts(
						thinFacts,
						"a thin chord joins two sites",
						"the thin chords are finitely many",
						"the thin chords have total width at most w")
					thinInSquare, finiteThin, thinWidthBound := thinParts[0], thinParts[1], thinParts[2]
					alphabetFits := arg.Have(
						"a thin word and two row codes fit in 1000 w bits",
						"sum(«thin chords», u) + 32 * w + 32 * w ≤ 1000 * w",
						ByArith(
							thinWidthBound,
							nat_arith.MulSym.At(arg.TermAs[Nat]("1000"), w),
							nat_arith.MulSym.At(arg.TermAs[Nat]("32"), w)))

					// The triangulation, and the codes of the thin chords, the rows and the
					// packed labels. The thick chords extend to a triangulation M of the
					// polygon closed by the chord (0, N), each interval of which splits at its
					// pivot p.
					M, p, triangulation := arg.Unpack2As[Set[Prod[Nat, Nat]], Fun[Prod[Nat, Nat], Nat]](
						GroupPremises(positive, kPositive, straight, polygon_web.PaddedTriangulation.At(N, k, u)),
						"M",
						"p")
					triangulated := arg.Conjuncts(
						triangulation,
						"M is finite",
						"M holds the closing chord (0, N)",
						"M holds every thick chord",
						"each interval of M splits at its pivot")
					finiteM, closing, thickInM, pivots :=
						triangulated[0], triangulated[1], triangulated[2], triangulated[3]
					rootChords := arg.TermAs[Set[Prod[Nat, Nat]]]("«root chords»")
					rootInM := arg.Have(
						"the chords of M between 0 and N are chords of M",
						"«root chords» ⊆ M",
						BySets())
					finiteRootChords := arg.Have(
						"so they are finitely many",
						"finite(«root chords»)",
						By(finiteM, rootInM, finite_set.FiniteSubset.At(rootChords, M)))
					finiteSites := arg.Have(
						"there are finitely many sites",
						"finite({i:num | i < N})",
						By(At(num_segment.FiniteBelowStrict, N)))
					square := arg.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})")
					d, thinCode := arg.ObtainAs[Fun2[Nat, Prod[Nat, Nat], Nat]](
						"code the thin assignments one-to-one by the thin words",
						"∃d:(num → prod(num, num) → num). "+
							"    (∀t:num. t ∈ «thin words» ⇒ d(t) ∈ «thin assignments») ∧ "+
							"    (∀a:(prod(num, num) → num). a ∈ «thin assignments» ⇒ ∃t:num. t ∈ «thin words» ∧ d(t) = a) ∧ "+
							"    injective_on(«thin words», d)",
						By(finiteThin, At(int_bounds.BoundedAssignmentsCode, thinChords, u)),
						Named("d"))
					R, rowCode := arg.ObtainAs[Fun3[Nat, Nat, Nat, Nat]](
						"code the rows of each site one-to-one by the row codes of the site",
						"∃R:(num → num → num → num). ∀i:num. "+
							"    i < N ⇒ "+
							"    (∀v:num. v ∈ «row codes»(i) ⇒ R(i, v) ∈ «row rectangle»(i)) ∧ "+
							"    (∀a:(num → num). a ∈ «row rectangle»(i) ⇒ ∃v:num. v ∈ «row codes»(i) ∧ R(i, v) = a) ∧ "+
							"    injective_on(«row codes»(i), R(i))",
						By(At(chooseRowCodes, N, u)),
						Named("R"))
					D, E, packing := arg.Obtain2As[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]], Fun[Prod[Nat, Prod[Nat, Nat]], Nat]](
						"pack a thin word and two row codes into one code, and unpack it",
						"∃D:(num → prod(num, prod(num, num))). ∃E:(prod(num, prod(num, num)) → num). "+
							"    (∀i:num. i ∈ «packed codes» ⇒ D(i) ∈ «packed triples» ∧ E(D(i)) = i) ∧ "+
							"    (∀j:prod(num, prod(num, num)). j ∈ «packed triples» ⇒ E(j) ∈ «packed codes» ∧ D(E(j)) = j)",
						By(At(int_bounds.PackedTripleCodec, thinWidth, rowWidth)),
						Named("D", "E"))

					// The local tables.
					localNumerators := arg.Have(
						"at a site, 2^(C w) times a weight is an integer of size at most 2^(C w + C w)",
						Statement{
							Binders: "∀i z:num. ∀v:(num → num).",
							Hypotheses: []string{
								"i < N",
							},
							Conclusion: "real_of_int(«numerator»(i, z, v)) = &2 ^ (C * w) * g(i, z, v) ∧ " +
								"|«numerator»(i, z, v)| ≤ 2 ^ (C * w + C * w)",
						},
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							a.FixAs[Nat]("z")
							a.FixAs[Fun[Nat, Nat]]("v")
							site := a.Assume()
							dyadic := a.Have(
								"the web makes the weight dyadic at scale C w",
								"real_dyadic(C * w, g(i, z, v))",
								By(siteData.At(i), site))
							m, scaled := a.Obtain(
								"so 2^(C w) g(i, z, v) is an integer m of size at most 2^(C w + C w)",
								"∃m:int. real_of_int(m) = &2 ^ (C * w) * g(i, z, v) ∧ |m| ≤ 2 ^ (C * w + C * w)",
								By(dyadic, At(scaleDyadicNumerator, a.TermAs[Nat]("C * w"), a.TermAs[Real]("g(i, z, v)"))),
								Named("m"))
							rounded := a.Have(
								"which rounding to an integer recovers",
								"«numerator»(i, z, v) = m",
								By(scaled, At(real_int.IntOfRealRetraction, m)))
							a.Show(
								"so the numerator is m",
								By(scaled, rounded))
						}))
					numeratorBound := arg.Have(
						"so each numerator at a site is at most 2^(C w + C w)",
						"∀i z:num. ∀v:(num → num). i < N ⇒ |«numerator»(i, z, v)| ≤ 2 ^ (C * w + C * w)",
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							z := a.FixAs[Nat]("z")
							v := a.FixAs[Fun[Nat, Nat]]("v")
							site := a.Assume()
							a.Show(
								"by the numerator at the site",
								By(localNumerators.At(i, z, v), site))
						}))
					tableBounds := arg.Have(
						"so the site tables are at most 2^(C w + C w) and the chord indicators at most 1",
						"(∀t i v z:num. |«site table»(t, i, v, z)| ≤ 2 ^ (C * w + C * w)) ∧ "+
							"(∀t:num. ∀q:prod(num, num). ∀l r:num. |«chord indicator»(t, q, l, r)| ≤ 1)",
						By(
							numeratorBound,
							At(boundLocalNumeratorTables, N, k, u, R, d, numerator, arg.TermAs[Nat]("C * w + C * w"))))

					// The disk, and its boundary value as a sum of masked weights.
					V, σ, b, H, f, disk := arg.Obtain5(
						"sew the interval disks along the triangulation into "+
							"one disk whose boundary value is the packed root sum",
						"«terminal disk»(1000 * w, "+
							"    N * (32 * w + (C * w + C * w)), "+
							"    λx:(num → num). Σ_{j<2 ^ (1000 * w)} «root table»(x(0), j) * «interval»(x, (0, N), j))",
						By(
							hasTerminal,
							terminalsAreSites,
							alphabetFits,
							finiteM,
							pivots,
							tableBounds,
							packing,
							At(
								diskFromPackedRows,
								M,
								N,
								thinWidth,
								rowWidth,
								s,
								arg.Term("«site table»"),
								arg.Term("«chord indicator»"),
								D,
								E,
								arg.TermAs[Nat]("C * w + C * w"),
								arg.TermAs[Nat]("1000 * w"),
								p)),
						Named("V", "σ", "b", "H", "f"))
					diskParts := arg.Conjuncts(
						disk,
						"V has at most three vertices per terminal",
						"σ is a port map on V",
						"V and σ form a disk with boundary b",
						"b is one-to-one on the terminals",
						"the boundary darts are open",
						"the exponents add up to at most N (32 w + 2 C w)",
						"each vertex table is bounded by its exponent",
						"the boundary value is the packed root sum")
					widthFits := arg.Have(
						"the input width w is within the alphabet width 1000 w",
						"w ≤ 1000 * w",
						ByArith())
					wider := arg.Have(
						"so labels below 2^w are labels below 2^(1000 w)",
						"2 ^ w ≤ 2 ^ (1000 * w)",
						By(widthFits, nat_order.PowTwoMonotone.At(w, arg.TermAs[Nat]("1000 * w"))))

					// The root codes: a thin word t and a first-row label r are packed as the
					// triple (t, r, 0), and the root table reads only the codes of such triples.
					codec := arg.Conjuncts(
						packing,
						"a packed code decodes to a packed triple, whose code it is",
						"a packed triple has a packed code, which decodes back to it")
					decodes, encodes := codec[0], codec[1]
					rowLabels := arg.TermAs[Set[Nat]]("{r:num | r < 2 ^ (32 * w)}")
					rowPairs := arg.TermAs[Set[Prod[Nat, Nat]]](
						"set_cross({l:num | l < 2 ^ (32 * w)}, {r:num | r < 2 ^ (32 * w)})")
					firstRows := arg.TermAs[Set[Prod[Nat, Nat]]]("«first rows»")
					rootCode := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«root code»")
					rootCodes := arg.TermAs[Set[Nat]]("«root codes»")
					finiteThinWords := arg.Have(
						"there are finitely many thin words",
						"finite(«thin words»)",
						By(At(num_segment.FiniteBelowStrict, arg.TermAs[Nat]("2 ^ sum(«thin chords», u)"))))
					zeroRow := arg.Have(
						"0 is a row label",
						"0 < 2 ^ (32 * w)",
						ByArith())
					coded := arg.Have(
						"a first row (t, r) is coded by the packed triple (t, r, 0), to which its code decodes",
						Statement{
							Binders: "∀q:prod(num, num).",
							Hypotheses: []string{
								"q ∈ «first rows»",
							},
							Conclusion: "«root code»(q) ∈ «packed codes» ∧ D(«root code»(q)) = (fst(q), snd(q), 0)",
						},
						Derive(func(a *Argument) {
							q := a.FixAs[Prod[Nat, Nat]]("q")
							firstRow := a.Assume()
							triple := a.Have(
								"(fst(q), snd(q), 0) is a packed triple",
								"(fst(q), snd(q), 0) ∈ «packed triples»",
								BySets(
									firstRow,
									zeroRow,
									set_product.InCrossProjections.At(thinWords, rowLabels, q),
									set_product.InCross.At(
										thinWords, rowPairs, a.TermAs[Nat]("fst(q)"), a.TermAs[Prod[Nat, Nat]]("(snd(q), 0)")),
									set_product.InCross.At(rowLabels, rowLabels, a.TermAs[Nat]("snd(q)"), a.TermAs[Nat]("0"))))
							a.Show(
								"whose code decodes back to it",
								By(triple, encodes.At(a.TermAs[Prod[Nat, Prod[Nat, Nat]]]("(fst(q), snd(q), 0)"))))
						}))
					oneToOne := arg.Have(
						"distinct first rows have distinct codes, each code decoding back to its triple",
						"injective_on(«first rows», «root code»)",
						Unfold(functions.InjectiveOnDef),
						Derive(func(a *Argument) {
							q1 := a.FixAs[Prod[Nat, Nat]]("q₁")
							q2 := a.FixAs[Prod[Nat, Nat]]("q₂")
							same := a.Assume()
							triples := a.Have(
								"two first rows with one code decode to one triple",
								"(fst(q₁), snd(q₁), 0) = (fst(q₂), snd(q₂), 0)",
								By(same, coded.At(q1), coded.At(q2)))
							a.Show(
								"so the two rows agree in both coordinates",
								By(
									triples,
									pairs.PairEq.At(
										a.TermAs[Nat]("fst(q₁)"),
										a.TermAs[Prod[Nat, Nat]]("(snd(q₁), 0)"),
										a.TermAs[Nat]("fst(q₂)"),
										a.TermAs[Prod[Nat, Nat]]("(snd(q₂), 0)")),
									pairs.PairEq.At(
										a.TermAs[Nat]("snd(q₁)"), a.TermAs[Nat]("0"), a.TermAs[Nat]("snd(q₂)"), a.TermAs[Nat]("0")),
									pairs.PairEta.At(q1),
									pairs.PairEta.At(q2)))
						}))
					rootCodesFit := arg.Have(
						"so the root codes are labels below 2^(1000 w)",
						"«root codes» ⊆ {j:num | j < 2 ^ (1000 * w)}",
						Simp(Fwd(set_image.ImageSubsetIff)),
						Derive(func(a *Argument) {
							q := a.FixAs[Prod[Nat, Nat]]("q")
							firstRow := a.Assume()
							a.Show(
								"the code of a first row is a packed code, and the packed codes lie below 2^(1000 w)",
								ByArith(
									firstRow,
									coded.At(q),
									alphabetFits,
									nat_order.PowTwoMonotone.At(
										a.TermAs[Nat]("sum(«thin chords», u) + 32 * w + 32 * w"), a.TermAs[Nat]("1000 * w"))))
						}))
					packedSum := arg.Have(
						"on inputs below 2^w, the boundary value is the sum over "+
							"thin words and uniform row words of the masked weights",
						Statement{
							Binders: "∀x:(num → num).",
							Hypotheses: []string{
								"∀i:num. i < s ⇒ x(i) < 2 ^ w",
							},
							Conclusion: "disk_boundary_value(V, σ, s, b, 1000 * w, f, x) = " +
								"Σ_{t<2 ^ sum(«thin chords», u)} Σ_{y∈«uniform row words»} «masked weight»(x, t, y)",
						},
						Derive(func(a *Argument) {
							x := a.FixAs[Fun[Nat, Nat]]("x")
							inputs := a.Assume()
							fits := a.Have(
								"the inputs are below 2^(1000 w)",
								"∀i:num. i < s ⇒ x(i) < 2 ^ (1000 * w)",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									terminal := c.Assume()
									c.Show(
										"as 2^w ≤ 2^(1000 w)",
										ByArith(inputs.At(i), terminal, wider))
								}))
							rootValue := a.Simplified(
								GroupPremises(fits, diskParts[7].At(x)),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(nat_order.LessEqRefl))
							rootTerm := a.TermAs[Fun[Nat, Int]]("«root term»(x)")
							offRootCodes := a.Have(
								"a root term vanishes off the root codes",
								"∀j:num. j < 2 ^ (1000 * w) ∧ j ∉ «root codes» ⇒ «root term»(x, j) = 0",
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									outside := c.Assume()
									rowCode := c.Assuming(
										c.TermAs[Bool]("j ∈ «packed codes» ∧ snd(snd(D(j))) = 0"),
										"the root table is 0 off the codes of the triples (t, r, 0)",
										Given(func(side *Argument, notRowCode Fact) {
											side.Show(
												"so the root term is 0",
												ByArith(notRowCode))
										}))
									decoded := c.Have(
										"j decodes to a packed triple, whose code it is",
										"D(j) ∈ «packed triples» ∧ E(D(j)) = j",
										By(rowCode, decodes.At(j)))
									triple := c.TermAs[Prod[Nat, Prod[Nat, Nat]]]("D(j)")
									thin := c.TermAs[Nat]("fst(D(j))")
									label := c.TermAs[Nat]("fst(snd(D(j)))")
									firstRow := c.Have(
										"its thin word and first row label form a first row",
										"(fst(D(j)), fst(snd(D(j)))) ∈ «first rows»",
										BySets(
											decoded,
											set_product.InCrossProjections.At(thinWords, rowPairs, triple),
											set_product.InCrossProjections.At(rowLabels, rowLabels, c.TermAs[Prod[Nat, Nat]]("snd(D(j))")),
											set_product.InCross.At(thinWords, rowLabels, thin, label)))
									c.Show(
										"so j is the root code of that first row, which it is not",
										By(
											outside,
											rowCode,
											decoded,
											firstRow,
											set_image.FunInImage.At(
												rootCode, firstRows, c.TermAs[Prod[Nat, Nat]]("(fst(D(j)), fst(snd(D(j))))")),
											pairs.PairEta.At(triple),
											pairs.PairEta.At(c.TermAs[Prod[Nat, Nat]]("snd(D(j))")),
											pairs.Fst.At(thin, label),
											pairs.Snd.At(thin, label)))
								}))
							onFirstRows := a.Have(
								"at a first row (t, r), the root term at its code is the site table at r times the interval weight",
								Statement{
									Binders: "∀q:prod(num, num).",
									Hypotheses: []string{
										"q ∈ «first rows»",
									},
									Conclusion: "«first row term»(x, fst(q), snd(q)) = «root term»(x, «root code»(q))",
								},
								Derive(func(c *Argument) {
									q := c.FixAs[Prod[Nat, Nat]]("q")
									firstRow := c.Assume()
									first := c.TermAs[Nat]("fst(q)")
									second := c.TermAs[Nat]("snd(q)")
									ends := c.TermAs[Prod[Nat, Nat]]("(snd(q), 0)")
									zeroLabel := c.TermAs[Nat]("0")
									c.Show(
										"its code is a packed code decoding to (t, r, 0)",
										By(
											firstRow,
											coded.At(q),
											positive,
											closing,
											pairs.Fst.At(first, ends),
											pairs.Snd.At(first, ends),
											pairs.Fst.At(second, zeroLabel),
											pairs.Snd.At(second, zeroLabel)))
								}))
							overFirstRows := a.Have(
								"the double sum is the sum over the first rows, which "+
									"their codes carry one-to-one onto the root codes",
								"Σ_{t<2 ^ sum(«thin chords», u)} Σ_{r<2 ^ (32 * w)} «first row term»(x, t, r) = "+
									"Σ_{j∈«root codes»} «root term»(x, j)",
								By(
									onFirstRows,
									oneToOne,
									finiteThinWords,
									At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("2 ^ (32 * w)")),
									int_sum.CrossSum.At(thinWords, rowLabels, a.TermAs[Fun2[Nat, Nat, Int]]("«first row term»(x)")),
									int_sum.Congruence.At(
										firstRows,
										a.TermAs[Fun[Prod[Nat, Nat], Int]]("λq:prod(num, num). «first row term»(x, fst(q), snd(q))"),
										a.TermAs[Fun[Prod[Nat, Nat], Int]]("λq:prod(num, num). «root term»(x, «root code»(q))")),
									int_bounds.IntSumReindex.At(firstRows, rootCodes, rootCode, rootTerm)))
							unpacked := a.Have(
								"the root terms vanish off the root codes, so the packed "+
									"root sum is the sum over thin words and first-row labels",
								"Σ_{j<2 ^ (1000 * w)} «root term»(x, j) = "+
									"Σ_{t<2 ^ sum(«thin chords», u)} Σ_{r<2 ^ (32 * w)} «first row term»(x, t, r)",
								By(
									overFirstRows,
									rootCodesFit,
									offRootCodes,
									int_sum.Superset.At(rootCodes, a.TermAs[Set[Nat]]("{j:num | j < 2 ^ (1000 * w)}"), rootTerm)))
							firstRow := a.Have(
								"for a thin word t, the first row's label and the interior rows together are a uniform row word",
								"∀t:num. "+
									"    Σ_{r<2 ^ (32 * w)} «first row term»(x, t, r) = "+
									"    Σ_{y∈«uniform row words»} «masked weight»(x, t, y)",
								Derive(func(c *Argument) {
									t := c.FixAs[Nat]("t")
									c.Show(
										"the first site is a terminal, whose input is x(0)",
										By(
											positive,
											hasTerminal,
											At(
												collectRootRows,
												M,
												N,
												rowWidth,
												s,
												c.Term("«site table»"),
												c.Term("«chord indicator»"),
												t,
												x)))
								}))
							rows := a.Have(
								"so summing over the thin words gives the sum of the masked weights",
								"Σ_{t<2 ^ sum(«thin chords», u)} Σ_{r<2 ^ (32 * w)} «first row term»(x, t, r) = "+
									"Σ_{t<2 ^ sum(«thin chords», u)} Σ_{y∈«uniform row words»} «masked weight»(x, t, y)",
								By(
									firstRow,
									int_sum.Congruence.At(
										thinWords,
										a.TermAs[Fun[Nat, Int]]("λt:num. Σ_{r<2 ^ (32 * w)} «first row term»(x, t, r)"),
										a.TermAs[Fun[Nat, Int]]("λt:num. Σ_{y∈«uniform row words»} «masked weight»(x, t, y)"))))
							a.Show(
								"chaining the three",
								By(rootValue, unpacked, rows))
						}))

					// The scaled polygon value as an integer sum over the symmetric labelings.
					scaledSum := arg.Have(
						"cast to the reals, the sum over the symmetric labelings of the "+
							"products of numerators is the polygon value scaled by 2^(N C w)",
						"∀x:(num → num). "+
							"    real_of_int(Σ_{a∈«symmetric labelings»} «labeling numerator»(x, a)) = "+
							"    &2 ^ (N * C * w) * polygon_value(N, s, w, u, g, x)",
						Derive(func(a *Argument) {
							x := a.FixAs[Fun[Nat, Nat]]("x")
							factors := a.Have(
								"each factor is the numerator of a weight at a site",
								Statement{
									Binders: "∀a:(prod(num, num) → num). ∀i:num.",
									Hypotheses: []string{
										"a ∈ «symmetric labelings»",
										"i ∈ {i:num | i < N}",
									},
									Conclusion: "real_of_int(«numerator»(i, COND(i < s, x(i), 0), λj:num. a((i, j)))) = " +
										"&2 ^ (C * w) * g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))",
								},
								Derive(func(c *Argument) {
									c.FixAs[Fun[Prod[Nat, Nat], Nat]]("a")
									i := c.FixAs[Nat]("i")
									memberships := c.Assume()
									site := c.Have(
										"i is a site",
										"i < N",
										BySets(memberships))
									c.Show(
										"by the numerator at the site i",
										By(
											localNumerators.At(
												i,
												c.TermAs[Nat]("COND(i < s, x(i), 0)"),
												c.TermAs[Fun[Nat, Nat]]("λj:num. a((i, j))")),
											site))
								}))
							scaled := a.Have(
								"clearing the denominator 2^(C w) at each of the sites",
								"real_of_int(Σ_{a∈«symmetric labelings»} «labeling numerator»(x, a)) = "+
									"&2 ^ (C * w * card({i:num | i < N})) * "+
									"Σ_{a∈«symmetric labelings»} product({i:num | i < N}, λi:num. g(i, COND(i < s, x(i), 0), λj:num. a((i, j))))",
								By(
									finiteSites,
									factors,
									At(finiteSymmetricLabelings, N, u),
									At(
										ctx.AtTypeVars(
											castAndScalePolygonSum,
											TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]](),
											TypeBinder.BindB[Nat]()),
										a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«symmetric labelings»"),
										sites,
										a.TermAs[Fun2[Fun[Prod[Nat, Nat], Nat], Nat, Real]](
											"λa:(prod(num, num) → num). λi:num. g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"),
										a.TermAs[Fun2[Fun[Prod[Nat, Nat], Nat], Nat, Int]](
											"λa:(prod(num, num) → num). λi:num. «numerator»(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"),
										a.TermAs[Nat]("C * w"))))
							exponent := a.Have(
								"N sites at scale C w give the exponent N C w",
								"C * w * card({i:num | i < N}) = N * C * w",
								By(
									At(num_segment.CardBelowStrict, N),
									nat_arith.MulSym.At(a.TermAs[Nat]("C * w"), N),
									nat_arith.MulAssoc.At(N, C, w)))
							a.Show(
								"which is the scaled polygon value",
								By(exponent, scaled, At(polygon_web.PolygonValueDef, N, s, w, u, g, x)))
						}))

					// The row words and the thin words decode one-to-one.
					rowInverse := arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«row inverse»")
					inverseRows := arg.Have(
						"the inverse of each row decoder undoes it on both sides",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < N",
							},
							Conclusion: "(∀a:(num → num). " +
								"    a ∈ «row rectangle»(i) ⇒ " +
								"    «row inverse»(i, a) ∈ «row codes»(i) ∧ R(i, «row inverse»(i, a)) = a) ∧ " +
								"(∀v:num. v ∈ «row codes»(i) ⇒ «row inverse»(i, R(i, v)) = v)",
						},
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							site := a.Assume()
							a.Show(
								"as R(i) carries the row codes of i one-to-one onto its row rectangle",
								By(
									rowCode.At(i),
									site,
									At(
										ctx.AtTypeVars(inverseOnBothSides, TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Nat]]()),
										a.TermAs[Set[Nat]]("«row codes»(i)"),
										a.TermAs[Set[Fun[Nat, Nat]]]("«row rectangle»(i)"),
										a.TermAs[Fun2[Nat, Nat, Nat]]("R(i)"))))
						}))
					rowsBijection := arg.Have(
						"so encoding the rows of a labeling of the square and decoding them back are inverse",
						"(∀a:(prod(num, num) → num). "+
							"    a ∈ «square» ⇒ «encode»(a) ∈ «row words» ∧ «decode»(«encode»(a)) = a) ∧ "+
							"(∀y:(num → num). y ∈ «row words» ⇒ «decode»(y) ∈ «square» ∧ «encode»(«decode»(y)) = y)",
						By(inverseRows, rowCode, At(rowsEncodeAndDecode, N, u, R, rowInverse)))
					wordsWiden := arg.Have(
						"every row word is a uniform row word",
						"«row words» ⊆ «uniform row words»",
						Derive(func(a *Argument) {
							within := a.Have(
								"the row codes of a site lie below 2^(32 w)",
								"∀i:num. i ∈ {i:num | i < N} ⇒ «row codes»(i) ⊆ {v:num | v < 2 ^ (32 * w)}",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									inSites := c.Assume()
									site := c.Have(
										"i is a site",
										"i < N",
										BySets(inSites))
									alphabets := c.Have(
										"its load is at most 32 w",
										"2 ^ polygon_load(N, u, i) ≤ 2 ^ (32 * w)",
										By(
											loads.At(i),
											site,
											nat_order.PowTwoMonotone.At(c.TermAs[Nat]("polygon_load(N, u, i)"), rowWidth)))
									below := c.Have(
										"so a row code of i is below 2^(32 w)",
										"∀v:num. v < 2 ^ polygon_load(N, u, i) ⇒ v < 2 ^ (32 * w)",
										Derive(func(e *Argument) {
											e.FixAs[Nat]("v")
											code := e.Assume()
											e.Show(
												"by the bound on the alphabets",
												ByArith(alphabets, code))
										}))
									c.Show(
										"which is the inclusion",
										BySets(below))
								}))
							a.Show(
								"widening the carriers widens the words",
								By(
									within,
									At(
										int_bounds.IndexedFunctionsMono,
										sites,
										zero,
										a.TermAs[Fun2[Nat, Nat, Bool]]("«row codes»"),
										a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. {v:num | v < 2 ^ (32 * w)}"))))
						}))
					thinInverse := arg.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Nat]]("«thin inverse»")
					thinBijection := arg.Have(
						"the inverse of the thin decoder undoes it on both sides",
						"(∀t:num. t ∈ «thin words» ⇒ d(t) ∈ «thin assignments» ∧ «thin inverse»(d(t)) = t) ∧ "+
							"(∀a:(prod(num, num) → num). "+
							"    a ∈ «thin assignments» ⇒ «thin inverse»(a) ∈ «thin words» ∧ d(«thin inverse»(a)) = a)",
						By(
							thinCode,
							At(
								ctx.AtTypeVars(
									inverseOnBothSides,
									TypeBinder.BindA[Nat](),
									TypeBinder.BindB[Fun[Prod[Nat, Nat], Nat]]()),
								thinWords,
								arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«thin assignments»"),
								d)))
					symmetricInSquare := arg.Have(
						"a symmetric labeling is a labeling of the square",
						"«symmetric labelings» ⊆ «square»",
						BySets())
					restricted := arg.Have(
						"restricting a symmetric labeling to the thin chords gives a thin assignment",
						Statement{
							Binders: "∀a:(prod(num, num) → num).",
							Hypotheses: []string{
								"a ∈ «symmetric labelings»",
							},
							Conclusion: "normalize_on(«thin chords», 0, a) ∈ «thin assignments»",
						},
						Derive(func(a *Argument) {
							labeling := a.FixAs[Fun[Prod[Nat, Nat], Nat]]("a")
							symmetric := a.Assume()
							inSquare := a.Have(
								"a is a labeling of the square",
								"a ∈ «square»",
								BySets(symmetric))
							onThin := a.Have(
								"on a thin chord q the restriction reads a, which is below 2^u(q) there",
								Statement{
									Binders: "∀q:prod(num, num).",
									Hypotheses: []string{
										"q ∈ «thin chords»",
									},
									Conclusion: "normalize_on(«thin chords», 0, a, q) ∈ {v:num | v < 2 ^ u(q)}",
								},
								Derive(func(c *Argument) {
									q := c.FixAs[Prod[Nat, Nat]]("q")
									thin := c.Assume()
									inGrid := c.Have(
										"q is a pair of sites",
										"q ∈ set_cross({i:num | i < N}, {i:num | i < N})",
										BySets(thin, thinInSquare))
									c.Show(
										"a is below 2^u(q) at q",
										By(
											inSquare,
											inGrid,
											thin,
											indexed_functions.IndexedFunctionsCoordinate.At(
												square,
												c.TermAs[Fun[Prod[Nat, Nat], Nat]]("λp:prod(num, num). 0"),
												c.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λp:prod(num, num). {v:num | v < 2 ^ u(p)}"),
												q,
												labeling),
											functions.NormalizeOnIn.At(thinChords, c.TermAs[Nat]("0"), labeling, q)))
								}))
							offThin := a.Have(
								"off the thin chords the restriction is 0",
								"∀q:prod(num, num). q ∉ «thin chords» ⇒ normalize_on(«thin chords», 0, a, q) = 0",
								Derive(func(c *Argument) {
									q := c.FixAs[Prod[Nat, Nat]]("q")
									outside := c.Assume()
									c.Show(
										"by the normalization",
										By(outside, functions.NormalizeOnOut.At(thinChords, c.TermAs[Nat]("0"), labeling, q)))
								}))
							a.Show(
								"so the restriction is a thin assignment",
								Unfold(indexed_functions.IndexedFunctionsDef),
								BySets(onThin, offThin))
						}))
					table := arg.TermAs[Fun2[Fun[Nat, Nat], Prod[Nat, Nat], Nat]]("«decode»")
					acceptedPairs := arg.TermAs[Set[Prod[Nat, Fun[Nat, Nat]]]]("«accepted pairs»")
					symmetricLabelings := arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«symmetric labelings»")
					acceptedBijection := arg.Have(
						"decoding the row word carries the accepted pairs one-to-one onto the symmetric labelings",
						"injective_on(«accepted pairs», λq:prod(num, num → num). «decode»(snd(q))) ∧ "+
							"image(λq:prod(num, num → num). «decode»(snd(q)), «accepted pairs») = «symmetric labelings»",
						By(
							symmetricInSquare,
							rowsBijection,
							thinBijection,
							restricted,
							At(
								ctx.AtTypeVars(
									matchThinCodeToRows,
									TypeBinder.BindA[Fun[Nat, Nat]](),
									TypeBinder.BindB[Fun[Prod[Nat, Nat], Nat]](),
									TypeBinder.BindC[Nat](),
									TypeBinder.BindD[Fun[Prod[Nat, Nat], Nat]]()),
								arg.TermAs[Set[Fun[Nat, Nat]]]("«row words»"),
								symmetricLabelings,
								arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«square»"),
								thinWords,
								arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«thin assignments»"),
								table,
								arg.TermAs[Fun2[Fun[Prod[Nat, Nat], Nat], Nat, Nat]]("«encode»"),
								d,
								thinInverse,
								arg.TermAs[Fun2[Fun[Prod[Nat, Nat], Nat], Prod[Nat, Nat], Nat]](
									"λa:(prod(num, num) → num). normalize_on(«thin chords», 0, a)"))))

					// The masks accept exactly the accepted pairs.
					thickInRoot := arg.Have(
						"every thick chord is a chord of M between 0 and N",
						"∀q:prod(num, num). fst(q) < snd(q) ∧ snd(q) < N ∧ k ≤ u(q) ⇒ q ∈ «root chords»",
						Derive(func(a *Argument) {
							q := a.FixAs[Prod[Nat, Nat]]("q")
							thick := a.Assume()
							inM := a.Have(
								"q is a chord of M",
								"q ∈ M",
								By(
									Normalized,
									thickInM.At(a.TermAs[Nat]("fst(q)"), a.TermAs[Nat]("snd(q)")),
									thick,
									pairs.PairEta.At(q)))
							bounds := a.Have(
								"it lies between 0 and N",
								"0 ≤ fst(q) ∧ snd(q) ≤ N",
								ByArith(thick))
							a.Show(
								"so it is a chord of M between 0 and N",
								BySets(inM, bounds, thick))
						}))
					acceptance := arg.Have(
						"a thin word with a uniform row word passes the masks exactly when the pair is accepted",
						Statement{
							Binders: "∀q:prod(num, num → num).",
							Hypotheses: []string{
								"q ∈ set_cross(«thin words», «uniform row words»)",
							},
							Conclusion: "«accepts»(fst(q), snd(q)) ⇔ q ∈ «accepted pairs»",
						},
						Derive(func(a *Argument) {
							q := a.FixAs[Prod[Nat, Fun[Nat, Nat]]]("q")
							inGrid := a.Assume()
							t := a.TermAs[Nat]("fst(q)")
							y := a.TermAs[Fun[Nat, Nat]]("snd(q)")
							coordinates := a.Have(
								"its coordinates are a thin word and a uniform row word",
								"fst(q) ∈ «thin words» ∧ snd(q) ∈ «uniform row words»",
								BySets(inGrid, set_product.InCrossProjections.At(thinWords, uniformWords, q)))
							words := a.Conjuncts(
								coordinates,
								"fst(q) is a thin word",
								"snd(q) is a uniform row word")
							thinWord, uniform := words[0], words[1]
							decodedThin := a.Have(
								"d(fst(q)) is a thin assignment",
								"d(fst(q)) ∈ «thin assignments»",
								By(thinCode, thinWord))
							padding := a.Have(
								"so it vanishes off the thin chords",
								"∀e:prod(num, num). e ∉ «thin chords» ⇒ d(fst(q), e) = 0",
								Derive(func(c *Argument) {
									chord := c.FixAs[Prod[Nat, Nat]]("e")
									outside := c.Assume()
									c.Show(
										"as a thin assignment does",
										By(
											outside,
											decodedThin,
											indexed_functions.IndexedFunctionsInactive.At(
												thinChords,
												c.TermAs[Fun[Prod[Nat, Nat], Nat]]("λp:prod(num, num). 0"),
												c.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λp:prod(num, num). {a:num | a < 2 ^ u(p)}"),
												chord,
												c.TermAs[Fun[Prod[Nat, Nat], Nat]]("d(fst(q))"))))
								}))
							checks := a.Have(
								"the masks accept it exactly when its row word decodes into "+
									"a symmetric table restricting to d(fst(q)) on the thin chords",
								"«accepts»(fst(q), snd(q)) ⇔ "+
									"snd(q) ∈ «row words» ∧ "+
									"(∀i j:num. i < N ∧ j < N ⇒ «decode»(snd(q), (i, j)) = «decode»(snd(q), (j, i))) ∧ "+
									"d(fst(q)) = normalize_on(«thin chords», 0, «decode»(snd(q)))",
								By(padding, thickInRoot, uniform, At(readPackedAcceptance, N, k, rowWidth, M, u, R, d, t, y)))
							decodesIntoSquare := a.Have(
								"a row word decodes into a labeling of the square",
								"snd(q) ∈ «row words» ⇒ «decode»(snd(q)) ∈ «square»",
								By(rowCode, At(rowsDecodeIntoRectangle, N, u, R, y)))
							symmetricTable := a.Have(
								"the decoded table is a symmetric labeling exactly when it is a symmetric labeling of the square",
								"«decode»(snd(q)) ∈ «symmetric labelings» ⇔ "+
									"«decode»(snd(q)) ∈ «square» ∧ "+
									"(∀i j:num. i < N ∧ j < N ⇒ «decode»(snd(q), (i, j)) = «decode»(snd(q), (j, i)))",
								BySets())
							membership := a.Have(
								"q is accepted exactly when its coordinates are",
								"q ∈ «accepted pairs» ⇔ "+
									"fst(q) ∈ «thin words» ∧ "+
									"snd(q) ∈ «row words» ∧ "+
									"«decode»(snd(q)) ∈ «symmetric labelings» ∧ "+
									"d(fst(q)) = normalize_on(«thin chords», 0, «decode»(snd(q)))",
								BySets())
							a.Show(
								"so the masks accept exactly the accepted pairs",
								By(checks, decodesIntoSquare, symmetricTable, membership, thinWord))
						}))

					// Reindexing the masked sum along the decoding.
					finiteUniform := arg.Have(
						"there are finitely many uniform row words",
						"finite(«uniform row words»)",
						By(
							finiteSites,
							At(num_segment.FiniteBelowStrict, arg.TermAs[Nat]("2 ^ (32 * w)")),
							indexed_functions.IndexedFunctionsFinite.At(
								sites,
								zero,
								arg.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. {v:num | v < 2 ^ (32 * w)}"))))
					acceptedInGrid := arg.Have(
						"an accepted pair is a thin word with a uniform row word",
						"«accepted pairs» ⊆ set_cross(«thin words», «uniform row words»)",
						BySets(
							wordsWiden,
							At(
								set_product.InCrossProjections.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Nat]]()),
								thinWords,
								uniformWords)))
					reindexed := arg.Have(
						"reindexing along the decoding, the sum of the masked weights is "+
							"the sum over the symmetric labelings of their products of numerators",
						"∀x:(num → num). "+
							"    Σ_{t<2 ^ sum(«thin chords», u)} Σ_{y∈«uniform row words»} «masked weight»(x, t, y) = "+
							"    Σ_{a∈«symmetric labelings»} «labeling numerator»(x, a)",
						Derive(func(a *Argument) {
							x := a.FixAs[Fun[Nat, Nat]]("x")
							weightMasks := a.Have(
								"the masked weight of (t, y) is the product of the numerators "+
									"at the decoded rows where the masks accept, and 0 elsewhere",
								"∀t:num. ∀y:(num → num). "+
									"    «masked weight»(x, t, y) = COND(«accepts»(t, y), «row numerator»(x, y), 0)",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("t")
									c.FixAs[Fun[Nat, Nat]]("y")
									c.Show(
										"the site masks and the chord indicators multiply",
										By(
											finiteSites,
											finiteRootChords,
											At(
												int_bounds.IntProductJointMask,
												sites,
												rootChords,
												c.TermAs[Fun[Nat, Bool]]("λi:num. «accepted»(t, i, y(i))"),
												c.TermAs[Fun[Prod[Nat, Nat], Bool]](
													"λq:prod(num, num). "+
														"    «chord check»(q, COND(fst(q) = N, 0, y(fst(q))), COND(snd(q) = N, 0, y(snd(q))))"),
												c.TermAs[Fun[Nat, Int]]("λi:num. «numerator»(i, COND(i < s, x(i), 0), R(i, y(i)))"))))
								}))
							rejected := a.Have(
								"a pair of the grid that is not accepted fails the masks, so it weighs 0",
								Statement{
									Binders: "∀q:prod(num, num → num).",
									Hypotheses: []string{
										"q ∈ set_cross(«thin words», «uniform row words»)",
										"q ∉ «accepted pairs»",
									},
									Conclusion: "«masked weight»(x, fst(q), snd(q)) = 0",
								},
								Derive(func(c *Argument) {
									q := c.FixAs[Prod[Nat, Fun[Nat, Nat]]]("q")
									placed := c.Assume()
									c.Show(
										"its weight is its numerator product where the masks accept it, which they do not",
										weightMasks.At(c.TermAs[Nat]("fst(q)"), c.TermAs[Fun[Nat, Nat]]("snd(q)")).Rw(),
										GroupPremises(placed, acceptance.At(q)).Rw(),
										By(placed))
								}))
							accepted := a.Have(
								"an accepted pair weighs the product of the numerators of its decoded labeling",
								Statement{
									Binders: "∀q:prod(num, num → num).",
									Hypotheses: []string{
										"q ∈ «accepted pairs»",
									},
									Conclusion: "«masked weight»(x, fst(q), snd(q)) = «labeling numerator»(x, «decode»(snd(q)))",
								},
								Derive(func(c *Argument) {
									q := c.FixAs[Prod[Nat, Fun[Nat, Nat]]]("q")
									inAccepted := c.Assume()
									second := c.TermAs[Fun[Nat, Nat]]("snd(q)")
									inGrid := c.Have(
										"q is a pair of the grid",
										"q ∈ set_cross(«thin words», «uniform row words»)",
										BySets(inAccepted, acceptedInGrid))
									rowWord := c.Have(
										"its row word is a row word",
										"snd(q) ∈ «row words»",
										BySets(inAccepted))
									numerators := c.Have(
										"at a row word, the decoded rows are the rows of its decoded labeling",
										"«row numerator»(x, snd(q)) = «labeling numerator»(x, «decode»(snd(q)))",
										By(rowCode, rowWord, At(readNumeratorRowProduct, N, s, u, R, numerator, x, second)))
									c.Show(
										"its weight is its numerator product where the masks accept it, which they do",
										weightMasks.At(c.TermAs[Nat]("fst(q)"), second).Rw(),
										GroupPremises(inGrid, acceptance.At(q)).Rw(),
										By(inAccepted, numerators))
								}))
							a.Show(
								"so the sum over the grid is the sum over the accepted pairs, "+
									"which the decoding carries onto the symmetric labelings",
								By(
									finiteThinWords,
									finiteUniform,
									acceptedInGrid,
									acceptedBijection,
									rejected,
									accepted,
									At(
										ctx.AtTypeVars(
											int_bounds.IntSumSupportReindex,
											TypeBinder.BindA[Nat](),
											TypeBinder.BindB[Fun[Nat, Nat]](),
											TypeBinder.BindC[Fun[Prod[Nat, Nat], Nat]]()),
										thinWords,
										uniformWords,
										acceptedPairs,
										symmetricLabelings,
										a.TermAs[Fun[Prod[Nat, Fun[Nat, Nat]], Fun[Prod[Nat, Nat], Nat]]](
											"λq:prod(num, num → num). «decode»(snd(q))"),
										a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λt:num. λy:(num → num). «masked weight»(x, t, y)"),
										a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
											"λa:(prod(num, num) → num). «labeling numerator»(x, a)"))))
						}))

					// The disk realizes the scaled polygon value.
					scaledValue := arg.Have(
						"so on inputs below 2^w the boundary value is the polygon value scaled by 2^(N C w)",
						Statement{
							Binders: "∀x:(num → num).",
							Hypotheses: []string{
								"∀i:num. i < s ⇒ x(i) < 2 ^ w",
							},
							Conclusion: "real_of_int(disk_boundary_value(V, σ, s, b, 1000 * w, f, x)) = " +
								"&2 ^ (N * C * w) * polygon_value(N, s, w, u, g, x)",
						},
						Derive(func(a *Argument) {
							x := a.FixAs[Fun[Nat, Nat]]("x")
							inputs := a.Assume()
							a.Show(
								"by the masked sum, its reindexing and the cast",
								GroupPremises(inputs, packedSum.At(x)).Rw(),
								reindexed.At(x).Rw(),
								By(scaledSum.At(x)))
						}))
					exponentBudget := arg.Have(
						"the row width and the two scale exponents add up to (2 C + 32) w",
						"32 * w + (C * w + C * w) = (2 * C + 32) * w",
						RingNf(),
						Refl())
					vertexBudget := arg.Have(
						"so the exponents add up to at most N (2 C + 32) w",
						"sum(V, H) ≤ N * (2 * C + 32) * w",
						By(diskParts[5], exponentBudget, nat_arith.MulAssoc.At(N, arg.TermAs[Nat]("2 * C + 32"), w)))
					arg.Take(V)
					arg.Take(σ)
					arg.Take(b)
					arg.Take(H)
					arg.Take(f)
					arg.Show(
						"which is the disk the statement asks for",
						By(
							At(port_map.PortMapOnDef, V, σ),
							diskParts[1],
							diskParts[0],
							diskParts[3],
							diskParts[4],
							diskParts[2],
							vertexBudget,
							diskParts[6],
							scaledValue))
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					N, s, w *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
					k, C *Expr[Nat],
					web, kDef, kPositive, straight Fact,
				) {
					arg.Show(
						"the thin chords fit in one word, and the polygon value is a short sum of bounded disk pieces",
						SplitConj(
							Case(
								"the thin chords have total width at most w",
								By(kDef, At(boundThinChordWidth, N, k, w, u))),
							Case(
								"the polygon value is a short sum of bounded disk pieces",
								Derive(func(a *Argument) {
									terminals := a.Have(
										"the web has a terminal, and its terminals are sites",
										"0 < s ∧ s ≤ N",
										By(web, At(polygon_web.PolygonWebDef, N, s, w, u, g, C)))
									// The polygon value is the boundary value of one disk sewn along the
									// triangulation, whose integer tables expand into signed digits: the
									// disk realizes the polygon value scaled by 2^(N C w).
									V, σ, boundary, H, tables, realized := a.Unpack5As[
										Set[Nat],
										Fun[Prod[Nat, Nat], Prod[Nat, Nat]],
										Fun[Nat, Prod[Nat, Nat]],
										Fun[Nat, Nat],
										Fun[Nat, IntegerPolynomial]](
										GroupPremises(web, kDef, kPositive, straight, At(realizePackedPolygon, N, s, w, u, g, k, C)),
										"V",
										"σ",
										"b",
										"H",
										"f")
									disk := a.Conjuncts(
										realized,
										"V is finite",
										"σ is a port map on V",
										"V has at most three vertices per terminal",
										"b is one-to-one on the terminals",
										"the boundary darts are open",
										"V and σ form a disk with boundary b",
										"the exponents add up to at most N (2 C + 32) w",
										"each vertex table is bounded by its exponent",
										"on inputs below 2^w the boundary value is the scaled polygon value")
									budgets := a.Have(
										"the scale is within the exponent budget, and the vertex budget within the two",
										"N * C * w ≤ N * (C + 32) * w ∧ N * (2 * C + 32) * w ≤ N * C * w + N * (C + 32) * w",
										Arith(),
										TrivialNormalized())
									expansion := a.Have(
										"the integer vertex tables expand into signed digits, and the common scale cancels",
										"∃m:num. ∃F:(num → (num → num) → int). ∃e:(num → int). "+
											"    m ≤ (N * (2 * C + 32) * w + 1) ^ card(V) ∧ "+
											"    (∀i:num. i < m ⇒ disk_bounded_piece(s, w, 1000 * w, F(i)) ∧ |e(i)| ≤ N * (C + 32) * w) ∧ "+
											"    (∀x:(num → num). "+
											"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ "+
											"        polygon_value(N, s, w, u, g, x) = Σ_{i<m} real_zpow(&2, e(i)) * real_of_int(F(i, x)))",
										By(
											disk[0],
											disk[1],
											disk[2],
											disk[3],
											disk[4],
											disk[5],
											disk[6],
											disk[7],
											disk[8],
											budgets,
											disk_value.DiskBoundedPieceExpansion.At(
												V,
												σ,
												s,
												w,
												a.TermAs[Nat]("1000 * w"),
												boundary,
												H,
												tables,
												a.TermAs[Nat]("N * (2 * C + 32) * w"),
												a.TermAs[Nat]("N * C * w"),
												a.TermAs[Nat]("N * (C + 32) * w"),
												a.TermAs[Fun[Fun[Nat, Nat], Real]]("λx:(num → num). polygon_value(N, s, w, u, g, x)"))))
									baseBound := a.Have(
										"the digits' base is within the base of the statement",
										"N * (2 * C + 32) * w + 1 ≤ 2 * N * (C + 32) * w + 1",
										Arith(),
										TrivialNormalized())
									vertexCount := a.Have(
										"the disk has at most four vertices per site",
										"card(V) ≤ 4 * N",
										ByArith(disk[2], terminals))
									widerBase := a.Have(
										"widening the base of the count",
										"(N * (2 * C + 32) * w + 1) ^ card(V) ≤ (2 * N * (C + 32) * w + 1) ^ card(V)",
										By(
											baseBound,
											nat_order.PowBaseMonotone.At(
												a.TermAs[Nat]("N * (2 * C + 32) * w + 1"),
												a.TermAs[Nat]("2 * N * (C + 32) * w + 1"),
												a.TermAs[Nat]("card(V)"))))
									widerExponent := a.Have(
										"and the exponent to 4 N",
										"(2 * N * (C + 32) * w + 1) ^ card(V) ≤ (2 * N * (C + 32) * w + 1) ^ (4 * N)",
										ByArith(
											vertexCount,
											nat_order.LessEqPow.At(
												a.TermAs[Nat]("2 * N * (C + 32) * w + 1"),
												a.TermAs[Nat]("card(V)"),
												a.TermAs[Nat]("4 * N"))))
									termCount, pieces, shifts, laws := a.Unpack3(expansion, "termCount", "pieces", "shifts")
									countBound := a.Have(
										"the expansion has at most the claimed number of terms",
										"termCount ≤ (2 * N * (C + 32) * w + 1) ^ (4 * N)",
										ByArith(laws, widerBase, widerExponent))
									a.Take(termCount)
									a.Take(pieces)
									a.Take(shifts)
									a.Show(
										"which is the bounded signed-digit expansion of the polygon value",
										By(countBound, laws))
								}))))
				})
		}),
})}
