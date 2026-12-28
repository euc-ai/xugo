package polygon_web

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// labeling is the Go type of a labeling of pairs: of the wires of a grid, or of the darts of
// a port map, whose port states are labelings of the darts.
type labeling = Fun[Prod[Nat, Nat], Nat]

// PortMapPolygonWeb — a port map on at most K vertices whose boundary darts are
// listed by b(0), …, b(s − 1) is represented on the polygon of 4K positions by a
// web of cost 8 whose value at every boundary word is the map's boundary value:
// list the darts so that the i-th terminal dart sits at position i, wire each
// dart to its partner and to the first dart of its vertex, and give the first
// dart the vertex table and every other dart the check that its two wires agree.
var PortMapPolygonWeb = portMapPolygonWebThm{family.Add(registry.ProofEntry{
	Name: "PortMapPolygonWeb",
	Key:  "prop_4fdd5e431b0a632f",
	Build: family.Sections(Statement{
		Binders: "∀K:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀w:num. " +
			"∀f:(num → (num → num) → int).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"card(V) ≤ K",
			"0 < s",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"∀v:num. ∀y:(num → num). v ∈ V ⇒ |real_of_int(f(v, y))| ≤ &2 ^ w",
		},
		Conclusion: "∃u:(prod(num, num) → num). ∃g:(num → num → (num → num) → real). " +
			"    polygon_web(4 * K, s, w, u, g, 8) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"        polygon_value(4 * K, s, w, u, g, x) = " +
			"        real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)))",
		Abbrev: Abbrev{
			{Name: "own", Text: "λp z:num. λA:(num → num). " +
				"    COND(p < s, z, COND(σ(δ(p)) = δ(p), 0, A(π(σ(δ(p))))))"},
			{Name: "link", Text: "λp q:num. " +
				"    p < M ∧ " +
				"    q < M ∧ " +
				"    δ(p) ≠ δ(q) ∧ " +
				"    (σ(δ(p)) = δ(q) ∨ fst(δ(p)) = fst(δ(q)) ∧ (snd(δ(p)) = 0 ∨ snd(δ(q)) = 0))"},
			{Name: "wires", Text: "λr:prod(num, num). COND(«link»(fst(r), snd(r)), w, 0)"},
			{Name: "tables", Text: "λp z:num. λA:(num → num). " +
				"    COND(p < M, " +
				"        COND(snd(δ(p)) = 0, " +
				"            real_of_int(f(fst(δ(p)), " +
				"                    λi:num. " +
				"                        COND(i < 4, COND(i = 0, «own»(p, z, A), A(π((fst(δ(p)), i)))), 0))), " +
				"            COND(A(π((fst(δ(p)), 0))) = «own»(p, z, A), &1, &0)), " +
				"        &1)"},
			{Name: "boundary", Text: "λd:prod(num, num). nat_sum({i:num | i < s ∧ b(i) = d}, x)"},
			{Name: "states", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V), 2 ^ w) ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = «boundary»(d)))}"},
			{Name: "encode", Text: "λy:(prod(num, num) → num). λr:prod(num, num). " +
				"    COND(«link»(fst(r), snd(r)), COND(snd(δ(fst(r))) = 0, y(δ(snd(r))), y(δ(fst(r)))), 0)"},
			{Name: "decode", Text: "λa:(prod(num, num) → num). λd:prod(num, num). " +
				"    COND(d ∈ port_darts(V), «own»(π(d), COND(π(d) < s, x(π(d)), 0), λj:num. a((π(d), j))), 0)"},
			{Name: "checks", Text: "λa:(prod(num, num) → num). ∀p:num. " +
				"    p < M ∧ snd(δ(p)) ≠ 0 ⇒ " +
				"    a((p, π((fst(δ(p)), 0)))) = «own»(p, COND(p < s, x(p), 0), λj:num. a((p, j)))"},
			{Name: "labelings", Text: "{a:prod(num, num) → num | " +
				"    a ∈ " +
				"    indexed_functions(set_cross({i:num | i < N}, {i:num | i < N}), " +
				"        λp:prod(num, num). 0, " +
				"        λp:prod(num, num). {z:num | z < 2 ^ «wires»(p)}) ∧ " +
				"    (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}"},
		},
	}, portMapPolygonWebSections),
})}

// portMapPolygonWebSections proves the web's shape and its value as two
// sections, then lists the darts and names the web.
func portMapPolygonWebSections(ctx *Script, headline string) *GoalStackNode {
	// A wire joins its two ends both ways: two darts are joined when σ pairs them
	// or they sit at one vertex with one of them its first dart, and σ undoes
	// itself on the darts.
	linkSymmetric := ctx.Lemma(Statement{
		Binders: "∀M:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀δ:(num → prod(num, num)). " +
			"∀π:(prod(num, num) → num). " +
			"∀p q:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀i:num. i < M ⇒ δ(i) ∈ port_darts(V) ∧ π(δ(i)) = i",
			"«link»(p, q)",
		},
		Conclusion: "«link»(q, p)",
	},
		func(
			a *Argument,
			M *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			δ *Arrow[Nat, Prod[Nat, Nat]],
			π *Arrow[Prod[Nat, Nat], Nat],
			p, q *Expr[Nat],
			mapOn, listing, joined Fact,
		) {
			pairing := a.Conjuncts(
				a.Unfolded(mapOn, port_map.PortMapOnDef),
				"finitely many vertices",
				"σ fixes every point that is not a dart",
				"σ pairs the darts among themselves")[2]
			atDart := a.Have(
				"p holds a dart",
				"δ(p) ∈ port_darts(V)",
				By(joined, listing.At(p)))
			a.Show(
				"σ undoes itself on the darts",
				By(Normalized, joined, atDart, pairing.At(a.TermAs[Prod[Nat, Nat]]("δ(p)"))))
		})

	// The shape of the web built on a listing δ of the darts of a port map by
	// positions below M, with its inverse π: a wire of width w joins two positions
	// whose darts are paired by σ or sit at one vertex with one of them its first
	// dart, and the first dart of each vertex carries the vertex's table. Every
	// position meets at most five wires, the wires are symmetric and loopless, and
	// every table is an integer of size at most 2^w, so the web has cost 8.
	shape := ctx.Lemma(Statement{
		Binders: "∀N M s w:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀δ:(num → prod(num, num)). " +
			"∀π:(prod(num, num) → num). " +
			"∀f:(num → (num → num) → int).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < s",
			"s ≤ M",
			"M ≤ N",
			"∀i:num. i < M ⇒ δ(i) ∈ port_darts(V) ∧ π(δ(i)) = i",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ π(d) < M ∧ δ(π(d)) = d",
			"∀v:num. ∀y:(num → num). v ∈ V ⇒ |real_of_int(f(v, y))| ≤ &2 ^ w",
		},
		Conclusion: "polygon_web(N, s, w, «wires», «tables», 8)",
	},
		func(
			a *Argument,
			N, M, s, w *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			δ *Arrow[Nat, Prod[Nat, Nat]],
			π *Arrow[Prod[Nat, Nat], Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			mapOn, positive, fewTerminals, fewDarts, listing, placing, bounded Fact,
		) {
			power := a.Have(
				"2^(8w) is an integer",
				"integer(&2 ^ (8 * w))",
				By(
					real_pow.OfNumPow.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("8 * w")),
					real_int.IntegerOfNum.At(a.TermAs[Nat]("2 ^ (8 * w)"))))
			wider := a.Have(
				"w is at most 8w",
				"w ≤ 8 * w",
				ByArith())
			grows := a.Have(
				"2^w is at most 2^(8w)",
				"&2 ^ w ≤ &2 ^ (8 * w)",
				By(wider, real_pow.PowMonoExp.At(a.TermAs[Real]("&2"), w, a.TermAs[Nat]("8 * w"))))
			vertexDyadic := a.Have(
				"each vertex table value is dyadic at 8w",
				"∀v:num. ∀y:(num → num). v ∈ V ⇒ real_dyadic(8 * w, real_of_int(f(v, y)))",
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					inV := c.Assume()
					c.Show(
						"an integer of size at most 2^w",
						Unfold(real_dyadic.RealDyadicDef),
						ByArith(
							power,
							grows,
							bounded.At(v, y),
							inV,
							real_int.IntegerClosedUnderMul.At(
								c.TermAs[Real]("&2 ^ (8 * w)"), c.TermAs[Real]("real_of_int(f(v, y))")),
							real_int.RepresentativeIsInteger.At(c.TermAs[Int]("f(v, y)"))))
				}))
			one := a.Have(
				"1 is dyadic at 8w",
				"real_dyadic(8 * w, &1)",
				Unfold(real_dyadic.RealDyadicDef),
				ByArith(power, real_pow.OneLessEqPow.At(a.TermAs[Real]("&2"), a.TermAs[Nat]("8 * w"))))
			nonneg := a.Have(
				"2^(8w) bounds the size of 0",
				"|&0| ≤ &2 ^ (8 * w)",
				ByArith(real_pow.PowNonneg.At(a.TermAs[Real]("&2"), a.TermAs[Nat]("8 * w"))))
			vanishes := a.Have(
				"2^(8w) times 0 is 0",
				"&2 ^ (8 * w) * &0 = &0",
				ByArith())
			zero := a.Have(
				"0 is dyadic at 8w",
				"real_dyadic(8 * w, &0)",
				Unfold(real_dyadic.RealDyadicDef),
				By(vanishes, nonneg, real_int.IntegerOfNum.At(a.TermAs[Nat]("0"))))
			tablesDyadic := a.Have(
				"every table value is dyadic at 8w",
				"∀p z:num. ∀A:(num → num). real_dyadic(8 * w, «tables»(p, z, A))",
				Derive(func(c *Argument) {
					p := c.FixAs[Nat]("p")
					c.FixAs[Nat]("z")
					c.FixAs[Fun[Nat, Nat]]("A")
					c.Cases(c.Term("p < M"))
					c.When(
						"a position holding a dart carries a vertex table or a check",
						func(e *Argument, early Fact) {
							inV := e.Have(
								"the dart at p lies at a vertex",
								"fst(δ(p)) ∈ V",
								By(early, listing.At(p), port_map.PortDartMember.At(V, e.TermAs[Prod[Nat, Nat]]("δ(p)"))))
							e.Show(
								"a vertex value, 1 or 0",
								By(inV, vertexDyadic, one, zero))
						})
					c.Otherwise(
						"a position past the darts carries the constant 1",
						func(e *Argument, late Fact) {
							e.Show(
								"the constant 1",
								By(late, one))
						})
				}))
			symmetric := a.Have(
				"a wire joins its two ends both ways",
				"∀p q:num. «link»(p, q) ⇒ «link»(q, p)",
				By(mapOn, listing, At(linkSymmetric, M, V, σ, δ, π)))
			loads := a.Have(
				"each position meets at most five wires",
				"∀p:num. p < N ⇒ polygon_load(N, «wires», p) ≤ 32 * w",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("p")
					c.Assume()
					ports := c.TermAs[Set[Nat]]("{k:num | k < 4}")
					atVertex := c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λk:num. (fst(δ(p)), k)")
					sides := c.TermAs[Set[Prod[Nat, Nat]]]("image(λk:num. (fst(δ(p)), k), {k:num | k < 4})")
					targets := c.TermAs[Set[Prod[Nat, Nat]]](
						"insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4}))")
					reach := c.Have(
						"every position wired to p holds a dart of p's vertex or the mate of p's dart",
						Statement{
							Binders: "∀q:num.",
							Hypotheses: []string{
								"q < N",
								"«link»(p, q)",
							},
							Conclusion: "q ∈ image(π, insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4})))",
						},
						Derive(func(e *Argument) {
							q := e.FixAs[Nat]("q")
							wired := e.Assume()
							dq := e.TermAs[Prod[Nat, Nat]]("δ(q)")
							atQ := e.Have(
								"q holds a dart",
								"δ(q) ∈ port_darts(V) ∧ π(δ(q)) = q",
								By(wired, listing.At(q)))
							port := e.Have(
								"its port number is below 4",
								"snd(δ(q)) < 4",
								By(atQ, port_map.PortDartMember.At(V, dq)))
							inTargets := e.Have(
								"δ(q) is the mate of δ(p) or a dart at the vertex of δ(p)",
								"δ(q) ∈ insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4}))",
								BySets(
									wired,
									port,
									pairs.PairEta.At(dq),
									set_image.FunInImage.At(atVertex, ports, e.TermAs[Nat]("snd(δ(q))"))))
							e.Show(
								"q is the place of δ(q)",
								By(atQ, inTargets, set_image.FunInImage.At(π, targets, dq)))
						}))
					met := c.TermAs[Set[Nat]]("{q:num | q < N ∧ «link»(p, q)}")
					placed := c.TermAs[Set[Nat]](
						"image(π, insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4})))")
					included := c.Have(
						"the positions wired to p are places of targets",
						"{q:num | q < N ∧ «link»(p, q)} ⊆ "+
							"image(π, insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4})))",
						BySets(reach))
					finiteSides := c.Have(
						"p's vertex has finitely many darts",
						"finite(image(λk:num. (fst(δ(p)), k), {k:num | k < 4}))",
						By(
							num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("4")),
							finite_set.FiniteImage.At(atVertex, ports)))
					fourSides := c.Have(
						"p's vertex has at most four darts",
						"card(image(λk:num. (fst(δ(p)), k), {k:num | k < 4})) ≤ 4",
						By(
							num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("4")),
							num_segment.CardBelowStrict.At(c.TermAs[Nat]("4")),
							cardinality.CardImageLe.At(atVertex, ports)))
					fiveTargets := c.Have(
						"so there are at most five targets",
						"finite(insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4}))) ∧ "+
							"card(insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4}))) ≤ 5",
						By(
							finiteSides,
							fourSides,
							cardinality.InsertCountsAtMostOneMore.At(
								sides, c.TermAs[Prod[Nat, Nat]]("σ(δ(p))"), c.TermAs[Nat]("4"))))
					targetParts := c.Conjuncts(
						fiveTargets,
						"finitely many targets",
						"at most five targets")
					finitePlaced := c.Have(
						"finitely many places of targets",
						"finite(image(π, insert(σ(δ(p)), image(λk:num. (fst(δ(p)), k), {k:num | k < 4}))))",
						By(targetParts[0], finite_set.FiniteImage.At(π, targets)))
					fewMet := c.Have(
						"at most five positions are wired to p",
						"card({q:num | q < N ∧ «link»(p, q)}) ≤ 5",
						ByArith(
							targetParts[0],
							targetParts[1],
							included,
							finitePlaced,
							cardinality.CardImageLe.At(π, targets),
							cardinality.CardSubset.At(met, placed)))
					finiteMet := c.Have(
						"finitely many positions are wired to p",
						"finite({q:num | q < N ∧ «link»(p, q)})",
						By(included, finitePlaced, finite_set.FiniteSubset.At(met, placed)))
					counted := c.Have(
						"the load at p sums the widths of its wires",
						"polygon_load(N, «wires», p) = nat_sum({j:num | j < N}, λj:num. COND(«link»(p, j), w, 0))",
						Simp(Fwd(PolygonLoadDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						Refl())
					summed := c.Have(
						"which is w for each wire",
						"nat_sum({j:num | j < N}, λj:num. COND(«link»(p, j), w, 0)) = "+
							"card({q:num | q < N ∧ «link»(p, q)}) * w",
						By(
							finiteMet,
							nat_sum.Restrict.At(c.TermAs[Set[Nat]]("{j:num | j < N}"),
								c.TermAs[Fun[Nat, Bool]]("λq:num. «link»(p, q)"),
								c.TermAs[Fun[Nat, Nat]]("λq:num. w")),
							nat_sum.SumConst.At(met, w)))
					c.Show(
						"five wires of width w",
						ByArith(counted, summed, fewMet))
				}))
			loopless := a.Have(
				"no wire joins a position to itself",
				"∀i:num. «wires»((i, i)) = 0",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					c.Show(
						"a position holds one dart",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						Basic())
				}))
			mirrored := a.Have(
				"the width of a wire does not depend on the order of its ends",
				"∀i j:num. «wires»((i, j)) = «wires»((j, i))",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					j := c.FixAs[Nat]("j")
					c.Cases(c.Term("«link»(i, j)"))
					c.When(
						"both ways a wire of width w",
						func(e *Argument, joined Fact) {
							e.Show(
								"the reverse link holds too",
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(joined, symmetric.At(i, j)))
						})
					c.Otherwise(
						"both ways no wire",
						func(e *Argument, apart Fact) {
							e.Show(
								"the reverse link fails too",
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(apart, symmetric.At(j, i)))
						})
				}))
			reachN := a.Have(
				"the terminals are among the positions",
				"s ≤ N",
				ByArith(fewTerminals, fewDarts))
			perPosition := a.Have(
				"at each position the web is lightly loaded, loopless, symmetric and dyadic",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < N",
					},
					Conclusion: "polygon_load(N, «wires», i) ≤ 32 * w ∧ " +
						"«wires»((i, i)) = 0 ∧ " +
						"(∀j:num. j < N ⇒ «wires»((i, j)) = «wires»((j, i))) ∧ " +
						"(∀z:num. ∀v:(num → num). real_dyadic(8 * w, «tables»(i, z, v)))",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					inside := c.Assume()
					c.Show(
						"the four facts at i",
						By(inside, loads.At(i), loopless.At(i), mirrored.At(i), tablesDyadic.At(i)))
				}))
			a.Show(
				"the web is symmetric, loopless, lightly loaded and dyadic",
				Unfold(PolygonWebDef),
				By(positive, reachN, perPosition))
		})

	// The value of the same web is the port map's boundary value at every
	// boundary word: a symmetric labeling of its wires that every check
	// accepts records one port state, the value of each dart read at its own
	// position, and the state's weight is the product of the vertex tables.
	value := ctx.Lemma(Statement{
		Binders: "∀N M s w:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀δ:(num → prod(num, num)). " +
			"∀π:(prod(num, num) → num). " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"s ≤ M",
			"M ≤ N",
			"∀i:num. i < s ⇒ δ(i) = b(i)",
			"∀i:num. i < M ⇒ δ(i) ∈ port_darts(V) ∧ π(δ(i)) = i",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ π(d) < M ∧ δ(π(d)) = d",
			"∀i:num. i < s ⇒ x(i) < 2 ^ w",
		},
		Conclusion: "polygon_value(N, s, w, «wires», «tables», x) = " +
			"real_of_int(disk_boundary_value(V, σ, s, b, w, f, x))",
	},
		func(
			a *Argument,
			N, M, s, w *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			b, δ *Arrow[Nat, Prod[Nat, Nat]],
			π *Arrow[Prod[Nat, Nat], Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Nat, Nat],
			mapOn, oneToOne, openBoundary, fewTerminals, fewDarts, starts, listing, placing, small Fact,
		) {
			mapParts := a.Conjuncts(
				a.Unfolded(mapOn, port_map.PortMapOnDef),
				"finitely many vertices",
				"σ fixes every point that is not a dart",
				"σ pairs the darts among themselves")
			terminalsOpen := a.Have(
				"the terminal positions hold open darts",
				"∀i:num. i < s ⇒ δ(i) ∈ port_darts(V) ∧ σ(δ(i)) = δ(i)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					early := c.Assume()
					inOpen := c.Have(
						"b(i) is an open dart",
						"b(i) ∈ port_open(V, σ)",
						BySets(early, openBoundary, port_map.PortBoundaryMember.At(s, b, c.TermAs[Prod[Nat, Nat]]("b(i)"))))
					c.Show(
						"δ(i) is b(i)",
						By(Normalized, starts.At(i), early, c.Unfolded(inOpen, port_map.PortOpenDef)))
				}))
			sameTerminal := a.Have(
				"b lists each terminal dart once",
				"∀i k:num. i < s ∧ k < s ∧ b(k) = b(i) ⇒ k = i",
				By(a.Unfolded(oneToOne, functions.InjectiveOnDef)))
			boundaryAt := a.Have(
				"a terminal dart carries its terminal's value",
				"∀d:prod(num, num). ∀i:num. i < s ∧ δ(i) = d ⇒ «boundary»(d) = x(i)",
				Derive(func(c *Argument) {
					c.FixAs[Prod[Nat, Nat]]("d")
					i := c.FixAs[Nat]("i")
					at := c.Conjuncts(
						c.Assume(),
						"a terminal",
						"its dart")
					single := c.Have(
						"only the i-th terminal sits at d",
						"{k:num | k < s ∧ b(k) = d} = {i}",
						BySets(at[0], at[1], sameTerminal, starts.At(i)))
					c.Show(
						"a sum over one terminal",
						Unfold(nat_sum.NatSumDef),
						By(single, monoidal.Sing.Read(nat_sum.MonoidalNatAdd).At(x, i)))
				}))
			boundaryOff := a.Have(
				"a dart that is no terminal carries 0",
				"∀d:prod(num, num). (∀i:num. i < s ⇒ b(i) ≠ d) ⇒ «boundary»(d) = 0",
				Derive(func(c *Argument) {
					c.FixAs[Prod[Nat, Nat]]("d")
					none := c.Assume()
					empty := c.Have(
						"no terminal sits at d",
						"{i:num | i < s ∧ b(i) = d} = ∅",
						BySets(none))
					c.Show(
						"an empty sum",
						By(empty, nat_sum.Clauses))
				}))
			ownValue := a.Have(
				"in a port state, each position reads the value of its own dart",
				Statement{
					Binders:    "∀y:(prod(num, num) → num). ∀p:num.",
					Hypotheses: []string{"y ∈ «states»", "p < M"},
					Conclusion: "«own»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j))) = y(δ(p))",
				},
				Derive(func(c *Argument) {
					c.FixAs[labeling]("y")
					p := c.FixAs[Nat]("p")
					given := c.Conjuncts(
						c.Assume(),
						"y is a port state",
						"p holds a dart")
					inside := given[1]
					dp := c.TermAs[Prod[Nat, Nat]]("δ(p)")
					stateParts := c.Conjuncts(
						given[0],
						"y is a labeling of the darts",
						"y respects σ and the boundary")
					atP := c.Have(
						"p holds a dart",
						"δ(p) ∈ port_darts(V) ∧ π(δ(p)) = p",
						By(inside, listing.At(p)))
					rule := c.Have(
						"y at the dart of p",
						"y(δ(p)) = y(σ(δ(p))) ∧ (σ(δ(p)) = δ(p) ⇒ y(δ(p)) = «boundary»(δ(p)))",
						By(atP, stateParts[1].At(dp)))
					c.Cases(c.Term("p < s"))
					c.When(
						"a terminal position reads the boundary word",
						func(e *Argument, early Fact) {
							e.Show(
								"the terminal dart carries x(p)",
								By(early, rule, starts.At(p), terminalsOpen.At(p), boundaryAt.At(dp, p)))
						})
					c.Otherwise(
						"a later position reads its dart's partner wire",
						func(e *Argument, late Fact) {
							e.Cases(e.Term("σ(δ(p)) = δ(p)"))
							e.When(
								"an open dart off the boundary carries 0",
								func(c *Argument, open Fact) {
									notTerminal := c.Have(
										"no terminal sits at δ(p)",
										"∀i:num. i < s ⇒ b(i) ≠ δ(p)",
										Derive(func(e *Argument) {
											i := e.FixAs[Nat]("i")
											early := e.Assume()
											atTerminal := e.SupposeNot()
											listed := e.Have(
												"i is a position",
												"i < M",
												ByArith(early, fewTerminals))
											same := e.Have(
												"the terminal's position would be p",
												"i = p",
												By(atTerminal, early, listed, atP, starts.At(i), listing.At(i)))
											e.Show(
												"but p lies past the terminals",
												ByArith(early, late, same))
										}))
									c.Show(
										"no terminal, value 0",
										By(late, open, rule, boundaryOff.At(dp), notTerminal))
								})
							e.Otherwise(
								"a paired dart reads the wire to its partner",
								func(c *Argument, closed Fact) {
									mate := c.TermAs[Prod[Nat, Nat]]("σ(δ(p))")
									mateDart := c.Have(
										"the partner is a dart",
										"σ(δ(p)) ∈ port_darts(V)",
										By(atP, mapParts[2].At(dp)))
									c.Show(
										"the wire to the partner carries the common value",
										By(late, closed, inside, rule, atP, placing.At(mate), mateDart, pairs.Fst, pairs.Snd))
								})
						})
				}))
			tableAt := a.Have(
				"in a port state, the first dart of each vertex "+
					"carries the vertex table and every other check passes",
				Statement{
					Binders:    "∀y:(prod(num, num) → num). ∀p:num.",
					Hypotheses: []string{"y ∈ «states»"},
					Conclusion: "«tables»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j))) = " +
						"COND(p < M ∧ snd(δ(p)) = 0, " +
						"    real_of_int(f(fst(δ(p)), λi:num. COND(i < 4, y((fst(δ(p)), i)), 0))), " +
						"    &1)",
				},
				Derive(func(c *Argument) {
					y := c.FixAs[labeling]("y")
					p := c.FixAs[Nat]("p")
					state := c.Assume()
					dp := c.TermAs[Prod[Nat, Nat]]("δ(p)")
					c.Cases(c.Term("p < M"))
					c.When(
						"a position holding a dart",
						func(e *Argument, inside Fact) {
							atP := e.Have(
								"p holds a dart",
								"δ(p) ∈ port_darts(V) ∧ π(δ(p)) = p",
								By(inside, listing.At(p)))
							vertex := e.Have(
								"the dart at p lies at a vertex",
								"fst(δ(p)) ∈ V",
								By(atP, port_map.PortDartMember.At(V, dp)))
							eta := e.Have(
								"δ(p) is its vertex and port",
								"(fst(δ(p)), snd(δ(p))) = δ(p)",
								By(pairs.PairEta.At(dp)))
							own := e.Have(
								"p reads the value of its dart",
								"«own»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j))) = y(δ(p))",
								By(state, inside, ownValue.At(y, p)))
							e.Cases(e.Term("snd(δ(p)) = 0"))
							e.When(
								"the first dart of a vertex carries the vertex table",
								func(c *Argument, first Fact) {
									ports := c.Have(
										"the wires at p carry the values of the other darts of its vertex",
										Statement{
											Binders: "∀i:num.",
											Hypotheses: []string{
												"i < 4",
											},
											Conclusion: "COND(i = 0, " +
												"    «own»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j))), " +
												"    «encode»(y, (p, π((fst(δ(p)), i))))) = " +
												"y((fst(δ(p)), i))",
										},
										Derive(func(e *Argument) {
											i := e.FixAs[Nat]("i")
											port := e.Assume()
											other := e.TermAs[Prod[Nat, Nat]]("(fst(δ(p)), i)")
											e.Cases(e.Term("i = 0"))
											e.When(
												"the dart at p itself",
												func(c *Argument, zero Fact) {
													c.Show(
														"its own value",
														By(zero, own, eta, first))
												})
											e.Otherwise(
												"another dart of the vertex, wired to p",
												func(c *Argument, nonzero Fact) {
													otherDart := c.Have(
														"it is a dart",
														"(fst(δ(p)), i) ∈ port_darts(V)",
														By(vertex, port, port_map.PortDartAt.At(V, c.TermAs[Nat]("fst(δ(p))"), i)))
													c.Show(
														"the wire to it carries its value",
														By(nonzero, first, inside, eta, otherDart, placing.At(other), pairs.Fst, pairs.Snd))
												})
										}))
									tuple := c.Have(
										"the table reads the values at the vertex",
										"(λi:num. "+
											"    COND(i < 4, "+
											"        COND(i = 0, "+
											"            «own»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j))), "+
											"            «encode»(y, (p, π((fst(δ(p)), i))))), "+
											"        0)) = "+
											"(λi:num. COND(i < 4, y((fst(δ(p)), i)), 0))",
										By(ports))
									c.Show(
										"the vertex table at the state's values",
										By(inside, first, tuple))
								})
							e.Otherwise(
								"any other dart passes its check",
								func(c *Argument, later Fact) {
									head := c.TermAs[Prod[Nat, Nat]]("(fst(δ(p)), 0)")
									headDart := c.Have(
										"the first dart of its vertex is a dart",
										"(fst(δ(p)), 0) ∈ port_darts(V)",
										By(vertex, port_map.PortDartAt.At(V, c.TermAs[Nat]("fst(δ(p))"), c.TermAs[Nat]("0"))))
									wire := c.Have(
										"the wire to the first dart carries the value of p's dart",
										"«encode»(y, (p, π((fst(δ(p)), 0)))) = y(δ(p))",
										By(later, inside, eta, headDart, placing.At(head), pairs.Fst, pairs.Snd))
									c.Show(
										"the check passes",
										By(inside, later, own, wire))
								})
						})
					c.Otherwise(
						"a position past the darts carries 1",
						func(e *Argument, past Fact) {
							e.Show(
								"both sides are 1",
								By(past))
						})
				}))
			below := a.TermAs[Set[Nat]]("{p:num | p < N}")
			heads := a.TermAs[Set[Nat]]("image(λv:num. π((v, 0)), V)")
			headOf := a.TermAs[Fun[Nat, Nat]]("λv:num. π((v, 0))")
			headsIn := a.Have(
				"the first darts of the vertices sit at positions",
				"∀v:num. v ∈ V ⇒ π((v, 0)) < M ∧ δ(π((v, 0))) = (v, 0)",
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					vertex := c.Assume()
					head := c.Have(
						"its first dart is a dart",
						"(v, 0) ∈ port_darts(V)",
						By(vertex, port_map.PortDartAt.At(V, v, c.TermAs[Nat]("0"))))
					c.Show(
						"π places it",
						By(head, placing.At(c.TermAs[Prod[Nat, Nat]]("(v, 0)"))))
				}))
			headsInjective := a.Have(
				"distinct vertices have distinct first positions",
				"injective_on(V, λv:num. π((v, 0)))",
				Derive(func(c *Argument) {
					c.Do(Unfold(functions.InjectiveOnDef))
					u := c.FixAs[Nat]("u")
					v := c.FixAs[Nat]("v")
					same := c.Assume()
					c.Show(
						"δ recovers the first darts",
						By(same, headsIn.At(u), headsIn.At(v), pairs.Fst))
				}))
			headsBelowN := a.Have(
				"the first positions lie below N",
				"∀v:num. v ∈ V ⇒ π((v, 0)) < N",
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					vertex := c.Assume()
					c.Show(
						"below M, which is at most N",
						ByArith(vertex, fewDarts, headsIn.At(v)))
				}))
			headsBelow := a.Have(
				"so they are positions of the polygon",
				"image(λv:num. π((v, 0)), V) ⊆ {p:num | p < N}",
				BySets(headsBelowN))
			weightAt := a.Have(
				"the weight of a port state's labeling is the product of the vertex tables",
				Statement{
					Binders:    "∀y:(prod(num, num) → num).",
					Hypotheses: []string{"y ∈ «states»"},
					Conclusion: "real_product({p:num | p < N}, " +
						"    λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j)))) = " +
						"real_of_int(int_product(V, λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0))))",
				},
				Derive(func(c *Argument) {
					y := c.FixAs[labeling]("y")
					state := c.Assume()
					T, TDef := c.LetAs[Fun[Nat, Real]]("T",
						"λp:num. "+
							"    COND(p < M ∧ snd(δ(p)) = 0, "+
							"        real_of_int(f(fst(δ(p)), λi:num. COND(i < 4, y((fst(δ(p)), i)), 0))), "+
							"        &1)")
					tables := c.TermAs[Fun[Nat, Real]](
						"λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j)))")
					vertexTables := c.TermAs[Fun[Nat, Int]]("λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0))")
					pointwise := c.Have(
						"each table is the vertex value or 1",
						Statement{
							Binders: "∀p:num.",
							Hypotheses: []string{
								"p ∈ {p:num | p < N}",
							},
							Conclusion: "«tables»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j))) = T(p)",
						},
						Derive(func(e *Argument) {
							p := e.FixAs[Nat]("p")
							e.Assume()
							e.Show(
								"the table at p in the state y",
								By(state, TDef, tableAt.At(y, p)))
						}))
					offHeads := c.Have(
						"positions other than first positions carry 1",
						"∀p:num. p ∈ {p:num | p < N} ∧ p ∉ image(λv:num. π((v, 0)), V) ⇒ T(p) = &1",
						Derive(func(e *Argument) {
							p := e.FixAs[Nat]("p")
							outside := e.Assume()
							e.Cases(e.Term("p < M ∧ snd(δ(p)) = 0"))
							e.When(
								"a first dart would sit at a first position",
								func(c *Argument, head Fact) {
									dp := c.TermAs[Prod[Nat, Nat]]("δ(p)")
									atP := c.Have(
										"p holds a dart",
										"δ(p) ∈ port_darts(V) ∧ π(δ(p)) = p",
										By(head, listing.At(p)))
									vertex := c.Have(
										"the dart at p lies at a vertex",
										"fst(δ(p)) ∈ V",
										By(atP, port_map.PortDartMember.At(V, dp)))
									inHeads := c.Have(
										"p is the first position of its vertex",
										"p ∈ image(λv:num. π((v, 0)), V)",
										By(
											Normalized,
											head,
											atP,
											vertex,
											pairs.PairEta.At(dp),
											set_image.FunInImage.At(headOf, V, c.TermAs[Nat]("fst(δ(p))"))))
									c.Show(
										"contradiction",
										By(outside, inHeads))
								})
							e.Otherwise(
								"no vertex table",
								func(c *Argument, other Fact) {
									c.Show(
										"the value is 1",
										By(other, TDef))
								})
						}))
					headValue := c.Have(
						"at the first position of a vertex, T is the vertex table",
						"∀v:num. v ∈ V ⇒ T(π((v, 0))) = real_of_int(f(v, λi:num. COND(i < 4, y((v, i)), 0)))",
						Derive(func(e *Argument) {
							v := e.FixAs[Nat]("v")
							vertex := e.Assume()
							e.Show(
								"its dart is (v, 0)",
								By(vertex, headsIn.At(v), TDef, pairs.Fst, pairs.Snd))
						}))
					composite := c.Have(
						"T after the first positions",
						"T ∘ (λv:num. π((v, 0))) = λv:num. T(π((v, 0)))",
						By(functions.ComposeApply))
					headProduct := c.TermAs[Fun[Nat, Real]]("λv:num. T(π((v, 0)))")
					vertexProduct := c.TermAs[Fun[Nat, Real]](
						"λv:num. real_of_int(f(v, λi:num. COND(i < 4, y((v, i)), 0)))")
					valued := c.Have(
						"each table takes its value under T",
						"real_product({p:num | p < N}, "+
							"    λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. «encode»(y, (p, j)))) = "+
							"real_product({p:num | p < N}, T)",
						By(pointwise, real_product.Congruence.At(below, tables, T)))
					restricted := c.Have(
						"only the first positions contribute",
						"real_product(image(λv:num. π((v, 0)), V), T) = real_product({p:num | p < N}, T)",
						By(headsBelow, offHeads, real_product.Superset.At(heads, below, T)))
					reindexed := c.Have(
						"the first positions are the vertices, one each",
						"real_product(image(λv:num. π((v, 0)), V), T) = real_product(V, λv:num. T(π((v, 0))))",
						Unfold(real_product.RealProductDef),
						By(
							headsInjective,
							composite,
							real_ring.MonoidalMul,
							monoidal.Image.At(c.TermAs[Op[Real]]("real_mul"), headOf, T, V)))
					tabulated := c.Have(
						"at each vertex T is its table",
						"real_product(V, λv:num. T(π((v, 0)))) = "+
							"real_product(V, λv:num. real_of_int(f(v, λi:num. COND(i < 4, y((v, i)), 0))))",
						By(headValue, real_product.Congruence.At(V, headProduct, vertexProduct)))
					c.Show(
						"a product of integers",
						By(
							valued,
							restricted,
							reindexed,
							tabulated,
							mapParts[0],
							real_int_product.IntProductBridge.At(V, vertexTables)))
				}))
			stateValues := a.Have(
				"a port state takes values below 2^w on the darts and 0 elsewhere",
				Statement{
					Binders:    "∀y:(prod(num, num) → num).",
					Hypotheses: []string{"y ∈ «states»"},
					Conclusion: "(∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) < 2 ^ w) ∧ " +
						"(∀d:prod(num, num). d ∉ port_darts(V) ⇒ y(d) = 0)",
				},
				Derive(func(c *Argument) {
					c.FixAs[labeling]("y")
					state := c.Assume()
					stateParts := c.Conjuncts(
						state,
						"y is a labeling of the darts",
						"y respects σ and the boundary")
					c.Show(
						"the labelings of the darts",
						By(c.Unfolded(
							c.Unfolded(stateParts[0], port_map.PortStatesDef), indexed_functions.IndexedFunctionsDef)))
				}))
			decodeEncode := a.Have(
				"reading each dart at its own position recovers a port state from its labeling",
				"∀y:(prod(num, num) → num). ∀d:prod(num, num). y ∈ «states» ⇒ «decode»(«encode»(y), d) = y(d)",
				Derive(func(c *Argument) {
					y := c.FixAs[labeling]("y")
					d := c.FixAs[Prod[Nat, Nat]]("d")
					state := c.Assume()
					values := c.Conjuncts(
						GroupPremises(state, stateValues.At(y)),
						"values on the darts",
						"0 off the darts")
					c.Cases(c.Term("d ∈ port_darts(V)"))
					c.When(
						"a dart is read at its position",
						func(e *Argument, dart Fact) {
							placed := e.Have(
								"d sits at π(d)",
								"π(d) < M ∧ δ(π(d)) = d",
								By(dart, placing.At(d)))
							e.Show(
								"its own value",
								By(dart, placed, state, ownValue.At(y, e.TermAs[Nat]("π(d)"))))
						})
					c.Otherwise(
						"off the darts both are 0",
						func(e *Argument, outside Fact) {
							e.Show(
								"0",
								By(outside, values[1].At(d)))
						})
				}))
			encodeInjective := a.Have(
				"distinct port states have distinct labelings",
				"injective_on(«states», «encode»)",
				Derive(func(c *Argument) {
					c.Do(Unfold(functions.InjectiveOnDef))
					y := c.FixAs[labeling]("y")
					z := c.FixAs[labeling]("z")
					same := c.Conjuncts(
						c.Assume(),
						"y is a port state",
						"z is a port state",
						"the same labeling")
					wires := c.Have(
						"wire by wire",
						"∀r:prod(num, num). «encode»(y, r) = «encode»(z, r)",
						By(same[2]))
					darts := c.Have(
						"dart by dart",
						"∀d:prod(num, num). y(d) = z(d)",
						Derive(func(e *Argument) {
							d := e.FixAs[Prod[Nat, Nat]]("d")
							e.Show(
								"each is read off the common labeling",
								By(
									GroupPremises(same[0], decodeEncode.At(y, d)),
									GroupPremises(same[1], decodeEncode.At(z, d)),
									wires.At(e.TermAs[Prod[Nat, Nat]]("(π(d), π(σ(δ(π(d)))))")),
									pairs.Fst,
									pairs.Snd))
						}))
					c.Show(
						"as functions",
						By(darts))
				}))
			linkSymmetric := a.Have(
				"a wire joins its two ends both ways",
				"∀p q:num. «link»(p, q) ⇒ «link»(q, p)",
				By(mapOn, listing, At(linkSymmetric, M, V, σ, δ, π)))
			encodeLabels := a.Have(
				"the labeling of a port state is a symmetric labeling of the wires",
				"∀y:(prod(num, num) → num). y ∈ «states» ⇒ «encode»(y) ∈ «labelings»",
				Derive(func(c *Argument) {
					y := c.FixAs[labeling]("y")
					state := c.Assume()
					values := c.Conjuncts(
						GroupPremises(state, stateValues.At(y)),
						"values on the darts",
						"0 off the darts")
					stateParts := c.Conjuncts(
						state,
						"y is a labeling of the darts",
						"y respects σ and the boundary")
					fits := c.Have(
						"each wire's value fits its width",
						"∀r:prod(num, num). «encode»(y, r) < 2 ^ «wires»(r)",
						Derive(func(e *Argument) {
							e.FixAs[Prod[Nat, Nat]]("r")
							e.Cases(e.Term("«link»(fst(r), snd(r))"))
							e.When(
								"a wire of width w carries a dart's value",
								func(c *Argument, joined Fact) {
									first := c.TermAs[Nat]("fst(r)")
									second := c.TermAs[Nat]("snd(r)")
									c.Show(
										"a value of y on a dart",
										By(
											joined,
											listing.At(first),
											listing.At(second),
											values[0].At(c.TermAs[Prod[Nat, Nat]]("δ(fst(r))")),
											values[0].At(c.TermAs[Prod[Nat, Nat]]("δ(snd(r))"))))
								})
							e.Otherwise(
								"no wire carries 0",
								func(c *Argument, apart Fact) {
									unit := c.Have(
										"an empty width admits only 0",
										"0 < 2 ^ 0",
										ByArith())
									c.Show(
										"0 below 1",
										By(apart, unit))
								})
						}))
					offGrid := c.Have(
						"pairs off the grid carry 0",
						"∀r:prod(num, num). r ∉ set_cross({i:num | i < N}, {i:num | i < N}) ⇒ «encode»(y, r) = 0",
						Derive(func(e *Argument) {
							r := e.FixAs[Prod[Nat, Nat]]("r")
							outside := e.Assume()
							notIn := e.Have(
								"one end lies past N",
								"¬(fst(r) < N ∧ snd(r) < N)",
								By(outside, set_product.InCrossProjections.At(below, below, r)))
							far := e.Have(
								"so past M",
								"¬(fst(r) < M ∧ snd(r) < M)",
								ByArith(notIn, fewDarts))
							e.Show(
								"no wire",
								By(far))
						}))
					mirrored := c.Have(
						"the labeling is symmetric",
						"∀i j:num. i < N ∧ j < N ⇒ «encode»(y, (i, j)) = «encode»(y, (j, i))",
						Derive(func(e *Argument) {
							i := e.FixAs[Nat]("i")
							j := e.FixAs[Nat]("j")
							e.Assume()
							e.Cases(e.Term("«link»(i, j)"))
							e.When(
								"both ways a wire",
								func(c *Argument, joined Fact) {
									di := c.TermAs[Prod[Nat, Nat]]("δ(i)")
									atI := c.Have(
										"i holds a dart",
										"δ(i) ∈ port_darts(V)",
										By(joined, listing.At(i)))
									c.Show(
										"both ends read the common value",
										By(
											joined,
											atI,
											linkSymmetric.At(i, j),
											stateParts[1].At(di),
											pairs.PairEta.At(di),
											pairs.PairEta.At(c.TermAs[Prod[Nat, Nat]]("δ(j)")),
											pairs.Fst,
											pairs.Snd))
								})
							e.Otherwise(
								"both ways no wire",
								func(c *Argument, apart Fact) {
									forth := c.Have(
										"no wire from i to j",
										"«encode»(y, (i, j)) = 0",
										By(apart, pairs.Fst, pairs.Snd))
									back := c.Have(
										"nor from j to i",
										"«encode»(y, (j, i)) = 0",
										By(apart, linkSymmetric.At(j, i), pairs.Fst, pairs.Snd))
									c.Show(
										"0 both ways",
										By(forth, back))
								})
						}))
					c.Show(
						"a symmetric labeling within the widths",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(fits, offGrid, mirrored))
				}))
			labelFacts := a.Have(
				"a symmetric labeling carries at most w bits on a wire and nothing off the wires",
				Statement{
					Binders:    "∀a:(prod(num, num) → num).",
					Hypotheses: []string{"a ∈ «labelings»"},
					Conclusion: "(∀p q:num. «link»(p, q) ⇒ a((p, q)) < 2 ^ w) ∧ " +
						"(∀p q:num. ¬«link»(p, q) ⇒ a((p, q)) = 0) ∧ " +
						"(∀p q:num. a((p, q)) = a((q, p)))",
				},
				Derive(func(c *Argument) {
					c.FixAs[labeling]("a")
					labelParts := c.Conjuncts(
						c.Assume(),
						"a labels the grid within the widths",
						"a is symmetric")
					grid := c.Conjuncts(
						c.Unfolded(labelParts[0], indexed_functions.IndexedFunctionsDef),
						"within the widths on the grid",
						"0 off the grid")
					unit := c.Have(
						"an empty width admits only 0",
						"2 ^ 0 = 1",
						ByArith())
					onGrid := c.Have(
						"a pair of positions below N lies on the grid",
						"∀p q:num. (p, q) ∈ set_cross({i:num | i < N}, {i:num | i < N}) ⇔ p < N ∧ q < N",
						By(set_product.InCross))
					bounded := c.Have(
						"a wire carries fewer than 2^w",
						"∀p q:num. «link»(p, q) ⇒ a((p, q)) < 2 ^ w",
						Derive(func(c *Argument) {
							p := c.FixAs[Nat]("p")
							q := c.FixAs[Nat]("q")
							joined := c.Assume()
							inside := c.Have(
								"both ends lie below N",
								"p < N ∧ q < N",
								ByArith(joined, fewDarts))
							c.Show(
								"its width is w",
								By(
									joined,
									inside,
									onGrid.At(p, q),
									grid[0].At(c.TermAs[Prod[Nat, Nat]]("(p, q)")),
									pairs.Fst,
									pairs.Snd))
						}))
					empty := c.Have(
						"a pair with no wire carries 0",
						"∀p q:num. ¬«link»(p, q) ⇒ a((p, q)) = 0",
						Derive(func(c *Argument) {
							p := c.FixAs[Nat]("p")
							q := c.FixAs[Nat]("q")
							apart := c.Assume()
							r := c.TermAs[Prod[Nat, Nat]]("(p, q)")
							c.Cases(c.Term("p < N ∧ q < N"))
							c.When(
								"on the grid the width is 0",
								func(c *Argument, inside Fact) {
									below := c.Have(
										"the value is below 2^0",
										"a((p, q)) < 2 ^ 0",
										By(apart, inside, onGrid.At(p, q), grid[0].At(r), pairs.Fst, pairs.Snd))
									c.Show(
										"so it is 0",
										ByArith(below, unit))
								})
							c.Otherwise(
								"off the grid the value is 0",
								func(c *Argument, outside Fact) {
									c.Show(
										"off the grid",
										By(outside, onGrid.At(p, q), grid[1].At(r)))
								})
						}))
					mirrored := c.Have(
						"a is symmetric everywhere",
						"∀p q:num. a((p, q)) = a((q, p))",
						Derive(func(c *Argument) {
							p := c.FixAs[Nat]("p")
							q := c.FixAs[Nat]("q")
							c.Cases(c.Term("p < N ∧ q < N"))
							c.When(
								"on the grid by symmetry",
								func(c *Argument, inside Fact) {
									c.Show(
										"symmetric",
										By(inside, labelParts[1].At(p, q)))
								})
							c.Otherwise(
								"off the grid both are 0",
								func(c *Argument, outside Fact) {
									c.Show(
										"both off the grid",
										By(
											outside,
											onGrid.At(p, q),
											onGrid.At(q, p),
											grid[1].At(c.TermAs[Prod[Nat, Nat]]("(p, q)")),
											grid[1].At(c.TermAs[Prod[Nat, Nat]]("(q, p)"))))
								})
						}))
					c.Show(
						"the three facts",
						By(bounded, empty, mirrored))
				}))
			pairedLate := a.Have(
				"a paired dart sits past the terminals",
				"∀d:prod(num, num). d ∈ port_darts(V) ∧ σ(d) ≠ d ⇒ ¬(π(d) < s)",
				Derive(func(c *Argument) {
					d := c.FixAs[Prod[Nat, Nat]]("d")
					paired := c.Assume()
					early := c.SupposeNot()
					c.Show(
						"a terminal position holds an open dart",
						By(Normalized, paired, early, placing.At(d), terminalsOpen.At(c.TermAs[Nat]("π(d)"))))
				}))
			readOff := a.Have(
				"the value read at a dart's position",
				Statement{
					Binders:    "∀a:(prod(num, num) → num). ∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(V)"},
					Conclusion: "«decode»(a, d) = COND(π(d) < s, x(π(d)), COND(σ(d) = d, 0, a((π(d), π(σ(d))))))",
				},
				Derive(func(c *Argument) {
					c.FixAs[labeling]("a")
					d := c.FixAs[Prod[Nat, Nat]]("d")
					dart := c.Assume()
					c.Show(
						"δ returns d at π(d)",
						By(Normalized, dart, placing.At(d)))
				}))
			decodeState := a.Have(
				"reading a symmetric labeling at the darts gives a port state",
				"∀a:(prod(num, num) → num). a ∈ «labelings» ⇒ «decode»(a) ∈ «states»",
				Derive(func(c *Argument) {
					lab := c.FixAs[labeling]("a")
					in := c.Assume()
					facts := c.Conjuncts(
						GroupPremises(in, labelFacts.At(lab)),
						"wires within width",
						"0 off wires",
						"symmetric")
					fits := c.Have(
						"each dart's value is below 2^w",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «decode»(a, d) < 2 ^ w",
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							read := c.Have(
								"its reading",
								"«decode»(a, d) = COND(π(d) < s, x(π(d)), COND(σ(d) = d, 0, a((π(d), π(σ(d))))))",
								By(dart, readOff.At(lab, d)))
							c.Cases(c.Term("π(d) < s"))
							c.When(
								"a terminal reads its word",
								func(c *Argument, early Fact) {
									c.Show(
										"x is below 2^w",
										By(read, early, small.At(c.TermAs[Nat]("π(d)"))))
								})
							c.Otherwise(
								"a later position",
								func(c *Argument, late Fact) {
									c.Cases(c.Term("σ(d) = d"))
									c.When(
										"an open dart reads 0",
										func(c *Argument, open Fact) {
											positive := c.Have(
												"2^w is positive",
												"0 < 2 ^ w",
												ByArith())
											c.Show(
												"0",
												By(read, late, open, positive))
										})
									c.Otherwise(
										"a paired dart reads its wire",
										func(c *Argument, closed Fact) {
											mate := c.TermAs[Prod[Nat, Nat]]("σ(d)")
											mateDart := c.Have(
												"its partner is a dart",
												"σ(d) ∈ port_darts(V)",
												By(dart, mapParts[2].At(d)))
											joined := c.Have(
												"a wire joins the two positions",
												"«link»(π(d), π(σ(d)))",
												By(Normalized, dart, mateDart, closed, placing.At(d), placing.At(mate)))
											c.Show(
												"a wire value",
												By(read, late, closed, joined, facts[0].At(c.TermAs[Nat]("π(d)"), c.TermAs[Nat]("π(σ(d))"))))
										})
								})
						}))
					offDarts := c.Have(
						"off the darts the reading is 0",
						"∀d:prod(num, num). d ∉ port_darts(V) ⇒ «decode»(a, d) = 0",
						Derive(func(c *Argument) {
							c.FixAs[Prod[Nat, Nat]]("d")
							outside := c.Assume()
							c.Show(
								"not a dart",
								By(outside))
						}))
					respects := c.Have(
						"the reading respects σ and the boundary",
						Statement{
							Binders: "∀d:prod(num, num).",
							Hypotheses: []string{
								"d ∈ port_darts(V)",
							},
							Conclusion: "«decode»(a, d) = «decode»(a, σ(d)) ∧ (σ(d) = d ⇒ «decode»(a, d) = «boundary»(d))",
						},
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							mate := c.TermAs[Prod[Nat, Nat]]("σ(d)")
							read := c.Have(
								"its reading",
								"«decode»(a, d) = COND(π(d) < s, x(π(d)), COND(σ(d) = d, 0, a((π(d), π(σ(d))))))",
								By(dart, readOff.At(lab, d)))
							c.Cases(c.Term("σ(d) = d"))
							c.When(
								"an open dart carries the boundary value",
								func(c *Argument, open Fact) {
									c.Cases(c.Term("π(d) < s"))
									c.When(
										"a terminal dart",
										func(c *Argument, early Fact) {
											terminal := c.TermAs[Nat]("π(d)")
											placed := c.Have(
												"the terminal at π(d) holds d",
												"δ(π(d)) = d",
												By(dart, placing.At(d)))
											c.Show(
												"the terminal's value",
												By(read, open, early, GroupPremises(early, placed, boundaryAt.At(d, terminal))))
										})
									c.Otherwise(
										"no terminal sits at d",
										func(c *Argument, late Fact) {
											notTerminal := c.Have(
												"no terminal sits at d",
												"∀i:num. i < s ⇒ b(i) ≠ d",
												Derive(func(c *Argument) {
													i := c.FixAs[Nat]("i")
													earlyI := c.Assume()
													atTerminal := c.SupposeNot()
													listed := c.Have(
														"i is a position",
														"i < M",
														ByArith(earlyI, fewTerminals))
													same := c.Have(
														"the terminal's position would be π(d)",
														"i = π(d)",
														By(Normalized, atTerminal, earlyI, listed, starts.At(i), listing.At(i)))
													c.Show(
														"but π(d) lies past the terminals",
														ByArith(earlyI, late, same))
												}))
											c.Show(
												"value 0",
												By(read, open, late, notTerminal, boundaryOff.At(d)))
										})
								})
							c.Otherwise(
								"a paired dart reads the wire both ways",
								func(c *Argument, closed Fact) {
									mateDart := c.Have(
										"its partner is a paired dart",
										"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
										By(dart, mapParts[2].At(d)))
									readMate := c.Have(
										"the partner's reading",
										"«decode»(a, σ(d)) = "+
											"COND(π(σ(d)) < s, x(π(σ(d))), COND(σ(σ(d)) = σ(d), 0, a((π(σ(d)), π(σ(σ(d)))))))",
										By(mateDart, readOff.At(lab, mate)))
									c.Show(
										"both read the common wire",
										By(
											read,
											readMate,
											closed,
											mateDart,
											dart,
											pairedLate.At(d),
											pairedLate.At(mate),
											facts[2].At(c.TermAs[Nat]("π(d)"), c.TermAs[Nat]("π(σ(d))"))))
								})
						}))
					c.Show(
						"a port state",
						Simp(Fwd(port_map.PortStatesDef), Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(fits, offDarts, respects))
				}))
			encodeDecode := a.Have(
				"a labeling that passes every check is the labeling of the state it reads",
				Statement{
					Binders:    "∀a:(prod(num, num) → num). ∀r:prod(num, num).",
					Hypotheses: []string{"a ∈ «labelings»", "«checks»(a)"},
					Conclusion: "«encode»(«decode»(a), r) = a(r)",
				},
				Derive(func(c *Argument) {
					lab := c.FixAs[labeling]("a")
					r := c.FixAs[Prod[Nat, Nat]]("r")
					given := c.Conjuncts(
						c.Assume(),
						"a symmetric labeling",
						"it passes every check")
					facts := c.Conjuncts(
						GroupPremises(given[0], labelFacts.At(lab)),
						"wires within width",
						"0 off wires",
						"symmetric")
					p := c.TermAs[Nat]("fst(r)")
					q := c.TermAs[Nat]("snd(r)")
					dp := c.TermAs[Prod[Nat, Nat]]("δ(fst(r))")
					dq := c.TermAs[Prod[Nat, Nat]]("δ(snd(r))")
					eta := c.Have(
						"r is the pair of its ends",
						"(fst(r), snd(r)) = r",
						By(pairs.PairEta.At(r)))
					c.Cases(c.Term("«link»(fst(r), snd(r))"))
					c.When(
						"a wire carries the value read at its ends",
						func(c *Argument, joined Fact) {
							atP := c.Have(
								"its first end holds a dart",
								"δ(fst(r)) ∈ port_darts(V) ∧ π(δ(fst(r))) = fst(r)",
								By(joined, listing.At(p)))
							atQ := c.Have(
								"its second end holds a dart",
								"δ(snd(r)) ∈ port_darts(V) ∧ π(δ(snd(r))) = snd(r)",
								By(joined, listing.At(q)))
							readP := c.Have(
								"the value read at the first end",
								"«decode»(a, δ(fst(r))) = «own»(fst(r), COND(fst(r) < s, x(fst(r)), 0), λj:num. a((fst(r), j)))",
								By(atP, readOff.At(lab, dp)))
							readQ := c.Have(
								"the value read at the second end",
								"«decode»(a, δ(snd(r))) = «own»(snd(r), COND(snd(r) < s, x(snd(r)), 0), λj:num. a((snd(r), j)))",
								By(atQ, readOff.At(lab, dq)))
							c.Cases(c.Term("σ(δ(fst(r))) = δ(snd(r))"))
							c.When(
								"the ends hold paired darts",
								func(c *Argument, paired Fact) {
									mated := c.Have(
										"the second dart is paired back to the first",
										"σ(δ(snd(r))) = δ(fst(r))",
										By(Normalized, paired, atP, mapParts[2].At(dp)))
									c.Show(
										"both ends read the wire",
										By(
											joined,
											paired,
											mated,
											atP,
											atQ,
											readP,
											readQ,
											eta,
											pairedLate.At(dp),
											pairedLate.At(dq),
											facts[2].At(p, q),
											pairs.Fst))
								})
							c.Otherwise(
								"the ends hold two darts of one vertex, one of them its first",
								func(c *Argument, unpaired Fact) {
									etaP := c.Have(
										"the first dart is its vertex and port",
										"(fst(δ(fst(r))), snd(δ(fst(r)))) = δ(fst(r))",
										By(pairs.PairEta.At(dp)))
									etaQ := c.Have(
										"the second dart is its vertex and port",
										"(fst(δ(snd(r))), snd(δ(snd(r)))) = δ(snd(r))",
										By(pairs.PairEta.At(dq)))
									c.Cases(c.Term("snd(δ(fst(r))) = 0"))
									c.When(
										"the first end holds the first dart",
										func(c *Argument, head Fact) {
											checked := c.Have(
												"the check at the second end reads the wire to the first",
												"a((snd(r), π((fst(δ(snd(r))), 0)))) = "+
													"«own»(snd(r), COND(snd(r) < s, x(snd(r)), 0), λj:num. a((snd(r), j)))",
												By(joined, unpaired, head, etaP, etaQ, given[1].At(q)))
											c.Show(
												"the second end reads the wire",
												By(
													joined,
													unpaired,
													head,
													etaP,
													etaQ,
													atP,
													readQ,
													checked,
													eta,
													facts[2].At(p, q),
													pairs.Fst,
													pairs.Snd))
										})
									c.Otherwise(
										"the second end holds the first dart",
										func(c *Argument, later Fact) {
											checked := c.Have(
												"the check at the first end reads the wire to the second",
												"a((fst(r), π((fst(δ(fst(r))), 0)))) = "+
													"«own»(fst(r), COND(fst(r) < s, x(fst(r)), 0), λj:num. a((fst(r), j)))",
												By(joined, later, given[1].At(p)))
											c.Show(
												"the first end reads the wire",
												By(joined, unpaired, later, etaP, etaQ, atQ, readP, checked, eta, pairs.Fst, pairs.Snd))
										})
								})
						})
					c.Otherwise(
						"no wire carries 0",
						func(c *Argument, apart Fact) {
							c.Show(
								"both are 0",
								By(apart, eta, facts[1].At(p, q), pairs.Fst, pairs.Snd))
						})
				}))
			states := a.TermAs[Set[labeling]]("«states»")
			labelings := a.TermAs[Set[labeling]]("«labelings»")
			encode := a.TermAs[Fun[labeling, labeling]]("«encode»")
			encoded := a.TermAs[Set[labeling]]("image(«encode», «states»)")
			weight := a.TermAs[Fun[labeling, Real]](
				"λa:(prod(num, num) → num). " +
					"    real_product({p:num | p < N}, λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))))")
			stateWeight := a.TermAs[Fun[labeling, Real]](
				"λy:(prod(num, num) → num). " +
					"    real_of_int(int_product(V, λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0))))")
			stateTables := a.TermAs[Fun[labeling, Int]](
				"λy:(prod(num, num) → num). int_product(V, λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0)))")
			weightZero := a.Have(
				"a symmetric labeling that is no port state's labeling fails a check and weighs 0",
				Statement{
					Binders:    "∀a:(prod(num, num) → num).",
					Hypotheses: []string{"a ∈ «labelings»", "a ∉ image(«encode», «states»)"},
					Conclusion: "real_product({p:num | p < N}, " +
						"    λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j)))) = " +
						"&0",
				},
				Derive(func(c *Argument) {
					labeled := c.FixAs[labeling]("a")
					given := c.Conjuncts(
						c.Assume(),
						"a symmetric labeling",
						"of no port state")
					c.Cases(c.Term("«checks»(a)"))
					c.When(
						"passing every check would make it a state's labeling",
						func(c *Argument, passes Fact) {
							agree := c.Have(
								"it is the labeling of the state it reads",
								"∀r:prod(num, num). «encode»(«decode»(a), r) = a(r)",
								Derive(func(c *Argument) {
									r := c.FixAs[Prod[Nat, Nat]]("r")
									c.Show(
										"the check-passing labeling at r",
										By(GroupPremises(given[0], passes, encodeDecode.At(labeled, r))))
								}))
							same := c.Have(
								"as functions",
								"«encode»(«decode»(a)) = a",
								By(agree))
							read := c.TermAs[labeling]("«decode»(a)")
							c.Show(
								"contradiction",
								By(
									given[1],
									same,
									GroupPremises(given[0], decodeState.At(labeled)),
									set_image.FunInImage.At(encode, states, read)))
						})
					c.Otherwise(
						"a failed check is a zero factor",
						func(c *Argument, fails Fact) {
							p, failing := c.ObtainAs[Nat](
								"a position whose check fails",
								"∃p:num. "+
									"    p < M ∧ "+
									"    snd(δ(p)) ≠ 0 ∧ "+
									"    a((p, π((fst(δ(p)), 0)))) ≠ «own»(p, COND(p < s, x(p), 0), λj:num. a((p, j)))",
								By(fails))
							parts := c.Conjuncts(
								failing,
								"a position",
								"not a first dart",
								"its check fails")
							zero := c.Have(
								"its table vanishes",
								"«tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))) = &0",
								By(parts[0], parts[1], parts[2]))
							inside := c.Have(
								"it lies below N",
								"p ∈ {p:num | p < N}",
								ByArith(parts[0], fewDarts))
							c.Show(
								"a product with a zero factor",
								By(
									zero,
									inside,
									num_segment.FiniteBelowStrict.At(N),
									real_product.ProductZero.At(below,
										c.TermAs[Fun[Nat, Real]]("λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j)))"), p)))
						})
				}))
			darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			finiteLabelings := a.Have(
				"there are finitely many labelings of the darts below 2^w",
				"finite(port_states(port_darts(V), 2 ^ w))",
				Simp(Fwd(port_map.PortStatesDef)),
				By(
					mapParts[0],
					port_map.PortDartsFinite.At(V),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 ^ w")),
					indexed_functions.IndexedFunctionsFinite.At(darts,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). 0"),
						a.TermAs[Fun[Prod[Nat, Nat], Set[Nat]]]("λd:prod(num, num). {i:num | i < 2 ^ w}"))))
			finiteStates := a.Have(
				"so finitely many port states",
				"finite(«states»)",
				By(finiteLabelings, finite_set.FiniteRestrict))
			encodedLabels := a.Have(
				"the labelings of port states are symmetric labelings",
				"image(«encode», «states») ⊆ «labelings»",
				By(encodeLabels, set_image.ImageSubsetIff))
			restricted := a.Have(
				"only the labelings of port states weigh anything",
				"real_sum(image(«encode», «states»), "+
					"    λa:(prod(num, num) → num). "+
					"        real_product({p:num | p < N}, "+
					"            λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))))) = "+
					"real_sum(«labelings», "+
					"    λa:(prod(num, num) → num). "+
					"        real_product({p:num | p < N}, "+
					"            λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j)))))",
				By(encodedLabels, weightZero, real_sum.Superset.At(encoded, labelings, weight)))
			composed := a.TermAs[Fun[labeling, Real]](
				"(λa:(prod(num, num) → num). " +
					"    real_product({p:num | p < N}, " +
					"        λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))))) ∘ " +
					"«encode»")
			reindexed := a.Have(
				"the labelings are the port states, one each",
				"real_sum(image(«encode», «states»), "+
					"    λa:(prod(num, num) → num). "+
					"        real_product({p:num | p < N}, "+
					"            λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))))) = "+
					"real_sum(«states», "+
					"    (λa:(prod(num, num) → num). "+
					"        real_product({p:num | p < N}, "+
					"            λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))))) ∘ "+
					"    «encode»)",
				By(encodeInjective, real_sum.Image.At(states, encode, weight)))
			weighed := a.Have(
				"each port state weighs the product of its vertex tables",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"y ∈ «states»",
					},
					Conclusion: "((λa:(prod(num, num) → num). " +
						"        real_product({p:num | p < N}, " +
						"            λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))))) ∘ " +
						"    «encode»)(y) = " +
						"real_of_int(int_product(V, λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0))))",
				},
				Derive(func(c *Argument) {
					y := c.FixAs[labeling]("y")
					state := c.Assume()
					c.Show(
						"the weight after the labeling",
						By(state, weightAt.At(y), functions.ComposeApply))
				}))
			summed := a.Have(
				"so the sum over the port states",
				"real_sum(«states», "+
					"    (λa:(prod(num, num) → num). "+
					"        real_product({p:num | p < N}, "+
					"            λp:num. «tables»(p, COND(p < s, x(p), 0), λj:num. a((p, j))))) ∘ "+
					"    «encode») = "+
					"real_sum(«states», "+
					"    λy:(prod(num, num) → num). "+
					"        real_of_int(int_product(V, λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0)))))",
				By(weighed, real_sum.Congruence.At(states, composed, stateWeight)))
			bridged := a.Have(
				"a sum of integers",
				"real_of_int(int_sum(«states», "+
					"        λy:(prod(num, num) → num). "+
					"            int_product(V, λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0))))) = "+
					"real_sum(«states», "+
					"    λy:(prod(num, num) → num). "+
					"        real_of_int(int_product(V, λv:num. f(v, λi:num. COND(i < 4, y((v, i)), 0)))))",
				By(finiteStates, real_int.IntSumBridge.At(states, stateTables)))
			a.Show(
				"the polygon value sums the port states' weights",
				Unfold(PolygonValueDef),
				Unfold(disk_value.DiskBoundaryValueDef),
				Unfold(port_map.PortContractDef),
				By(restricted, reindexed, summed, bridged))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		K *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		s *Expr[Nat],
		b *Arrow[Nat, Prod[Nat, Nat]],
		w *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		mapOn, fewVertices, positive, oneToOne, openBoundary, bounded Fact,
	) {
		mapParts := a.Conjuncts(
			a.Unfolded(mapOn, port_map.PortMapOnDef),
			"finitely many vertices",
			"σ fixes every point that is not a dart",
			"σ pairs the darts among themselves")
		darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
		terminalDarts := a.Have(
			"the boundary darts are darts",
			"∀i:num. i < s ⇒ b(i) ∈ port_darts(V)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				early := c.Assume()
				inOpen := c.Have(
					"b(i) is an open dart",
					"b(i) ∈ port_open(V, σ)",
					BySets(early, openBoundary, port_map.PortBoundaryMember.At(s, b, c.TermAs[Prod[Nat, Nat]]("b(i)"))))
				c.Show(
					"an open dart is a dart",
					By(c.Unfolded(inOpen, port_map.PortOpenDef)))
			}))
		finiteDarts := a.Have(
			"a finite set of vertices has finitely many darts",
			"finite(port_darts(V))",
			By(mapParts[0], port_map.PortDartsFinite.At(V)))
		delta, pi, listing := a.Unpack2As[Fun[Nat, Prod[Nat, Nat]], Fun[Prod[Nat, Nat], Nat]](
			GroupPremises(
				finiteDarts, terminalDarts, oneToOne, At(num_segment.FiniteListingFromPrefix, darts, s, b)),
			"δ", "π")
		listed := a.Conjuncts(
			listing,
			"the terminals come first",
			"δ lists b first",
			"δ lists the darts",
			"π places them")
		fourDarts := a.Have(
			"each vertex has four darts",
			"card(port_darts(V)) = card(V) * 4",
			Unfold(port_map.PortDartsDef),
			By(
				mapParts[0],
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4")),
				num_segment.CardBelowStrict.At(a.TermAs[Nat]("4")),
				cardinality.CardProduct.At(V, a.TermAs[Set[Nat]]("{i:num | i < 4}"))))
		fit := a.Have(
			"the darts fit on the polygon of 4K positions",
			"card(port_darts(V)) ≤ 4 * K",
			ByArith(fourDarts, fewVertices))
		N := a.TermAs[Nat]("4 * K")
		M, MDef := a.LetAs[Nat]("M", "card(port_darts(V))")
		u, uDef := a.LetAs[Fun[Prod[Nat, Nat], Nat]]("u", "«wires»")
		g, gDef := a.LetAs[Fun3[Nat, Nat, Fun[Nat, Nat], Real]]("g", "«tables»")
		isWeb := a.Have(
			"the web on the listing is lightly loaded, symmetric and dyadic",
			"polygon_web(4 * K, s, w, u, g, 8)",
			By(
				MDef,
				uDef,
				gDef,
				mapOn,
				positive,
				listed[0],
				fit,
				listed[2],
				listed[3],
				bounded,
				At(shape, N, M, s, w, V, σ, delta, pi, f)))
		valued := a.Have(
			"and its value at every boundary word is the boundary value",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"∀i:num. i < s ⇒ x(i) < 2 ^ w",
				},
				Conclusion: "polygon_value(4 * K, s, w, u, g, x) = " +
					"real_of_int(disk_boundary_value(V, σ, s, b, w, f, x))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				small := c.Assume()
				c.Show(
					"the value of the web on the listing",
					By(
						MDef,
						uDef,
						gDef,
						mapOn,
						oneToOne,
						openBoundary,
						listed[0],
						fit,
						listed[1],
						listed[2],
						listed[3],
						small,
						At(value, N, M, s, w, V, σ, b, delta, pi, f, x)))
			}))
		a.Take(u)
		a.Take(g)
		a.Show(
			"the web and its value",
			By(isWeb, valued))
	})
}
