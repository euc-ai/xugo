package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotTreeTemperature — a profile on the slots of each level supplies
// the projected root readings at any depths allowed by the root gate.
// Transfer the input taps to the realized leaves, then sum the products
// routed to each slot as the two child subtrees meet.
var RawSlotTreeTemperature = rawSlotTreeTemperatureThm{family.Add(registry.ProofEntry{
	Name: "RawSlotTreeTemperature",
	Key:  "prop_243ba229802d0b30",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀η:real. " +
			"∀n:num. " +
			"∀B Y:group_ops(num). " +
			"∀X:(num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀L:(num → num). " +
			"∀Q:group_ops(num). " +
			"∀μ:(num → num → num). " +
			"∀b c:(prod(num, num) → num → num). " +
			"∀u:(num → prod(num, num) → num → num). " +
			"∀H:(num → prod(num, num) → real). " +
			"∀T:(prod(num, num) → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"«realized»(«root»)",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"gate_biadditive(Q, Q, Q, μ)",
			"∀d:num. d < n ⇒ L(d) = 2 * L(suc(d))",
			"«maps»(L(0), B, b)",
			"«maps»(2 * L(0), Y, c)",
			"∀d:num. d ≤ n ⇒ «level»(d)",
			"«edge»(L(0), B, X(0), Y, b, u(0), c, γ)",
			"∀d:num. d < n ⇒ «link»(d)",
			"«bounds»(L(0), «near», «sector»(0, 0), root_sector(η), H(0), H(0), T)",
			"∀d j:num. d < n ∧ j < 2 ^ d ⇒ «depths»(d, j)",
			"«input»(L(0), b, «near», H(0), l(0))",
			"∀j:num. j < 2 ^ n ⇒ «leaves»(j)",
		},
		Conclusion: "«outputs»(2 * L(0), c, root_sector(η), T, r(«root»))",
		Abbrev: Abbrev{
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "λl:num. set_cross(slot_positions(l), slot_positions(l))"},
			{Name: "fibre", Text: "λl:num. λw:prod(num, num). " +
				"    {e:prod(prod(num, num), prod(num, num)) | e ∈ «pairs»(l) ∧ «route»(e) = w}"},
			{Name: "same", Text: "λg f:(D → (num → num) → num). " +
				"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)}"},
			{Name: "read", Text: "λs:(prod(num, num) → num → num). " +
				"λw:prod(num, num). " +
				"λf:(D → (num → num) → num). " +
				"λi:D. " +
				"λx:(num → num). " +
				"    s(w, f(i, x))"},
			{Name: "tap", Text: "λI:prod(real, real). λh:real. λi:D. probe_tap(K(i), Q, I, depth_site(h))"},
			{Name: "supplied", Text: "λI:prod(real, real). λh:real. λf:(D → (num → num) → num). " +
				"    probe_limit_supplied(U, K, ν, p, C, «tap»(I, h), f)"},
			{Name: "outputs", Text: "λm:num. " +
				"λs:(prod(num, num) → num → num). " +
				"λI:prod(real, real). " +
				"λa:(prod(num, num) → real). " +
				"λf:(D → (num → num) → num). " +
				"∀w:prod(num, num). " +
				"    w ∈ slot_positions(m) ⇒ " +
				"    probe_limit_argument(U, C, λi:D. Q, λi:D. I, «read»(s, w, f)) ∧ " +
				"    «supplied»(I, a(w), «read»(s, w, f))"},
			{Name: "node", Text: "λm:num. " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λI:prod(real, real). " +
				"λa:(prod(num, num) → real). " +
				"λf:(D → (num → num) → num). " +
				"    probe_limit_tempered(U, K, ν, p, C, λi:D. G, I, f) ∧ «outputs»(m, s, I, a, f)"},
			{Name: "maps", Text: "λm:num. " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"∀k:prod(num, num). " +
				"    k ∈ slot_positions(m) ⇒ group_homomorphism(G, Q, s(k))"},
			{Name: "input", Text: "λm:num. " +
				"λs:(prod(num, num) → num → num). " +
				"λI:prod(real, real). " +
				"λa:(prod(num, num) → real). " +
				"λf:(D → (num → num) → num). " +
				"∀k:prod(num, num). " +
				"    k ∈ slot_positions(m) ⇒ «supplied»(I, a(k), «read»(s, k, f))"},
			{Name: "edge", Text: "λm:num. " +
				"λG F Z:group_ops(num). " +
				"λs t v:(prod(num, num) → num → num). " +
				"λφ:(num → num → num). " +
				"    (∀x y:num. x ∈ G.carrier ∧ y ∈ F.carrier ⇒ φ(x, y) ∈ Z.carrier) ∧ " +
				"    (∃d:(num → prod(prod(num, num), prod(num, num)) → num). " +
				"        (∀e:prod(prod(num, num), prod(num, num)). " +
				"            e ∈ «pairs»(m) ⇒ group_homomorphism(Z, Q, λz:num. d(z, e))) ∧ " +
				"        (∀x y:num. ∀e:prod(prod(num, num), prod(num, num)). " +
				"            x ∈ G.carrier ∧ y ∈ F.carrier ∧ e ∈ «pairs»(m) ⇒ " +
				"            d(φ(x, y), e) = μ(s(fst(e), x), t(snd(e), y))) ∧ " +
				"        (∀z:num. ∀k:prod(num, num). " +
				"            z ∈ Z.carrier ∧ k ∈ slot_positions(2 * m) ⇒ " +
				"            v(k, z) = module_sum(Q.mul, Q.one, «fibre»(m, k), d(z))))"},
			{Name: "bounds", Text: "λm:num. λI J R:prod(real, real). λa b h:(prod(num, num) → real). " +
				"    sector_between(I, R, J) ∧ " +
				"    (∀e:prod(prod(num, num), prod(num, num)). " +
				"        e ∈ «pairs»(m) ⇒ h(«route»(e)) ≤ gate_equilibrium_depth(I, J, R, a(fst(e)), b(snd(e))))"},
			{Name: "fragment", Text: "λZ:group_ops(num). " +
				"λφ:(num → num → num). " +
				"λI J R:prod(real, real). " +
				"λf g y:(D → (num → num) → num). " +
				"    probe_limit_fragment(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. Z, " +
				"        sector_hull(I, J), " +
				"        R, " +
				"        λi:D. λx:(num → num). φ(f(i, x), g(i, x)), " +
				"        y)"},
			{Name: "Z", Text: "λk:num. λi:D. COND(k = 0, B, X(n))"},
			{Name: "root", Text: "tree_gate(η, n, γ, Y, λa j:num. β(a), λa j:num. X(a))"},
			{Name: "realized", Text: "term_realized(U, K, ν, p, C, «Z», leaf_sector(η, n), l, r)"},
			{Name: "near", Text: "gate_child(η, root_sector(η), 0)"},
			{Name: "sector", Text: "λd j:num. far_sector(η, d, j)"},
			{Name: "left", Text: "λd j:num. «sector»(suc(d), 2 * j)"},
			{Name: "right", Text: "λd j:num. «sector»(suc(d), 2 * j + 1)"},
			{Name: "level", Text: "λd:num. «maps»(L(d), X(d), u(d))"},
			{Name: "link", Text: "λd:num. " +
				"    «edge»(L(suc(d)), X(suc(d)), X(suc(d)), X(d), u(suc(d)), u(suc(d)), u(d), β(d))"},
			{Name: "depths", Text: "λd j:num. " +
				"    «bounds»(L(suc(d)), «left»(d, j), «right»(d, j), «sector»(d, j), H(suc(d)), H(suc(d)), H(d))"},
			{Name: "leaves", Text: "λj:num. «input»(L(n), u(n), «sector»(n, j), H(n), l(j + 1))"},
			{Name: "readings", Text: "λv:(num → num → D → (num → num) → num). λj:num. " +
				"    probe_limit_tempered(U, K, ν, p, C, λi:D. X(n), «sector»(n, j), v(n, j)) ∧ " +
				"    «same»(v(n, j), l(j + 1)) ∈ U"},
			{Name: "joins", Text: "λv:(num → num → D → (num → num) → num). λd j:num. " +
				"    «fragment»(X(d), " +
				"        β(d), " +
				"        «left»(d, j), " +
				"        «right»(d, j), " +
				"        «sector»(d, j), " +
				"        v(suc(d), 2 * j), " +
				"        v(suc(d), 2 * j + 1), " +
				"        v(d, j))"},
			{Name: "far", Text: "λv:(num → num → D → (num → num) → num). λd j:num. " +
				"    «node»(L(d), X(d), u(d), «sector»(d, j), H(d), v(d, j))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			leaf := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀Q G:group_ops(num). " +
					"∀m:num. " +
					"∀s:(prod(num, num) → num → num). " +
					"∀I:prod(real, real). " +
					"∀a:(prod(num, num) → real). " +
					"∀f g:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"abelian_group_on(Q)",
					"finite(Q.carrier)",
					"«maps»(m, G, s)",
					"probe_limit_tempered(U, K, ν, p, C, λi:D. G, I, f)",
					"«same»(f, g) ∈ U",
					"«input»(m, s, I, a, g)",
				},
				Conclusion: "«node»(m, G, s, I, a, f)",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					Q, G *Expr[GroupOps[Nat]],
					m *Expr[Nat],
					s *Arrow2[Prod[Nat, Nat], Nat, Nat],
					I *Expr[Prod[Real, Real]],
					a *Arrow[Prod[Nat, Nat], Real],
					f, g *Arrow2[D, Fun[Nat, Nat], Nat],
					system, abelian, finite, maps, tempered, agree, input Fact,
				) {
					arg.Show(
						"The realized leaf carries the input profile",
						SplitConj(
							Case(
								"The realized reading is tempered",
								By(tempered)),
							Case(
								"Each projected reading admits the given tap",
								Derive(func(b *Argument) {
									w := b.FixAs[Prod[Nat, Nat]]("w")
									slot := b.Assume()
									ultra := b.Have(
										"The system has an ultrafilter",
										"ultra_on(U)",
										By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
									laws := ultrafilter.UltraOnDef.At(U)
									constant := b.Have(
										"A fixed fact holds at every index",
										"∀P:bool. P ⇒ {i:D | P} ∈ U",
										BySets(ultra, laws))
									source := b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. G")
									target := b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Q")
									reverse := b.Have(
										"The input agrees with the realized leaf",
										"«same»(g, f) ∈ U",
										By(agree))
									given := b.Have(
										"The input is tempered on the same sector",
										"probe_limit_tempered(U, K, ν, p, C, λi:D. G, I, g)",
										By(
											system,
											tempered,
											reverse,
											term_circuit.ProbeLimitTemperedCongruence.At(U, K, ν, p, C, source, I, f, g)))
									included := b.Have(
										"Projection preserves equality on every valid assignment",
										"«same»(f, g) ⊆ «same»(«read»(s, w, f), «read»(s, w, g))",
										BySets())
									projected := b.Have(
										"The projections agree on a large set",
										"«same»(«read»(s, w, f), «read»(s, w, g)) ∈ U",
										By(ultra, agree, included, laws))
									image := b.Have(
										"Projection sends any tempered reading to an argument in Q",
										Statement{Binders: "∀y:(D → (num → num) → num).",
											Hypotheses: []string{"probe_limit_tempered(U, K, ν, p, C, λi:D. G, I, y)"},
											Conclusion: "probe_limit_argument(U, C, λi:D. Q, λi:D. I, «read»(s, w, y))"},
										Derive(func(c *Argument) {
											y := c.FixAs[Fun2[D, Fun[Nat, Nat], Nat]]("y")
											valid := c.Assume()
											c.Show(
												"Apply the slot homomorphism at every index",
												By(
													ultra,
													constant,
													slot,
													maps.At(w),
													valid,
													term_circuit.ProbeLimitTemperedDef.At(U, K, ν, p, C, source, I, y),
													term_circuit.ProbeLimitArgumentImage.At(
														U, C, source, target, c.TermAs[Fun2[D, Nat, Nat]]("λi:D. s(w)"), I, y)))
										}))
									b.Show(
										"Transfer the tap from the given projection to the realized projection",
										By(
											tempered,
											image.At(f),
											given,
											image.At(g),
											system,
											constant,
											abelian,
											finite,
											projected,
											slot,
											input.At(w),
											term_circuit.ProbeLimitTemperedDef.At(U, K, ν, p, C, source, I, f),
											term_circuit.ProbeLimitDepthTapOn.At(U, K, ν, p, target, I, a.Apply(w)),
											probe_limit.ProbeLimitSuppliedCongruence.At(U, K, ν, p, target,
												b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"), C,
												b.TermAs[Fun[D, ConeProbe[A]]]("«tap»(I, a(w))"),
												b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«read»(s, w, g)"),
												b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«read»(s, w, f)"))))
								}))))
				})

			gate := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀Q:group_ops(num). " +
					"∀μ:(num → num → num). " +
					"∀m:num. " +
					"∀G F Z:group_ops(num). " +
					"∀s t v:(prod(num, num) → num → num). " +
					"∀φ:(num → num → num). " +
					"∀I J R:prod(real, real). " +
					"∀a b h:(prod(num, num) → real). " +
					"∀f g y:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"abelian_group_on(Q)",
					"finite(Q.carrier)",
					"gate_biadditive(Q, Q, Q, μ)",
					"«maps»(m, G, s)",
					"«maps»(m, F, t)",
					"«maps»(2 * m, Z, v)",
					"«edge»(m, G, F, Z, s, t, v, φ)",
					"«bounds»(m, I, J, R, a, b, h)",
					"«fragment»(Z, φ, I, J, R, f, g, y)",
					"«node»(m, G, s, I, a, f)",
					"«node»(m, F, t, J, b, g)",
				},
				Conclusion: "«node»(2 * m, Z, v, R, h, y)",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					Q *Expr[GroupOps[Nat]],
					μ *Arrow2[Nat, Nat, Nat],
					m *Expr[Nat],
					G, F, Z *Expr[GroupOps[Nat]],
					s, t, v *Arrow2[Prod[Nat, Nat], Nat, Nat],
					φ *Arrow2[Nat, Nat, Nat],
					I, J, R *Expr[Prod[Real, Real]],
					a, b, h *Arrow[Prod[Nat, Nat], Real],
					f, g, y *Arrow2[D, Fun[Nat, Nat], Nat],
					system, context, abelian, finite, targetGate Fact,
					firstMaps, secondMaps, outputMaps, edge, bounds, fragment, first, second Fact,
				) {
					source := arg.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Z")
					arg.Show(
						"The gate doubles the length and supplies the parent profile",
						SplitConj(
							Case(
								"The realized fragment gives a tempered parent",
								By(
									fragment,
									term_circuit.ProbeLimitFragmentDef.At(U, K, ν, p, C, source,
										arg.TermAs[Prod[Real, Real]]("sector_hull(I, J)"), R,
										arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. λx:(num → num). φ(f(i, x), g(i, x))"), y))),
							Case(
								"Collect the products routed to a fixed output slot",
								Derive(func(c *Argument) {
									w := c.FixAs[Prod[Nat, Nat]]("w")
									slot := c.Assume()
									gateData := c.Conjuncts(
										edge,
										"The source gate lands in Z",
										"The pair products resolve every output slot")
									order := c.Conjuncts(
										bounds,
										"R lies between the two sectors",
										"Every routed product covers its target depth")
									left := c.Conjuncts(
										first,
										"The first reading is tempered",
										"Its slots supply the first profile")
									right := c.Conjuncts(
										second,
										"The second reading is tempered",
										"Its slots supply the second profile")
									d, coordinates := c.UnpackAs[Fun2[Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat]](gateData[1], "d")
									products := c.Conjuncts(
										coordinates,
										"Each pair projects Z into Q",
										"Projection commutes with the gate",
										"A slot sums its fibre")
									slots := c.TermAs[Set[Prod[Nat, Nat]]]("slot_positions(m)")
									pairs := c.TermAs[Set[Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]]("«pairs»(m)")
									fibre := c.TermAs[Set[Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]]("«fibre»(m, w)")
									finitePairs := c.Have(
										"The two finite lists give finitely many pairs",
										"finite(«pairs»(m))",
										By(RawSlotRouting.At(m), finite_set.FiniteProduct.At(slots, slots)))
									subset := c.Have(
										"Only pairs of input slots enter the fibre",
										"«fibre»(m, w) ⊆ «pairs»(m)",
										BySets())
									finiteFibre := c.Have(
										"The fibre is finite",
										"finite(«fibre»(m, w))",
										By(finitePairs, subset, finite_set.FiniteSubset.At(fibre, pairs)))
									formula := c.Have(
										"Read the slot as the sum of its pair coordinates",
										"∀z:num. z ∈ Z.carrier ⇒ v(w, z) = module_sum(Q.mul, Q.one, «fibre»(m, w), d(z))",
										Derive(func(c *Argument) {
											z := c.FixAs[Nat]("z")
											inZ := c.Assume()
											c.Show(
												"Use the slot formula on Z",
												By(inZ, slot, products[2].At(z, w)))
										}))
									components := c.Have(
										"Each pair in the fibre has supplied inputs and meets the bound for w",
										Statement{
											Binders:    "∀e:prod(prod(num, num), prod(num, num)).",
											Hypotheses: []string{"e ∈ «fibre»(m, w)"},
											Conclusion: "group_homomorphism(G, Q, s(fst(e))) ∧ " +
												"group_homomorphism(F, Q, t(snd(e))) ∧ " +
												"group_homomorphism(Z, Q, λz:num. d(z, e)) ∧ " +
												"(∀x k:num. x ∈ G.carrier ∧ k ∈ F.carrier ⇒ d(φ(x, k), e) = μ(s(fst(e), x), t(snd(e), k))) ∧ " +
												"h(w) ≤ gate_equilibrium_depth(I, J, R, a(fst(e)), b(snd(e))) ∧ " +
												"«supplied»(I, a(fst(e)), «read»(s, fst(e), f)) ∧ " +
												"«supplied»(J, b(snd(e)), «read»(t, snd(e), g))"},
										Derive(func(c *Argument) {
											e := c.FixAs[Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]("e")
											routed := c.Conjuncts(
												c.Assume(),
												"The pair belongs to the product",
												"The pair is routed to w")
											positions := c.Have(
												"Both coordinates are input slots",
												"fst(e) ∈ slot_positions(m) ∧ snd(e) ∈ slot_positions(m)",
												By(routed[0], set_product.InCrossProjections.At(slots, slots, e)))
											i := c.TermAs[Prod[Nat, Nat]]("fst(e)")
											j := c.TermAs[Prod[Nat, Nat]]("snd(e)")
											c.Show(
												"Read the two child profiles at these coordinates",
												By(
													routed[0],
													positions,
													firstMaps.At(i),
													secondMaps.At(j),
													products[0].At(e),
													products[1],
													routed[1],
													order[1].At(e),
													left[1].At(i),
													right[1].At(j)))
										}))
									c.Show(
										"The common lower bound supplies the sum over the fibre",
										By(
											system,
											context,
											finiteFibre,
											abelian,
											finite,
											gateData[0],
											targetGate,
											left[0],
											right[0],
											order[0],
											fragment,
											slot,
											outputMaps.At(w),
											formula,
											components,
											term_circuit.ProbeLimitTemperedDef.At(
												U, K, ν, p, C, c.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. G"), I, f),
											term_circuit.ProbeLimitTemperedDef.At(
												U, K, ν, p, C, c.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. F"), J, g),
											RawSlotTemperature.At(U, K, ν, p, C, fibre, G, F, Z, Q, φ, μ,
												c.TermAs[Fun2[Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat, Nat]](
													"λe:prod(prod(num, num), prod(num, num)). s(fst(e))"),
												c.TermAs[Fun2[Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat, Nat]](
													"λe:prod(prod(num, num), prod(num, num)). t(snd(e))"),
												d, c.TermAs[Fun[Nat, Nat]]("v(w)"), I, J, R, f, g, y,
												c.TermAs[Fun[Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Real]](
													"λe:prod(prod(num, num), prod(num, num)). a(fst(e))"),
												c.TermAs[Fun[Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Real]](
													"λe:prod(prod(num, num), prod(num, num)). b(snd(e))"),
												h.Apply(w))))
								}))))
				})

			farTree := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀η:real. " +
					"∀n:num. " +
					"∀X:(num → group_ops(num)). " +
					"∀β:(num → num → num → num). " +
					"∀l:(num → D → (num → num) → num). " +
					"∀L:(num → num). " +
					"∀Q:group_ops(num). " +
					"∀μ:(num → num → num). " +
					"∀u:(num → prod(num, num) → num → num). " +
					"∀H:(num → prod(num, num) → real). " +
					"∀v:(num → num → D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"abelian_group_on(Q)",
					"finite(Q.carrier)",
					"gate_biadditive(Q, Q, Q, μ)",
					"∀d:num. d < n ⇒ L(d) = 2 * L(suc(d))",
					"∀d:num. d ≤ n ⇒ «level»(d)",
					"∀d:num. d < n ⇒ «link»(d)",
					"∀d j:num. d < n ∧ j < 2 ^ d ⇒ «depths»(d, j)",
					"∀j:num. j < 2 ^ n ⇒ «leaves»(j)",
					"∀j:num. j < 2 ^ n ⇒ «readings»(v, j)",
					"∀d j:num. d < n ∧ j < 2 ^ d ⇒ «joins»(v, d, j)",
				},
				Conclusion: "∀h d j:num. d + h = n ∧ j < 2 ^ d ⇒ «far»(v, d, j)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					η *Expr[Real],
					n *Expr[Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					β *Expr[Fun3[Nat, Nat, Nat, Nat]],
					l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					L *Arrow[Nat, Nat],
					Q *Expr[GroupOps[Nat]],
					μ *Arrow2[Nat, Nat, Nat],
					u *Expr[Fun3[Nat, Prod[Nat, Nat], Nat, Nat]],
					H *Arrow[Nat, Fun[Prod[Nat, Nat], Real]],
					v *Arrow2[Nat, Nat, Fun2[D, Fun[Nat, Nat], Nat]],
					system, context, abelian, finite, targetGate Fact,
					lengths, maps, edges, bounds, inputs, readings, joins Fact,
				) {
					a.Induct("h")
					a.Base(
						"At height zero each far reading agrees with the corresponding input",
						func(b *Argument) {
							b.FixAs[Nat]("d")
							j := b.FixAs[Nat]("j")
							position := b.Assume()
							atLeaf := b.Have(
								"The position is at the last level",
								"d = n ∧ n ≤ n ∧ j < 2 ^ n",
								ByArith(position))
							indices := b.Conjuncts(
								atLeaf,
								"The level is n",
								"The slot maps are defined there",
								"The position is a leaf index")
							b.Show(
								"Transfer the profile at depth n from input j + 1",
								indices[0].Rw(),
								By(
									system,
									abelian,
									finite,
									indices[1],
									indices[2],
									maps.At(n),
									readings.At(j),
									inputs.At(j),
									At(leaf, U, K, ν, p, C, Q, X.Apply(n), L.Apply(n),
										b.TermAs[Fun2[Prod[Nat, Nat], Nat, Nat]]("u(n)"),
										b.TermAs[Prod[Real, Real]]("«sector»(n, j)"),
										H.Apply(n), v.Apply(n, j),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(j + 1)"))))
						})
					a.Step(
						"Join the two subtrees of height h",
						func(b *Argument, previous Fact) {
							d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
							position := b.Assume()
							indices := b.Have(
								"Both children lie at the next level with height h",
								"d < n ∧ d ≤ n ∧ suc(d) ≤ n ∧ suc(d) + h = n ∧ 2 * j < 2 ^ suc(d) ∧ 2 * j + 1 < 2 ^ suc(d)",
								ByArith(position, nat_arith.PowTwoSuc.At(d)))
							length := b.Have(
								"The parent has twice the length of each child",
								"L(d) = 2 * L(suc(d))",
								By(indices, lengths.At(d)))
							parentMaps := b.Have(
								"The parent projections cover the doubled length",
								"«maps»(2 * L(suc(d)), X(d), u(d))",
								length.RwRev(),
								By(indices, maps.At(d)))
							below := b.TermAs[Nat]("suc(d)")
							i := b.TermAs[Nat]("2 * j")
							k := b.TermAs[Nat]("2 * j + 1")
							children := b.Have(
								"The two child readings carry the profile at their common level",
								"«far»(v, suc(d), 2 * j) ∧ «far»(v, suc(d), 2 * j + 1)",
								By(indices, previous.At(below, i), previous.At(below, k)))
							childMaps := b.Have(
								"Both children use the same slot homomorphisms",
								"«level»(suc(d))",
								By(indices, maps.At(below)))
							slotMaps := b.TermAs[Fun2[Prod[Nat, Nat], Nat, Nat]]("u(suc(d))")
							b.Show(
								"The gate at position j supplies the profile at depth d",
								length.Rw(),
								By(
									system,
									context,
									abelian,
									finite,
									targetGate,
									position,
									indices,
									childMaps,
									parentMaps,
									edges.At(d),
									bounds.At(d, j),
									joins.At(d, j),
									children,
									At(
										gate,
										U,
										K,
										ν,
										p,
										C,
										Q,
										μ,
										L.Apply(below),
										X.Apply(below),
										X.Apply(below),
										X.Apply(d),
										slotMaps,
										slotMaps,
										b.TermAs[Fun2[Prod[Nat, Nat], Nat, Nat]]("u(d)"),
										b.TermAs[Fun2[Nat, Nat, Nat]]("β(d)"),
										b.TermAs[Prod[Real, Real]]("«left»(d, j)"),
										b.TermAs[Prod[Real, Real]]("«right»(d, j)"),
										b.TermAs[Prod[Real, Real]]("«sector»(d, j)"),
										H.Apply(below),
										H.Apply(below),
										H.Apply(d),
										v.Apply(below, i),
										v.Apply(below, k),
										v.Apply(d, j))))
						})
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					η *Expr[Real],
					n *Expr[Nat],
					B, Y *Expr[GroupOps[Nat]],
					X *Arrow[Nat, GroupOps[Nat]],
					γ *Arrow2[Nat, Nat, Nat],
					β *Expr[Fun3[Nat, Nat, Nat, Nat]],
					l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
					L *Arrow[Nat, Nat],
					Q *Expr[GroupOps[Nat]],
					μ *Arrow2[Nat, Nat, Nat],
					b, c *Arrow2[Prod[Nat, Nat], Nat, Nat],
					u *Expr[Fun3[Nat, Prod[Nat, Nat], Nat, Nat]],
					H *Arrow[Nat, Fun[Prod[Nat, Nat], Real]],
					T *Arrow[Prod[Nat, Nat], Real],
					system, context, realized, abelian, finite, targetGate, lengths Fact,
					nearMaps, rootMaps, maps, rootEdge, edges, rootBounds, bounds, nearInput, inputs Fact,
				) {
					f, v, tree := a.Unpack2As[Fun2[D, Fun[Nat, Nat], Nat], Fun2[Nat, Nat, Fun2[D, Fun[Nat, Nat], Nat]]](
						GroupPremises(system, realized, GateTreeReadings.At(U, K, ν, p, C, η, n, B, Y, X, γ, β, l, r)),
						"f",
						"v")
					readings := a.Conjuncts(
						tree,
						"The near leaf is tempered",
						"It agrees with input zero",
						"The far leaves agree with the remaining inputs and are tempered",
						"The far gates have their prescribed fragments",
						"The root joins the near leaf to the far subtree")
					zero := ctx.Nat(0)
					start := a.Have(
						"The far root has height n at position zero",
						"0 + n = n ∧ 0 < 2 ^ 0 ∧ 0 ≤ n",
						ByArith())
					far := a.Have(
						"The far subtree supplies the profile at level zero",
						"«far»(v, 0, 0)",
						By(
							system,
							context,
							abelian,
							finite,
							targetGate,
							lengths,
							maps,
							edges,
							bounds,
							inputs,
							readings[2],
							readings[3],
							start,
							At(farTree, U, K, ν, p, C, η, n, X, β, l, L, Q, μ, u, H, v, n, zero, zero)))
					near := a.TermAs[Prod[Real, Real]]("«near»")
					profile := H.Apply(zero)
					first := a.Have(
						"The near reading supplies the same profile",
						"«node»(L(0), B, b, «near», H(0), f)",
						By(
							system,
							abelian,
							finite,
							nearMaps,
							readings[0],
							readings[1],
							nearInput,
							At(
								leaf,
								U,
								K,
								ν,
								p,
								C,
								Q,
								B,
								L.Apply(zero),
								b,
								near,
								profile,
								f,
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(0)"))))
					a.Show(
						"Join the two level zero profiles to supply T at the root",
						By(
							system,
							context,
							abelian,
							finite,
							targetGate,
							nearMaps,
							start,
							maps.At(zero),
							rootMaps,
							rootEdge,
							rootBounds,
							readings[4],
							first,
							far,
							At(gate, U, K, ν, p, C, Q, μ, L.Apply(zero), B, X.Apply(zero), Y, b,
								a.TermAs[Fun2[Prod[Nat, Nat], Nat, Nat]]("u(0)"), c, γ, near,
								a.TermAs[Prod[Real, Real]]("«sector»(0, 0)"),
								a.TermAs[Prod[Real, Real]]("root_sector(η)"),
								profile, profile, T, f, a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("v(0, 0)"),
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(«root»)"))))
				})
		}),
})}
