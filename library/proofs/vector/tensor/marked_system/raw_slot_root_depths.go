package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotRootDepths supplies the root readings at signed depths determined by
// the height of the tree. Each gate halves the gain for a positive slope,
// keeps the unit gain for a negative slope and adds twice the share error.
var RawSlotRootDepths = rawSlotRootDepthsThm{family.Add(registry.ProofEntry{
	Name: "RawSlotRootDepths",
	Key:  "prop_74844ddd07f3fd0f",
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
			"∀M ε z:real.",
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
			"&1 ≤ M",
			"&0 ≤ ε",
			"∀d:num. d ≤ n ⇒ 0 < L(d)",
			"«shares»(«near», «sector»(0, 0), root_sector(η))",
			"∀d j:num. d < n ∧ j < 2 ^ d ⇒ «shares»(«left»(d, j), «right»(d, j), «sector»(d, j))",
			"«input»(L(0), b, «near», «initial»(L(0)), l(0))",
			"∀j:num. j < 2 ^ n ⇒ «input»(L(n), u(n), «sector»(n, j), «initial»(L(n)), l(j + 1))",
		},
		Conclusion: "«outputs»(2 * L(0), c, root_sector(η), «T», r(«root»))",
		Abbrev: Abbrev{
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "λl:num. set_cross(slot_positions(l), slot_positions(l))"},
			{Name: "fibre", Text: "λl:num. λw:prod(num, num). " +
				"    {e:prod(prod(num, num), prod(num, num)) | e ∈ «pairs»(l) ∧ «route»(e) = w}"},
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
				"            e ∈ «pairs»(m) ⇒ group_homomorphism(Z, Q, λg:num. d(g, e))) ∧ " +
				"        (∀x y:num. ∀e:prod(prod(num, num), prod(num, num)). " +
				"            x ∈ G.carrier ∧ y ∈ F.carrier ∧ e ∈ «pairs»(m) ⇒ " +
				"            d(φ(x, y), e) = μ(s(fst(e), x), t(snd(e), y))) ∧ " +
				"        (∀g:num. ∀k:prod(num, num). " +
				"            g ∈ Z.carrier ∧ k ∈ slot_positions(2 * m) ⇒ " +
				"            v(k, g) = module_sum(Q.mul, Q.one, «fibre»(m, k), d(g))))"},
			{Name: "bounds", Text: "λm:num. λI J R:prod(real, real). λa b h:(prod(num, num) → real). " +
				"    sector_between(I, R, J) ∧ " +
				"    (∀e:prod(prod(num, num), prod(num, num)). " +
				"        e ∈ «pairs»(m) ⇒ h(«route»(e)) ≤ gate_equilibrium_depth(I, J, R, a(fst(e)), b(snd(e))))"},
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
			{Name: "shares", Text: "λI J O:prod(real, real). " +
				"    fst(I) ≤ snd(I) ∧ " +
				"    fst(J) ≤ snd(J) ∧ " +
				"    sector_between(I, O, J) ∧ " +
				"    |gate_share(I, J, O) - &1 / &2| ≤ ε ∧ " +
				"    |gate_share(J, I, O) - &1 / &2| ≤ ε"},
			{Name: "Δ", Text: "λs:num. &1 / (&(2 ^ s) * M)"},
			{Name: "loss", Text: "λs:num. &2 * &s * ε"},
			{Name: "depth", Text: "λm:num. λδ h:real. λw:prod(num, num). " +
				"    (COND(snd(w) = 0, &0, COND(z < &0, &1, δ)) - &fst(w) / &m) * z - h * |z|"},
			{Name: "initial", Text: "λm:num. «depth»(m, &1 / M, &0)"},
			{Name: "profile", Text: "λm s:num. «depth»(m, «Δ»(s), «loss»(s))"},
			{Name: "H", Text: "λd:num. «profile»(L(d), n - d)"},
			{Name: "T", Text: "«profile»(2 * L(0), n + 1)"},
			{Name: "depths", Text: "λd j:num. " +
				"    «bounds»(L(suc(d)), " +
				"        «left»(d, j), " +
				"        «right»(d, j), " +
				"        «sector»(d, j), " +
				"        «H»(suc(d)), " +
				"        «H»(suc(d)), " +
				"        «H»(d))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			gainBounds := ctx.Lemma(Statement{
				Binders:    "∀M:real. ∀s:num.",
				Hypotheses: []string{"&1 ≤ M"},
				Conclusion: "&0 ≤ «Δ»(s) ∧ «Δ»(s) ≤ &1 / M ∧ &1 / M ≤ &1",
			}, func(a *Argument, M *Expr[Real], s *Expr[Nat], scale Fact) {
				power := a.Have(
					"Every dyadic factor is at least one",
					"&1 ≤ &(2 ^ s)",
					ByArith(nat_order.LessThanPowTwoSelf.At(s)))
				a.Show(
					"Dividing by this factor only decreases the initial gain",
					ByArith(scale, power))
			})

			degree := ctx.Lemma(Statement{
				Binders:    "∀m:num. ∀q:prod(num, num).",
				Hypotheses: []string{"q ∈ slot_positions(m)"},
				Conclusion: "fst(q) ≤ m",
			}, func(a *Argument, m *Expr[Nat], q *Expr[Prod[Nat, Nat]], active Fact) {
				tags := a.Have(
					"The lift degrees stop before the endpoint and the remainder degrees include it",
					"∀i t:num. (i, t) ∈ slot_positions(m) ⇔ i < m ∧ t = 0 ∨ i ≤ m ∧ t = 1",
					Simp(Fwd(SlotPositionsDef)),
					BySets(pairs.PairEq))
				a.Show(
					"Both intervals bound the first coordinate by m",
					ByArith(active, tags.At(a.TermAs[Nat]("fst(q)"), a.TermAs[Nat]("snd(q)")), pairs.PairEta.At(q)))
			})

			gate := ctx.Lemma(Statement{
				Binders: "∀M ε z:real. ∀m k s t:num. ∀I J O:prod(real, real).",
				Hypotheses: []string{
					"&1 ≤ M",
					"&0 ≤ ε",
					"0 < m",
					"k = 2 * m",
					"t = s + 1",
					"«shares»(I, J, O)",
				},
				Conclusion: "«bounds»(m, I, J, O, «profile»(m, s), «profile»(m, s), «profile»(k, t))",
			}, func(
				a *Argument,
				M, ε, z *Expr[Real],
				m, k, s, t *Expr[Nat],
				I, J, O *Expr[Prod[Real, Real]],
				scale, loss, positive, double, height, shares Fact,
			) {
				geometry := a.Conjuncts(
					shares,
					"The first sector has ordered endpoints",
					"The second sector has ordered endpoints",
					"The parent lies between the children",
					"The first share is within ε of half",
					"The second share is within ε of half")
				a.Show(
					"The parent profile is admissible for this gate",
					SplitConj(
						Case(
							"The sectors occur in the required order",
							By(geometry[2])),
						Case(
							"Every routed pair meets the equilibrium bound",
							Derive(func(b *Argument) {
								e := b.FixAs[Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]("e")
								active := b.Assume()
								lower := b.Have(
									"Both shares are at least half minus ε",
									"&1 / &2 - ε ≤ gate_share(I, J, O) ∧ &1 / &2 - ε ≤ gate_share(J, I, O)",
									ByArith(geometry[3], geometry[4]))
								gains := b.Have(
									"The child gain lies in the unit interval",
									"&0 ≤ «Δ»(s) ∧ «Δ»(s) ≤ &1",
									ByArith(scale, At(gainBounds, M, s)))
								left := b.TermAs[Prod[Nat, Nat]]("fst(e)")
								right := b.TermAs[Prod[Nat, Nat]]("snd(e)")
								slots := b.TermAs[Set[Prod[Nat, Nat]]]("slot_positions(m)")
								degrees := b.Have(
									"The two input degrees are bounded by the child length",
									"fst(fst(e)) ≤ m ∧ fst(snd(e)) ≤ m",
									By(
										active,
										set_product.InCrossProjections.At(slots, slots, e),
										At(degree, m, left),
										At(degree, m, right)))
								update := b.Have(
									"At the next height the gain halves and the error increases by twice ε",
									"«Δ»(t) = «Δ»(s) / &2 ∧ «loss»(t) = «loss»(s) + &2 * ε",
									ByArith(height, scale, nat_arith.PowTwoSuc.At(s)))
								b.Show(
									"Apply the signed depth estimate at the two child slots",
									By(
										geometry[0],
										geometry[1],
										geometry[2],
										lower,
										loss,
										gains,
										positive,
										degrees,
										double,
										update,
										RawSlotDepthStep.At(
											I, J, O, ε, z, b.TermAs[Real]("«loss»(s)"), b.TermAs[Real]("«Δ»(s)"), m, left, right)))
							}))))
			})

			lowerNear := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀B Q:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀f:(D → (num → num) → num). " +
					"∀b:(prod(num, num) → num → num). " +
					"∀m s:num. " +
					"∀M ε z:real.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"abelian_group_on(Q)",
					"finite(Q.carrier)",
					"probe_limit_tempered(U, K, ν, p, C, λi:D. B, I, f)",
					"«maps»(m, B, b)",
					"«input»(m, b, I, «initial»(m), f)",
					"&1 ≤ M",
					"&0 ≤ ε",
				},
				Conclusion: "«input»(m, b, I, «profile»(m, s), f)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					B, Q *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					f *Arrow2[D, Fun[Nat, Nat], Nat],
					b *Arrow2[Prod[Nat, Nat], Nat, Nat],
					m, s *Expr[Nat],
					M, ε, z *Expr[Real],
					system, context, abelian, finite, tempered, maps, inputs, scale, loss Fact,
				) {
					k := a.FixAs[Prod[Nat, Nat]]("k")
					slot := a.Assume()
					shallower := a.Have(
						"For negative z the gain stays fixed. Otherwise the "+
							"gain can only decrease, and the error is nonnegative",
						"«profile»(m, s, k) ≤ «initial»(m, k)",
						ByArith(loss, scale, At(gainBounds, M, s)))
					ultra := a.Have(
						"The system has an ultrafilter",
						"ultra_on(U)",
						By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
					constant := a.Have(
						"A fixed fact holds at every index",
						"∀P:bool. P ⇒ {i:D | P} ∈ U",
						BySets(ultra, ultrafilter.UltraOnDef.At(U)))
					source := a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. B")
					target := a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Q")
					projected := a.Have(
						"The tempered leaf has positive sector width and the slot map gives an argument in Q",
						"fst(I) < snd(I) ∧ probe_limit_argument(U, C, λi:D. Q, λi:D. I, «read»(b, k, f))",
						By(
							ultra,
							constant,
							slot,
							maps.At(k),
							tempered,
							term_circuit.ProbeLimitTemperedDef.At(U, K, ν, p, C, source, I, f),
							term_circuit.ProbeLimitArgumentImage.At(
								U, C, source, target, a.TermAs[Fun2[D, Nat, Nat]]("λi:D. b(k)"), I, f)))
					a.Show(
						"The original tap supplies this shallower depth on the same reading",
						By(
							system,
							context,
							constant,
							abelian,
							finite,
							shallower,
							projected,
							slot,
							inputs.At(k),
							probe_limit.ProbeLimitTapShallower.At(
								U,
								K,
								ν,
								p,
								C,
								target,
								a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«read»(b, k, f)"),
								a.TermAs[Real]("«profile»(m, s, k)"),
								a.TermAs[Real]("«initial»(m, k)"))))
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
					M, ε, z *Expr[Real],
					system, context, realized, abelian, finite, targetGate, lengths Fact,
					nearMaps, rootMaps, maps, rootEdge, edges, scale, loss, positive Fact,
					rootShares, shares, nearInput, farInputs Fact,
				) {
					tempered := a.Have(
						"Realization includes the tempered input at leaf zero",
						"probe_limit_tempered(U, K, ν, p, C, λi:D. B, «near», l(0))",
						Derive(func(arg *Argument) {
							tree := arg.Simplified(
								realized,
								Fwd(TreeGateDef),
								Fwd(term_circuit.TermRealizedDef),
								Fwd(LeafSectorDef))
							arg.Show(
								"The left child of the root is the near leaf",
								By(tree))
						}))
					zero := ctx.Nat(0)
					near := a.TermAs[Prod[Real, Real]]("«near»")
					height := a.TermAs[Nat]("n - 0")
					first := a.Have(
						"Lower the near input to the profile of the far subtree at level zero",
						"«input»(L(0), b, «near», «H»(0), l(0))",
						By(
							system,
							context,
							abelian,
							finite,
							tempered,
							nearMaps,
							nearInput,
							scale,
							loss,
							At(
								lowerNear,
								U,
								K,
								ν,
								p,
								C,
								B,
								Q,
								near,
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(0)"),
								b,
								L.Apply(zero),
								height,
								M,
								ε,
								z)))
					initial := a.Have(
						"At height zero the gain is the initial gain and the loss vanishes",
						"«Δ»(n - n) = &1 / M ∧ «loss»(n - n) = &0",
						ByArith(scale))
					leaves := a.Have(
						"All far inputs already carry the profile at level n",
						"∀j:num. j < 2 ^ n ⇒ «input»(L(n), u(n), «sector»(n, j), «H»(n), l(j + 1))",
						By(farInputs, initial))
					rootHeight := a.Have(
						"Joining the two branches adds one level above the far tree",
						"0 ≤ n ∧ n + 1 = n - 0 + 1",
						ByArith())
					root := a.Have(
						"The root admits the profile of height n + 1",
						"«bounds»(L(0), «near», «sector»(0, 0), root_sector(η), «H»(0), «H»(0), «T»)",
						By(
							scale,
							loss,
							rootHeight,
							positive.At(zero),
							rootShares,
							At(gate, M, ε, z, L.Apply(zero), a.TermAs[Nat]("2 * L(0)"), height, a.TermAs[Nat]("n + 1"),
								near, a.TermAs[Prod[Real, Real]]("«sector»(0, 0)"), a.TermAs[Prod[Real, Real]]("root_sector(η)"))))
					internal := a.Have(
						"Every far gate carries the child profile to the profile one level higher",
						"∀d j:num. d < n ∧ j < 2 ^ d ⇒ «depths»(d, j)",
						Derive(func(arg *Argument) {
							d, j := arg.FixAs[Nat]("d"), arg.FixAs[Nat]("j")
							position := arg.Assume()
							next := arg.Have(
								"The children lie in the tree with one less gate below them",
								"suc(d) ≤ n ∧ n - d = n - suc(d) + 1",
								ByArith(position))
							child := arg.TermAs[Nat]("suc(d)")
							arg.Show(
								"The length doubles at the parent while its height increases by one",
								By(
									scale,
									loss,
									position,
									next,
									positive.At(child),
									lengths.At(d),
									shares.At(d, j),
									At(
										gate,
										M,
										ε,
										z,
										L.Apply(child),
										L.Apply(d),
										arg.TermAs[Nat]("n - suc(d)"),
										arg.TermAs[Nat]("n - d"),
										arg.TermAs[Prod[Real, Real]]("«left»(d, j)"),
										arg.TermAs[Prod[Real, Real]]("«right»(d, j)"),
										arg.TermAs[Prod[Real, Real]]("«sector»(d, j)"))))
						}))
					a.Show(
						"Propagate the signed profiles through the realized tree",
						By(
							system,
							context,
							realized,
							abelian,
							finite,
							targetGate,
							lengths,
							nearMaps,
							rootMaps,
							maps,
							rootEdge,
							edges,
							root,
							internal,
							first,
							leaves,
							At(
								RawSlotTreeTemperature.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
								U,
								K,
								ν,
								p,
								C,
								η,
								n,
								B,
								Y,
								X,
								γ,
								β,
								l,
								r,
								L,
								Q,
								μ,
								b,
								c,
								u,
								a.TermAs[Fun2[Nat, Prod[Nat, Nat], Real]]("«H»"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("«T»"))))
				})
		}),
})}
