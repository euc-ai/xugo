package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotRefinement builds a single tree with free leaf slots. Its totals
// project to the quotient product and its leading coefficients to field
// convolution. The same tree transports signed depths from leaves to root.
var RawSlotRefinement = rawSlotRefinementThm{family.Add(registry.ProofEntry{
	Name: "RawSlotRefinement",
	Key:  "prop_a6d06246b87afec5",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀η ε M:real. " +
			"∀n:num. " +
			"∀L:(num → num). " +
			"∀Q:group_ops(num). " +
			"∀A₁:(num → group_ops(num)). " +
			"∀F:field_ops(num). " +
			"∀β π:(num → num → num). " +
			"∀V:(num → group_ops(num)). " +
			"∀ψ γ:(num → num → num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"finite(Q.carrier)",
			"abelian_group_on(Q)",
			"gate_biadditive(Q, Q, Q, β)",
			"slot_grades(L(0), Q, β, A₁, F, π)",
			"slot_codes(L(0), F, V, ψ, γ)",
			"&1 ≤ M",
			"slot_tree(η, ε, n, L)",
		},
		Conclusion: "∃G:(num → group_ops(num)). " +
			"∃b:(num → prod(num, num) → num → num). " +
			"∃σ φ:(num → num → num). " +
			"∃T:gate_term(D). " +
			"∃Z:group_ops(num). " +
			"∃u:(prod(num, num) → num → num). " +
			"∃ω ρ:(num → num). " +
			"    (∀k:num. " +
			"        k < 2 ^ n + 1 ⇒ " +
			"        «level»(«length»(k), G(k), b(k), σ(k), φ(k)) ∧ «free»(«length»(k), G(k), b(k))) ∧ " +
			"    «level»(2 * L(0), Z, u, ω, ρ) ∧ " +
			"    «formed»(λk:num. λi:D. G(k), T) ∧ " +
			"    term_group(λk:num. λi:D. G(k), T) = (λi:D. Z) ∧ " +
			"    term_sector(leaf_sector(η, n), T) = root_sector(η) ∧ " +
			"    «formed»(λk:num. λi:D. Q, «quotient») ∧ " +
			"    «formed»(«fieldLeaves», «fieldTree») ∧ " +
			"    (∀C:(D → cone_context(A)). " +
			"    ∀l:(num → D → (num → num) → num). " +
			"    ∀r:(gate_term(D) → D → (num → num) → num). " +
			"        probe_limit_context(U, K, ν, C) ∧ «realized»(C, λk:num. λi:D. G(k), l, r, T) ⇒ " +
			"        «compare»(C, l, r(T), λk:num. λi:D. Q, «quotient», σ, Q, ω) ∧ " +
			"        «compare»(C, l, r(T), «fieldLeaves», «fieldTree», φ, V(2 * L(0)), ρ) ∧ " +
			"        (∀z:real. " +
			"            (∀k:num. " +
			"                k < 2 ^ n + 1 ⇒ «input»(C, z, «length»(k), b(k), leaf_sector(η, n, k), l(k))) ⇒ " +
			"            «outputs»(C, z, u, r(T))))",
		Abbrev: Abbrev{
			{Name: "total", Text: "λn:num. λs:(prod(num, num) → num → num). λx:num. " +
				"    module_sum(Q.mul, Q.one, slot_positions(n), λw:prod(num, num). s(w, x))"},
			{Name: "node", Text: "λn:num. " +
				"λW:group_ops(num). " +
				"λδ:(num → num → num). " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λτ θ:(num → num). " +
				"    abelian_group_on(G) ∧ " +
				"    finite(G.carrier) ∧ " +
				"    (∀w:prod(num, num). " +
				"        w ∈ slot_positions(n) ⇒ " +
				"        group_homomorphism(G, A₁(fst(w)), s(w)) ∧ group_homomorphism(G, Q, s(w))) ∧ " +
				"    group_homomorphism(G, Q, τ) ∧ " +
				"    (∀x:num. x ∈ G.carrier ⇒ τ(x) = «total»(n, s, x)) ∧ " +
				"    group_homomorphism(G, W, θ) ∧ " +
				"    (∀x i:num. x ∈ G.carrier ∧ i < n ⇒ δ(θ(x), i) = π(i, s((i, 0), x)))"},
			{Name: "level", Text: "λl:num. " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λτ θ:(num → num). " +
				"    «node»(l, V(l), ψ(l), G, s, τ, θ)"},
			{Name: "free", Text: "λl:num. λG:group_ops(num). λs:(prod(num, num) → num → num). " +
				"    raw_slot_coding(l, A₁, G, λx i:num. s((i, 0), x), λx i:num. s((i, 1), x))"},
			{Name: "near", Text: "gate_child(η, root_sector(η), 0)"},
			{Name: "sector", Text: "λd j:num. far_sector(η, d, j)"},
			{Name: "length", Text: "λk:num. COND(k = 0, L(0), L(n))"},
			{Name: "leaves", Text: "{k:num | k < 2 ^ n + 1}"},
			{Name: "tree", Text: "λh:(num → num → num). " +
				"λY:group_ops(num). " +
				"λg:(num → num → num → num). " +
				"λX:(num → group_ops(num)). " +
				"    tree_gate⟨D:D⟩(η, n, h, Y, λa j:num. g(a), λa j:num. X(a))"},
			{Name: "quotient", Text: "«tree»(β, Q, λa:num. β, λa:num. Q)"},
			{Name: "vectors", Text: "λa:num. V(L(a))"},
			{Name: "convolve", Text: "λa:num. γ(L(suc(a)))"},
			{Name: "fieldTree", Text: "«tree»(γ(L(0)), V(2 * L(0)), «convolve», «vectors»)"},
			{Name: "fieldLeaves", Text: "λk:num. λi:D. V(«length»(k))"},
			{Name: "formed", Text: "λW:(num → D → group_ops(num)). λT:gate_term(D). " +
				"    term_formed(U, W, leaf_sector(η, n), «leaves», T)"},
			{Name: "realized", Text: "λC:(D → cone_context(A)). " +
				"λW:(num → D → group_ops(num)). " +
				"λl:(num → D → (num → num) → num). " +
				"λr:(gate_term(D) → D → (num → num) → num). " +
				"    term_realized(U, K, ν, p, C, W, leaf_sector(η, n), l, r)"},
			{Name: "same", Text: "λC:(D → cone_context(A)). λg f:(D → (num → num) → num). " +
				"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)}"},
			{Name: "image", Text: "λψ:(num → num). λf:(D → (num → num) → num). λi:D. λx:(num → num). " +
				"    ψ(f(i, x))"},
			{Name: "output", Text: "λC:(D → cone_context(A)). " +
				"λG:group_ops(num). " +
				"λf g:(D → (num → num) → num). " +
				"    probe_limit_argument(U, C, λi:D. G, λi:D. root_sector(η), f) ∧ " +
				"    (∀h:real. probe_limit_congruent(U, K, ν, p, C, λi:D. G, root_sector(η), f, g, h))"},
			{Name: "compare", Text: "λC:(D → cone_context(A)). " +
				"λl:(num → D → (num → num) → num). " +
				"λr:(D → (num → num) → num). " +
				"λW:(num → D → group_ops(num)). " +
				"λT:gate_term(D). " +
				"λσ:(num → num → num). " +
				"λZ:group_ops(num). " +
				"λω:(num → num). " +
				"∀l₁:(num → D → (num → num) → num). " +
				"∀r₁:(gate_term(D) → D → (num → num) → num). " +
				"    «realized»(C, W, l₁, r₁, T) ∧ " +
				"    (∀k:num. k < 2 ^ n + 1 ⇒ «same»(C, «image»(σ(k), l(k)), l₁(k)) ∈ U) ⇒ " +
				"    «output»(C, Z, «image»(ω, r), r₁(T))"},
			{Name: "read", Text: "λs:(prod(num, num) → num → num). " +
				"λw:prod(num, num). " +
				"λf:(D → (num → num) → num). " +
				"λi:D. " +
				"λx:(num → num). " +
				"    s(w, f(i, x))"},
			{Name: "tap", Text: "λI:prod(real, real). λh:real. λi:D. probe_tap(K(i), Q, I, depth_site(h))"},
			{Name: "supplied", Text: "λC:(D → cone_context(A)). " +
				"λI:prod(real, real). " +
				"λh:real. " +
				"λf:(D → (num → num) → num). " +
				"    probe_limit_supplied(U, K, ν, p, C, «tap»(I, h), f)"},
			{Name: "depth", Text: "λz:real. λm:num. λδ h:real. λw:prod(num, num). " +
				"    (COND(snd(w) = 0, &0, COND(z < &0, &1, δ)) - &fst(w) / &m) * z - h * |z|"},
			{Name: "initial", Text: "λz:real. λm:num. «depth»(z, m, &1 / M, &0)"},
			{Name: "final", Text: "λz:real. " +
				"    «depth»(z, 2 * L(0), &1 / (&(2 ^ (n + 1)) * M), &2 * &(n + 1) * ε)"},
			{Name: "input", Text: "λC:(D → cone_context(A)). " +
				"λz:real. " +
				"λm:num. " +
				"λs:(prod(num, num) → num → num). " +
				"λI:prod(real, real). " +
				"λf:(D → (num → num) → num). " +
				"∀w:prod(num, num). " +
				"    w ∈ slot_positions(m) ⇒ «supplied»(C, I, «initial»(z, m, w), «read»(s, w, f))"},
			{Name: "outputs", Text: "λC:(D → cone_context(A)). " +
				"λz:real. " +
				"λs:(prod(num, num) → num → num). " +
				"λf:(D → (num → num) → num). " +
				"∀w:prod(num, num). " +
				"    w ∈ slot_positions(2 * L(0)) ⇒ " +
				"    probe_limit_argument(U, C, λi:D. Q, λi:D. root_sector(η), «read»(s, w, f)) ∧ " +
				"    «supplied»(C, root_sector(η), «final»(z, w), «read»(s, w, f))"},
			{Name: "ordered", Text: "∀a j:num. " +
				"    a < n ∧ j < 2 ^ a ⇒ " +
				"    sector_between(far_sector(η, suc(a), 2 * j), " +
				"        far_sector(η, a, j), " +
				"        far_sector(η, suc(a), 2 * j + 1))"},
			{Name: "maps", Text: "λm:num. " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"∀k:prod(num, num). " +
				"    k ∈ slot_positions(m) ⇒ group_homomorphism(G, Q, s(k))"},
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "λl:num. set_cross(slot_positions(l), slot_positions(l))"},
			{Name: "fibre", Text: "λl:num. λw:prod(num, num). " +
				"    {p:prod(prod(num, num), prod(num, num)) | p ∈ «pairs»(l) ∧ «route»(p) = w}"},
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
				"            d(φ(x, y), e) = β(s(fst(e), x), t(snd(e), y))) ∧ " +
				"        (∀g:num. ∀k:prod(num, num). " +
				"            g ∈ Z.carrier ∧ k ∈ slot_positions(2 * m) ⇒ " +
				"            v(k, g) = module_sum(Q.mul, Q.one, «fibre»(m, k), d(g))))"},
		},
	},
		func(a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			η, ε, M *Expr[Real],
			n *Expr[Nat],
			L *Arrow[Nat, Nat],
			Q *Expr[GroupOps[Nat]],
			A1 *Arrow[Nat, GroupOps[Nat]],
			F *Expr[FieldOps[Nat]],
			β, π *Arrow2[Nat, Nat, Nat],
			V *Arrow[Nat, GroupOps[Nat]],
			ψ, γ *Arrow[Nat, Op[Nat]],
			system, finiteQ, abelian, product, graded, coded, scale, tree Fact,
		) {
			type slots = Fun2[Prod[Nat, Nat], Nat, Nat]
			type coordinates = Fun[Nat, slots]
			type reading = Fun[Nat, Nat]
			type groups = Fun[Nat, GroupOps[Nat]]
			type gates = Fun[Nat, Op[Nat]]
			type tips = Fun3[Nat, D, reading, Nat]
			type values = Fun3[GateTerm[D], D, reading, Nat]
			type signal = Fun2[D, reading, Nat]

			gradeData := a.Conjuncts(
				a.Unfolded(graded, SlotGradesDef),
				"Every level through the output length is a finite abelian subgroup with the operations of Q",
				"The product of two levels through the near length lands in the level of the summed degrees",
				"Every leading coefficient below the output length is additive",
				"The leading coefficient of a product of levels below the near length is the product of theirs")
			grades, products, projections, projectedProducts :=
				gradeData[0], gradeData[1], gradeData[2], gradeData[3]
			codeData := a.Conjuncts(
				a.Unfolded(coded, SlotCodesDef),
				"Every length through the output length has a vector coding",
				"Every such code is finite",
				"Every gate through the near length is biadditive",
				"Every such gate computes convolution")
			codes, finiteV, biadditive, convolution := codeData[0], codeData[1], codeData[2], codeData[3]
			treeData := a.Conjuncts(
				a.Unfolded(tree, SlotTreeDef),
				"The share tolerance is nonnegative",
				"Each length is twice the next one",
				"Every length is positive",
				"Every leaf sector is nondegenerate",
				"The near sector is ordered",
				"The far sector is ordered",
				"The children bracket the root",
				"The near share is close to half",
				"The far share is close to half",
				"The internal far gates obey the same estimates")
			errorBound, doubling, positive, widths := treeData[0], treeData[1], treeData[2], treeData[3]
			nearOrdered, farOrdered, between, nearShare, farShare :=
				treeData[4], treeData[5], treeData[6], treeData[7], treeData[8]
			farShares := treeData[9]

			X, u, σ, φ, g, ends := a.Unpack5As[groups, coordinates, Op[Nat], Op[Nat], gates](
				GroupPremises(
					abelian,
					product,
					grades,
					products,
					projections,
					projectedProducts,
					doubling,
					codes,
					convolution,
					RawSlotLevels.At(n, L, Q, A1, F, β, π, V, ψ, γ)))
			B, Z, b, c, τ, readings := a.Unpack5As[GroupOps[Nat], GroupOps[Nat], slots, slots, reading](
				ends, "B", "Z", "b", "c", "τ")
			χ, ω, ρ, f, raw := a.Unpack4As[reading, reading, reading, Op[Nat]](readings)
			data := a.Conjuncts(
				raw,
				"Each far level has its two readings",
				"The terminal far slots are free",
				"Each far gate routes pairs of slots and respects both readings",
				"The near group is abelian",
				"The near group is finite",
				"The near slots read into the grades and the quotient",
				"The near total is additive",
				"The near total sums all slots",
				"The near vector is additive",
				"The near vector reads the lifts",
				"The near slots are free",
				"The root group is abelian",
				"The root group is finite",
				"The root slots read into the grades and the quotient",
				"The root total is additive",
				"The root total sums all slots",
				"The root vector is additive",
				"The root vector reads the lifts",
				"The root gate is biadditive",
				"The root gate routes pairs of slots",
				"Both root readings commute with the gate")
			levels, terminal, links := data[0], data[1], data[2]
			nearSlots, rootSlots := data[5], data[13]
			rootTotalMap, rootVectorMap := data[14], data[16]
			rootGate, routing, commute := data[18], data[19], data[20]

			filter := a.Have(
				"The system is indexed by an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			ordered := a.Have(
				"Every pair of far children brackets its parent",
				"«ordered»",
				By(farShares))
			rootOrder := a.Have(
				"The far subtree lies on the other side of the root from the near leaf",
				"sector_between(«near», root_sector(η), gate_child(η, root_sector(η), 1))",
				By(between, FarSectorDef))
			farGroups := a.Have(
				"At each depth all positions use the same finite abelian group",
				"∀a j:num. a ≤ n ∧ j < 2 ^ a ⇒ abelian_group_on(X(a)) ∧ finite(X(a).carrier)",
				By(levels))
			farGates := a.Have(
				"At each branching depth all positions use the same biadditive gate",
				"∀a j:num. a < n ∧ j < 2 ^ a ⇒ gate_biadditive(X(suc(a)), X(suc(a)), X(a), g(a))",
				By(links))
			formed := a.Have(
				"The raw tree is formed with the prescribed group and sector at its root",
				"«formed»(λk:num. λi:D. COND(k = 0, B, X(n)), «tree»(f, Z, g, X)) ∧ "+
					"term_group(λk:num. λi:D. COND(k = 0, B, X(n)), «tree»(f, Z, g, X)) = (λi:D. Z) ∧ "+
					"term_sector(leaf_sector(η, n), «tree»(f, Z, g, X)) = root_sector(η)",
				By(
					filter,
					data[3],
					data[4],
					data[11],
					data[12],
					farGroups,
					rootGate,
					farGates,
					widths,
					rootOrder,
					ordered,
					GateTreeFormed.At(
						U,
						η,
						n,
						B,
						Z,
						a.TermAs[Fun2[Nat, Nat, GroupOps[Nat]]]("λa j:num. X(a)"),
						f,
						a.TermAs[Fun2[Nat, Nat, Op[Nat]]]("λa j:num. g(a)"))))
			quotientGroups := a.Have(
				"All quotient nodes carry Q",
				"∀a j:num. a ≤ n ∧ j < 2 ^ a ⇒ abelian_group_on(Q) ∧ finite(Q.carrier)",
				By(abelian, finiteQ))
			quotientGates := a.Have(
				"Every quotient gate uses the same product",
				"∀a j:num. a < n ∧ j < 2 ^ a ⇒ gate_biadditive(Q, Q, Q, β)",
				By(product))
			quotient := a.Have(
				"The quotient tree is formed",
				"«formed»(λk:num. λi:D. Q, «quotient»)",
				By(
					filter,
					abelian,
					finiteQ,
					quotientGroups,
					product,
					quotientGates,
					widths,
					rootOrder,
					ordered,
					GateTreeFormed.At(
						U,
						η,
						n,
						Q,
						Q,
						a.TermAs[Fun2[Nat, Nat, GroupOps[Nat]]]("λa j:num. Q"),
						β,
						a.TermAs[Fun2[Nat, Nat, Op[Nat]]]("λa j:num. β"))))

			zero := a.TermAs[Nat]("0")
			full := L.Apply(zero)
			double := a.TermAs[Nat]("2 * L(0)")
			lengths := a.Have(
				"Lengths never increase as the depth increases",
				"∀d:num. d ≤ n ⇒ L(d) ≤ L(0)",
				Derive(func(t *Argument) {
					d := t.Binder("d")
					t.Induct(d)
					t.Base(
						"The initial length is the bound",
						ByArith())
					t.Step(
						"Each length is twice the next one",
						func(t *Argument, previous Fact) { t.Do(ByArith(previous, doubling.At(d))) })
				}))
			vectorGroups := a.Have(
				"The vector codes live on finite abelian groups",
				"∀m:num. m ≤ 2 * L(0) ⇒ abelian_group_on(V(m)) ∧ finite(V(m).carrier)",
				a.ForEach(func(m *Expr[Nat]) Action {
					return By(codes.At(m), finiteV.At(m), VectorCodingDef.At(F, m, V.Apply(m), ψ.Apply(m)))
				}))
			top := a.Have(
				"The near vector and its product have lengths L(0) and twice L(0)",
				"abelian_group_on(V(L(0))) ∧ "+
					"finite(V(L(0)).carrier) ∧ "+
					"abelian_group_on(V(2 * L(0))) ∧ "+
					"finite(V(2 * L(0)).carrier) ∧ "+
					"gate_biadditive(V(L(0)), V(L(0)), V(2 * L(0)), γ(L(0)))",
				ByArith(vectorGroups.At(full), vectorGroups.At(double), biadditive.At(full)))
			vectorNodes := a.Have(
				"The vector groups cover all far nodes",
				"∀d j:num. d ≤ n ∧ j < 2 ^ d ⇒ abelian_group_on(V(L(d))) ∧ finite(V(L(d)).carrier)",
				Derive(func(t *Argument) {
					d := t.FixAs[Nat]("d")
					t.FixAs[Nat]("j")
					t.Do(ByArith(lengths.At(d), vectorGroups.At(L.Apply(d))))
				}))
			vectorGates := a.Have(
				"Convolution takes the two child lengths to the parent length",
				"∀d:num. d < n ⇒ gate_biadditive(V(L(suc(d))), V(L(suc(d))), V(L(d)), γ(L(suc(d))))",
				Derive(func(t *Argument) {
					d := t.FixAs[Nat]("d")
					next := t.TermAs[Nat]("suc(d)")
					t.Do(ByArith(lengths.At(next), doubling.At(d), biadditive.At(L.Apply(next))))
				}))
			across := a.Have(
				"The vector gate is uniform across a level",
				"∀a j:num. a < n ∧ j < 2 ^ a ⇒ gate_biadditive(V(L(suc(a))), V(L(suc(a))), V(L(a)), γ(L(suc(a))))",
				By(vectorGates))
			branch := a.Have(
				"Choosing the leaf length selects the corresponding vector group",
				"«fieldLeaves» = (λk:num. λi:D. COND(k = 0, V(L(0)), V(L(n))))",
				Funext(),
				Derive(func(t *Argument) {
					t.FixAs[Nat]("k")
					t.Cases(t.Term("k = 0"))
					t.When(
						"The near leaf has the initial length",
						func(t *Argument, near Fact) { t.Do(By(near)) })
					t.Otherwise(
						"The far leaves have the terminal length",
						func(t *Argument, far Fact) { t.Do(By(far)) })
				}))
			field := a.Have(
				"The field tree is formed",
				"«formed»(«fieldLeaves», «fieldTree»)",
				branch.Rw(),
				By(
					filter,
					top,
					vectorNodes,
					across,
					widths,
					rootOrder,
					ordered,
					GateTreeFormed.At(
						U,
						η,
						n,
						V.Apply(full),
						V.Apply(double),
						a.TermAs[Fun2[Nat, Nat, GroupOps[Nat]]]("λa j:num. V(L(a))"),
						γ.Apply(full),
						a.TermAs[Fun2[Nat, Nat, Op[Nat]]]("λa j:num. γ(L(suc(a)))"))))
			farMaps := a.Have(
				"Each far slot maps to the quotient",
				"∀a:num. a ≤ n ⇒ «maps»(L(a), X(a), u(a))",
				By(levels))
			rootEdge := a.Have(
				"The root gate lands in the root group and sums each fibre of slot pairs",
				"«edge»(L(0), B, X(0), Z, b, u(0), c, f)",
				By(rootGate, routing, term_circuit.GateBiadditiveDef.At(B, a.TermAs[GroupOps[Nat]]("X(0)"), Z, f)))
			farEdges := a.Have(
				"The far gates sum the fibres of their slot pairs",
				"∀d:num. d < n ⇒ «edge»(L(suc(d)), X(suc(d)), X(suc(d)), X(d), u(suc(d)), u(suc(d)), u(d), g(d))",
				Derive(func(t *Argument) {
					d := t.FixAs[Nat]("d")
					child := t.TermAs[GroupOps[Nat]]("X(suc(d))")
					t.Do(By(
						links.At(d),
						term_circuit.GateBiadditiveDef.At(
							child, child, t.TermAs[GroupOps[Nat]]("X(d)"), t.TermAs[Op[Nat]]("g(d)"))))
				}))
			totals := a.Have(
				"Every internal total is additive",
				"∀a:num. a < n ⇒ group_homomorphism(X(a), Q, σ(a))",
				a.ForEach(func(d *Expr[Nat]) Action { return ByArith(levels.At(d)) }))
			vectors := a.Have(
				"Every internal vector is additive",
				"∀a:num. a < n ⇒ group_homomorphism(X(a), V(L(a)), φ(a))",
				a.ForEach(func(d *Expr[Nat]) Action { return ByArith(levels.At(d)) }))
			totalSquares := a.Have(
				"The total carries each far gate to the quotient product",
				Statement{
					Binders:    "∀a:num.",
					Hypotheses: []string{"a < n"},
					Conclusion: "∀x y:num. " +
						"    x ∈ X(suc(a)).carrier ∧ y ∈ X(suc(a)).carrier ⇒ " +
						"    g(a, x, y) ∈ X(a).carrier ∧ σ(a, g(a, x, y)) = β(σ(suc(a), x), σ(suc(a), y))",
				},
				a.ForEach(func(d *Expr[Nat]) Action { return By(links.At(d), farEdges.At(d)) }))
			vectorSquares := a.Have(
				"The vector carries each far gate to convolution",
				Statement{
					Binders:    "∀a:num.",
					Hypotheses: []string{"a < n"},
					Conclusion: "∀x y:num. " +
						"    x ∈ X(suc(a)).carrier ∧ y ∈ X(suc(a)).carrier ⇒ " +
						"    g(a, x, y) ∈ X(a).carrier ∧ φ(a, g(a, x, y)) = γ(L(suc(a)), φ(suc(a), x), φ(suc(a), y))",
				},
				a.ForEach(func(d *Expr[Nat]) Action { return By(links.At(d), farEdges.At(d)) }))

			a.Take(a.TermAs[groups]("λk:num. COND(k = 0, B, X(n))"))
			a.Take(a.TermAs[coordinates]("λk:num. COND(k = 0, b, u(n))"))
			a.Take(a.TermAs[Op[Nat]]("λk:num. COND(k = 0, τ, σ(n))"))
			a.Take(a.TermAs[Op[Nat]]("λk:num. COND(k = 0, χ, φ(n))"))
			a.Take(a.TermAs[GateTerm[D]]("«tree»(f, Z, g, X)"))
			a.Take(Z)
			a.Take(c)
			a.Take(ω)
			a.Take(ρ)
			leaves := a.Have(
				"Every leaf carries free slots and both readings",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < 2 ^ n + 1"},
					Conclusion: "«level»(«length»(k), " +
						"    COND(k = 0, B, X(n)), " +
						"    COND(k = 0, b, u(n)), " +
						"    COND(k = 0, τ, σ(n)), " +
						"    COND(k = 0, χ, φ(n))) ∧ " +
						"«free»(«length»(k), COND(k = 0, B, X(n)), COND(k = 0, b, u(n)))",
				},
				Derive(func(t *Argument) {
					t.FixAs[Nat]("k")
					t.Cases(t.Term("k = 0"))
					t.When(
						"The first leaf is the independent near copy",
						func(t *Argument, near Fact) {
							t.Do(ByArith(near, data[3], data[4], nearSlots, data[6], data[7], data[8], data[9], data[10]))
						})
					t.Otherwise(
						"The other leaves use the terminal far level",
						func(t *Argument, far Fact) { t.Do(ByArith(far, levels.At(n), terminal)) })
				}))
			rootLevel := a.Have(
				"The root carries both readings of the output length",
				"«level»(2 * L(0), Z, c, ω, ρ)",
				By(data[11], data[12], rootSlots, rootTotalMap, data[15], rootVectorMap, data[17]))
			a.Show(
				"The raw tree supports both comparisons and the slot depth estimate",
				SplitConj(
					Case(
						"The leaf codes, root readings and three formed trees",
						By(leaves, rootLevel, formed, quotient, field)),
					Case(
						"Fix a realization of the raw tree",
						Derive(func(t *Argument) {
							C := t.FixAs[Fun[D, ConeContext[A]]]("C")
							l := t.FixAs[tips]("l")
							r := t.FixAs[values]("r")
							realization := t.Conjuncts(
								t.Assume(),
								"The context is admissible",
								"The raw tree is realized in it")
							context, source := realization[0], realization[1]
							sector := t.TermAs[Prod[Real, Real]]("root_sector(η)")
							t.Show(
								"All three conclusions use this same realization",
								SplitConjAll(

									Case(
										"The total agrees with the quotient tree at every depth",
										Derive(func(d *Argument) {
											l1 := d.FixAs[tips]("l₁")
											r1 := d.FixAs[values]("r₁")
											target := d.Conjuncts(
												d.Assume(),
												"The target tree is realized",
												"The readings agree at every leaf")
											first := d.Have(
												"The near leaf is numbered zero",
												"«same»(C, «image»(τ, l(0)), l₁(0)) ∈ U",
												ByArith(target[1].At(zero)))
											rest := d.Have(
												"The far leaves start at one",
												"∀j:num. j < 2 ^ n ⇒ «same»(C, «image»(σ(n), l(j + 1)), l₁(j + 1)) ∈ U",
												Derive(func(e *Argument) {
													e.FixAs[Nat]("j")
													e.Do(ByArith(target[1].At(e.TermAs[Nat]("j + 1"))))
												}))
											uniform := d.Have(
												"Every far quotient gate is biadditive",
												"∀a:num. a < n ⇒ gate_biadditive(Q, Q, Q, β)",
												By(product))
											realized := d.Have(
												"Both leaf choices carry the quotient group",
												"«realized»(C, λk:num. λi:D. COND(k = 0, Q, Q), l₁, r₁, «quotient»)",
												By(target[0]))
											square := d.Have(
												"The root total is the product of the child totals",
												"∀x y:num. x ∈ B.carrier ∧ y ∈ X(0).carrier ⇒ f(x, y) ∈ Z.carrier ∧ ω(f(x, y)) = β(τ(x), σ(0, y))",
												By(rootEdge, commute))
											comparison := d.Have(
												"Projection gives a tempered reading congruent to the target at every depth",
												"probe_limit_tempered(U, "+
													"    K, "+
													"    ν, "+
													"    p, "+
													"    C, "+
													"    λi:D. Q, "+
													"    root_sector(η), "+
													"    «image»(ω, r(«tree»(f, Z, g, X)))) ∧ "+
													"(∀h:real. "+
													"    probe_limit_congruent(U, "+
													"        K, "+
													"        ν, "+
													"        p, "+
													"        C, "+
													"        λi:D. Q, "+
													"        root_sector(η), "+
													"        «image»(ω, r(«tree»(f, Z, g, X))), "+
													"        r₁(«quotient»), "+
													"        h))",
												By(
													system,
													context,
													source,
													realized,
													between,
													ordered,
													product,
													uniform,
													rootTotalMap,
													totals,
													square,
													totalSquares,
													first,
													rest,
													GateTreeProjection.At(
														U,
														K,
														ν,
														p,
														C,
														η,
														n,
														B,
														Z,
														X,
														f,
														g,
														l,
														r,
														Q,
														Q,
														d.TermAs[groups]("λa:num. Q"),
														β,
														d.TermAs[gates]("λa:num. β"),
														l1,
														r1,
														τ,
														ω,
														σ)))
											d.Show(
												"Temperedness includes the argument condition",
												By(
													comparison,
													term_circuit.ProbeLimitTemperedDef.At(
														U,
														K,
														ν,
														p,
														C,
														d.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Q"),
														sector,
														d.TermAs[signal]("«image»(ω, r(«tree»(f, Z, g, X)))"))))
										})),

									Case(
										"The leading coefficients agree with the convolution tree at every depth",
										Derive(func(d *Argument) {
											l1 := d.FixAs[tips]("l₁")
											r1 := d.FixAs[values]("r₁")
											target := d.Conjuncts(
												d.Assume(),
												"The target tree is realized",
												"The readings agree at every leaf")
											first := d.Have(
												"The near leaf is numbered zero",
												"«same»(C, «image»(χ, l(0)), l₁(0)) ∈ U",
												ByArith(target[1].At(zero)))
											rest := d.Have(
												"The far leaves start at one",
												"∀j:num. j < 2 ^ n ⇒ «same»(C, «image»(φ(n), l(j + 1)), l₁(j + 1)) ∈ U",
												Derive(func(e *Argument) {
													e.FixAs[Nat]("j")
													e.Do(ByArith(target[1].At(e.TermAs[Nat]("j + 1"))))
												}))
											realized := d.Have(
												"The leaf group depends on the selected length",
												"«realized»(C, λk:num. λi:D. COND(k = 0, V(L(0)), V(L(n))), l₁, r₁, «fieldTree»)",
												By(target[0], branch))
											square := d.Have(
												"The root vector is the convolution of the child vectors",
												Statement{
													Binders:    "∀x y:num.",
													Hypotheses: []string{"x ∈ B.carrier", "y ∈ X(0).carrier"},
													Conclusion: "f(x, y) ∈ Z.carrier ∧ ρ(f(x, y)) = γ(L(0), χ(x), φ(0, y))",
												},
												By(rootEdge, commute))
											comparison := d.Have(
												"Projection gives a tempered reading congruent to the target at every depth",
												"probe_limit_tempered(U, "+
													"    K, "+
													"    ν, "+
													"    p, "+
													"    C, "+
													"    λi:D. V(2 * L(0)), "+
													"    root_sector(η), "+
													"    «image»(ρ, r(«tree»(f, Z, g, X)))) ∧ "+
													"(∀h:real. "+
													"    probe_limit_congruent(U, "+
													"        K, "+
													"        ν, "+
													"        p, "+
													"        C, "+
													"        λi:D. V(2 * L(0)), "+
													"        root_sector(η), "+
													"        «image»(ρ, r(«tree»(f, Z, g, X))), "+
													"        r₁(«fieldTree»), "+
													"        h))",
												By(
													system,
													context,
													source,
													realized,
													between,
													ordered,
													top,
													vectorGates,
													rootVectorMap,
													vectors,
													square,
													vectorSquares,
													first,
													rest,
													GateTreeProjection.At(
														U,
														K,
														ν,
														p,
														C,
														η,
														n,
														B,
														Z,
														X,
														f,
														g,
														l,
														r,
														V.Apply(full),
														V.Apply(double),
														d.TermAs[groups]("«vectors»"),
														γ.Apply(full),
														d.TermAs[gates]("«convolve»"),
														l1,
														r1,
														χ,
														ρ,
														φ)))
											d.Show(
												"Temperedness includes the argument condition",
												By(
													comparison,
													term_circuit.ProbeLimitTemperedDef.At(
														U,
														K,
														ν,
														p,
														C,
														d.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. V(2 * L(0))"),
														sector,
														d.TermAs[signal]("«image»(ρ, r(«tree»(f, Z, g, X)))"))))
										})),

									Case(
										"Any common leaf supply yields the root supplies",
										Derive(func(d *Argument) {
											z := d.FixAs[Real]("z")
											supplies := d.Assume()
											first := d.Have(
												"The near supply has the initial length and left sector",
												"«input»(C, z, L(0), b, «near», l(0))",
												ByArith(supplies.At(zero), LeafSectorDef.At(η, n, zero)))
											rest := d.Have(
												"Far position j uses leaf j + 1 and its terminal sector",
												"∀j:num. j < 2 ^ n ⇒ «input»(C, z, L(n), u(n), «sector»(n, j), l(j + 1))",
												Derive(func(e *Argument) {
													e.FixAs[Nat]("j")
													next := e.TermAs[Nat]("j + 1")
													e.Do(ByArith(supplies.At(next), LeafSectorDef.At(η, n, next)))
												}))
											w := d.FixAs[Prod[Nat, Nat]]("w")
											slot := d.Assume()
											d.Show(
												"Propagate these readings through the same routing fibres to the root slot",
												By(
													system,
													context,
													source,
													abelian,
													finiteQ,
													product,
													doubling,
													nearSlots,
													rootSlots,
													farMaps,
													rootEdge,
													farEdges,
													scale,
													errorBound,
													positive,
													nearOrdered,
													farOrdered,
													between,
													nearShare,
													farShare,
													farShares,
													first,
													rest,
													slot,
													RawSlotRootDepths.At(U, K, ν, p, C, η, n, B, Z, X, f, g, l, r, L, Q, β, b, c, u, M, ε, z, w)))
										}))))
						}))))
		}),
})}
