package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPrimeReadings realizes the prescribed digits at one prime on a common
// slot tree. A lift of each leaf letter gives the two input readings.
// At the root, truncation reads the leading slot and kills higher degrees.
var RawPrimeReadings = rawPrimeReadingsThm{family.Add(registry.ProofEntry{
	Name: "RawPrimeReadings",
	Key:  "prop_b296b3f94550764b",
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
			"∀ψ γ:(num → num → num → num). " +
			"∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num). " +
			"∀θ:(complex → num). " +
			"∀Y:(num → group_ops(num)). " +
			"∀τ ι:(num → num → num). " +
			"∀m:num. " +
			"∀R:(num → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀d:(num → real). " +
			"∀W:(num → set(num)). " +
			"∀w:(num → num → num → complex). " +
			"∀e:(num → complex). " +
			"∀v:(num → num → num → num). " +
			"∀a:((num → num) → num → num). " +
			"∀ζ:(num → num → num). " +
			"∀y:(num → D → (num → num) → num).",
		Hypotheses: []string{
			"digit_quotient(E, P, N, δ, Q, f)",
			"field_on(F)",
			"finite(F.carrier)",
			"digit_grades(2 * L(0), E, P, N, f, Q, β, A₁, F, π)",
			"digit_truncations(2 * L(0), E, N, δ, f, Q, F, θ, A₁, Y, π, τ, ι)",
			"residue_codes(F, V, ψ, γ)",
			"probe_limit_system(U, K, ν, p)",
			"slot_tree(η, ε, n, L)",
			"gate_biadditive(Q, Q, Q, β)",
			"fresh_inputs(m, R, J, d, M)",
			"∀k:num. " +
				"    k < 2 ^ n + 1 ⇒ " +
				"    leaf_letters(«length»(k), " +
				"        m, " +
				"        R, " +
				"        J, " +
				"        d, " +
				"        «leaf»(k), " +
				"        ζ(k), " +
				"        W(k), " +
				"        v(k), " +
				"        λx:(num → num). a(x, k), " +
				"        V(«length»(k)), " +
				"        ψ(«length»(k)), " +
				"        y(k)) ∧ " +
				"    letter_digits(«length»(k), E, P, N, δ, θ, W(k), w(k), e, v(k))",
		},
		Conclusion: "∃G:(num → group_ops(num)). " +
			"∃b:(num → prod(num, num) → num → num). " +
			"∃σ φ:(num → num → num). " +
			"∃T:gate_term(D). " +
			"∃Z:group_ops(num). " +
			"∃u:(prod(num, num) → num → num). " +
			"∃ω ρ:(num → num). " +
			"∃g:(num → D → (num → num) → num). " +
			"    abelian_group_on(Z) ∧ " +
			"    finite(Z.carrier) ∧ " +
			"    group_homomorphism(Z, Q, ω) ∧ " +
			"    group_homomorphism(Z, V(2 * L(0)), ρ) ∧ " +
			"    «formed»(λk:num. λi:D. G(k), T) ∧ " +
			"    term_group(λk:num. λi:D. G(k), T) = (λi:D. Z) ∧ " +
			"    term_sector(leaf_sector(η, n), T) = root_sector(η) ∧ " +
			"    «formed»(λk:num. λi:D. Q, «quotient») ∧ " +
			"    «formed»(«fieldLeaves», «fieldTree») ∧ " +
			"    (∀k:num. k < 2 ^ n + 1 ⇒ «reading»(k, G(k), b(k), σ(k), φ(k), g(k))) ∧ " +
			"    (∀c:num. " +
			"        c < 2 * L(0) ⇒ " +
			"        group_homomorphism(V(2 * L(0)), «additive», λx:num. ψ(2 * L(0), x, c)) ∧ " +
			"        (∀x:num. " +
			"            x ∈ Z.carrier ⇒ " +
			"            ω(x) = «total»(2 * L(0), u, x) ∧ " +
			"            «digit»(ρ, x, c) ∈ «additive».carrier ∧ " +
			"            τ(c, u((c, 0), x)) = ι(c, «digit»(ρ, x, c)) ∧ " +
			"            (∀s:prod(num, num). " +
			"                s ∈ slot_positions(2 * L(0)) ⇒ " +
			"                u(s, x) ∈ Q.carrier ∧ (c < fst(s) ⇒ τ(c, u(s, x)) = Y(c).one)))) ∧ " +
			"    (∀C:(D → cone_context(A)). " +
			"    ∀l:(num → D → (num → num) → num). " +
			"    ∀r:(gate_term(D) → D → (num → num) → num). " +
			"        probe_limit_context(U, K, ν, C) ∧ «realized»(C, λk:num. λi:D. G(k), l, r, T) ⇒ " +
			"        «compare»(C, l, r(T), λk:num. λi:D. Q, «quotient», σ, Q, ω) ∧ " +
			"        «compare»(C, l, r(T), «fieldLeaves», «fieldTree», φ, V(2 * L(0)), ρ) ∧ " +
			"        (∀z:real. " +
			"            (∀k:num. k < 2 ^ n + 1 ⇒ «input»(C, z, «length»(k), b(k), «leaf»(k), l(k))) ⇒ " +
			"            «outputs»(C, z, u, r(T))))",
		Abbrev: Abbrev{
			{Name: "total", Text: "λn:num. λs:(prod(num, num) → num → num). λx:num. " +
				"    module_sum(Q.mul, Q.one, slot_positions(n), λq:prod(num, num). s(q, x))"},
			{Name: "length", Text: "λk:num. COND(k = 0, L(0), L(n))"},
			{Name: "leaves", Text: "{k:num | k < 2 ^ n + 1}"},
			{Name: "tree", Text: "λh:(num → num → num). " +
				"λY:group_ops(num). " +
				"λg:(num → num → num → num). " +
				"λX:(num → group_ops(num)). " +
				"    tree_gate⟨D:D⟩(η, n, h, Y, λs j:num. g(s), λs j:num. X(s))"},
			{Name: "quotient", Text: "«tree»(β, Q, λs:num. β, λs:num. Q)"},
			{Name: "vectors", Text: "λs:num. V(L(s))"},
			{Name: "convolve", Text: "λs:num. γ(L(suc(s)))"},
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
				"λq:prod(num, num). " +
				"λf:(D → (num → num) → num). " +
				"λi:D. " +
				"λx:(num → num). " +
				"    s(q, f(i, x))"},
			{Name: "tap", Text: "λI:prod(real, real). λh:real. λi:D. probe_tap(K(i), Q, I, depth_site(h))"},
			{Name: "supplied", Text: "λC:(D → cone_context(A)). " +
				"λI:prod(real, real). " +
				"λh:real. " +
				"λf:(D → (num → num) → num). " +
				"    probe_limit_supplied(U, K, ν, p, C, «tap»(I, h), f)"},
			{Name: "depth", Text: "λz:real. λm:num. λδ h:real. λq:prod(num, num). " +
				"    (COND(snd(q) = 0, &0, COND(z < &0, &1, δ)) - &fst(q) / &m) * z - h * |z|"},
			{Name: "initial", Text: "λz:real. λm:num. «depth»(z, m, &1 / M, &0)"},
			{Name: "final", Text: "λz:real. " +
				"    «depth»(z, 2 * L(0), &1 / (&(2 ^ (n + 1)) * M), &2 * &(n + 1) * ε)"},
			{Name: "input", Text: "λC:(D → cone_context(A)). " +
				"λz:real. " +
				"λm:num. " +
				"λs:(prod(num, num) → num → num). " +
				"λI:prod(real, real). " +
				"λf:(D → (num → num) → num). " +
				"∀q:prod(num, num). " +
				"    q ∈ slot_positions(m) ⇒ «supplied»(C, I, «initial»(z, m, q), «read»(s, q, f))"},
			{Name: "outputs", Text: "λC:(D → cone_context(A)). " +
				"λz:real. " +
				"λs:(prod(num, num) → num → num). " +
				"λf:(D → (num → num) → num). " +
				"∀q:prod(num, num). " +
				"    q ∈ slot_positions(2 * L(0)) ⇒ " +
				"    probe_limit_argument(U, C, λi:D. Q, λi:D. root_sector(η), «read»(s, q, f)) ∧ " +
				"    «supplied»(C, root_sector(η), «final»(z, q), «read»(s, q, f))"},
			{Name: "letters", Text: "λj:num. R(j).carrier"},
			{Name: "base", Text: "λi:D. fresh_context(K(i), m, «letters», J)"},
			{Name: "words", Text: "indexed_functions({j:num | j < m}, λj:num. 0, «letters»)"},
			{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
				"    COND(i = rem(j, N), c * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "placed", Text: "λz:real. λi:D. cone_place(«base»(i), λj:num. depth_site(-d(j) * z))"},
			{Name: "leaf", Text: "λk:num. leaf_sector(η, n, k)"},
			{Name: "digits", Text: "λk b j:num. e(v(k, b, j))"},
			{Name: "residual", Text: "λk b i:num. " +
				"    w(k, b, i) - " +
				"    module_sum(complex_add, " +
				"        &0, " +
				"        {j:num | j < «length»(k)}, " +
				"        λj:num. «lift»(j, «digits»(k, b, j), i))"},
			{Name: "batch", Text: "λk:num. λx:(num → num). f(w(k, a(x, k)))"},
			{Name: "tapped", Text: "λk:num. λH:group_ops(num). λh:real. λi:D. " +
				"    probe_tap(K(i), H, «leaf»(k), depth_site(h))"},
			{Name: "reading", Text: "λk:num. " +
				"λH:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λt r:(num → num). " +
				"λg:(D → (num → num) → num). " +
				"    (∀i:D. ∀x:(num → num). " +
				"        x ∈ «words» ⇒ t(g(i, x)) = «batch»(k, x) ∧ r(g(i, x)) = y(k, i, x)) ∧ " +
				"    «supplied»(«base», «leaf»(k), &0, λi:D. «batch»(k)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, «base», «tapped»(k, V(«length»(k)), &0), y(k)) ∧ " +
				"    (∀z:real. " +
				"        probe_limit_tempered(U, K, ν, p, «placed»(z), λi:D. H, «leaf»(k), g) ∧ " +
				"        probe_limit_supplied(U, K, ν, p, «placed»(z), «tapped»(k, H, -|z|), g) ∧ " +
				"        «input»(«placed»(z), z, «length»(k), s, «leaf»(k), g))"},
			{Name: "additive", Text: "additive_group(field_ring(F))"},
			{Name: "digit", Text: "λr:(num → num). λx c:num. ψ(2 * L(0), r(x), c)"},
		},
	},
		func(
			arg *Argument,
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
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N *Expr[Nat],
			δ *Expr[Complex],
			f *Arrow[Fun[Nat, Complex], Nat],
			θ *Arrow[Complex, Nat],
			Y *Arrow[Nat, GroupOps[Nat]],
			τ, ι *Arrow2[Nat, Nat, Nat],
			m *Expr[Nat],
			R *Arrow[Nat, GroupOps[Nat]],
			J *Arrow[Nat, Prod[Real, Real]],
			d *Arrow[Nat, Real],
			W *Arrow[Nat, Set[Nat]],
			w *Arrow[Nat, Fun2[Nat, Nat, Complex]],
			e *Arrow[Nat, Complex],
			v *Arrow[Nat, Op[Nat]],
			a *Arrow2[Fun[Nat, Nat], Nat, Nat],
			ζ *Arrow[Nat, Fun[Nat, Nat]],
			y *Arrow[Nat, Fun2[D, Fun[Nat, Nat], Nat]],
			quotient, field, finiteF, graded, truncated, coded, system, geometry, product, fresh, leaves Fact,
		) {
			type reading = Fun[Nat, Nat]
			type signal = Fun2[D, reading, Nat]
			type slots = Fun2[Prod[Nat, Nat], Nat, Nat]

			quotientData := arg.Conjuncts(
				arg.Unfolded(quotient, DigitQuotientDef),
				"The base field is a host",
				"The place is a prime of it",
				"The batch length is positive",
				"The shift is integral",
				"The shift is nonzero",
				"The shift has order one at the prime",
				"The quotient is abelian",
				"The quotient is finite",
				"The quotient is the image of the batch vectors",
				"The quotient map is additive")
			abelian, finiteQ := quotientData[6], quotientData[7]
			gradeData := arg.Conjuncts(
				arg.Unfolded(graded, DigitGradesDef),
				"Every level through the output length is a finite "+
					"abelian subgroup of Q that is the image of its digit ideal",
				"The product of two levels lands in the level of the summed degrees through the output length",
				"The leading coefficient of a product below the output "+
					"length is the product of the leading coefficients")
			levels, products, leading := gradeData[0], gradeData[1], gradeData[2]
			truncations := arg.Unfolded(truncated, DigitTruncationsDef)
			codeData := arg.Conjuncts(
				arg.Unfolded(coded, ResidueCodesDef),
				"Every length has a finite vector code",
				"Every length has a biadditive convolution gate")
			codes, gates := codeData[0], codeData[1]
			geometryData := arg.Conjuncts(
				arg.Unfolded(geometry, SlotTreeDef),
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
			doubling, positive, widths := geometryData[1], geometryData[2], geometryData[3]
			inputData := arg.Conjuncts(
				arg.Unfolded(fresh, FreshInputsDef),
				"The rate bound is at least one",
				"Every input has a finite abelian group on a nondegenerate sector",
				"Every rate lies between zero and one less the reciprocal of the bound")
			scale := inputData[0]

			grading := arg.Have(
				"The digit grades through the output length are the slot grades of the near length",
				"slot_grades(L(0), Q, β, A₁, F, π)",
				Simp(Fwd(SlotGradesDef)),
				ByArith(levels, products, leading, truncations))
			coding := arg.Have(
				"The residue codes serve every length of the slot tree",
				"slot_codes(L(0), F, V, ψ, γ)",
				Simp(Fwd(SlotCodesDef)),
				By(codes, gates))
			G, b, σ, φ, T, root := arg.Unpack5As[Fun[Nat, GroupOps[Nat]], Fun[Nat, slots], Op[Nat], Op[Nat], GateTerm[D]](GroupPremises(
				system,
				finiteQ,
				abelian,
				product,
				grading,
				coding,
				scale,
				geometry,
				RawSlotRefinement.At(U, K, ν, p, η, ε, M, n, L, Q, A1, F, β, π, V, ψ, γ)))
			Z, u, ω, ρ, refined := arg.Unpack4As[GroupOps[Nat], slots, reading, reading](root)
			bounded := arg.Have(
				"The lengths decrease along the far subtree",
				"∀s:num. s ≤ n ⇒ L(s) ≤ L(0)",
				Derive(func(t *Argument) {
					s := t.Binder("s")
					t.Induct(s)
					t.Base(
						"At depth zero both lengths coincide",
						ByArith())
					t.Step(
						"The next length is half its predecessor",
						func(t *Argument, previous Fact) { t.Do(ByArith(previous, doubling.At(s))) })
				}))
			limits := arg.Have(
				"Both leaf lengths lie in the filtered range",
				"∀k:num. 0 < «length»(k) ∧ «length»(k) ≤ 2 * L(0)",
				ByArith(bounded.At(n), positive.At(n), positive.At(arg.TermAs[Nat]("0"))))

			treeData := arg.Conjuncts(
				refined,
				"Each leaf has a free slot code and two readings",
				"The root group is abelian",
				"The root group is finite",
				"The root slots map into their grades and the quotient",
				"The root total is additive",
				"The root total sums all slots",
				"The field reading is additive",
				"The field reading records the leading slots",
				"The raw tree is formed",
				"Its output group is the root group",
				"Its sector is the root sector",
				"The quotient tree is formed",
				"The field tree is formed",
				"Every realization preserves both comparisons and the depth estimates")
			each := arg.Have(
				"Every active leaf admits a reading from its assigned letter",
				"∀k:num. k < 2 ^ n + 1 ⇒ ∃g:(D → (num → num) → num). «reading»(k, G(k), b(k), σ(k), φ(k), g)",
				Derive(func(t *Argument) {
					k := t.FixAs[Nat]("k")
					active := t.Assume()
					length := t.TermAs[Nat]("«length»(k)")
					width := t.Have(
						"The leaf has positive sector width",
						"fst(«leaf»(k)) < snd(«leaf»(k))",
						ByArith(active, widths.At(k)))
					layers := t.Have(
						"The layers of the leaf are the digit levels through its length with their residues",
						"digit_layers(«length»(k), E, P, N, δ, f, Q, A₁, π, θ)",
						Simp(Fwd(DigitLayersDef)),
						ByArith(limits.At(k), levels, truncations))
					leaf := t.Conjuncts(
						GroupPremises(active, treeData[0].At(k)),
						"The leaf group is abelian",
						"It is finite",
						"Every slot maps into its grade and the quotient",
						"The leaf total is additive",
						"The leaf total sums all slots",
						"The field projection is additive",
						"Its coordinates read the leading slots",
						"The leaf slots are free")
					slotCode, totalSlots := leaf[7], leaf[4]
					fieldAdditive, fieldDigits := leaf[5], leaf[6]
					slotGroup := t.Have(
						"The leaf group with its slots, total and field reading is a slot group of the leaf length",
						"slot_group(«length»(k), Q, A₁, π, V(«length»(k)), ψ(«length»(k)), G(k), b(k), σ(k), φ(k))",
						Simp(Fwd(SlotGroupDef)),
						By(slotCode, totalSlots, leaf[0], leaf[1], fieldAdditive, fieldDigits))
					packet := t.Conjuncts(
						GroupPremises(active, leaves.At(k)),
						"The leaf reads its letters and labels off the inputs",
						"The letters carry batches with the prescribed digits")
					letters, digits := packet[0], packet[1]
					lengthPos := t.Have(
						"The leaf has at least one digit",
						"0 < «length»(k)",
						By(limits.At(k)))
					fieldCode := t.Conjuncts(
						codes.At(length),
						"The field labels use the vector encoding",
						"The vector group is finite")
					_, readings := t.UnpackAs[reading](GroupPremises(
						system, fresh, lengthPos, width, letters, quotient, layers, slotGroup,
						field, fieldCode[0], fieldCode[1], digits,
						RawSlotDigitInput.At(
							U,
							K,
							ν,
							p,
							E,
							P,
							N,
							length,
							δ,
							f,
							Q,
							A1,
							θ,
							π,
							t.TermAs[GroupOps[Nat]]("G(k)"),
							t.TermAs[slots]("b(k)"),
							t.TermAs[reading]("σ(k)"),
							t.TermAs[reading]("φ(k)"),
							F,
							V.Apply(length),
							ψ.Apply(length),
							W.Apply(k),
							w.Apply(k),
							e,
							v.Apply(k),
							m,
							R,
							J,
							d,
							t.TermAs[Prod[Real, Real]]("«leaf»(k)"),
							M,
							ζ.Apply(k),
							t.TermAs[Fun[reading, Nat]]("λx:(num → num). a(x, k)"),
							y.Apply(k))), "h")
					t.Take(t.TermAs[signal]("λi:D. λx:(num → num). h(a(x, k))"))
					t.Show(
						"The same letter code gives both endpoints and the supplies at every slope",
						By(readings))
				}))
			g, inputsRead := arg.ObtainAs[Fun[Nat, signal]](
				"Choose a reading at each active leaf",
				"∃g:(num → D → (num → num) → num). ∀k:num. "+
					"    k < 2 ^ n + 1 ⇒ «reading»(k, G(k), b(k), σ(k), φ(k), g(k))",
				By(each))

			double := arg.TermAs[Nat]("2 * L(0)")
			projectionsAtRoot := arg.Have(
				"The coordinates of the root vector are additive",
				"∀c:num. c < 2 * L(0) ⇒ group_homomorphism(V(2 * L(0)), «additive», λx:num. ψ(2 * L(0), x, c))",
				By(
					field,
					finiteF,
					codes.At(double),
					VectorCodingProjections.At(F, double, V.Apply(double), ψ.Apply(double))))
			degree := arg.Have(
				"Every root slot has degree at most the output length",
				"∀s:prod(num, num). s ∈ slot_positions(2 * L(0)) ⇒ fst(s) ≤ 2 * L(0)",
				Simp(Fwd(SlotPositionsDef)),
				BySets(pairs.Fst, nat_order.LessEqOfLessThan))
			slotValues := arg.Have(
				"Root slot values lie in the corresponding degree subgroup and the quotient",
				Statement{
					Binders:    "∀s:prod(num, num). ∀x:num.",
					Hypotheses: []string{"s ∈ slot_positions(2 * L(0))", "x ∈ Z.carrier"},
					Conclusion: "u(s, x) ∈ A₁(fst(s)).carrier ∧ u(s, x) ∈ Q.carrier",
				},
				Derive(func(t *Argument) {
					s := t.FixAs[Prod[Nat, Nat]]("s")
					x := t.FixAs[Nat]("x")
					domain := t.Assume()
					slot := t.TermAs[reading]("u(s)")
					t.Show(
						"Use both slot homomorphisms",
						By(
							domain,
							treeData[3].At(s),
							group_homomorphism.MapIn.At(Z, A1.Apply(t.TermAs[Nat]("fst(s)")), slot, x),
							group_homomorphism.MapIn.At(Z, Q, slot, x)))
				}))

			tags := arg.Have(
				"Each root coordinate is recovered by truncating its leading slot",
				Statement{
					Binders:    "∀c:num.",
					Hypotheses: []string{"c < 2 * L(0)"},
					Conclusion: "group_homomorphism(V(2 * L(0)), «additive», λx:num. ψ(2 * L(0), x, c)) ∧ " +
						"(∀x:num. " +
						"    x ∈ Z.carrier ⇒ " +
						"    ω(x) = «total»(2 * L(0), u, x) ∧ " +
						"    «digit»(ρ, x, c) ∈ «additive».carrier ∧ " +
						"    τ(c, u((c, 0), x)) = ι(c, «digit»(ρ, x, c)) ∧ " +
						"    (∀s:prod(num, num). " +
						"        s ∈ slot_positions(2 * L(0)) ⇒ " +
						"        u(s, x) ∈ Q.carrier ∧ (c < fst(s) ⇒ τ(c, u(s, x)) = Y(c).one)))",
				},
				Derive(func(t *Argument) {
					c := t.FixAs[Nat]("c")
					below := t.Assume()
					present := t.Have(
						"The leading slot at this degree is present",
						"(c, 0) ∈ slot_positions(2 * L(0))",
						Simp(Fwd(SlotPositionsDef)),
						BySets(below))
					t.Show(
						"Compare the coordinate projection with the root sum",
						SplitConj(
							Case(
								"The projection is additive",
								By(below, projectionsAtRoot.At(c))),
							Case(
								"Truncation acts on one degree and kills the higher ones",
								Derive(func(q *Argument) {
									x := q.FixAs[Nat]("x")
									member := q.Assume()
									digitIn := q.Have(
										"The field reading and its projection preserve membership",
										"«digit»(ρ, x, c) ∈ «additive».carrier",
										By(
											member,
											treeData[6],
											below,
											projectionsAtRoot.At(c),
											group_homomorphism.MapIn.At(Z, V.Apply(double), ρ, x),
											group_homomorphism.MapIn.At(
												V.Apply(double),
												q.TermAs[GroupOps[Nat]]("«additive»"),
												q.TermAs[reading]("λt:num. ψ(2 * L(0), t, c)"),
												q.TermAs[Nat]("ρ(x)"))))
									leadingIn := q.Have(
										"The leading slot belongs to the degree c subgroup",
										"u((c, 0), x) ∈ A₁(c).carrier",
										By(
											member,
											present,
											slotValues.At(q.TermAs[Prod[Nat, Nat]]("(c, 0)"), x),
											pairs.Fst.At(c, q.TermAs[Nat]("0"))))
									truncation := q.Have(
										"On this subgroup the truncation factors through the leading coefficient",
										"τ(c, u((c, 0), x)) = ι(c, «digit»(ρ, x, c))",
										By(below, member, leadingIn, treeData[7].At(x, c), truncations.At(c)))
									higher := q.Have(
										"All higher slots lie in the kernel of truncation",
										Statement{
											Binders:    "∀s:prod(num, num).",
											Hypotheses: []string{"s ∈ slot_positions(2 * L(0))"},
											Conclusion: "u(s, x) ∈ Q.carrier ∧ (c < fst(s) ⇒ τ(c, u(s, x)) = Y(c).one)",
										},
										By(below, member, degree, slotValues, truncations.At(c)))
									q.Show(
										"The full sum has the required coordinate and vanishing laws",
										By(member, treeData[5].At(x), digitIn, truncation, higher))
								}))))
				}))

			arg.Take(G)
			arg.Take(b)
			arg.Take(σ)
			arg.Take(φ)
			arg.Take(T)
			arg.Take(Z)
			arg.Take(u)
			arg.Take(ω)
			arg.Take(ρ)
			arg.Take(g)
			arg.Show(
				"Use the same refined tree for every realization and slope",
				By(refined, inputsRead, tags))
		}),
})}
