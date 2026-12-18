package pl_profiles

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MatchingTaps — the infimal convolution of two finite affine maxima,
// bounded below at one point, is attained on the plane and is the maximum
// of a finite table whose taps have matching barycentric slopes. A height
// bounds the split cost exactly when its packed coordinates satisfy a row
// for each pair of taps; projecting away the split coordinates leaves
// finitely many multipliers, and those of positive total weight, normalized,
// are the output taps. The cancelled columns make the two marginals agree
// on the slope, and the lower bound at one input forces the table to be
// nonempty.
var MatchingTaps = matchingTapsThm{family.Add(registry.ProofEntry{
	Name: "MatchingTaps",
	Key:  "prop_2ff4f159eaa16ca6",
	Reading: "A bounded-below infimal convolution of two finite affine maxima is a " +
		"finite affine maximum. Each output slope has matching barycentric " +
		"representations on the two input tables, with the two weighted intercepts added.",
	Build: family.Sections(Statement{
		Binders: "∀S T:set(num → real). ∀f g:((num → real) → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"finite(T)",
			"T ≠ ∅",
			"f = tap_maximum(S)",
			"g = tap_maximum(T)",
			"∃x:(num → real). ∃b:real. " +
				"    vec⟨2⟩(real_of_num(0), x) ∧ " +
				"    (∀y:(num → real). vec⟨2⟩(real_of_num(0), y) ⇒ b ≤ f(y) + g(vec_add(real_sub, x, y)))",
		},
		Conclusion: "(∀x:(num → real). " +
			"    vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"    ∃y:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), y) ∧ " +
			"        plane_convolution(f, g, x) = f(y) + g(vec_add(real_sub, x, y))) ∧ " +
			"(∃C:set(num → real). " +
			"    finite(C) ∧ " +
			"    C ≠ ∅ ∧ " +
			"    (∀x:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), x) ⇒ plane_convolution(f, g, x) = tap_maximum(C, x)) ∧ " +
			"    (∀w:(num → real). " +
			"        w ∈ C ⇒ " +
			"        ∃a b:((num → real) → real). " +
			"            (∀u:(num → real). u ∈ S ⇒ &0 ≤ a(u)) ∧ " +
			"            Σ_{u∈S} a(u) = &1 ∧ " +
			"            (∀u:(num → real). u ∈ T ⇒ &0 ≤ b(u)) ∧ " +
			"            Σ_{u∈T} b(u) = &1 ∧ " +
			"            (∀i:num. i < 2 ⇒ w(i) = Σ_{u∈S} a(u) * u(i) ∧ w(i) = Σ_{u∈T} b(u) * u(i)) ∧ " +
			"            w(2) = Σ_{u∈S} a(u) * u(2) + Σ_{u∈T} b(u) * u(2)))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "λu x:(num → real). dot⟨2⟩(real_add, real_mul, u, x) + u(2)"},
			// In the packed vector (x₀, x₁, h, y₀, y₁), a row evaluates
			// the slope contribution of r(y) + q(x−y) − h. The bound
			// moves the two intercepts to the right-hand side.
			{Name: "row", Text: "λr q:(num → real). λj:num. " +
				"    COND(j < 2, q(j), COND(j = 2, -&1, COND(j = 3, r(0) - q(0), r(1) - q(1))))"},
			{Name: "split", Text: "λz:(num → real). λj:num. COND(j < 2, z(j + 3), &0)"},
			{Name: "height", Text: "λx:(num → real). λh:real. λj:num. COND(j < 2, x(j), h)"},
			{Name: "packed", Text: "λx y:(num → real). λh:real. λj:num. " +
				"    «height»(x, COND(j = 2, h, COND(j = 3, y(0), y(1))), j)"},
			{Name: "weight", Text: "λm:num. λw:(num → real). Σ_{i<m} w(i)"},
			{Name: "col", Text: "λm:num. λw:(num → real). λq:(num → num → real). λj:num. " +
				"    Σ_{i<m} w(i) * q(i, j)"},
			{Name: "residual", Text: "λm:num. λr q:(num → num → real). λw x:(num → real). λh:real. " +
				"    Σ_{i<m} w(i) * (Σ_{j<3} «row»(r(i), q(i), j) * «height»(x, h, j) + (r(i, 2) + q(i, 2)))"},
			{Name: "normalTap", Text: "λm:num. λr q:(num → num → real). λw:(num → real). λj:num. " +
				"    COND(j < 2, «col»(m, w, q, j), «col»(m, w, r, 2) + «col»(m, w, q, 2)) / «weight»(m, w)"},
			{Name: "affineRow", Text: "λr q x:(num → real). λh:real. " +
				"    Σ_{j<3} «row»(r, q, j) * «height»(x, h, j) + (r(2) + q(2))"},
			{Name: "indices", Text: "λm:num. {i:num | i < m}"},
			{Name: "fibre", Text: "λm:num. λq:(num → num → real). λu:(num → real). " +
				"    {i:num | i ∈ «indices»(m) ∧ q(i) = u}"},
			// Collect the weights of all rows selecting the same tap.
			{Name: "fibreWeight", Text: "λm:num. λq:(num → num → real). λw:(num → real). λu:(num → real). " +
				"    sum(«fibre»(m, q, u), w)"},
			{Name: "marginal", Text: "λm:num. λq:(num → num → real). λw:(num → real). λu:(num → real). " +
				"    «fibreWeight»(m, q, w, u) / «weight»(m, w)"},
			{Name: "positive", Text: "λm:num. λD:set(num → real). " +
				"    {w:(num → real) | w ∈ D ∧ &0 < «weight»(m, w)}"},
			{Name: "tapTable", Text: "λm:num. λr q:(num → num → real). λD:set(num → real). " +
				"    image(«normalTap»(m, r, q), «positive»(m, D))"},
			{Name: "cost", Text: "λf g:((num → real) → real). λx y:(num → real). " +
				"    f(y) + g(vec_add(real_sub, x, y))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			finiteTapMaximum := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
				},
				Conclusion: "(∃u:(num → real). u ∈ S ∧ «tap»(u, x) = tap_maximum(S, x)) ∧ " +
					"(∀u:(num → real). u ∈ S ⇒ «tap»(u, x) ≤ tap_maximum(S, x))",
			},
				func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], x *Arrow[Nat, Real], finiteS, nonemptyS Fact) {
					maximum := a.Have(
						"The table maximum is the supremum of the tap evaluations",
						"tap_maximum(S, x) = sup(image(λu:(num → real). «tap»(u, x), S))",
						Simp(Rev(finite_polyhedra.PlaneTapDef)),
						By(TapMaximumImage.At(S, x)))
					a.Show(
						"A finite nonempty table attains the supremum of its evaluations",
						By(
							finiteS,
							nonemptyS,
							maximum,
							real_sup_inf.FiniteImageExtrema.At(
								S, a.TermAs[Fun[Fun[Nat, Real], Real]]("λu:(num → real). «tap»(u, x)"))))
				})
			splitTapCoordinates := ctx.Lemma("∀r q x y:(num → real). "+
				"    «tap»(r, y) + «tap»(q, vec_add(real_sub, x, y)) = "+
				"    q(0) * x(0) + q(1) * x(1) + (r(0) - q(0)) * y(0) + (r(1) - q(1)) * y(1) + (r(2) + q(2))",
				func(a *Argument, r, q, x, y *Arrow[Nat, Real]) {
					a.Show(
						"Read both taps and the difference in coordinates",
						Simp(Fwd(finite_polyhedra.PlaneDotCoordinates), Fwd(vec_space.VecAddDef)),
						ByArith())
				})
			pairCostBound := ctx.Lemma(Statement{
				Binders: "∀S T:set(num → real). ∀y z:(num → real). ∀h:real.",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"finite(T)",
					"T ≠ ∅",
				},
				Conclusion: "tap_maximum(S, y) + tap_maximum(T, z) ≤ h ⇔ " +
					"∀r q:(num → real). r ∈ S ∧ q ∈ T ⇒ «tap»(r, y) + «tap»(q, z) ≤ h",
			},
				func(
					a *Argument,
					S, T *Expr[Set[Fun[Nat, Real]]],
					y, z *Arrow[Nat, Real],
					h *Expr[Real],
					finiteS, nonemptyS, finiteT, nonemptyT Fact,
				) {
					first := a.Conjuncts(
						GroupPremises(finiteS, nonemptyS, At(finiteTapMaximum, S, y)),
						"The first maximum is attained",
						"The first maximum bounds the tap evaluations")
					second := a.Conjuncts(
						GroupPremises(finiteT, nonemptyT, At(finiteTapMaximum, T, z)),
						"The second maximum is attained",
						"The second maximum bounds the tap evaluations")
					a.Iff()
					a.Forward(
						"A bound on the sum of the maxima bounds every tap pair",
						func(b *Argument, cap Fact) {
							r := b.FixAs[Fun[Nat, Real]]("r")
							q := b.FixAs[Fun[Nat, Real]]("q")
							inTables := b.Assume()
							b.Show(
								"Add the two evaluation bounds",
								ByArith(first[1].At(r), second[1].At(q), cap, inTables))
						})
					a.Backward(
						"A bounded tap pair realizes the sum of the maxima",
						func(b *Argument, pairBound Fact) {
							r, firstAttains := b.UnpackAs[Fun[Nat, Real]](first[0], "r")
							q, secondAttains := b.UnpackAs[Fun[Nat, Real]](second[0], "q")
							b.Show(
								"Use the bound at the two maximizers",
								ByArith(secondAttains, firstAttains, pairBound.At(r, q)))
						})
				})
			extendInitialSum := ctx.Lemma("∀f:(num → real). ∀k:num. "+
				"    sum(«indices»(suc(k)), f) = sum(«indices»(k), f) + f(k)",
				func(a *Argument, f *Arrow[Nat, Real], k *Expr[Nat]) {
					a.Show(
						"The segment below k + 1 adds the term at k",
						By(real_sum.BelowClauses.At(f)))
				})
			firstThreeTerms := ctx.Lemma("∀f:(num → real). «weight»(3, f) = f(0) + f(1) + f(2)",
				func(a *Argument, f *Arrow[Nat, Real]) {
					a.Show(
						"Add the terms at 0, 1 and 2 to the empty sum",
						ByArith(
							real_sum.BelowClauses.At(f),
							At(extendInitialSum, f, a.TermAs[Nat]("0")),
							At(extendInitialSum, f, a.TermAs[Nat]("1")),
							At(extendInitialSum, f, a.TermAs[Nat]("2"))))
				})
			firstFiveTerms := ctx.Lemma("∀f:(num → real). «weight»(5, f) = f(0) + f(1) + f(2) + f(3) + f(4)",
				func(a *Argument, f *Arrow[Nat, Real]) {
					a.Show(
						"Add the terms at 3 and 4 to the first three",
						ByArith(
							At(firstThreeTerms, f),
							At(extendInitialSum, f, a.TermAs[Nat]("3")),
							At(extendInitialSum, f, a.TermAs[Nat]("4"))))
				})
			fullRowCoordinates := ctx.Lemma("∀r q z:(num → real). "+
				"    «weight»(5, λj:num. «row»(r, q, j) * z(j)) = "+
				"    q(0) * z(0) + q(1) * z(1) - z(2) + (r(0) - q(0)) * z(3) + (r(1) - q(1)) * z(4)",
				func(a *Argument, r, q, z *Arrow[Nat, Real]) {
					a.Show(
						"Read the row's five entries",
						ByArith(At(firstFiveTerms, a.TermAs[Fun[Nat, Real]]("λj:num. «row»(r, q, j) * z(j)"))))
				})
			retainedRowCoordinates := ctx.Lemma("∀r q z:(num → real). "+
				"    «weight»(3, λj:num. «row»(r, q, j) * z(j)) = q(0) * z(0) + q(1) * z(1) - z(2)",
				func(a *Argument, r, q, z *Arrow[Nat, Real]) {
					a.Show(
						"Read the row's first three entries",
						ByArith(At(firstThreeTerms, a.TermAs[Fun[Nat, Real]]("λj:num. «row»(r, q, j) * z(j)"))))
				})
			recoveredSplitIsPlane := ctx.Lemma("∀z:(num → real). vec⟨2⟩(&0, λj:num. «split»(z, j))",
				func(a *Argument, z *Arrow[Nat, Real]) {
					a.Show(
						"The split vanishes from the third coordinate on",
						ByArith(vec_space.VecDef))
				})
			packedCoordinates := ctx.Lemma(Statement{
				Binders: "∀x y:(num → real). ∀h:real. ∀j:num.",
				Hypotheses: []string{
					"j < 3",
				},
				Conclusion: "«packed»(x, y, h, j) = «height»(x, h, j)",
			},
				func(a *Argument, x, y *Arrow[Nat, Real], h *Expr[Real], j *Expr[Nat], retainedIndex Fact) {
					a.Show(
						"The first three packed coordinates are the input and the height",
						ByArith(retainedIndex))
				})
			packedRowBound := ctx.Lemma("∀r q x y:(num → real). ∀h:real. "+
				"    «weight»(5, λj:num. «row»(r, q, j) * «packed»(x, y, h, j)) ≤ -(r(2) + q(2)) ⇔ "+
				"    «tap»(r, y) + «tap»(q, vec_add(real_sub, x, y)) ≤ h",
				func(a *Argument, r, q, x, y *Arrow[Nat, Real], h *Expr[Real]) {
					row := At(fullRowCoordinates, r, q, a.TermAs[Fun[Nat, Real]]("λj:num. «packed»(x, y, h, j)"))
					splitCost := At(splitTapCoordinates, r, q, x, y)
					a.Iff()
					a.Forward(
						"The packed row implies the bound on the split cost",
						func(b *Argument, packedRow Fact) {
							b.Show(
								"Both sides expand to the same coordinates",
								ByArith(packedRow, row, splitCost))
						})
					a.Backward(
						"A bounded split cost satisfies the packed row",
						func(b *Argument, splitBound Fact) {
							b.Show(
								"Both sides expand to the same coordinates",
								ByArith(splitBound, row, splitCost))
						})
				})
			liftedRowBound := ctx.Lemma(Statement{
				Binders: "∀r q x z:(num → real). ∀h:real.",
				Hypotheses: []string{
					"∀j:num. j < 3 ⇒ z(j) = «height»(x, h, j)",
				},
				Conclusion: "«weight»(5, λj:num. «row»(r, q, j) * z(j)) ≤ -(r(2) + q(2)) ⇔ " +
					"«tap»(r, λj:num. «split»(z, j)) + «tap»(q, vec_add(real_sub, x, λj:num. «split»(z, j))) ≤ h",
			},
				func(a *Argument, r, q, x, z *Arrow[Nat, Real], h *Expr[Real], retained Fact) {
					firstCoordinate := a.Have(
						"the lift keeps the first coordinate",
						"z(0) = x(0)",
						ByArith(retained.At(a.TermAs[Nat]("0"))))
					secondCoordinate := a.Have(
						"the lift keeps the second coordinate",
						"z(1) = x(1)",
						ByArith(retained.At(a.TermAs[Nat]("1"))))
					height := retained.At(a.TermAs[Nat]("2"))
					firstSlope := Scaled(a.TermAs[Real]("q(0)"), firstCoordinate)
					secondSlope := Scaled(a.TermAs[Real]("q(1)"), secondCoordinate)
					row := At(fullRowCoordinates, r, q, z)
					splitCost := At(splitTapCoordinates, r, q, x, a.TermAs[Fun[Nat, Real]]("λj:num. «split»(z, j)"))
					a.Iff()
					a.Forward(
						"a feasible lifted row bounds the pair's cost",
						func(b *Argument, feasible Fact) {
							b.Show(
								"rewrite the row with the recovered split",
								ByArith(feasible, firstSlope, secondSlope, height, row, splitCost))
						})
					a.Backward(
						"a cost bound at the recovered split satisfies the row",
						func(b *Argument, costBound Fact) {
							b.Show(
								"insert the retained coordinates in the row",
								ByArith(costBound, firstSlope, secondSlope, height, row, splitCost))
						})
				})
			pairRowSystem := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀r q:(num → num → real). ∀S T:set(num → real). ∀x:(num → real). ∀h:real.",
				Hypotheses: []string{
					"finite(S)", "S ≠ ∅", "finite(T)", "T ≠ ∅",
					"∀i:num. i < m ⇒ r(i) ∈ S ∧ q(i) ∈ T",
					"∀u v:(num → real). u ∈ S ∧ v ∈ T ⇒ ∃i:num. i < m ∧ r(i) = u ∧ q(i) = v",
				},
				Conclusion: "(∃z:(num → real). " +
					"    (∀j:num. j < 3 ⇒ z(j) = «height»(x, h, j)) ∧ " +
					"    (∀i:num. " +
					"        i < m ⇒ «weight»(5, λj:num. «row»(r(i), q(i), j) * z(j)) ≤ -(r(i, 2) + q(i, 2)))) ⇔ " +
					"∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(tap_maximum(S), tap_maximum(T), x, y) ≤ h",
			}, func(
				a *Argument,
				m *Expr[Nat],
				r, q *Arrow2[Nat, Nat, Real],
				S, T *Expr[Set[Fun[Nat, Real]]],
				x *Arrow[Nat, Real],
				h *Expr[Real],
				finiteS, nonemptyS, finiteT, nonemptyT, listedPairs, enumeratePairs Fact,
			) {
				a.Iff()
				a.Forward(
					"decode a feasible row vector as a planar split",
					func(c *Argument, feasible Fact) {
						z, equations := c.UnpackAs[Fun[Nat, Real]](feasible, "z")
						feasibleData := c.Conjuncts(
							equations,
							"the retained coordinates contain x and the height",
							"every row inequality holds")
						retainedCoordinates, rowBounds := feasibleData[0], feasibleData[1]
						y := c.TermAs[Fun[Nat, Real]]("λj:num. «split»(z, j)")
						complementarySplit := c.TermAs[Fun[Nat, Real]]("vec_add(real_sub, x, λj:num. «split»(z, j))")
						allPairs := c.Have(
							"each pair of taps appears in a feasible row",
							Statement{
								Binders:    "∀u v:(num → real).",
								Hypotheses: []string{"u ∈ S", "v ∈ T"},
								Conclusion: "«tap»(u, λj:num. «split»(z, j)) + " +
									"«tap»(v, vec_add(real_sub, x, λj:num. «split»(z, j))) ≤ " +
									"h",
							},
							Derive(func(d *Argument) {
								u := d.FixAs[Fun[Nat, Real]]("u")
								v := d.FixAs[Fun[Nat, Real]]("v")
								allowed := d.Assume()
								i, row := d.ObtainAs[Nat](
									"find the row of this pair",
									"∃i:num. i < m ∧ r(i) = u ∧ q(i) = v",
									By(allowed, enumeratePairs.At(u, v)))
								d.Show(
									"the corresponding row bounds the two affine values",
									By(
										row,
										rowBounds.At(i),
										retainedCoordinates,
										At(liftedRowBound, d.TermAs[Fun[Nat, Real]]("r(i)"), d.TermAs[Fun[Nat, Real]]("q(i)"), x, z, h)))
							}))
						c.Take(y)
						c.Show(
							"the decoded split is a plane point whose cost is at most the height",
							SplitConjAll(
								Case(
									"the decoded split has only two coordinates",
									By(At(recoveredSplitIsPlane, z))),
								Case(
									"taking both finite maxima preserves the row bound",
									By(
										finiteS,
										nonemptyS,
										finiteT,
										nonemptyT,
										allPairs,
										At(pairCostBound, S, T, y, complementarySplit, h))),
							))
					})
				a.Backward(
					"encode a planar split into the five retained and eliminated slots",
					func(c *Argument, existsSplit Fact) {
						y, costBound := c.UnpackAs[Fun[Nat, Real]](existsSplit, "y")
						complementarySplit := c.TermAs[Fun[Nat, Real]]("vec_add(real_sub, x, y)")
						allPairs := c.Have(
							"the two maxima bound every row pair",
							"∀u v:(num → real). u ∈ S ∧ v ∈ T ⇒ «tap»(u, y) + «tap»(v, vec_add(real_sub, x, y)) ≤ h",
							By(
								finiteS,
								nonemptyS,
								finiteT,
								nonemptyT,
								costBound,
								At(pairCostBound, S, T, y, complementarySplit, h)))
						c.Take(c.TermAs[Fun[Nat, Real]]("λj:num. «packed»(x, y, h, j)"))
						c.Show(
							"the packed vector satisfies every row",
							SplitConjAll(
								Case(
									"the first three coordinates recover the input and height",
									By(At(packedCoordinates, x, y, h))),
								Case(
									"each row inequality follows from its pair of affine values",
									Derive(func(d *Argument) {
										i := d.FixAs[Nat]("i")
										index := d.Assume()
										u := d.TermAs[Fun[Nat, Real]]("r(i)")
										v := d.TermAs[Fun[Nat, Real]]("q(i)")
										d.Show(
											"substitute the two taps indexed by this row",
											By(index, listedPairs.At(i), allPairs.At(u, v), At(packedRowBound, u, v, x, y, h)))
									})),
							))
					})
			})

			projectPairRows := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀r q:(num → num → real). ∀S T:set(num → real).",
				Hypotheses: []string{
					"finite(S)", "S ≠ ∅", "finite(T)", "T ≠ ∅",
					"∀i:num. i < m ⇒ r(i) ∈ S ∧ q(i) ∈ T",
					"∀u v:(num → real). u ∈ S ∧ v ∈ T ⇒ ∃i:num. i < m ∧ r(i) = u ∧ q(i) = v",
				},
				Conclusion: "∃D:set(num → real). " +
					"    finite(D) ∧ " +
					"    (∀w:(num → real). " +
					"        w ∈ D ⇒ " +
					"        (∀i:num. i < m ⇒ &0 ≤ w(i)) ∧ " +
					"        (∀j:num. j < 2 ⇒ «weight»(m, λi:num. w(i) * (r(i, j) - q(i, j))) = &0)) ∧ " +
					"    (∀x:(num → real). ∀h:real. " +
					"        (∀w:(num → real). w ∈ D ⇒ «residual»(m, r, q, w, x, h) ≤ &0) ⇔ " +
					"        ∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(tap_maximum(S), tap_maximum(T), x, y) ≤ h)",
			}, func(a *Argument, m *Expr[Nat], r, q *Arrow2[Nat, Nat, Real], S, T *Expr[Set[Fun[Nat, Real]]],
				finiteS, nonemptyS, finiteT, nonemptyT, listedPairs, enumeratePairs Fact) {
				rows := a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. «row»(r(i), q(i), j)")
				bounds := a.TermAs[Fun[Nat, Real]]("λi:num. -(r(i, 2) + q(i, 2))")
				coordinateRange := a.Have(
					"three coordinates are retained out of five",
					"3 ≤ 5",
					ByArith())
				D, projection := a.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(coordinateRange,
						finite_polyhedra.FiniteProjection.At(m, a.TermAs[Nat]("5"), a.TermAs[Nat]("3"), rows, bounds)),
					"D")
				projected := a.Conjuncts(
					projection,
					"the multiplier table is finite",
					"multipliers cancel the eliminated columns",
					"the projected inequalities characterize feasible retained coordinates")
				a.Take(D)
				a.Show(
					"the multiplier table of the finite projection has the three properties",
					SplitConjAll(
						Case(
							"finite projection supplies finitely many multipliers",
							By(projected[0])),
						Case(
							"each multiplier is nonnegative and pairs equal slopes",
							Derive(func(c *Argument) {
								w := c.FixAs[Fun[Nat, Real]]("w")
								inTable := c.Assume()
								projectionWeight := c.Have(
									"read the sign and cancellation conditions",
									"(∀i:num. i < m ⇒ &0 ≤ w(i)) ∧ "+
										"(∀j:num. 3 ≤ j ∧ j < 5 ⇒ «weight»(m, λi:num. w(i) * «row»(r(i), q(i), j)) = &0)",
									By(inTable, projected[1].At(w)))
								weightData := c.Conjuncts(
									projectionWeight,
									"weights are nonnegative",
									"weighted eliminated columns vanish")
								c.Show(
									"the multiplier is nonnegative and balances the slopes",
									SplitConjAll(
										Case(
											"keep the nonnegative weights",
											By(weightData[0])),
										Case(
											"the difference of weighted slopes is exactly the eliminated column",
											Derive(func(d *Argument) {
												d.FixAs[Nat]("j")
												coordinate := d.Assume()
												eliminated := d.Have(
													"use cancellation in the corresponding column",
													"«weight»(m, λi:num. w(i) * «row»(r(i), q(i), j + 3)) = &0",
													ByArith(coordinate, weightData[1].At(d.TermAs[Nat]("j + 3"))))
												sameWeights := d.Have(
													"read the column as the difference of slopes",
													"∀i:num. w(i) * (r(i, j) - q(i, j)) = w(i) * «row»(r(i), q(i), j + 3)",
													Derive(func(e *Argument) {
														e.FixAs[Nat]("i")
														e.Cases(e.Term("j = 0"))
														e.When(
															"the first eliminated column compares first coordinates",
															func(z *Argument, first Fact) {
																z.Show(
																	"read column three",
																	ByArith(first))
															})
														e.Otherwise(
															"the other eliminated column compares second coordinates",
															func(z *Argument, second Fact) {
																atOne := z.Have(
																	"the remaining slope coordinate is one",
																	"j = 1",
																	ByArith(coordinate, second))
																z.Show(
																	"read column four",
																	ByArith(atOne))
															})
													}))
												d.Show(
													"sum the pointwise column identity",
													By(
														eliminated,
														sameWeights,
														real_sum.CongruenceEverywhere.At(d.TermAs[Set[Nat]]("«indices»(m)"),
															d.TermAs[Fun[Nat, Real]]("λi:num. w(i) * (r(i, j) - q(i, j))"),
															d.TermAs[Fun[Nat, Real]]("λi:num. w(i) * «row»(r(i), q(i), j + 3)"))))
											})),
									))
							})),
						Case(
							"read the projected residuals as the feasible split heights",
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Real]]("x")
								h := c.FixAs[Real]("h")
								packed := c.TermAs[Fun[Nat, Real]]("λj:num. «height»(x, h, j)")
								epigraph := c.Simplified(projected[2], Fwd(real_ring.RealSubDef), Fwd(real_ring.NegNeg))
								epigraph = c.Simplified(epigraph, Rev(real_ring.RealSubDef))
								c.Show(
									"specialize the retained vector and interpret its feasible rows",
									By(
										finiteS,
										nonemptyS,
										finiteT,
										nonemptyT,
										listedPairs,
										enumeratePairs,
										epigraph.At(packed),
										At(pairRowSystem, m, r, q, S, T, x, h)))
							})),
					))
			})

			weightedRowCoordinates := ctx.Lemma("∀m:num. "+
				"∀r q:(num → num → real). "+
				"∀w x:(num → real). "+
				"∀h:real. "+
				"    «residual»(m, r, q, w, x, h) = "+
				"    «col»(m, w, q, 0) * x(0) + "+
				"    «col»(m, w, q, 1) * x(1) - "+
				"    «weight»(m, w) * h + "+
				"    («col»(m, w, r, 2) + «col»(m, w, q, 2))",
				func(
					a *Argument,
					m *Expr[Nat],
					r, q *Arrow2[Nat, Nat, Real],
					w, x *Arrow[Nat, Real],
					h *Expr[Real],
				) {
					indices := a.TermAs[Set[Nat]]("«indices»(m)")
					rowExpansion := a.Have(
						"Expand the contribution of a row into weighted coordinates and intercepts",
						"∀i:num. "+
							"    w(i) * «affineRow»(r(i), q(i), x, h) = "+
							"    w(i) * q(i, 0) * x(0) + w(i) * q(i, 1) * x(1) - w(i) * h + (w(i) * r(i, 2) + w(i) * q(i, 2))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Show(
								"scale the row identity by its multiplier",
								ByArith(Scaled(b.TermAs[Real]("w(i)"),
									At(retainedRowCoordinates,
										b.TermAs[Fun[Nat, Real]]("r(i)"), b.TermAs[Fun[Nat, Real]]("q(i)"),
										b.TermAs[Fun[Nat, Real]]("λj:num. «height»(x, h, j)")))))
						}))
					expandedResidual := a.Have(
						"Replace each row contribution by its affine expansion",
						"«residual»(m, r, q, w, x, h) = "+
							"«weight»(m, "+
							"    λi:num. "+
							"        w(i) * q(i, 0) * x(0) + "+
							"        w(i) * q(i, 1) * x(1) - "+
							"        w(i) * h + "+
							"        (w(i) * r(i, 2) + w(i) * q(i, 2)))",
						By(
							rowExpansion,
							real_sum.CongruenceEverywhere.At(
								indices,
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * «affineRow»(r(i), q(i), x, h)"),
								a.TermAs[Fun[Nat, Real]](
									"λi:num. "+
										"    w(i) * q(i, 0) * x(0) + "+
										"    w(i) * q(i, 1) * x(1) - "+
										"    w(i) * h + "+
										"    (w(i) * r(i, 2) + w(i) * q(i, 2))"))))
					distributed := a.Have(
						"distribute the sum over the separate coordinates and the intercept",
						"«residual»(m, r, q, w, x, h) = "+
							"«weight»(m, λi:num. w(i) * q(i, 0) * x(0)) + "+
							"«weight»(m, λi:num. w(i) * q(i, 1) * x(1)) - "+
							"«weight»(m, λi:num. w(i) * h) + "+
							"(«col»(m, w, r, 2) + «col»(m, w, q, 2))",
						ByArith(
							expandedResidual,
							At(num_segment.FiniteBelowStrict, m),
							real_sum.Add.At(
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 0) * x(0) + w(i) * q(i, 1) * x(1) - w(i) * h"),
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, 2) + w(i) * q(i, 2)"),
								indices),
							real_sum.Sub.At(
								indices,
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 0) * x(0) + w(i) * q(i, 1) * x(1)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * h")),
							real_sum.Add.At(
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 0) * x(0)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 1) * x(1)"),
								indices),
							real_sum.Add.At(
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, 2)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 2)"),
								indices)))
					a.Show(
						"take the common coordinate and height factors out of the sums",
						ByArith(
							distributed,
							real_sum.ScalarRight.At(
								a.TermAs[Real]("x(0)"), a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 0)"), indices),
							real_sum.ScalarRight.At(
								a.TermAs[Real]("x(1)"), a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, 1)"), indices),
							real_sum.ScalarRight.At(h, w, indices)))
				})
			normalizePositiveRow := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀r q:(num → num → real). ∀w x:(num → real). ∀h:real.",
				Hypotheses: []string{
					"&0 < «weight»(m, w)",
				},
				Conclusion: "«residual»(m, r, q, w, x, h) ≤ &0 ⇔ " +
					"dot⟨2⟩(real_add, real_mul, λj:num. «normalTap»(m, r, q, w, j), x) + " +
					"«normalTap»(m, r, q, w, 2) ≤ " +
					"h",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					r, q *Arrow2[Nat, Nat, Real],
					w, x *Arrow[Nat, Real],
					h *Expr[Real],
					positive Fact,
				) {
					total := a.TermAs[Real]("«weight»(m, w)")
					tap := a.TermAs[Fun[Nat, Real]]("«normalTap»(m, r, q, w)")
					evaluation := a.Have(
						"The total weight times the normalized tap recovers the weighted coefficients",
						"«weight»(m, w) * «tap»(«normalTap»(m, r, q, w), x) = "+
							"«col»(m, w, q, 0) * x(0) + «col»(m, w, q, 1) * x(1) + («col»(m, w, r, 2) + «col»(m, w, q, 2))",
						ByArith(positive, Scaled(total, finite_polyhedra.PlaneDotCoordinates.At(tap, x))))
					residual := At(weightedRowCoordinates, m, r, q, w, x, h)
					a.Iff()
					a.Forward(
						"The weighted row bounds the normalized tap by the height",
						func(b *Argument, weightedBound Fact) {
							b.Show(
								"Cancel the positive total weight",
								ByArith(evaluation, weightedBound, positive, residual))
						})
					a.Backward(
						"The normalized tap bound implies the weighted row inequality",
						func(b *Argument, tapBound Fact) {
							b.Show(
								"Scale the bound by the positive total weight",
								ByArith(evaluation, tapBound, positive, residual))
						})
				})
			zeroWeightedSum := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀w f:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < m ⇒ &0 ≤ w(i)",
					"¬(&0 < «weight»(m, w))",
				},
				Conclusion: "«weight»(m, λi:num. w(i) * f(i)) = &0",
			},
				func(a *Argument, m *Expr[Nat], w, f *Arrow[Nat, Real], nonnegative, notPositive Fact) {
					indices := a.TermAs[Set[Nat]]("«indices»(m)")
					nonnegativeOnIndices := a.Have(
						"The weights are nonnegative on the summation set",
						"∀i:num. i ∈ «indices»(m) ⇒ &0 ≤ w(i)",
						BySets(nonnegative))
					zeroTotal := a.Have(
						"The nonnegative total must be zero",
						"«weight»(m, w) = &0",
						ByArith(notPositive, nonnegativeOnIndices, real_sum.Nonneg.At(indices, w)))
					vanishingContributions := a.Have(
						"Every weighted summand vanishes",
						"∀i:num. i ∈ «indices»(m) ⇒ w(i) * f(i) = &0",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							inRange := b.Assume()
							b.Show(
								"A nonnegative weight in a zero total is itself zero",
								ByArith(
									zeroTotal,
									inRange,
									nonnegativeOnIndices,
									At(num_segment.FiniteBelowStrict, m),
									real_sum.NonnegEqZero.At(indices, w, i)))
						}))
					a.Show(
						"Sum the vanishing terms",
						By(
							vanishingContributions,
							real_sum.EqZero.At(indices, a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * f(i)"))))
				})
			balancedMoments := ctx.Lemma(Statement{
				Binders: "∀m j:num. ∀r q:(num → num → real). ∀w:(num → real).",
				Hypotheses: []string{
					"«weight»(m, λi:num. w(i) * (r(i, j) - q(i, j))) = &0",
				},
				Conclusion: "«col»(m, w, r, j) = «col»(m, w, q, j)",
			},
				func(
					a *Argument,
					m, j *Expr[Nat],
					r, q *Arrow2[Nat, Nat, Real],
					w *Arrow[Nat, Real],
					balanced Fact,
				) {
					indices := a.TermAs[Set[Nat]]("«indices»(m)")
					distributed := a.Have(
						"Distribute the row weight over the coordinate difference",
						"∀i:num. w(i) * (r(i, j) - q(i, j)) = w(i) * r(i, j) - w(i) * q(i, j)",
						a.ForEach(func(_ *Expr[Nat]) Action { return ByArith() }))
					a.Show(
						"The vanishing sum of differences is the difference of the two column sums",
						ByArith(
							distributed,
							balanced,
							At(num_segment.FiniteBelowStrict, m),
							real_sum.CongruenceEverywhere.At(
								indices,
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * (r(i, j) - q(i, j))"),
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, j) - w(i) * q(i, j)")),
							real_sum.Sub.At(
								indices,
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * r(i, j)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * q(i, j)"))))
				})
			nonnegativeFibre := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀q:(num → num → real). ∀w u:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < m ⇒ &0 ≤ w(i)",
				},
				Conclusion: "&0 ≤ «fibreWeight»(m, q, w, u)",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					q *Arrow2[Nat, Nat, Real],
					w, u *Arrow[Nat, Real],
					nonnegative Fact,
				) {
					nonnegativeOnFibre := a.Have(
						"The fibre is contained among the nonnegative row weights",
						"∀i:num. i ∈ «fibre»(m, q, u) ⇒ &0 ≤ w(i)",
						BySets(nonnegative))
					a.Show(
						"A sum of nonnegative weights is nonnegative",
						By(nonnegativeOnFibre, real_sum.Nonneg.At(a.TermAs[Set[Nat]]("«fibre»(m, q, u)"), w)))
				})
			groupFibreValues := ctx.Lemma(Statement{
				Binders: "∀m:num. " +
					"∀S:set(num → real). " +
					"∀q:(num → num → real). " +
					"∀w:(num → real). " +
					"∀f:((num → real) → real).",
				Hypotheses: []string{
					"∀i:num. i < m ⇒ q(i) ∈ S",
				},
				Conclusion: "Σ_{u∈S} «fibreWeight»(m, q, w, u) * f(u) = «weight»(m, λi:num. w(i) * f(q(i)))",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					S *Expr[Set[Fun[Nat, Real]]],
					q *Arrow2[Nat, Nat, Real],
					w *Arrow[Nat, Real],
					f *Arrow[Fun[Nat, Real], Real],
					listed Fact,
				) {
					weightedValues := a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * f(q(i))")
					coversProjectedRows := a.Have(
						"The image of the row indices lies in the table",
						"image(q, «indices»(m)) ⊆ S",
						BySets(listed))
					regroupedValues := a.Have(
						"Group the weighted values by their projected tap",
						"«weight»(m, λi:num. w(i) * f(q(i))) = Σ_{u∈S} «fibreWeight»(m, q, λi:num. w(i) * f(q(i)), u)",
						By(
							coversProjectedRows,
							At(num_segment.FiniteBelowStrict, m),
							real_sum.Regroup.At(a.TermAs[Set[Nat]]("«indices»(m)"), q, weightedValues, S)))
					factoredFibreTotals := a.Have(
						"A value is constant on each fibre and factors out of the fibre sum",
						"∀u:(num → real). "+
							"    «fibreWeight»(m, q, λi:num. w(i) * f(q(i)), u) = «fibreWeight»(m, q, w, u) * f(u)",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Real]]("u")
							fibre := b.TermAs[Set[Nat]]("«fibre»(m, q, u)")
							constantOnFibre := b.Have(
								"Every index in the fibre projects to the same tap",
								"∀i:num. i ∈ «fibre»(m, q, u) ⇒ w(i) * f(q(i)) = w(i) * f(u)",
								BySets())
							b.Show(
								"Factor the constant evaluation out of this fibre's weighted sum",
								By(
									constantOnFibre,
									real_sum.Congruence.At(fibre, weightedValues, b.TermAs[Fun[Nat, Real]]("λi:num. w(i) * f(u)")),
									real_sum.ScalarRight.At(b.TermAs[Real]("f(u)"), w, fibre)))
						}))
					a.Show(
						"Sum the fibre totals over the table",
						By(
							factoredFibreTotals,
							regroupedValues,
							real_sum.CongruenceEverywhere.At(
								S,
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λu:(num → real). «fibreWeight»(m, q, w, u) * f(u)"),
								a.TermAs[Fun[Fun[Nat, Real], Real]](
									"λu:(num → real). «fibreWeight»(m, q, λi:num. w(i) * f(q(i)), u)"))))
				})
			divideWeightedSum := ctx.Lemma("∀S:set(A). ∀w f:(A → real). ∀t:real. "+
				"    Σ_{u∈S} w(u) / t * f(u) = (Σ_{u∈S} w(u) * f(u)) / t",
				func(a *Argument, S *Expr[Set[A]], w, f *Arrow[A, Real], t *Expr[Real]) {
					divisorLast := a.Have(
						"Move the common divisor to the last factor of each summand",
						"∀u:A. w(u) * real_inv(t) * f(u) = w(u) * f(u) * real_inv(t)",
						a.ForEach(func(_ *Expr[A]) Action { return ByArith() }))
					a.Show(
						"Dividing by t multiplies by its inverse, a constant factor of the sum",
						Simp(Fwd(real_field.RealDivDef)),
						By(
							divisorLast,
							real_sum.CongruenceEverywhere.At(
								S,
								a.TermAs[Fun[A, Real]]("λu:A. w(u) * real_inv(t) * f(u)"),
								a.TermAs[Fun[A, Real]]("λu:A. w(u) * f(u) * real_inv(t)")),
							real_sum.ScalarRight.At(
								a.TermAs[Real]("real_inv(t)"),
								a.TermAs[Fun[A, Real]]("λu:A. w(u) * f(u)"),
								S)))
				})
			normalizedMarginal := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀S:set(num → real). ∀q:(num → num → real). ∀w:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < m ⇒ q(i) ∈ S ∧ &0 ≤ w(i)",
					"&0 < «weight»(m, w)",
				},
				Conclusion: "(∀u:(num → real). u ∈ S ⇒ &0 ≤ «marginal»(m, q, w, u)) ∧ " +
					"Σ_{u∈S} «marginal»(m, q, w, u) = &1 ∧ " +
					"(∀j:num. Σ_{u∈S} «marginal»(m, q, w, u) * u(j) = «col»(m, w, q, j) / «weight»(m, w))",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					S *Expr[Set[Fun[Nat, Real]]],
					q *Arrow2[Nat, Nat, Real],
					w *Arrow[Nat, Real],
					rows, positive Fact,
				) {
					weights := a.Have(
						"The row weights are nonnegative",
						"∀i:num. i < m ⇒ &0 ≤ w(i)",
						By(rows))
					points := a.Have(
						"Every row projects to a point in the table",
						"∀i:num. i < m ⇒ q(i) ∈ S",
						By(rows))
					weightedSum := a.Have(
						"Integrating over the marginal gives a normalized sum over rows",
						"∀f:((num → real) → real). "+
							"    Σ_{u∈S} «marginal»(m, q, w, u) * f(u) = (Σ_{i<m} w(i) * f(q(i))) / «weight»(m, w)",
						Derive(func(b *Argument) {
							f := b.FixAs[Fun[Fun[Nat, Real], Real]]("f")
							b.Show(
								"Group the rows by their projected point and divide by the total weight",
								By(
									points,
									At(groupFibreValues, m, S, q, w, f),
									At(b.Ctx().AtTypeVars(divideWeightedSum, TypeBinder.BindA[Fun[Nat, Real]]()),
										S, b.TermAs[Fun[Fun[Nat, Real], Real]]("«fibreWeight»(m, q, w)"), f,
										b.TermAs[Real]("«weight»(m, w)"))))
						}))
					a.Show(
						"The marginal is a probability distribution with the projected moments",
						SplitConj(
							Case(
								"The marginal is nonnegative and has total mass one",
								SplitConj(
									Case(
										"Each marginal weight is a nonnegative fibre total divided by a positive mass",
										Derive(func(b *Argument) {
											u := b.FixAs[Fun[Nat, Real]]("u")
											b.Assume()
											b.Show(
												"Divide the nonnegative fibre total by the positive mass",
												ByArith(positive, weights, At(nonnegativeFibre, m, q, w, u)))
										})),
									Case(
										"The constant function one gives the total mass",
										Derive(func(b *Argument) {
											sum := b.Simplified(
												weightedSum.At(b.TermAs[Fun[Fun[Nat, Real], Real]]("λu:(num → real). &1")),
												Fwd(real_ring.MulRightId))
											b.Show(
												"The normalized total is one",
												ByArith(sum, positive))
										})),
								)),
							Case(
								"The coordinate functions give the normalized moments",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("j")
									b.Show(
										"Evaluate the normalized sum on a coordinate function",
										By(weightedSum.At(b.TermAs[Fun[Fun[Nat, Real], Real]]("λu:(num → real). u(j)"))))
								})),
						))
				})
			matchingMarginals := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀S T:set(num → real). ∀r q:(num → num → real). ∀w:(num → real).",
				Hypotheses: []string{
					"∀i:num. i < m ⇒ r(i) ∈ S ∧ q(i) ∈ T ∧ &0 ≤ w(i)",
					"∀j:num. j < 2 ⇒ «weight»(m, λi:num. w(i) * (r(i, j) - q(i, j))) = &0",
					"&0 < «weight»(m, w)",
				},
				Conclusion: "∃a b:((num → real) → real). " +
					"    (∀u:(num → real). u ∈ S ⇒ &0 ≤ a(u)) ∧ " +
					"    Σ_{u∈S} a(u) = &1 ∧ " +
					"    (∀u:(num → real). u ∈ T ⇒ &0 ≤ b(u)) ∧ " +
					"    Σ_{u∈T} b(u) = &1 ∧ " +
					"    (∀i:num. " +
					"        i < 2 ⇒ " +
					"        «normalTap»(m, r, q, w, i) = Σ_{u∈S} a(u) * u(i) ∧ " +
					"        «normalTap»(m, r, q, w, i) = Σ_{u∈T} b(u) * u(i)) ∧ " +
					"    «normalTap»(m, r, q, w, 2) = Σ_{u∈S} a(u) * u(2) + Σ_{u∈T} b(u) * u(2)",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					S, T *Expr[Set[Fun[Nat, Real]]],
					r, q *Arrow2[Nat, Nat, Real],
					w *Arrow[Nat, Real],
					rows, balanced, positive Fact,
				) {
					firstMarginal := a.Have(
						"The first marginal has unit mass and the claimed moments",
						"(∀u:(num → real). u ∈ S ⇒ &0 ≤ «marginal»(m, r, w, u)) ∧ "+
							"Σ_{u∈S} «marginal»(m, r, w, u) = &1 ∧ "+
							"(∀j:num. Σ_{u∈S} «marginal»(m, r, w, u) * u(j) = «col»(m, w, r, j) / «weight»(m, w))",
						By(rows, positive, At(normalizedMarginal, m, S, r, w)))
					firstMoments := a.Conjuncts(
						firstMarginal,
						"the first marginal is nonnegative",
						"the first marginal has unit mass",
						"the first marginal's moments are the normalized weighted coordinates of the first taps")
					secondMarginal := a.Have(
						"The second marginal has unit mass and the claimed moments",
						"(∀u:(num → real). u ∈ T ⇒ &0 ≤ «marginal»(m, q, w, u)) ∧ "+
							"Σ_{u∈T} «marginal»(m, q, w, u) = &1 ∧ "+
							"(∀j:num. Σ_{u∈T} «marginal»(m, q, w, u) * u(j) = «col»(m, w, q, j) / «weight»(m, w))",
						By(rows, positive, At(normalizedMarginal, m, T, q, w)))
					secondMoments := a.Conjuncts(
						secondMarginal,
						"the second marginal is nonnegative",
						"the second marginal has unit mass",
						"the second marginal's moments are the normalized weighted coordinates of the second taps")
					a.Show(
						"Take the two normalized marginals as the matching weights",
						Witness(a.TermAs[Fun[Fun[Nat, Real], Real]]("λu:(num → real). «marginal»(m, r, w, u)")),
						Witness(a.TermAs[Fun[Fun[Nat, Real], Real]]("λu:(num → real). «marginal»(m, q, w, u)")),
						SplitConj(
							Case(
								"Both measures have unit mass and agree on the slope",
								SplitConj(
									Case(
										"Both marginals are nonnegative and have unit mass",
										By(firstMarginal, secondMarginal),
									),
									Case(
										"Each slope coordinate agrees in the two marginals",
										Derive(func(b *Argument) {
											i := b.FixAs[Nat]("i")
											isSlopeCoordinate := b.Assume()
											balancedColumnSums := b.Have(
												"cancellation equates the weighted column sums",
												"«col»(m, w, r, i) = «col»(m, w, q, i)",
												By(isSlopeCoordinate, balanced.At(i), At(balancedMoments, m, i, r, q, w)))
											b.Show(
												"both marginals give the same normalized slope",
												ByArith(isSlopeCoordinate, firstMoments[2].At(i), secondMoments[2].At(i), balancedColumnSums))
										}),
									),
								),
							),
							Case(
								"The intercept is the sum of the two normalized intercepts",
								ByArith(firstMoments[2].At(a.TermAs[Nat]("2")), secondMoments[2].At(a.TermAs[Nat]("2")), positive),
							),
						),
					)
				})
			normalizedTableBounds := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀r q:(num → num → real). ∀D:set(num → real). ∀x:(num → real). ∀h:real.",
				Hypotheses: []string{
					"∀w:(num → real). w ∈ D ⇒ ∀i:num. i < m ⇒ &0 ≤ w(i)",
				},
				Conclusion: "(∀v:(num → real). v ∈ «tapTable»(m, r, q, D) ⇒ «tap»(v, x) ≤ h) ⇔ " +
					"∀w:(num → real). w ∈ D ⇒ «residual»(m, r, q, w, x, h) ≤ &0",
			},
				func(a *Argument, m *Expr[Nat], r, q *Arrow2[Nat, Nat, Real], D *Expr[Set[Fun[Nat, Real]]],
					x *Arrow[Nat, Real], h *Expr[Real], nonnegative Fact) {
					a.Iff()
					a.Forward(
						"A bound on every normalized tap satisfies all projected rows",
						func(b *Argument, tapBounds Fact) {
							w := b.FixAs[Fun[Nat, Real]]("w")
							multiplier := b.Assume()
							b.Cases(b.Term("&0 < «weight»(m, w)"))
							b.When(
								"Normalize a row with positive total weight",
								func(c *Argument, positive Fact) {
									tap := c.TermAs[Fun[Nat, Real]]("«normalTap»(m, r, q, w)")
									inTable := c.Have(
										"The normalized row belongs to the table",
										"«normalTap»(m, r, q, w) ∈ «tapTable»(m, r, q, D)",
										BySets(positive, multiplier))
									c.Show(
										"Its tap bound gives the projected inequality",
										By(positive, inTable, tapBounds.At(tap), At(normalizePositiveRow, m, r, q, w, x, h)))
								})
							b.Otherwise(
								"A nonpositive total makes the projected row vanish",
								func(c *Argument, nonpositive Fact) {
									zero := c.Have(
										"The residual of this row is zero",
										"«residual»(m, r, q, w, x, h) = &0",
										By(
											nonpositive,
											multiplier,
											nonnegative.At(w),
											At(zeroWeightedSum, m, w, c.TermAs[Fun[Nat, Real]]("λi:num. «affineRow»(r(i), q(i), x, h)"))))
									c.Show(
										"The vanishing residual satisfies the projected inequality",
										ByArith(zero))
								})
						})
					a.Backward(
						"The projected inequalities bound each tap in the table",
						func(b *Argument, rowBounds Fact) {
							b.FixAs[Fun[Nat, Real]]("v")
							inTable := b.Assume()
							w, origin := b.ObtainAs[Fun[Nat, Real]](
								"A positive row of the projection produces this tap",
								"∃w:(num → real). w ∈ D ∧ &0 < «weight»(m, w) ∧ v = «normalTap»(m, r, q, w)",
								BySets(inTable),
								Named("w"))
							b.Show(
								"Its projected inequality is exactly the tap bound",
								By(origin, rowBounds.At(w), At(normalizePositiveRow, m, r, q, w, x, h)))
						})
				})
			enumerateTapPairs := ctx.Lemma(Statement{
				Binders: "∀S T:set(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"finite(T)",
				},
				Conclusion: "∃m:num. ∃r q:(num → num → real). " +
					"    (∀i:num. i < m ⇒ r(i) ∈ S ∧ q(i) ∈ T) ∧ " +
					"    (∀u v:(num → real). u ∈ S ∧ v ∈ T ⇒ ∃i:num. i < m ∧ r(i) = u ∧ q(i) = v)",
			},
				func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], finiteS, finiteT Fact) {
					pairsSet := a.TermAs[Set[Prod[Fun[Nat, Real], Fun[Nat, Real]]]]("set_cross(S, T)")
					size := a.TermAs[Nat]("card(set_cross(S, T))")
					finitePairs := a.Have(
						"Only finitely many tap pairs occur",
						"finite(set_cross(S, T))",
						By(finiteS, finiteT, finite_set.FiniteProduct.At(S, T)))
					_, enumeration := a.UnpackAs[Fun[Nat, Prod[Fun[Nat, Real], Fun[Nat, Real]]]](
						GroupPremises(finitePairs, num_segment.FiniteEnumeration.At(pairsSet)), "e")
					listing := a.Conjuncts(
						enumeration,
						"Every index lists a tap pair",
						"Every tap pair has an index",
						"Each pair is listed once")
					a.Take(size)
					a.Take(a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. fst(e(i))"))
					a.Take(a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. snd(e(i))"))
					a.Show(
						"The two projections list precisely the pairs of input taps",
						SplitConj(
							Case(
								"The listed projections lie in their respective tables",
								Derive(func(b *Argument) {
									i := b.FixAs[Nat]("i")
									below := b.Assume()
									b.Show(
										"Project the pair at this index",
										By(
											below,
											listing[0].At(i),
											set_product.InCrossProjections.At(S, T, b.TermAs[Prod[Fun[Nat, Real], Fun[Nat, Real]]]("e(i)"))))
								})),
							Case(
								"Every pair of input taps occurs",
								Derive(func(b *Argument) {
									u := b.FixAs[Fun[Nat, Real]]("u")
									v := b.FixAs[Fun[Nat, Real]]("v")
									both := b.Assume()
									i, occurs := b.ObtainAs[Nat](
										"The enumeration reaches the chosen tap pair",
										"∃i:num. i < card(set_cross(S, T)) ∧ e(i) = (u, v)",
										By(
											both,
											listing[1].At(b.TermAs[Prod[Fun[Nat, Real], Fun[Nat, Real]]]("(u, v)")),
											set_product.InCross.At(S, T, u, v)),
										Named("i"))
									b.Take(i)
									b.Show(
										"This index has the required projections",
										SplitConj(
											Case(
												"The index is in range and its first projection is the first tap",
												By(Normalized, occurs, pairs.Fst.At(u, v))),
											Case(
												"Its second projection is the second tap",
												By(Normalized, occurs, pairs.Snd.At(u, v))),
										))
								})),
						))
				})
			matchingTapEpigraph := ctx.Lemma(Statement{
				Binders: "∀S T:set(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"finite(T)",
					"T ≠ ∅",
				},
				Conclusion: "∃C:set(num → real). " +
					"    finite(C) ∧ " +
					"    (∀v:(num → real). " +
					"        v ∈ C ⇒ " +
					"        ∃a b:((num → real) → real). " +
					"            (∀u:(num → real). u ∈ S ⇒ &0 ≤ a(u)) ∧ " +
					"            Σ_{u∈S} a(u) = &1 ∧ " +
					"            (∀u:(num → real). u ∈ T ⇒ &0 ≤ b(u)) ∧ " +
					"            Σ_{u∈T} b(u) = &1 ∧ " +
					"            (∀i:num. i < 2 ⇒ v(i) = Σ_{u∈S} a(u) * u(i) ∧ v(i) = Σ_{u∈T} b(u) * u(i)) ∧ " +
					"            v(2) = Σ_{u∈S} a(u) * u(2) + Σ_{u∈T} b(u) * u(2)) ∧ " +
					"    (∀x:(num → real). ∀h:real. " +
					"        (∀v:(num → real). v ∈ C ⇒ «tap»(v, x) ≤ h) ⇔ " +
					"        ∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(tap_maximum(S), tap_maximum(T), x, y) ≤ h)",
			},
				func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], finiteS, nonemptyS, finiteT, nonemptyT Fact) {
					m, r, q, enumeratedRows := a.Obtain3As[Nat, Fun2[Nat, Nat, Real], Fun2[Nat, Nat, Real]](
						"Enumerate the input tap pairs",
						"∃m:num. ∃r q:(num → num → real). "+
							"    (∀i:num. i < m ⇒ r(i) ∈ S ∧ q(i) ∈ T) ∧ "+
							"    (∀u v:(num → real). u ∈ S ∧ v ∈ T ⇒ ∃i:num. i < m ∧ r(i) = u ∧ q(i) = v)",
						By(finiteS, finiteT, At(enumerateTapPairs, S, T)))
					D, projection := a.ObtainAs[Set[Fun[Nat, Real]]](
						"Project the pair-row system with its multipliers",
						"∃D:set(num → real). "+
							"    finite(D) ∧ "+
							"    (∀w:(num → real). "+
							"        w ∈ D ⇒ "+
							"        (∀i:num. i < m ⇒ &0 ≤ w(i)) ∧ "+
							"        (∀j:num. j < 2 ⇒ «weight»(m, λi:num. w(i) * (r(i, j) - q(i, j))) = &0)) ∧ "+
							"    (∀x:(num → real). ∀h:real. "+
							"        (∀w:(num → real). w ∈ D ⇒ «residual»(m, r, q, w, x, h) ≤ &0) ⇔ "+
							"        ∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(tap_maximum(S), tap_maximum(T), x, y) ≤ h)",
						By(enumeratedRows, finiteS, nonemptyS, finiteT, nonemptyT, At(projectPairRows, m, r, q, S, T)))
					projectionClaims := a.Conjuncts(
						projection,
						"finitely many multipliers",
						"every multiplier is nonnegative and cancels the slope differences",
						"the multipliers characterize the heights some split cost lies below")
					finiteMultipliers, certificates, heights :=
						projectionClaims[0], projectionClaims[1], projectionClaims[2]
					a.Take(a.TermAs[Set[Fun[Nat, Real]]]("«tapTable»(m, r, q, D)"))
					a.Show(
						"The normalized taps of the positive multipliers form the table",
						SplitConj(
							Case(
								"The table is finite and every tap has matching marginals",
								SplitConj(
									Case(
										"The normalized image is finite",
										Derive(func(c *Argument) {
											positive := c.TermAs[Set[Fun[Nat, Real]]]("«positive»(m, D)")
											positiveSubset := c.Have(
												"Positive multipliers form a subset of all multipliers",
												"«positive»(m, D) ⊆ D",
												BySets())
											finitePositiveMultipliers := c.Have(
												"Only finitely many positive multipliers remain",
												"finite(«positive»(m, D))",
												By(finiteMultipliers, positiveSubset, finite_set.FiniteSubset.At(positive, D)))
											c.Show(
												"Take the image of this finite subset",
												By(
													finitePositiveMultipliers,
													finite_set.FiniteImage.At(
														c.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
															"λw:(num → real). λj:num. «normalTap»(m, r, q, w, j)"),
														positive)))
										})),
									Case(
										"A normalized row provides matching weights for the tap",
										Derive(func(b *Argument) {
											b.FixAs[Fun[Nat, Real]]("v")
											tapInTable := b.Assume()
											w, tapOrigin := b.ObtainAs[Fun[Nat, Real]](
												"Choose a positive multiplier giving the tap",
												"∃w:(num → real). w ∈ D ∧ &0 < «weight»(m, w) ∧ v = λj:num. «normalTap»(m, r, q, w, j)",
												BySets(tapInTable))
											nonnegativeRows := b.Have(
												"Every row contributes nonnegative mass to its two taps",
												"∀i:num. i < m ⇒ r(i) ∈ S ∧ q(i) ∈ T ∧ &0 ≤ w(i)",
												By(enumeratedRows, tapOrigin, certificates.At(w)))
											b.Show(
												"Read the matching weights of the chosen multiplier",
												By(nonnegativeRows, tapOrigin, certificates.At(w), At(matchingMarginals, m, S, T, r, q, w)))
										})))),
							Case(
								"The normalized tap bounds characterize the feasible split heights",
								Derive(func(b *Argument) {
									x := b.FixAs[Fun[Nat, Real]]("x")
									h := b.FixAs[Real]("h")
									nonnegativeMultipliers := b.Have(
										"Every projected certificate has nonnegative row weights",
										"∀w:(num → real). w ∈ D ⇒ ∀i:num. i < m ⇒ &0 ≤ w(i)",
										Derive(func(c *Argument) {
											w := c.FixAs[Fun[Nat, Real]]("w")
											multiplierInSet := c.Assume()
											c.Show(
												"Read the sign condition of this certificate",
												By(certificates.At(w), multiplierInSet))
										}))
									b.Show(
										"The projected rows are the normalized tap bounds",
										By(nonnegativeMultipliers, heights.At(x, h), At(normalizedTableBounds, m, r, q, D, x, h)))
								}))))
				})
			attainedEndpoint := ctx.Lemma(Statement{
				Binders: "∀C:set(num → real). ∀f g:((num → real) → real). ∀x:(num → real).",
				Hypotheses: []string{
					"finite(C)",
					"C ≠ ∅",
					"∀h:real. " +
						"    (∀v:(num → real). v ∈ C ⇒ «tap»(v, x) ≤ h) ⇔ " +
						"    ∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(f, g, x, y) ≤ h",
				},
				Conclusion: "plane_convolution(f, g, x) = tap_maximum(C, x) ∧ " +
					"(∃y:(num → real). vec⟨2⟩(&0, y) ∧ plane_convolution(f, g, x) = «cost»(f, g, x, y))",
			},
				func(
					a *Argument,
					C *Expr[Set[Fun[Nat, Real]]],
					f, g *Arrow[Fun[Nat, Real], Real],
					x *Arrow[Nat, Real],
					finiteC, nonemptyC, epigraph Fact,
				) {
					height := a.TermAs[Real]("tap_maximum(C, x)")
					costs := a.TermAs[Set[Real]]("{«cost»(f, g, x, y):real | y:num → real | vec⟨2⟩(&0, y)}")
					bounds := a.Conjuncts(
						GroupPremises(finiteC, nonemptyC, At(finiteTapMaximum, C, x)),
						"Some tap attains the maximum",
						"Every tap lies below the maximum")
					y, split := a.ObtainAs[Fun[Nat, Real]](
						"Lift the greatest tap value to a feasible split",
						"∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(f, g, x, y) ≤ tap_maximum(C, x)",
						By(bounds[1], epigraph.At(height)))
					_, maximizingTap := a.UnpackAs[Fun[Nat, Real]](bounds[0], "u")
					lower := a.Have(
						"The greatest tap value bounds every split cost from below",
						"∀z:(num → real). vec⟨2⟩(&0, z) ⇒ tap_maximum(C, x) ≤ «cost»(f, g, x, z)",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Nat, Real]]("z")
							plane := b.Assume()
							zCost := b.TermAs[Real]("«cost»(f, g, x, z)")
							feasible := b.Have(
								"This split certifies feasibility of its cost",
								"∃v:(num → real). vec⟨2⟩(&0, v) ∧ «cost»(f, g, x, v) ≤ «cost»(f, g, x, z)",
								Witness(z),
								ByArith(plane))
							b.Show(
								"The maximizing tap cannot exceed a feasible cost",
								By(epigraph.At(zCost), maximizingTap, feasible))
						}))
					attained := a.Have(
						"The lifted split has precisely the maximum tap value",
						"«cost»(f, g, x, y) = tap_maximum(C, x)",
						ByArith(split, lower.At(y)))
					member := a.Have(
						"This value belongs to the set of split costs",
						"tap_maximum(C, x) ∈ {«cost»(f, g, x, y):real | y:num → real | vec⟨2⟩(&0, y)}",
						BySets(split, attained))
					least := a.Have(
						"This cost is the least element of that set",
						"∀b:real. b ∈ {«cost»(f, g, x, y):real | y:num → real | vec⟨2⟩(&0, y)} ⇒ tap_maximum(C, x) ≤ b",
						BySets(lower))
					convolution := a.Have(
						"The convolution equals this least split cost",
						"plane_convolution(f, g, x) = tap_maximum(C, x)",
						By(
							member,
							least,
							real_sup_inf.InfUniqueAttained.At(costs, height),
							finite_polyhedra.PlaneConvolutionDef.At(f, g, x)))
					a.Show(
						"The convolution is the maximum tap value and the lifted split attains it",
						SplitConj(
							Case(
								"Identify the convolution's value",
								By(convolution)),
							Case(
								"Use the lifted split as the minimizer",
								Derive(func(b *Argument) {
									b.Take(y)
									b.Show(
										"Its cost equals the convolution",
										By(convolution, split, attained))
								})),
						))
				})
			return ctx.Theorem(headline,
				func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], f, g *Arrow[Fun[Nat, Real], Real],
					finiteS, nonemptyS, finiteT, nonemptyT, firstMaximum, secondMaximum, bounded Fact) {
					C, representation := a.UnpackAs[Set[Fun[Nat, Real]]](
						GroupPremises(finiteS, nonemptyS, finiteT, nonemptyT, At(matchingTapEpigraph, S, T)), "C")
					output := a.Conjuncts(
						representation,
						"The output table is finite",
						"Each tap has matching weights",
						"Tap bounds characterize feasible heights")
					epigraph := a.Have(
						"The table bounds characterize the feasible split costs for f and g",
						"∀x:(num → real). ∀h:real. "+
							"    (∀v:(num → real). v ∈ C ⇒ «tap»(v, x) ≤ h) ⇔ "+
							"    ∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(f, g, x, y) ≤ h",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							h := b.FixAs[Real]("h")
							b.Show(
								"Read the epigraph equivalence with the stated input functions",
								By(firstMaximum, secondMaximum, output[2].At(x, h)))
						}))
					nonempty := a.Have(
						"The given lower bound forces a tap to remain",
						"C ≠ ∅",
						Derive(func(b *Argument) {
							empty := b.SupposeNot()
							x, _, boundedAtX := b.Unpack2As[Fun[Nat, Real], Real](bounded, "x", "lower")
							given := b.Conjuncts(
								boundedAtX,
								"The given point lies in the plane",
								"Every plane split there respects the lower bound")
							vacuous := b.Have(
								"An empty table would permit a height below the lower bound",
								"∀v:(num → real). v ∈ C ⇒ «tap»(v, x) ≤ lower - &1",
								BySets(Normalized, empty))
							y, below := b.ObtainAs[Fun[Nat, Real]](
								"Back-substitution would give a split below the lower bound",
								"∃y:(num → real). vec⟨2⟩(&0, y) ∧ «cost»(f, g, x, y) ≤ lower - &1",
								By(epigraph.At(x, b.TermAs[Real]("lower - &1")), vacuous))
							b.Show(
								"That split contradicts the given lower bound",
								ByArith(given[1].At(y), below))
						}))
					attained := a.Have(
						"The greatest tap value is the attained convolution on the plane",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"vec⟨2⟩(&0, x)",
							},
							Conclusion: "plane_convolution(f, g, x) = tap_maximum(C, x) ∧ " +
								"(∃y:(num → real). vec⟨2⟩(&0, y) ∧ plane_convolution(f, g, x) = «cost»(f, g, x, y))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							b.Assume()
							b.Show(
								"Apply the endpoint calculation at this point",
								By(output[0], nonempty, epigraph.At(x), At(attainedEndpoint, C, f, g, x)))
						}))
					a.Show(
						"The convolution is attained and the finite table has matching weights",
						SplitConj(
							Case(
								"Every plane input has a minimizing split",
								By(attained)),
							Case(
								"Use the projected table to represent the convolution",
								Derive(func(b *Argument) {
									b.Take(C)
									b.Show(
										"The table has the required value and weights",
										By(output[0], nonempty, attained, output[1]))
								})),
						))
				})
		}),
})}
