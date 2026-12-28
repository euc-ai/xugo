package tensor_array

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTapsConvexAt — on a fixed table with fixed extra taps, the cost
// is convex in their depths whenever the endpoints are marker tests.
// Scale each endpoint by its weight, then add their moves on one table.
var WindowTapsConvexAt = windowTapsConvexAtThm{family.Add(registry.ProofEntry{
	Name: "WindowTapsConvexAt",
	Key:  "prop_323404d739c7e61d",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T:window_test. " +
			"∀k:num. " +
			"∀f:(num → (num → num) → num). " +
			"∀a b:(num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_marker_test_on(K, Θ, «left»)",
			"window_marker_test_on(K, Θ, «right»)",
			"&0 ≤ r",
			"r ≤ &1",
		},
		Conclusion: "C(window_test_taps(T, k, f, «depths»)) ≤ r * C(«left») + (&1 - r) * C(«right»)",
		Abbrev: Abbrev{
			{Name: "left", Text: "window_test_taps(T, k, f, a)"},
			{Name: "right", Text: "window_test_taps(T, k, f, b)"},
			{Name: "depths", Text: "λi:num. r * a(i) + (&1 - r) * b(i)"},
			{Name: "z₁", Text: "λj l:num. r * «left».site(j, l)"},
			{Name: "z₂", Text: "λj l:num. (&1 - r) * «right».site(j, l)"},
			{Name: "g₁", Text: "λj:num. r * «left».mask_top(j)"},
			{Name: "g₂", Text: "λj:num. (&1 - r) * «right».mask_top(j)"},
			{Name: "h₁", Text: "λj:num. λξ:(num → real). r * «left».top(j, ξ)"},
			{Name: "h₂", Text: "λj:num. λξ:(num → real). (&1 - r) * «right».top(j, ξ)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		dilation := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀Θ:set(real). ∀T:window_test. ∀r:real.",
			Hypotheses: []string{"window_marker_test_on(K, Θ, T)"},
			Conclusion: "window_marker_test_on(K, Θ, window_test_scale(r, T))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			T *Expr[WindowTest],
			r *Expr[Real],
			marker Fact,
		) {
			test := a.Have(
				"a marker test is admissible",
				"window_test_on(K, Θ, T)",
				By(marker, window_product_formula.WindowMarkerTestOnDef))
			identity := a.Have(
				"moving to the original coordinates restores the table",
				"window_test_move(T, T.site, T.mask_top, T.top) = T",
				Simp(Fwd(window_product_formula.WindowTestMoveDef), Fwd(window_product_formula.WindowTestData.Ext)),
				ByArith())
			site := a.TermAs[Fun2[Nat, Nat, Real]]("T.site")
			mask := a.TermAs[Fun[Nat, Real]]("T.mask_top")
			top := a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("T.top")
			scaled := a.Have(
				"take a linear combination with the second coefficient zero",
				"window_marker_test_on(K, "+
					"    Θ, "+
					"    window_test_move(T, "+
					"        λj l:num. r * T.site(j, l) + &0 * T.site(j, l), "+
					"        λj:num. r * T.mask_top(j) + &0 * T.mask_top(j), "+
					"        λj:num. λξ:(num → real). r * T.top(j, ξ) + &0 * T.top(j, ξ)))",
				By(
					identity,
					marker,
					test,
					window_product_formula.WindowTestMoveOn.At(
						K, Θ, T, site, site, mask, mask, top, top, r, a.TermAs[Real]("&0"))))
			a.Show(
				"this combination is the dilation",
				Simp(Fwd(window_product_formula.WindowTestScaleDef)),
				ByArith(scaled))
		})
		combine := ctx.Lemma("∀T:window_test. "+
			"∀k:num. "+
			"∀f:(num → (num → num) → num). "+
			"∀a b:(num → real). "+
			"∀r:real. "+
			"    window_test_move(«left», "+
			"        λj l:num. «z₁»(j, l) + «z₂»(j, l), "+
			"        λj:num. «g₁»(j) + «g₂»(j), "+
			"        λj:num. λξ:(num → real). «h₁»(j, ξ) + «h₂»(j, ξ)) = "+
			"    window_test_taps(T, k, f, «depths»)",
			func(
				arg *Argument,
				T *Expr[WindowTest],
				k *Expr[Nat],
				f *Arrow2[Nat, Fun[Nat, Nat], Nat],
				a, b *Arrow[Nat, Real],
				r *Expr[Real],
			) {
				arg.Show(
					"only the extra legs change",
					Simp(
						Fwd(window_product_formula.WindowTestMoveDef),
						Fwd(marked_system.WindowTestTapsDef),
						Fwd(window_product_formula.WindowTestData.Ext),
						Fwd(plane_sector.DepthSiteDef)),
					Arith(),
					Funext(),
					Expect(Basic(),
						Case(
							"the depths of the extra legs combine coordinatewise",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								c.FixAs[Nat]()
								c.Cases(c.TermAs[Bool]("j < T.legs"))
								c.When(
									"each original leg stays at its site",
									func(d *Argument, original Fact) {
										d.Show(
											"the two coefficients sum to one",
											ByArith(original))
									})
								c.Otherwise(
									"an added leg lies on the vertical",
									func(d *Argument, added Fact) {
										d.Show(
											"its vertical coordinate is the weighted depth",
											ByArith(added))
									})
							})),
						Case(
							"the mask tops are unchanged",
							ByArith()),
						Case(
							"the window tops are unchanged",
							ByArith())))
			})
		second := ctx.Lemma("∀T:window_test. "+
			"∀k:num. "+
			"∀f:(num → (num → num) → num). "+
			"∀a b:(num → real). "+
			"∀r:real. "+
			"    window_test_move(«left», «z₂», «g₂», «h₂») = window_test_scale(&1 - r, «right»)",
			func(
				arg *Argument,
				T *Expr[WindowTest],
				k *Expr[Nat],
				f *Arrow2[Nat, Fun[Nat, Nat], Nat],
				a, b *Arrow[Nat, Real],
				r *Expr[Real],
			) {
				arg.Show(
					"the endpoints differ only in their sites",
					Simp(
						Fwd(window_product_formula.WindowTestMoveDef),
						Fwd(window_product_formula.WindowTestScaleDef),
						Fwd(marked_system.WindowTestTapsDef),
						Fwd(window_product_formula.WindowTestData.Ext)),
					ByArith())
			})
		homogeneous := ctx.Lemma(Statement{
			Binders: "∀H:(site_tensor(complex, num → real) → real). " +
				"∀K:field_ops(complex). " +
				"∀Θ:set(real). " +
				"∀V:set(set(num)). " +
				"∀C:(window_test → real). " +
				"∀T:window_test. " +
				"∀r:real.",
			Hypotheses: []string{"window_zero_cost(H, K, Θ, V, C)", "window_marker_test_on(K, Θ, T)", "&0 < r"},
			Conclusion: "C(window_test_scale(r, T)) = r * C(T)",
		}, func(
			a *Argument,
			H *Arrow[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			T *Expr[WindowTest],
			r *Expr[Real],
			cost, marker, positive Fact,
		) {
			test := a.Have(
				"a marker test is admissible",
				"window_test_on(K, Θ, T)",
				By(marker, window_product_formula.WindowMarkerTestOnDef))
			a.Show(
				"apply homogeneity of the zero-scale cost",
				By(cost, positive, test, window_product_formula.WindowZeroCostDef.At(H, K, Θ, V, C)))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			H *Arrow[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			T *Expr[WindowTest],
			k *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			a, b *Arrow[Nat, Real],
			r *Expr[Real],
			cost, left, right, lower, upper Fact,
		) {
			nonzero := arg.Unless(
				arg.TermAs[Bool]("r = &0"),
				"weight zero selects the second endpoint",
				Given(func(c *Argument, zero Fact) {
					same := c.Have(
						"the depths are those of the second test",
						"«depths» = b",
						Funext(),
						ByArith(zero))
					c.Show(
						"the second charge has full weight",
						same.Rw(),
						ByArith(zero))
				}))
			below := arg.Unless(
				arg.TermAs[Bool]("r = &1"),
				"weight one selects the first endpoint",
				Given(func(c *Argument, one Fact) {
					same := c.Have(
						"the depths are those of the first test",
						"«depths» = a",
						Funext(),
						ByArith(one))
					c.Show(
						"the first charge has full weight",
						same.Rw(),
						ByArith(one))
				}))
			A := arg.TermAs[WindowTest]("«left»")
			B := arg.TermAs[WindowTest]("«right»")
			q := arg.TermAs[Real]("&1 - r")
			Φ, Ω, E, comparison := arg.Unpack3As[
				Set[Real],
				Fun2[Set[Complex], Fun[Nat, tensor_window.WindowSystem[Nat]], Bool],
				Fun2[Set[Complex], Fun[Fun[Nat, tensor_window.WindowSystem[Nat]], Real], Real],
			](GroupPremises(
				cost, left, right, window_product_formula.WindowMarkerComparisonPair.At(H, K, Θ, V, C, A, B)))
			firstMove := window_product_formula.WindowTestScaleDef.At(r, A)
			otherMove := At(second, T, k, f, a, b, r)
			firstOn := arg.Have(
				"the first weighted endpoint is a marker test",
				"window_marker_test_on(K, Φ, window_test_move(«left», «z₁», «g₁», «h₁»))",
				By(comparison, At(dilation, K, Φ, A, r), firstMove))
			otherOn := arg.Have(
				"read the second weighted endpoint on the same table",
				"window_marker_test_on(K, Φ, window_test_move(«left», «z₂», «g₂», «h₂»))",
				By(comparison, At(dilation, K, Φ, B, q), otherMove))
			subtotal := arg.Have(
				"subadditivity bounds the combined reading by the two dilated charges",
				"C(window_test_taps(T, k, f, «depths»)) ≤ "+
					"C(window_test_scale(r, «left»)) + C(window_test_scale(&1 - r, «right»))",
				By(
					comparison,
					firstOn,
					otherOn,
					window_product_formula.WindowMoveSubadditive.At(
						H,
						K,
						Φ,
						V,
						C,
						arg.TermAs[Real]("&1"),
						Ω,
						E,
						A,
						arg.TermAs[Fun2[Nat, Nat, Real]]("«z₁»"),
						arg.TermAs[Fun2[Nat, Nat, Real]]("«z₂»"),
						arg.TermAs[Fun[Nat, Real]]("«g₁»"),
						arg.TermAs[Fun[Nat, Real]]("«g₂»"),
						arg.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«h₁»"),
						arg.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«h₂»")),
					At(combine, T, k, f, a, b, r),
					otherMove,
					firstMove))
			arg.Show(
				"both weights are positive, so move each factor outside its charge",
				ByArith(
					subtotal,
					comparison,
					lower,
					upper,
					nonzero,
					below,
					At(homogeneous, H, K, Φ, V, C, A, r),
					At(homogeneous, H, K, Φ, V, C, B, q)))
		})
	}),
})}
