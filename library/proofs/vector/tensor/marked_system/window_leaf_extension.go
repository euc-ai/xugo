package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLeafAdjoinExtension moves the m leaf readings behind the frame.
// The two blocks of legs exchange places, while the variables and the
// arguments on those variables stay fixed.
var WindowLeafAdjoinExtension = windowLeafAdjoinExtensionThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafAdjoinExtension",
	Key:  "prop_43b6f7622160bc18",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T P:window_test. " +
			"∀m:num. " +
			"∀h:real.",
		Hypotheses: []string{
			"field_on(K)",
			"∀i:num. " +
				"    i < T.arity ⇒ " +
				"    finite(T.alphabet(i)) ∧ " +
				"    T.alphabet(i) ≠ ∅ ∧ " +
				"    fst(T.sector(i)) < snd(T.sector(i)) ∧ " +
				"    fst(T.sector(i)) ∈ Θ ∧ " +
				"    snd(T.sector(i)) ∈ Θ",
			"∀j:num. j < T.legs ⇒ T.site(j) ∈ vec_plane",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(window_test_body(E, T)) ∧ " +
				"    y ∈ cone_assignments(window_test_body(E, T)) ∧ " +
				"    (∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)) ⇒ " +
				"    x = y",
			"m ≤ T.arity",
			"P.arity = m",
			"P.alphabet = T.alphabet",
			"P.sector = T.sector",
			"P.legs = m",
			"P.tapped = «read»",
			"P.site = «vertical»",
			"cone_context_on(K, ν, window_test_body(K, «raised»))",
		},
		Conclusion: "cone_extension(K, ν, «adjoined», window_test_body(K, «raised»), λi:num. i)",
		Abbrev: Abbrev{
			{Name: "read", Text: "λj:num. λx:(num → num). x(j)"},
			{Name: "vertical", Text: "λj:num. depth_site(h)"},
			{Name: "raised", Text: "window_test_taps(T, m, «read», λj:num. h)"},
			{Name: "adjoined", Text: "cone_adjoin(K, " +
				"    window_test_body(K, P), " +
				"    window_test_scale(&1, T), " +
				"    m, " +
				"    «read»)"},
			{Name: "swap", Text: "λj:num. COND(j < m, T.legs + j, j - m)"},
			{Name: "back", Text: "λj:num. COND(j < T.legs, m + j, j - T.legs)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T, P *Expr[WindowTest],
		m *Expr[Nat],
		h *Expr[Real],
		fieldOn, letters, plane, separate, within, arity, alphabet, sectors, legs, reading, vertical, raised Fact,
	) {
		V, prepended := a.UnpackAs[WindowTest](
			GroupPremises(letters, plane, separate, WindowPrependOn.At(E, Θ, T, m, h)), "V")
		prefix := a.Conjuncts(
			prepended,
			"An admissible test",
			"The original variable count",
			"The original alphabets",
			"The original sectors",
			"The two blocks of legs",
			"The leaf readings come first",
			"The leaf sites come first",
			"No masks",
			"No windows")
		valid, count, alphabets, directions := prefix[0], prefix[1], prefix[2], prefix[3]
		length, readings, sites := prefix[4], prefix[5], prefix[6]
		source := a.Have(
			"The test with the leaf block first gives a context",
			"cone_context_on(K, ν, window_test_body(K, V))",
			By(fieldOn, valid, WindowTestBodyOn.At(K, ν, E, Θ, V)))
		scale := a.Have(
			"At unit scale the frame is unchanged",
			"window_test_scale(&1, T) = T",
			Simp(
				Fwd(window_product_formula.WindowTestScaleDef),
				Fwd(window_product_formula.WindowTestMoveDef),
				Fwd(window_product_formula.WindowTestData.Ext)),
			ByArith())
		nonempty := a.Have(
			"Every active variable has a letter",
			"∀i:num. i < T.arity ⇒ T.alphabet(i) ≠ ∅",
			By(letters))
		identify := a.Have(
			"The adjoined context has exactly the words of the test with the leaf block first",
			"«adjoined» = window_test_body(K, V)",
			scale.Rw(),
			By(
				fieldOn,
				field.RingOn.At(K),
				within,
				nonempty,
				arity,
				alphabet,
				sectors,
				legs,
				reading,
				vertical,
				count,
				alphabets,
				directions,
				length,
				readings,
				sites,
				WindowLeafAdjoinBody.At(K, T, P, V, m, h)))
		variables := a.Have(
			"Neither order changes the variables",
			"V.arity = «raised».arity ∧ V.alphabet = «raised».alphabet ∧ V.sector = «raised».sector",
			Simp(Fwd(WindowTestTapsDef)),
			By(count, alphabets, directions))
		injection := a.Have(
			"The images of the two index intervals are disjoint",
			"injective_on({j:num | j < V.legs}, «swap»)",
			Simp(Fwd(functions.InjectiveOnDef), Fwd(length)),
			ByArith())
		onto := a.Have(
			"Moving the frame block back gives a preimage of each leg",
			"∀l:num. l < «raised».legs ⇒ ∃j:num. j < V.legs ∧ «swap»(j) = l",
			Simp(Fwd(WindowTestTapsDef), Fwd(length)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				leg := b.Assume()
				b.Take(b.TermAs[Nat]("«back»(l)"))
				b.Do(ByArith(leg))
			}))
		aligned := a.Have(
			"Each leg retains its site and its reading",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < V.legs"},
				Conclusion: "«swap»(j) < «raised».legs ∧ " +
					"«raised».site(«swap»(j)) = V.site(j) ∧ " +
					"«raised».tapped(«swap»(j)) = V.tapped(j)",
			},
			Simp(Fwd(WindowTestTapsDef), Fwd(length), Fwd(readings), Fwd(sites)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				leg := b.Assume()
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"The coordinate goes to the final block",
					func(c *Argument, leaf Fact) {
						location := c.Have(
							"The index within that block is j",
							"¬(T.legs + j < T.legs) ∧ T.legs + j - T.legs = j ∧ T.legs + j < T.legs + m",
							ByArith(leaf))
						c.Do(By(leaf, location))
					})
				b.Otherwise(
					"The old reading goes to the first block",
					func(c *Argument, old Fact) {
						location := c.Have(
							"Subtract the length of the coordinate block",
							"j - m < T.legs ∧ j - m < T.legs + m",
							ByArith(leg, old))
						c.Do(By(old, location))
					})
			}))
		a.Show(
			"The permutation gives the required extension along the identity",
			identify.Rw(),
			By(
				fieldOn,
				field.RingOn.At(K),
				source,
				raised,
				variables,
				injection,
				aligned,
				onto,
				WindowTestLegPermutation.At(
					K,
					ν,
					V,
					a.TermAs[WindowTest]("«raised»"),
					a.TermAs[Fun[Nat, Nat]]("«swap»"))))
	}),
})}
