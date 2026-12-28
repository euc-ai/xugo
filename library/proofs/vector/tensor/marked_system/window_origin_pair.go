package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowOriginPair compares the two ways to attach each window's taps
// to the other at the origin. Both probe lists agree on active data with
// the corresponding tapped tests, so the block swap gives an identity
// extension and finite truncation restrictions in both directions.
var WindowOriginPair = windowOriginPairThm{family.Add(registry.ProofEntry{
	Name: "WindowOriginPair",
	Key:  "prop_4e87e41c2edaed95",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀T R:window_test. " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I L:(num → prod(real, real)).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"T.arity = R.arity",
			"T.alphabet = R.alphabet",
			"T.sector = R.sector",
			"T.site = λj:num. depth_site(&0)",
			"R.site = λj:num. depth_site(&0)",
			"∀j:num. j < R.legs ⇒ image(R.tapped(j), cone_assignments(window_test_body(K, T))) = X(j).carrier",
			"∀j:num. j < T.legs ⇒ image(T.tapped(j), cone_assignments(window_test_body(K, R))) = Y(j).carrier",
			"cone_context_on(K, ν, «V»)",
			"cone_context_on(K, ν, «W»)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"cone_context_on(K, ν, window_test_body(K, R))",
		},
		Conclusion: "«W».arity = «V».arity ∧ " +
			"«W».legs = «V».legs ∧ " +
			"«W».site = «V».site ∧ " +
			"cone_extension(K, ν, «V», «W», λj:num. j) ∧ " +
			"(∃S:set(num → real). " +
			"    finite(S) ∧ " +
			"    S ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        S, " +
			"        cone_assignments(«V»), " +
			"        λx:(num → num). «W».body(x), " +
			"        «W».site, " +
			"        λx:(num → num). «V».body(x), " +
			"        «V».site)) ∧ " +
			"(∃H:set(num → real). " +
			"    finite(H) ∧ " +
			"    H ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        H, " +
			"        cone_assignments(«W»), " +
			"        λx:(num → num). «V».body(x), " +
			"        «V».site, " +
			"        λx:(num → num). «W».body(x), " +
			"        «W».site))",
		Abbrev: Abbrev{
			{Name: "V", Text: "probe_list_attach(K, " +
				"    window_test_body(K, T), " +
				"    λj:num. probe_tap(K, X(j), I(j), depth_site(&0)), " +
				"    R.tapped, " +
				"    R.legs)"},
			{Name: "W", Text: "probe_list_attach(K, " +
				"    window_test_body(K, R), " +
				"    λj:num. probe_tap(K, Y(j), L(j), depth_site(&0)), " +
				"    T.tapped, " +
				"    T.legs)"},
			{Name: "C", Text: "window_test_body(K, window_test_taps(T, R.legs, R.tapped, λj:num. &0))"},
			{Name: "D", Text: "window_test_body(K, window_test_taps(R, T.legs, T.tapped, λj:num. &0))"},
			{Name: "matches", Text: "λA₀ B:cone_context(A). " +
				"    cone_context_on(K, ν, B) ∧ " +
				"    A₀.arity = B.arity ∧ " +
				"    (∀v:num. v < A₀.arity ⇒ A₀.alphabet(v) = B.alphabet(v) ∧ A₀.sector(v) = B.sector(v)) ∧ " +
				"    A₀.legs = B.legs ∧ " +
				"    A₀.site = B.site ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(A₀) ⇒ A₀.body(x) = B.body(x))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			T, R *Expr[WindowTest],
			X, Y *Arrow[Nat, GroupOps[Nat]],
			I, L *Arrow[Nat, Prod[Real, Real]],
			isField, integral, arity, alphabet, sector, originT, originR Fact,
			ontoX, ontoY, validV, validW, validT, validR Fact,
		) {
			zero := a.TermAs[Real]("&0")
			tapsR := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("R.tapped")
			tapsT := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("T.tapped")
			dataV := a.Have(
				"Reading R on T realizes the first enlarged window on every assignment",
				"«matches»(«V», «C»)",
				By(
					isField,
					validT,
					originT,
					ontoX,
					WindowTapListData.At(K, ν, T, X, I, tapsR, a.TermAs[Nat]("R.legs"), zero)))
			dataW := a.Have(
				"Reading T on R realizes the window with the two blocks interchanged",
				"«matches»(«W», «D»)",
				By(
					isField,
					validR,
					originR,
					ontoY,
					WindowTapListData.At(K, ν, R, Y, L, tapsT, a.TermAs[Nat]("T.legs"), zero)))
			C := a.TermAs[ConeContext[A]]("«C»")
			D := a.TermAs[ConeContext[A]]("«D»")
			V := a.TermAs[ConeContext[A]]("«V»")
			W := a.TermAs[ConeContext[A]]("«W»")
			a.Show(
				"Transfer the swap from the tapped tests to the probe lists on their active data",
				By(
					isField,
					integral,
					arity,
					alphabet,
					sector,
					originT,
					originR,
					validV,
					validW,
					dataV,
					dataW,
					WindowOriginSwap.At(K, ν, T, R),
					probe_lattice.ProbeBaseActive.At(K, ν, C, D, V, W)))
		}),
})}
