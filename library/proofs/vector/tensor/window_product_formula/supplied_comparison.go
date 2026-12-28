// supplied_comparison.go — one test below another by supply: at one field
// the value of a test is at most that of a test with the same variables once
// its legs and readings are attached there, and in the limit a test whose
// legs and readings the read body of another supplies has values below the
// other's; a test that is another with its later tops moved is one such.

package window_product_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestMovedProbes — the taps of the legs of a test T in finite abelian
// groups, followed by the readings of T, are probes with admissible arguments
// on the body of a test U with the same variables, each value read on the
// variables of T: a tap across a proper sector at a site in the plane is a
// probe (ProbeTapOn), the legs of T sitting in the plane as its body is a
// context; and an argument of the body of T, read on its variables, is one of
// the body of U, which has the same variables
// (ProbeArgumentSameVariablesPull).
var WindowTestMovedProbes = windowTestMovedProbesThm{family.Add(registry.ProofEntry{
	Name: "WindowTestMovedProbes",
	Key:  "prop_de20f8d2c963945c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T U:window_test. " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀W X:(num → group_ops(num)). " +
			"∀L I:(num → prod(real, real)). " +
			"∀m j:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"window_test_same_variables(T, U)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"∀k:num. " +
				"    k < m ⇒ " +
				"    probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(window_test_body(K, T), X(k), I(k), f(k))",
			"∀k:num. " +
				"    k < T.legs ⇒ " +
				"    abelian_group_on(W(k)) ∧ " +
				"    finite(W(k).carrier) ∧ " +
				"    fst(L(k)) < snd(L(k)) ∧ " +
				"    probe_argument(window_test_body(K, T), W(k), L(k), T.tapped(k))",
			"j < T.legs + m",
		},
		Conclusion: "probe_on(K, " +
			"    ν, " +
			"    COND(j < T.legs, W(j), X(j - T.legs)), " +
			"    COND(j < T.legs, L(j), I(j - T.legs)), " +
			"    COND(j < T.legs, probe_tap(K, W(j), L(j), T.site(j)), F(j - T.legs))) ∧ " +
			"probe_argument(window_test_body(K, U), " +
			"    COND(j < T.legs, W(j), X(j - T.legs)), " +
			"    COND(j < T.legs, L(j), I(j - T.legs)), " +
			"    λx:(num → num). " +
			"        COND(j < T.legs, " +
			"            T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)), " +
			"            f(j - T.legs, cone_assignment_pull(T.arity, λi:num. i, x))))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		T, U *Expr[WindowTest],
		F *Arrow[Nat, cone_probe.ConeProbe[A]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		W, X *Arrow[Nat, GroupOps[Nat]],
		L, I *Arrow[Nat, Prod[Real, Real]],
		m, j *Expr[Nat],
		functional, same, context, readings, legs, inside Fact,
	) {
		bodyT := a.TermAs[ConeContext[A]]("window_test_body(K, T)")
		bodyU := a.TermAs[ConeContext[A]]("window_test_body(K, U)")
		body := a.Have(
			"the body of T carries the variables, the legs and the sites of T",
			"window_test_body(K, T).arity = T.arity ∧ "+
				"window_test_body(K, T).legs = T.legs ∧ "+
				"window_test_body(K, T).site = T.site",
			Simp(Fwd(WindowTestBodyDef)),
			Basic())
		alike := a.Have(
			"the body of U has the variables of the body of T, the tests having the same variables",
			"cone_same_variables(window_test_body(K, T), window_test_body(K, U))",
			Simp(
				Fwd(cone_context.ConeSameVariablesDef),
				Fwd(WindowTestBodyDef),
				Rev(WindowTestSameVariablesDef)),
			By(same))
		a.Cases(a.TermAs[Bool]("j < T.legs"))
		a.When(
			"a leg of T, tapped in its group across its sector at its site",
			func(b *Argument, early Fact) {
				planar := b.Have(
					"the site of the leg lies in the plane, the body of T being a context",
					"T.site(j) ∈ vec_plane",
					By(cone_context.ConeLegsInPlane.Read(context), body, early))
				b.Show(
					"the tap is a probe, and the value tapped, an argument of the "+
						"body of T, is one of the body of U read on the variables of T",
					By(
						legs.At(j),
						early,
						planar,
						functional,
						alike,
						body,
						At(
							cone_probe.ProbeTapOn,
							K,
							ν,
							p,
							b.TermAs[GroupOps[Nat]]("W(j)"),
							b.TermAs[Prod[Real, Real]]("L(j)"),
							b.TermAs[Fun[Nat, Real]]("T.site(j)")),
						At(
							cone_probe.ProbeArgumentSameVariablesPull,
							bodyT,
							bodyU,
							b.TermAs[GroupOps[Nat]]("W(j)"),
							b.TermAs[Prod[Real, Real]]("L(j)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("T.tapped(j)"))))
			})
		a.Otherwise(
			"a reading of T, at j - T.legs",
			func(b *Argument, late Fact) {
				within := b.Have(
					"which lies below m",
					"j - T.legs < m",
					ByArith(late, inside))
				b.Show(
					"is a probe on a value of the body of T, which is one of the body of U read on the variables of T",
					By(
						late,
						readings.At(b.TermAs[Nat]("j - T.legs")),
						within,
						alike,
						body,
						At(
							cone_probe.ProbeArgumentSameVariablesPull,
							bodyT,
							bodyU,
							b.TermAs[GroupOps[Nat]]("X(j - T.legs)"),
							b.TermAs[Prod[Real, Real]]("I(j - T.legs)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(j - T.legs)"))))
			})
	}),
})}

// WindowTestTappedBodyAttach — over a field, for tests T and U of one arity,
// the readings F attached to the tapped body at the values f are the taps of
// the legs of T followed by the readings, attached to the body of U at once,
// each value read on the variables of T. The tapped body is the body of U
// with the taps attached, and a list followed by another attaches as the
// second attached after the first, each value of the second read on the
// variables of the base (ProbeListAttachAppend): here on those of the body of
// U and then of T. The taps add no variable (ProbeTapListBody) and the tests
// have one arity, so wherever the attachment reads such a value it reads the
// value itself (ProbeListAttachReadsOld).
var WindowTestTappedBodyAttach = windowTestTappedBodyAttachThm{family.Add(registry.ProofEntry{
	Name: "WindowTestTappedBodyAttach",
	Key:  "prop_d5cb9a4195e07c70",
	Reading: "The taps add no variable, so with one arity the values of the readings are read " +
		"on the variables of T wherever the list is attached. With no leg in T the tapped body is " +
		"the body of U. The field is the one the law on the body of a list of taps is stated over.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀T U:window_test. " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀W:(num → group_ops(num)). " +
			"∀L:(num → prod(real, real)). " +
			"∀m:num.",
		Hypotheses: []string{
			"field_on(K)",
			"U.arity = T.arity",
		},
		Conclusion: "probe_list_attach(K, «tapped», F, f, m) = " +
			"probe_list_attach(K, window_test_body(K, U), «moved», «movedValues», T.legs + m)",
		Abbrev: Abbrev{
			// The legs of T tapped in their groups, then the readings of T.
			{Name: "moved", Text: "λj:num. " +
				"    COND(j < T.legs, probe_tap(K, W(j), L(j), T.site(j)), F(j - T.legs))"},
			{Name: "movedValues", Text: "λj:num. λx:(num → num). " +
				"    COND(j < T.legs, " +
				"        T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)), " +
				"        f(j - T.legs, cone_assignment_pull(T.arity, λi:num. i, x)))"},
			// The taps of T's legs and their values; the tapped body, and the attachment
			// it is defined as.
			{Name: "tap", Text: "λj:num. probe_tap(K, W(j), L(j), T.site(j))"},
			{Name: "tapValue", Text: "λj:num. λx:(num → num). " +
				"    T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x))"},
			{Name: "tapped", Text: "window_test_tapped_body(K, T, U, W, L)"},
			{Name: "attached", Text: "probe_list_attach(K, window_test_body(K, U), «tap», «tapValue», T.legs)"},
			// The moved values as the taps' values followed by the readings' values; the
			// readings' values as the appended list reads them, on the variables of the
			// body of U and then of T; and an assignment cut at the arity of the attachment.
			{Name: "joinedValues", Text: "λj:num. " +
				"    COND(j < T.legs, " +
				"        «tapValue»(j), " +
				"        λx:(num → num). f(j - T.legs, cone_assignment_pull(T.arity, λi:num. i, x)))"},
			{Name: "laterValues", Text: "λj:num. λx:(num → num). " +
				"    f(j, " +
				"        cone_assignment_pull(T.arity, " +
				"            λi:num. i, " +
				"            cone_assignment_pull(window_test_body(K, U).arity, λi:num. i, x)))"},
			{Name: "cut", Text: "λx:(num → num). cone_assignment_pull(«attached».arity, λi:num. i, x)"},
			// The format and the letters of the word of the body of U.
			{Name: "assignmentsU", Text: "indexed_functions({i:num | i < U.arity}, λi:num. 0, U.alphabet)"},
			{Name: "labelsU", Text: "λj:num. " +
				"    COND(j < U.legs, {number_label(U.tapped(j, y)) | y | y ∈ «assignmentsU»}, {λk:num. 0})"},
			{Name: "lettersU", Text: "λx:(num → num). λj:num. " +
				"    COND(j < U.legs, number_label(U.tapped(j, x)), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		T, U *Expr[WindowTest],
		F *Arrow[Nat, cone_probe.ConeProbe[A]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		W *Arrow[Nat, GroupOps[Nat]],
		L *Arrow[Nat, Prod[Real, Real]],
		m *Expr[Nat],
		isField, arity Fact,
	) {
		// An assignment, a label, and a list of values of readings.
		type assignment = Fun[Nat, Nat]
		type label = Fun[Nat, Nat]
		type values = Fun2[Nat, assignment, Nat]

		bodyU := a.TermAs[ConeContext[A]]("window_test_body(K, U)")
		attached := a.TermAs[ConeContext[A]]("«attached»")
		tap := a.TermAs[Fun[Nat, cone_probe.ConeProbe[A]]]("«tap»")
		tapValue := a.TermAs[values]("«tapValue»")
		legsT := a.TermAs[Nat]("T.legs")
		unfold := a.Have(
			"the tapped body is the body of U with the taps of T attached",
			"«tapped» = «attached»",
			By(At(WindowTestTappedBodyDef, K, T, U, W, L)))

		// The taps add no variable: the attachment has the arity of U, which is that of T.
		shapeU := bodyShapeClauses(a, At(WindowTestBodyShape, K, U))
		wordU := bodyWordClauses(a, At(WindowTestBodyWord, K, U))
		taps := a.Conjuncts(
			GroupPremises(
				isField,
				wordU.word,
				wordU.zeroLabel,
				wordU.vanish,
				At(probe_lattice.ProbeTapListBody,
					K,
					bodyU,
					a.TermAs[Fun[Nat, Set[label]]]("«labelsU»"),
					a.TermAs[Fun2[assignment, Nat, label]]("«lettersU»"),
					W,
					L,
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("T.site"),
					tapValue,
					legsT)),
			"the body of U with the taps attached has the variables of the body of U",
			"it has the legs of U and then one leg per tap",
			"the legs of U at their sites and each tap's leg at its site",
			"and at an assignment its body is a word")
		sameVariables := taps[0]
		variables := a.Conjuncts(
			a.Unfolded(sameVariables, cone_context.ConeSameVariablesDef),
			"the attachment has the arity of the body of U",
			"and, at each variable, its alphabet and its sector")
		arityAttached := variables[0]

		// The right side is the readings attached to the body of U with the taps attached.
		joined := a.Have(
			"the moved values are the taps' values and then the readings' values, each read on T's variables",
			"«movedValues» = «joinedValues»",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[assignment]("x")
				b.Cases(b.TermAs[Bool]("j < T.legs"))
				b.When(
					"at a leg of T both are the value T taps on the leg, read on T's variables",
					func(c *Argument, leg Fact) {
						c.Show(
							"the condition of the leg holds on both sides",
							By(leg))
					})
				b.Otherwise(
					"past the legs of T both are the value of a reading of T, read on T's variables",
					func(c *Argument, beyond Fact) {
						c.Show(
							"the condition of the leg fails on both sides",
							By(beyond))
					})
			}))
		appended := a.Have(
			"the taps and then the readings attached at once are the readings "+
				"attached after the taps, their values read on the variables of U's body",
			"probe_list_attach(K, window_test_body(K, U), «moved», «joinedValues», T.legs + m) = "+
				"probe_list_attach(K, «attached», F, «laterValues», m)",
			By(At(probe_lattice.ProbeListAttachAppend.Inst[A](),
				K,
				bodyU,
				tap,
				F,
				tapValue,
				a.TermAs[values]("λj:num. λx:(num → num). f(j, cone_assignment_pull(T.arity, λi:num. i, x))"),
				legsT,
				m)))
		pulls := a.Have(
			"an assignment cut at the arity of the attachment is itself when "+
				"read on the variables of U and then of T, the three arities being one",
			"∀x:(num → num). "+
				"    cone_assignment_pull(T.arity, "+
				"        λi:num. i, "+
				"        cone_assignment_pull(window_test_body(K, U).arity, λi:num. i, «cut»(x))) = "+
				"    «cut»(x)",
			Derive(func(b *Argument) {
				b.FixAs[assignment]("x")
				b.Show(
					"coordinate by coordinate, the assignment cut at the arity of the body of U",
					arityAttached.Rw(),
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Show(
							"below the one arity the coordinate, else zero",
							Simp(Fwd(cone_context.ConeAssignmentPullDef)),
							ByArith(shapeU.arity, arity))
					}))
			}))
		readsOld := a.Have(
			"so the readings' values read on those variables are the readings' values at every cut assignment",
			"∀j:num. ∀x:(num → num). j < m ⇒ «laterValues»(j, «cut»(x)) = f(j, «cut»(x))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				x := b.FixAs[assignment]("x")
				b.Assume()
				b.Show(
					"the pulls of the cut assignment",
					By(pulls.At(x)))
			}))
		sameValues := a.Have(
			"and the two lists of values attach alike",
			"probe_list_attach(K, «attached», F, «laterValues», m) = probe_list_attach(K, «attached», F, f, m)",
			By(
				readsOld,
				At(probe_lattice.ProbeListAttachReadsOld,
					K,
					attached,
					F,
					f,
					a.TermAs[values]("«laterValues»"),
					m)))
		a.Show(
			"the readings attached to the tapped body are the readings attached after the taps",
			unfold.Rw(),
			joined.Rw(),
			By(appended, sameValues))
	}),
})}

// WindowTestBaseComparison — the body of T with the readings F attached, at the
// values f, has cone value at most that of the body of U with the legs of T
// tapped in their groups and then the same readings attached, when U has the
// variables of T and each value T taps lies in a finite abelian group. The
// right side is the readings attached to the tapped body
// (WindowTestTappedBodyAttach). The tapped body is a context on the variables
// of T, of which the body of T is a restriction under truncation (the section
// tappedBody); attaching the same readings to both keeps the restriction
// (ProbeListAttachBaseRestriction), and the cone value of a restriction is at
// most that of the context it restricts (ConeValueRestriction).
var WindowTestBaseComparison = windowTestBaseComparisonThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBaseComparison",
	Key:  "prop_e8afc9c8ee24099a",
	Reading: "The body of a test is recovered from the legs of another test on the same " +
		"variables once each value it taps is tapped beside them in a finite abelian group " +
		"that holds it: with the same readings attached after, the first has the smaller cone " +
		"value. The readings are read on the variables of the body, wherever they are attached.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T U:window_test. " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀W X:(num → group_ops(num)). " +
			"∀L I:(num → prod(real, real)). " +
			"∀m:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"window_test_same_variables(T, U)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"cone_context_on(K, ν, window_test_body(K, U))",
			"∀k:num. " +
				"    k < m ⇒ " +
				"    probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(window_test_body(K, T), X(k), I(k), f(k))",
			"∀j:num. " +
				"    j < T.legs ⇒ " +
				"    abelian_group_on(W(j)) ∧ " +
				"    finite(W(j).carrier) ∧ " +
				"    fst(L(j)) < snd(L(j)) ∧ " +
				"    probe_argument(window_test_body(K, T), W(j), L(j), T.tapped(j))",
		},
		Conclusion: "cone_value(K, p, probe_list_attach(K, window_test_body(K, T), F, f, m)) ≤ " +
			"cone_value(K, " +
			"    p, " +
			"    probe_list_attach(K, window_test_body(K, U), «moved», «movedValues», T.legs + m))",
		Abbrev: Abbrev{
			// The legs of T tapped in their groups, then the readings of T.
			{Name: "moved", Text: "λj:num. " +
				"    COND(j < T.legs, probe_tap(K, W(j), L(j), T.site(j)), F(j - T.legs))"},
			{Name: "movedValues", Text: "λj:num. λx:(num → num). " +
				"    COND(j < T.legs, " +
				"        T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)), " +
				"        f(j - T.legs, cone_assignment_pull(T.arity, λi:num. i, x)))"},
			// The taps of T's legs, their values, and the body of U with them attached.
			{Name: "tap", Text: "λj:num. probe_tap(K, W(j), L(j), T.site(j))"},
			{Name: "tapValue", Text: "λj:num. λx:(num → num). " +
				"    T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x))"},
			{Name: "tapped", Text: "window_test_tapped_body(K, T, U, W, L)"},
			// The two lists of readings compared.
			{Name: "listT", Text: "probe_list_attach(K, window_test_body(K, T), F, f, m)"},
			{Name: "listTapped", Text: "probe_list_attach(K, «tapped», F, f, m)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// An assignment, a label, and a list of values of readings.
		type assignment = Fun[Nat, Nat]
		type label = Fun[Nat, Nat]
		type values = Fun2[Nat, assignment, Nat]

		// Both bodies are words at each assignment (WindowTestBodyWord, ProbeTapListBody),
		// and each leg of T reads, at the same site and with the same letter, the leg of
		// its tap, which stands after the legs of U: so the body of T is a restriction of
		// the tapped body (TruncationRestrictionWordLegs).
		tappedBody := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀T U:window_test. " +
				"∀W:(num → group_ops(num)). " +
				"∀L:(num → prod(real, real)).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"window_test_same_variables(T, U)",
				"cone_context_on(K, ν, window_test_body(K, T))",
				"cone_context_on(K, ν, window_test_body(K, U))",
				"∀j:num. " +
					"    j < T.legs ⇒ " +
					"    probe_on(K, ν, W(j), L(j), «tap»(j)) ∧ " +
					"    probe_argument(window_test_body(K, U), W(j), L(j), «tapValue»(j))",
				"∀j:num. j < T.legs ⇒ finite(W(j).carrier)",
			},
			Conclusion: "cone_context_on(K, ν, «tapped») ∧ " +
				"cone_same_variables(window_test_body(K, T), «tapped») ∧ " +
				"(∃S:set(num → real). " +
				"    S ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        S, " +
				"        cone_assignments(«tapped»), " +
				"        λx:(num → num). window_test_body(K, T).body(x), " +
				"        window_test_body(K, T).site, " +
				"        λx:(num → num). «tapped».body(x), " +
				"        «tapped».site))",
			Abbrev: Abbrev{
				// The assignments of the tests, the formats and the letters of the bodies' words.
				{Name: "assignmentsT", Text: "indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)"},
				{Name: "assignmentsU", Text: "indexed_functions({i:num | i < U.arity}, λi:num. 0, U.alphabet)"},
				{Name: "labelsT", Text: "λj:num. " +
					"    COND(j < T.legs, {number_label(T.tapped(j, y)) | y | y ∈ «assignmentsT»}, {λk:num. 0})"},
				{Name: "lettersT", Text: "λx:(num → num). λj:num. " +
					"    COND(j < T.legs, number_label(T.tapped(j, x)), λk:num. 0)"},
				{Name: "labelsU", Text: "λj:num. " +
					"    COND(j < U.legs, {number_label(U.tapped(j, y)) | y | y ∈ «assignmentsU»}, {λk:num. 0})"},
				{Name: "lettersU", Text: "λx:(num → num). λj:num. " +
					"    COND(j < U.legs, number_label(U.tapped(j, x)), λk:num. 0)"},
				// The word of the tapped body: U's labels and letters on U's legs, then those of the taps.
				{Name: "tappedLabels", Text: "λj:num. " +
					"    COND(j < window_test_body(K, U).legs, " +
					"        «labelsU»(j), " +
					"        COND(j < window_test_body(K, U).legs + T.legs, " +
					"            {number_label(c) | c | c ∈ W(j - window_test_body(K, U).legs).carrier}, " +
					"            {λk:num. 0}))"},
				{Name: "tappedLetters", Text: "λx:(num → num). λj:num. " +
					"    COND(j < window_test_body(K, U).legs, " +
					"        «lettersU»(x, j), " +
					"        COND(j < window_test_body(K, U).legs + T.legs, " +
					"            number_label(«tapValue»(j - window_test_body(K, U).legs, x)), " +
					"            λk:num. 0))"},
				// The leg of T at j is the leg of the tapped body after U's legs. The sites of
				// all legs, as ContextLegSites joins them to a given set of sites: here the
				// empty set, no site being given besides those of the legs.
				{Name: "shift", Text: "λj:num. window_test_body(K, U).legs + j"},
				{Name: "legSites", Text: "∅⟨A:num → real⟩ ∪ " +
					"image(window_test_body(K, T).site, {j:num | j < window_test_body(K, T).legs}) ∪ " +
					"image(«tapped».site, {j:num | j < «tapped».legs})"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			T, U *Expr[WindowTest],
			W *Arrow[Nat, GroupOps[Nat]],
			L *Arrow[Nat, Prod[Real, Real]],
			same, contextT, contextU, taps, finiteGroups Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			bodyT := a.TermAs[ConeContext[A]]("window_test_body(K, T)")
			bodyU := a.TermAs[ConeContext[A]]("window_test_body(K, U)")
			tapped := a.TermAs[ConeContext[A]]("«tapped»")
			tap := a.TermAs[Fun[Nat, cone_probe.ConeProbe[A]]]("«tap»")
			tapValue := a.TermAs[values]("«tapValue»")
			legsT := a.TermAs[Nat]("T.legs")
			labelsU := a.TermAs[Fun[Nat, Set[label]]]("«labelsU»")
			lettersU := a.TermAs[Fun2[assignment, Nat, label]]("«lettersU»")
			legSites := a.TermAs[Set[Fun[Nat, Real]]]("«legSites»")
			shapeT := bodyShapeClauses(a, At(WindowTestBodyShape, K, T))
			wordT := bodyWordClauses(a, At(WindowTestBodyWord, K, T))
			wordU := bodyWordClauses(a, At(WindowTestBodyWord, K, U))

			// The tapped body: the body of U with the taps of T attached, a context.
			unfold := a.Have(
				"the tapped body is the body of U with the taps of T attached",
				"«tapped» = probe_list_attach(K, window_test_body(K, U), «tap», «tapValue», T.legs)",
				By(At(WindowTestTappedBodyDef, K, T, U, W, L)))
			tappedData := a.Conjuncts(
				a.Simplified(
					GroupPremises(
						isField,
						wordU.word,
						wordU.zeroLabel,
						wordU.vanish,
						At(probe_lattice.ProbeTapListBody,
							K,
							bodyU,
							labelsU,
							lettersU,
							W,
							L,
							a.TermAs[Fun[Nat, Fun[Nat, Real]]]("T.site"),
							tapValue,
							legsT)),
					Rev(unfold)),
				"the tapped body has the variables of U's body",
				"it has the legs of U and then one leg per tap",
				"the legs of U at their sites and each tap's leg at its site",
				"and at an assignment of U's body its body is the word of "+
					"U's letters followed by the labels of the tapped values")
			tappedLikeU, legsTapped, sitesTapped, wordAtU :=
				tappedData[0], tappedData[1], tappedData[2], tappedData[3]
			contextTapped := a.Have(
				"the tapped body is a context, an extension of the body of U",
				"cone_context_on(K, ν, «tapped»)",
				unfold.Rw(),
				By(
					valuation,
					contextU,
					taps,
					At(probe_lattice.ProbeListAttachExtension.Inst[A](), K, ν, bodyU, tap, tapValue, W, L, legsT),
					cone_context.ConeExtensionDef))

			// It has the variables of the body of T, which are those of the body of U.
			alikeTU := a.Conjuncts(
				a.Unfolded(
					a.Have(
						"the body of U has the variables of the body of T, the tests having the same variables",
						"cone_same_variables(window_test_body(K, T), window_test_body(K, U))",
						Simp(Fwd(cone_context.ConeSameVariablesDef)),
						By(same, WindowTestSameVariablesDef)),
					cone_context.ConeSameVariablesDef),
				"the body of U has the arity of the body of T",
				"and, at each variable, its alphabet and its sector")
			arityU, variablesU := alikeTU[0], alikeTU[1]
			alikeUTapped := a.Conjuncts(
				a.Unfolded(tappedLikeU, cone_context.ConeSameVariablesDef),
				"the tapped body has the arity of the body of U",
				"and, at each variable, its alphabet and its sector")
			tappedArityU, tappedVariablesU := alikeUTapped[0], alikeUTapped[1]
			tappedArity := a.Have(
				"so the tapped body has the arity of the body of T",
				"«tapped».arity = window_test_body(K, T).arity",
				By(Normalized, tappedArityU, arityU))
			tappedVariables := a.Have(
				"and, at each variable, the alphabet and the sector of the body of T",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < window_test_body(K, T).arity"},
					Conclusion: "«tapped».alphabet(i) = window_test_body(K, T).alphabet(i) ∧ " +
						"«tapped».sector(i) = window_test_body(K, T).sector(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					inU := b.Have(
						"the variable is one of the body of U",
						"i < window_test_body(K, U).arity",
						ByArith(below, arityU))
					b.Show(
						"there the tapped body reads the body of U, which reads the body of T",
						By(below, inU, variablesU.At(i), tappedVariablesU.At(i)))
				}))
			sameAssignmentsTapped := a.Have(
				"so the tapped body has the assignments of the body of T",
				"cone_assignments(«tapped») = cone_assignments(window_test_body(K, T))",
				By(tappedArity, tappedVariables, At(cone_context.ConeAssignmentsSameVariables, bodyT, tapped)))
			sameAssignmentsU := a.Have(
				"and so has the body of U",
				"cone_assignments(window_test_body(K, U)) = cone_assignments(window_test_body(K, T))",
				By(arityU, variablesU, At(cone_context.ConeAssignmentsSameVariables, bodyT, bodyU)))

			// The sites of all legs: a finite set in the plane.
			noSites := a.Conjuncts(
				a.Have(
					"the empty set of sites is finite and lies in the plane",
					"finite(∅⟨A:num → real⟩) ∧ ∅⟨A:num → real⟩ ⊆ vec_plane",
					BySets(finite_set.FiniteRules)),
				"finite",
				"in the plane")
			noSitesFinite, noSitesInPlane := noSites[0], noSites[1]
			sites := a.Conjuncts(
				GroupPremises(
					contextT,
					contextTapped,
					noSitesFinite,
					noSitesInPlane,
					At(cone_context.ContextLegSites.Inst[A](),
						K,
						ν,
						bodyT,
						tapped,
						a.TermAs[Set[Fun[Nat, Real]]]("∅⟨A:num → real⟩"))),
				"the leg sites are finitely many",
				"and lie in the plane",
				"the empty set lies among them",
				"as does the site of each leg of T's body",
				"and of each leg of the tapped body")
			finiteSites, sitesInPlane, sitesOfT, sitesOfTapped := sites[0], sites[1], sites[3], sites[4]
			valuationOne := a.Have(
				"the valuation of one is at most zero",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			imageT := a.Have(
				"the sites of the legs of T's body lie among the leg sites",
				"image(window_test_body(K, T).site, {j:num | j < window_test_body(K, T).legs}) ⊆ «legSites»",
				By(
					sitesOfT,
					At(set_image.ImageSubsetIff.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Real]]()),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("window_test_body(K, T).site"),
						a.TermAs[Set[Nat]]("{j:num | j < window_test_body(K, T).legs}"),
						legSites)))
			imageTapped := a.Have(
				"and so do the sites of the tapped body's legs",
				"image(«tapped».site, {j:num | j < window_test_body(K, U).legs + T.legs}) ⊆ «legSites»",
				By(
					sitesOfTapped,
					legsTapped,
					At(set_image.ImageSubsetIff.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Real]]()),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«tapped».site"),
						a.TermAs[Set[Nat]]("{j:num | j < window_test_body(K, U).legs + T.legs}"),
						legSites)))

			// The formats of the two words: finite on the legs, and holding the letters.
			finiteT := a.Have(
				"the format of T's word is finite on each leg, a context having finitely many assignments",
				"∀j:num. j < window_test_body(K, T).legs ⇒ finite(«labelsT»(j))",
				By(cone_context.ConeAssignmentsFinite.Read(contextT), wordT.finite))
			finiteU := a.Have(
				"and so is the format of U's word",
				"∀j:num. j < window_test_body(K, U).legs ⇒ finite(«labelsU»(j))",
				By(cone_context.ConeAssignmentsFinite.Read(contextU), wordU.finite))
			tappedValues := a.Have(
				"at an assignment of U's body the value of each tap "+
					"lies in the tap's group, being an argument there",
				Statement{
					Binders:    "∀x:(num → num). ∀j:num.",
					Hypotheses: []string{"x ∈ cone_assignments(window_test_body(K, U)) ∧ j < T.legs"},
					Conclusion: "«tapValue»(j, x) ∈ W(j).carrier",
				},
				Derive(func(b *Argument) {
					b.FixAs[assignment]("x")
					j := b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"x is an assignment of U's body",
						"j is a leg of T")
					inBody, leg := given[0], given[1]
					b.Show(
						"an argument takes its values in its group",
						By(inBody, leg, taps.At(j), cone_probe.ProbeArgumentDef))
				}))
			formatTapped := a.Conjuncts(
				GroupPremises(
					finiteU,
					finiteGroups,
					wordU.holds,
					tappedValues,
					At(probe_lattice.ProbeTapListFormat, bodyU, labelsU, lettersU, W, tapValue, legsT)),
				"the format of the tapped body's word is finite on each of its legs",
				"the one zero label beyond them",
				"and holds its letters at each assignment of U's body")
			finiteTapped, zeroLabelTapped, holdsAtU := formatTapped[0], formatTapped[1], formatTapped[2]
			holdsTapped := a.Simplified(holdsAtU, Fwd(sameAssignmentsU))
			wordTapped := a.Simplified(wordAtU, Fwd(sameAssignmentsU))

			// Each leg of T is the leg of its tap, at the same site and with the same letter.
			sameSites := a.Have(
				"the leg j of T's body stands at the site of the leg of the tapped body after U's legs",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < window_test_body(K, T).legs"},
					Conclusion: "«tapped».site(«shift»(j)) = window_test_body(K, T).site(j)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					leg := b.Assume()
					b.Show(
						"the tapped body's site there is the tap's, the site of the leg of T",
						ByArith(
							leg,
							shapeT.legs,
							sitesTapped.At(b.TermAs[Nat]("window_test_body(K, U).legs + j")),
							shapeT.site))
				}))
			sameLetters := a.Have(
				"and at an assignment the tapped body's letter there is T's letter on the leg",
				Statement{
					Binders: "∀e:(num → num). ∀j:num.",
					Hypotheses: []string{
						"e ∈ cone_assignments(window_test_body(K, T)) ∧ j < window_test_body(K, T).legs",
					},
					Conclusion: "«tappedLetters»(e, «shift»(j)) = «lettersT»(e, j)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[assignment]("e")
					b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"e is an assignment of T's body",
						"j is one of its legs")
					inBody, leg := given[0], given[1]
					pulled := b.Have(
						"an assignment of T's body read on the variables of T is itself",
						"cone_assignment_pull(T.arity, λi:num. i, e) = e",
						By(inBody, shapeT.arity, At(cone_context.ConeAssignmentPullIdentity.Inst[A](), bodyT, e)))
					shifted := b.Have(
						"the leg after U's legs, less U's legs, is the leg",
						"window_test_body(K, U).legs + j - window_test_body(K, U).legs = j",
						ByArith())
					b.Show(
						"the tap's letter is the label of the value T taps at e on the leg",
						ByArith(leg, shapeT.legs, pulled, shifted))
				}))
			restricts := a.Have(
				"so the body of T is a restriction of the tapped body under truncation, on the leg sites",
				"truncation_restriction(K, "+
					"    ν, "+
					"    «legSites», "+
					"    cone_assignments(«tapped»), "+
					"    λx:(num → num). window_test_body(K, T).body(x), "+
					"    window_test_body(K, T).site, "+
					"    λx:(num → num). «tapped».body(x), "+
					"    «tapped».site)",
				sameAssignmentsTapped.Rw(),
				By(
					isField,
					valuationOne,
					finiteSites,
					imageT,
					imageTapped,
					finiteT,
					wordT.zeroLabel,
					finiteTapped,
					zeroLabelTapped,
					wordT.holds,
					holdsTapped,
					sameSites,
					sameLetters,
					wordT.word,
					wordTapped,
					At(truncation_restriction.TruncationRestrictionWordLegs,
						K,
						ν,
						legSites,
						a.TermAs[Set[assignment]]("cone_assignments(window_test_body(K, T))"),
						a.TermAs[Fun[assignment, SiteTensor[A, Nat]]]("λx:(num → num). window_test_body(K, T).body(x)"),
						a.TermAs[Fun[assignment, SiteTensor[A, Nat]]]("λx:(num → num). «tapped».body(x)"),
						a.TermAs[Fun[Nat, Set[label]]]("«labelsT»"),
						a.TermAs[Fun[Nat, Set[label]]]("«tappedLabels»"),
						a.TermAs[Fun2[assignment, Nat, label]]("«lettersT»"),
						a.TermAs[Fun2[assignment, Nat, label]]("«tappedLetters»"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("window_test_body(K, T).site"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«tapped».site"),
						a.TermAs[Fun[Nat, Nat]]("«shift»"),
						a.TermAs[Nat]("window_test_body(K, T).legs"),
						a.TermAs[Nat]("window_test_body(K, U).legs + T.legs"))))
			a.Show(
				"a context on the variables of T, with the restriction on the leg sites",
				SplitConjAll(
					Case(
						"the tapped body is a context",
						By(contextTapped)),
					Case(
						"it has the variables of T's body: its arity and, at each variable, its alphabet and its sector",
						Simp(Fwd(cone_context.ConeSameVariablesDef)),
						By(tappedArity, tappedVariables)),
					Case(
						"the leg sites carry the restriction",
						Witness(legSites),
						By(sitesInPlane, restricts))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			T, U *Expr[WindowTest],
			F *Arrow[Nat, cone_probe.ConeProbe[A]],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			W, X *Arrow[Nat, GroupOps[Nat]],
			L, I *Arrow[Nat, Prod[Real, Real]],
			m *Expr[Nat],
			functional, same, contextT, contextU, readings, legs Fact,
		) {
			bodyT := a.TermAs[ConeContext[A]]("window_test_body(K, T)")
			tapped := a.TermAs[ConeContext[A]]("«tapped»")
			listT := a.TermAs[ConeContext[A]]("«listT»")
			listTapped := a.TermAs[ConeContext[A]]("«listTapped»")
			valuation := a.Have(
				"the functional's valuation is an ultrametric log-absolute value",
				"ultrametric_log_abs(K, ν)",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))

			// The tapped body: a context on the variables of T, of which the body of T is a restriction.
			taps := a.Have(
				"the taps of T's legs are probes in their groups, the tapped "+
					"values read on T's variables their arguments on the body of U",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < T.legs"},
					Conclusion: "probe_on(K, ν, W(j), L(j), «tap»(j)) ∧ " +
						"probe_argument(window_test_body(K, U), W(j), L(j), «tapValue»(j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					leg := b.Assume()
					among := b.Have(
						"a leg of T is among the taps and readings moved to U",
						"j < T.legs + m",
						ByArith(leg))
					b.Show(
						"the moved probe at a leg of T is the tap of the leg",
						ByArith(
							leg,
							among,
							functional,
							same,
							contextT,
							readings,
							legs,
							At(WindowTestMovedProbes.Inst[A](), K, ν, p, T, U, F, f, W, X, L, I, m, j)))
				}))
			finiteGroups := a.Have(
				"each of the groups is finite",
				"∀j:num. j < T.legs ⇒ finite(W(j).carrier)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					leg := b.Assume()
					b.Show(
						"as the groups of the legs are given",
						By(leg, legs.At(j)))
				}))
			tappedFacts := a.Conjuncts(
				GroupPremises(
					valuation,
					same,
					contextT,
					contextU,
					taps,
					finiteGroups,
					At(ctx.AtTypeVars(tappedBody, TypeBinder.BindA[A]()), K, ν, T, U, W, L)),
				"the tapped body is a context",
				"with the variables of T's body",
				"and the body of T is a restriction of it on a set of plane sites")
			contextTapped, sameVariables, restricts := tappedFacts[0], tappedFacts[1], tappedFacts[2]
			S, onS := a.UnpackAs[Set[Fun[Nat, Real]]](restricts, "S")
			restriction := a.Conjuncts(
				onS,
				"the sites lie in the plane",
				"and carry the restriction")
			planeS, restrictedS := restriction[0], restriction[1]

			// The readings attached to both bodies keep the restriction, and the value follows.
			probesTapped := a.Have(
				"the readings of T are probes with arguments on the "+
					"tapped body, which has the variables of T's body",
				"∀k:num. k < m ⇒ probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(«tapped», X(k), I(k), f(k))",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					below := b.Assume()
					b.Show(
						"an argument on the body of T is one on the tapped body",
						By(
							below,
							readings.At(k),
							sameVariables,
							At(cone_probe.ProbeArgumentSameVariables.Inst[A](),
								bodyT,
								tapped,
								X.Apply(k),
								I.Apply(k),
								b.TermAs[Fun[assignment, Nat]]("f(k)"))))
				}))
			contextListT := a.Have(
				"the readings attached to the body of T form a context",
				"cone_context_on(K, ν, «listT»)",
				By(
					valuation,
					contextT,
					readings,
					At(probe_lattice.ProbeListAttachExtension.Inst[A](), K, ν, bodyT, F, f, X, I, m),
					cone_context.ConeExtensionDef))
			contextListTapped := a.Have(
				"and so do the readings attached to the tapped body",
				"cone_context_on(K, ν, «listTapped»)",
				By(
					valuation,
					contextTapped,
					probesTapped,
					At(probe_lattice.ProbeListAttachExtension.Inst[A](), K, ν, tapped, F, f, X, I, m),
					cone_context.ConeExtensionDef))
			lists := a.Conjuncts(
				GroupPremises(
					valuation,
					contextTapped,
					contextT,
					sameVariables,
					At(cone_context.ConeSameVariablesSym, bodyT, tapped),
					planeS,
					restrictedS,
					probesTapped,
					At(probe_lattice.ProbeListAttachBaseRestriction, K, ν, tapped, bodyT, F, f, X, I, S, m)),
				"the two lists have the same variables",
				"and the list on the body of T is a restriction of the list on the tapped body")
			listsAlike, listsRestrict := lists[0], lists[1]
			listVariables := a.Conjuncts(
				a.Unfolded(listsAlike, cone_context.ConeSameVariablesDef),
				"the list on the body of T has the arity of the list on the tapped body",
				"and, at each variable, its alphabet and its sector")
			listArity, listAlphabets := listVariables[0], listVariables[1]
			R, onR := a.UnpackAs[Set[Fun[Nat, Real]]](listsRestrict, "R")
			listRestriction := a.Conjuncts(
				onR,
				"the sites lie in the plane",
				"and carry the restriction")
			planeR, restrictedR := listRestriction[0], listRestriction[1]
			compared := a.Conjuncts(
				GroupPremises(
					functional,
					contextListTapped,
					contextListT,
					listArity,
					listAlphabets,
					planeR,
					restrictedR,
					At(cone_restriction.ConeValueRestriction.Inst[A](), K, ν, p, listTapped, listT, R)),
				"the rear values compare",
				"and the cone values")
			valuesCompared := compared[1]
			arity := a.Have(
				"U has the arity of T, having its variables",
				"U.arity = T.arity",
				By(same, WindowTestSameVariablesDef))
			a.Show(
				"the right side is the readings attached to the tapped body, where the comparison stands",
				By(
					valuesCompared,
					ultrametric_log_abs.LogAbsField.Read(valuation),
					arity,
					At(WindowTestTappedBodyAttach, K, T, U, F, f, W, L, m)))
		})
	}),
})}

// WindowTestIndexComparison — at one field the value of a test T, the cone
// value of its body plus the joint cost of its readings, is at most the value
// of a test U with the same variables plus the joint cost, in the body of U
// with its readings attached, of the taps of the legs of T followed by the
// readings of T: the body of T with its readings attached is below the body of
// U with the taps and the readings of T attached (WindowTestBaseComparison);
// attaching the readings of U before them adds at least their seed values
// (ProbeListAttachAfter), the taps having seed value zero (ProbeTapOn), and
// the cone values in the joint costs cancel.
var WindowTestIndexComparison = windowTestIndexComparisonThm{family.Add(registry.ProofEntry{
	Name: "WindowTestIndexComparison",
	Key:  "prop_1374ac5da9f124cb",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T U:window_test. " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀W X Y:(num → group_ops(num)). " +
			"∀L I J:(num → prod(real, real)). " +
			"∀m n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"window_test_same_variables(T, U)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"cone_context_on(K, ν, window_test_body(K, U))",
			"∀k:num. " +
				"    k < m ⇒ " +
				"    probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(window_test_body(K, T), X(k), I(k), f(k))",
			"∀k:num. " +
				"    k < n ⇒ " +
				"    probe_on(K, ν, Y(k), J(k), G(k)) ∧ probe_argument(window_test_body(K, U), Y(k), J(k), g(k))",
			"∀j:num. " +
				"    j < T.legs ⇒ " +
				"    abelian_group_on(W(j)) ∧ " +
				"    finite(W(j).carrier) ∧ " +
				"    fst(L(j)) < snd(L(j)) ∧ " +
				"    probe_argument(window_test_body(K, T), W(j), L(j), T.tapped(j))",
		},
		Conclusion: "cone_value(K, p, window_test_body(K, T)) + " +
			"probe_list_cost(K, p, window_test_body(K, T), F, f, m) ≤ " +
			"cone_value(K, p, window_test_body(K, U)) + " +
			"probe_list_cost(K, p, window_test_body(K, U), G, g, n) + " +
			"probe_list_cost(K, " +
			"    p, " +
			"    probe_list_attach(K, window_test_body(K, U), G, g, n), " +
			"    «moved», " +
			"    «movedValues», " +
			"    T.legs + m)",
		Abbrev: Abbrev{
			// The legs of T tapped in their groups, then the readings of T, with
			// their values, groups and sectors.
			{Name: "moved", Text: "λj:num. " +
				"    COND(j < T.legs, probe_tap(K, W(j), L(j), T.site(j)), F(j - T.legs))"},
			{Name: "movedValues", Text: "λj:num. λx:(num → num). " +
				"    COND(j < T.legs, " +
				"        T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)), " +
				"        f(j - T.legs, cone_assignment_pull(T.arity, λi:num. i, x)))"},
			{Name: "movedGroups", Text: "λj:num. COND(j < T.legs, W(j), X(j - T.legs))"},
			{Name: "movedSectors", Text: "λj:num. COND(j < T.legs, L(j), I(j - T.legs))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		T, U *Expr[WindowTest],
		F, G *Arrow[Nat, cone_probe.ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		W, X, Y *Arrow[Nat, GroupOps[Nat]],
		L, I, J *Arrow[Nat, Prod[Real, Real]],
		m, n *Expr[Nat],
		functional, same, contextT, contextU, readingsT, readingsU, legs Fact,
	) {
		probes := a.Have(
			"the taps of the legs of T and then the readings of T are probes on values of the body of U",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < T.legs + m"},
				Conclusion: "probe_on(K, ν, «movedGroups»(j), «movedSectors»(j), «moved»(j)) ∧ " +
					"probe_argument(window_test_body(K, U), «movedGroups»(j), «movedSectors»(j), «movedValues»(j))",
			},
			By(
				functional,
				same,
				contextT,
				readingsT,
				legs,
				At(WindowTestMovedProbes, K, ν, p, T, U, F, f, W, X, L, I, m)))
		base := a.Have(
			"the body of T with its readings is below the body of U with the taps and readings of T",
			"cone_value(K, p, probe_list_attach(K, window_test_body(K, T), F, f, m)) ≤ "+
				"cone_value(K, "+
				"    p, "+
				"    probe_list_attach(K, window_test_body(K, U), «moved», «movedValues», T.legs + m))",
			By(
				functional,
				same,
				contextT,
				contextU,
				readingsT,
				legs,
				At(WindowTestBaseComparison, K, ν, p, T, U, F, f, W, X, L, I, m)))
		wider := a.Have(
			"the body of U has the arity of U, which is that of T",
			"T.arity ≤ window_test_body(K, U).arity",
			Simp(Fwd(WindowTestBodyDef)),
			ByArith(same, WindowTestSameVariablesDef))
		readThrough := a.Have(
			"an assignment read on the variables of the body of U and then on those of T is read on those of T",
			"∀x:(num → num). "+
				"    cone_assignment_pull(T.arity, "+
				"        λi:num. i, "+
				"        cone_assignment_pull(window_test_body(K, U).arity, λi:num. i, x)) = "+
				"    cone_assignment_pull(T.arity, λi:num. i, x)",
			By(
				wider,
				At(
					cone_context.ConeAssignmentPullTwice,
					a.TermAs[Nat]("T.arity"),
					a.TermAs[Nat]("window_test_body(K, U).arity"))))
		after := a.Have(
			"attaching the readings of U before them adds at least their seed values",
			"cone_value(K, "+
				"    p, "+
				"    probe_list_attach(K, window_test_body(K, U), «moved», «movedValues», T.legs + m)) + "+
				"Σ_{i<n} probe_seed_value(K, p, G(i)) ≤ "+
				"cone_value(K, "+
				"    p, "+
				"    probe_list_attach(K, "+
				"        probe_list_attach(K, window_test_body(K, U), G, g, n), "+
				"        «moved», "+
				"        «movedValues», "+
				"        T.legs + m))",
			By(
				readThrough,
				readingsU,
				probes,
				contextU,
				functional,
				At(
					probe_lattice.ProbeListAttachAfter,
					K,
					ν,
					p,
					a.TermAs[ConeContext[A]]("window_test_body(K, U)"),
					G,
					a.TermAs[Fun[Nat, cone_probe.ConeProbe[A]]]("«moved»"),
					g,
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«movedValues»"),
					Y,
					a.TermAs[Fun[Nat, GroupOps[Nat]]]("«movedGroups»"),
					J,
					a.TermAs[Fun[Nat, Prod[Real, Real]]]("«movedSectors»"),
					n,
					a.TermAs[Nat]("T.legs + m"))))
		legsOfBody := a.Have(
			"the body of T carries the legs of T at their sites",
			"window_test_body(K, T).legs = T.legs ∧ window_test_body(K, T).site = T.site",
			Simp(Fwd(WindowTestBodyDef)),
			Basic())
		planar := a.Have(
			"the legs of T sit in the plane, its body being a context",
			"∀k:num. k < T.legs ⇒ T.site(k) ∈ vec_plane",
			By(cone_context.ConeLegsInPlane.Read(contextT), legsOfBody))
		tapSeeds := a.Have(
			"the taps have seed value zero",
			"Σ_{i<T.legs} probe_seed_value(K, p, «moved»(i)) = &0",
			Derive(func(b *Argument) {
				each := b.Have(
					"each tap is a probe of seed value zero",
					"∀i:num. i ∈ {i:num | i < T.legs} ⇒ probe_seed_value(K, p, «moved»(i)) = &0",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						member := c.Assume()
						early := c.Have(
							"i is a leg of T",
							"i < T.legs",
							BySets(member))
						c.Show(
							"where the tap of the leg is a probe of seed value zero",
							By(
								legs.At(i),
								early,
								planar,
								functional,
								At(
									cone_probe.ProbeTapOn,
									K,
									ν,
									p,
									c.TermAs[GroupOps[Nat]]("W(i)"),
									c.TermAs[Prod[Real, Real]]("L(i)"),
									c.TermAs[Fun[Nat, Real]]("T.site(i)"))))
					}))
				b.Show(
					"so their sum is zero",
					By(each, real_sum.EqZero))
			}))
		readingSeeds := a.Have(
			"past the legs of T the list is the readings of T",
			"Σ_{i<m} probe_seed_value(K, p, «moved»(T.legs + i)) = Σ_{i<m} probe_seed_value(K, p, F(i))",
			Derive(func(b *Argument) {
				pastLegs := b.Have(
					"the place T.legs + i of the list lies past the legs of T, i places after them",
					"∀i:num. ¬(T.legs + i < T.legs) ∧ T.legs + i - T.legs = i",
					ByArith())
				each := b.Have(
					"so the probe at that place is the reading F(i)",
					"∀i:num. probe_seed_value(K, p, «moved»(T.legs + i)) = probe_seed_value(K, p, F(i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"the list reads its second part there",
							By(Normalized, pastLegs.At(i)))
					}))
				b.Show(
					"term by term",
					By(each, real_sum.CongruenceEverywhere))
			}))
		a.Show(
			"the cone values in the joint costs cancel",
			Simp(Fwd(probe_lattice.ProbeListCostDef)),
			ByArith(
				after,
				base,
				tapSeeds,
				readingSeeds,
				At(
					real_sum.BelowSplit,
					a.TermAs[Nat]("T.legs"),
					m,
					a.TermAs[Fun[Nat, Real]]("λi:num. probe_seed_value(K, p, «moved»(i))"))))
	}),
})}

// WindowTestSuppliedBelow — in a rescaled limit system a test T whose legs
// and readings the read body of a window test U with the same variables
// supplies in the limit has values below those of U along the filter. The
// rescaled system is a limit system of its fields, valuations and prices
// (RescaledSystemOn, WindowSystemLimit), in which the body of U is a context
// (WindowTestBodyLimitContext) and the readings of U are probes with
// admissible arguments (WindowTestReadingsOn), so at almost every index the
// price is a tensor functional, the two bodies are contexts and the readings
// of both tests are probes on admissible values (ProbeLimitReadingsTogether).
// There the read body of U extends the body of U (ProbeListAttachExtension),
// so it is a context on which the taps of the legs of T and the readings of T
// are probes (WindowTestMovedProbes, ProbeArgumentExtension), and the value of
// T is at most that of U plus their joint cost there
// (WindowTestIndexComparison); each of them being supplied, that joint cost
// tends to zero along the filter (ProbeLimitSuppliedBelow).
var WindowTestSuppliedBelow = windowTestSuppliedBelowThm{family.Add(registry.ProofEntry{
	Name: "WindowTestSuppliedBelow",
	Key:  "prop_b95dd391990d07a0",
	Reading: "A test T all of whose legs and readings the read body of a test U supplies in " +
		"the limit of a rescaled limit system costs no more than U along its filter. U is a " +
		"window test over a number field, which makes its body a context of the limit and its " +
		"readings probes of the limit with admissible arguments; T is asked for less: the " +
		"variables of U, a body that is a context of the limit, and readings that are probes of " +
		"the limit with admissible arguments. The supply is asked of the read body of U, its body " +
		"with all its readings attached: for each leg of T, of the tap of its value at its site, " +
		"in a finite abelian group that holds its values, across a sector of positive length of " +
		"which the value is an argument; for each reading of T, of the reading on its value read " +
		"on the variables of the body. A reading of T that U reads itself is supplied, and a leg " +
		"of T that U taps itself at the same site is supplied in the group of the values it takes.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T U:window_test. " +
			"∀G X:(prod(num, D) → num → group_ops(num)). " +
			"∀L I:(num → prod(real, real)).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_host(K)",
			"window_test_on(K, Θ, U)",
			"window_test_same_variables(T, U)",
			"probe_limit_context(rescaled_system(V, Z).filter, " +
				"    «field», " +
				"    «valuation», " +
				"    λz:prod(num, D). window_test_body(«field»(z), T))",
			"∀j:num. " +
				"    j < T.legs ⇒ " +
				"    fst(L(j)) < snd(L(j)) ∧ " +
				"    {z:prod(num, D) | abelian_group_on(G(z, j)) ∧ finite(G(z, j).carrier)} ∈ " +
				"    rescaled_system(V, Z).filter ∧ " +
				"    probe_limit_argument(rescaled_system(V, Z).filter, " +
				"        λz:prod(num, D). window_test_body(«field»(z), T), " +
				"        λz:prod(num, D). G(z, j), " +
				"        λz:prod(num, D). L(j), " +
				"        λz:prod(num, D). T.tapped(j)) ∧ " +
				"    probe_limit_supplied(rescaled_system(V, Z).filter, " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        window_test_read_body(V, Z, U), " +
				"        λz:prod(num, D). probe_tap(«field»(z), G(z, j), L(j), T.site(j)), " +
				"        λz:prod(num, D). λx:(num → num). " +
				"            T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)))",
			"∀k:num. " +
				"    k < T.masks + T.windows ⇒ " +
				"    probe_limit_on(rescaled_system(V, Z).filter, " +
				"        «field», " +
				"        «valuation», " +
				"        λz:prod(num, D). X(z, k), " +
				"        λz:prod(num, D). I(k), " +
				"        λz:prod(num, D). window_test_probe(V, Z, T, z, k)) ∧ " +
				"    probe_limit_argument(rescaled_system(V, Z).filter, " +
				"        λz:prod(num, D). window_test_body(«field»(z), T), " +
				"        λz:prod(num, D). X(z, k), " +
				"        λz:prod(num, D). I(k), " +
				"        λz:prod(num, D). window_test_argument(V, Z, T, z, k)) ∧ " +
				"    probe_limit_supplied(rescaled_system(V, Z).filter, " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        window_test_read_body(V, Z, U), " +
				"        λz:prod(num, D). window_test_probe(V, Z, T, z, k), " +
				"        λz:prod(num, D). λx:(num → num). " +
				"            window_test_argument(V, Z, T, z, k, cone_assignment_pull(T.arity, λi:num. i, x)))",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    window_test_values(V, Z, T), " +
			"    window_test_values(V, Z, U))",
		Abbrev: Abbrev{
			// The groups and the types on which the readings of U are probes: a mask on
			// its own group, a window on the residue group of the index.
			{Name: "groupsU", Text: "λz:prod(num, D). λk:num. " +
				"    COND(k < U.masks, U.mask_group(k), window_group(rescaled_system(V, Z), z))"},
			{Name: "typesU", Text: "λk:num. COND(k < U.masks, U.mask_type(k), U.window_type(k - U.masks))"},
			// The legs of T tapped in their groups, then the readings of T, at an
			// index, with their values, groups and sectors.
			{Name: "movedAt", Text: "λz:prod(num, D). λj:num. " +
				"    COND(j < T.legs, " +
				"        probe_tap(«field»(z), G(z, j), L(j), T.site(j)), " +
				"        window_test_probe(V, Z, T, z, j - T.legs))"},
			{Name: "movedValuesAt", Text: "λz:prod(num, D). λj:num. λx:(num → num). " +
				"    COND(j < T.legs, " +
				"        T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)), " +
				"        window_test_argument(V, " +
				"            Z, " +
				"            T, " +
				"            z, " +
				"            j - T.legs, " +
				"            cone_assignment_pull(T.arity, λi:num. i, x)))"},
			{Name: "movedGroupsAt", Text: "λz:prod(num, D). λj:num. " +
				"    COND(j < T.legs, G(z, j), X(z, j - T.legs))"},
			{Name: "movedSectorsAt", Text: "λz:prod(num, D). λj:num. COND(j < T.legs, L(j), I(j - T.legs))"},
			// The indices where the price is a tensor functional, the body of a test
			// a context and each of its readings a probe on an admissible value: for
			// T, and for U; the indices where each value T taps lies in its group and
			// is an argument of the body of T; and the indices of all three.
			{Name: "togetherT", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z)) ∧ " +
				"    cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), T)) ∧ " +
				"    (∀k:num. " +
				"        k < T.masks + T.windows ⇒ " +
				"        probe_on(«field»(z), «valuation»(z), X(z, k), I(k), window_test_probe(V, Z, T, z, k)) ∧ " +
				"        probe_argument(window_test_body(«field»(z), T), " +
				"            X(z, k), " +
				"            I(k), " +
				"            window_test_argument(V, Z, T, z, k)))}"},
			{Name: "togetherU", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z)) ∧ " +
				"    cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), U)) ∧ " +
				"    (∀k:num. " +
				"        k < U.masks + U.windows ⇒ " +
				"        probe_on(«field»(z), " +
				"            «valuation»(z), " +
				"            «groupsU»(z, k), " +
				"            «typesU»(k), " +
				"            window_test_probe(V, Z, U, z, k)) ∧ " +
				"        probe_argument(window_test_body(«field»(z), U), " +
				"            «groupsU»(z, k), " +
				"            «typesU»(k), " +
				"            window_test_argument(V, Z, U, z, k)))}"},
			{Name: "legsT", Text: "{z:prod(num, D) | " +
				"    ∀j:num. " +
				"        j ∈ {j:num | j < T.legs} ⇒ " +
				"        z ∈ " +
				"        {z:prod(num, D) | " +
				"            abelian_group_on(G(z, j)) ∧ " +
				"            finite(G(z, j).carrier) ∧ " +
				"            probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j))}}"},
			{Name: "good", Text: "«togetherT» ∩ «togetherU» ∩ «legsT»"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T, U *Expr[WindowTest],
		G, X *Arrow2[Prod[Nat, D], Nat, GroupOps[Nat]],
		L, I *Arrow[Nat, Prod[Real, Real]],
		rescaled, host, onU, same, contextT, legs, readingsT Fact,
	) {
		// The scalars of the field of an index.
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		filter := a.TermAs[Set[Set[Prod[Nat, D]]]]("rescaled_system(V, Z).filter")
		fields := a.TermAs[Fun[Prod[Nat, D], FieldOps[scalar]]]("«field»")
		valuations := a.TermAs[Fun2[Prod[Nat, D], scalar, Real]]("«valuation»")
		prices := a.TermAs[Fun2[Prod[Nat, D], SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
		system := a.Have(
			"the rescaled system is a limit system of its fields, valuations and prices",
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			By(
				rescaled,
				tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
				tensor_window.WindowSystemLimit.At(
					H, p, a.TermAs[WindowSystem[Prod[Nat, D]]]("rescaled_system(V, Z)"))))
		contextU := a.Have(
			"the body of U, a window test, is a context in the limit",
			"probe_limit_context(rescaled_system(V, Z).filter, "+
				"    «field», "+
				"    «valuation», "+
				"    λz:prod(num, D). window_test_body(«field»(z), U))",
			By(rescaled, onU, WindowTestBodyLimitContext.At(H, p, t, V, Z, K, Θ, U)))
		ultra := a.Have(
			"the indices carry an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(system, probe_limit.ProbeLimitSystemDef))
		largeT := a.Have(
			"at almost every index the price is a tensor functional, the body "+
				"of T a context and each reading of T a probe on an admissible value",
			"«togetherT» ∈ rescaled_system(V, Z).filter",
			By(
				system,
				contextT,
				readingsT,
				probe_limit.ProbeLimitReadingsTogether.At(
					filter,
					fields,
					valuations,
					prices,
					a.TermAs[Fun[Prod[Nat, D], ConeContext[scalar]]](
						"λz:prod(num, D). window_test_body(«field»(z), T)"),
					a.TermAs[Fun2[Prod[Nat, D], Nat, cone_probe.ConeProbe[scalar]]]("window_test_probe(V, Z, T)"),
					a.TermAs[Fun3[Prod[Nat, D], Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, T)"),
					X,
					a.TermAs[Fun2[Prod[Nat, D], Nat, Prod[Real, Real]]]("λz:prod(num, D). I"),
					a.TermAs[Nat]("T.masks + T.windows"))))
		largeU := a.Have(
			"likewise for U, a window test: its masks are probes of the limit "+
				"on their own groups, its windows on the residue group of the index",
			"«togetherU» ∈ rescaled_system(V, Z).filter",
			By(
				system,
				contextU,
				rescaled,
				host,
				onU,
				At(WindowTestReadingsOn, H, p, t, V, Z, K, Θ, U),
				probe_limit.ProbeLimitReadingsTogether.At(
					filter,
					fields,
					valuations,
					prices,
					a.TermAs[Fun[Prod[Nat, D], ConeContext[scalar]]](
						"λz:prod(num, D). window_test_body(«field»(z), U)"),
					a.TermAs[Fun2[Prod[Nat, D], Nat, cone_probe.ConeProbe[scalar]]]("window_test_probe(V, Z, U)"),
					a.TermAs[Fun3[Prod[Nat, D], Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, U)"),
					a.TermAs[Fun2[Prod[Nat, D], Nat, GroupOps[Nat]]]("«groupsU»"),
					a.TermAs[Fun2[Prod[Nat, D], Nat, Prod[Real, Real]]]("λz:prod(num, D). «typesU»"),
					a.TermAs[Nat]("U.masks + U.windows"))))
		legT := a.Have(
			"each value T taps lies in a finite abelian group and "+
				"is an argument of the body of T at almost every index",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < T.legs"},
				Conclusion: "{z:prod(num, D) | " +
					"    abelian_group_on(G(z, j)) ∧ " +
					"    finite(G(z, j).carrier) ∧ " +
					"    probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j))} ∈ " +
					"rescaled_system(V, Z).filter",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				meet := b.Have(
					"the group and the argument each hold on a large set, and so on their meet",
					"{z:prod(num, D) | abelian_group_on(G(z, j)) ∧ finite(G(z, j).carrier)} ∩ "+
						"{z:prod(num, D) | "+
						"    probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j))} ∈ "+
						"rescaled_system(V, Z).filter",
					By(ultra, legs.At(j), below, probe_limit.ProbeLimitArgumentDef, ultrafilter.UltraOnDef))
				inside := b.Have(
					"the meet is the set where both hold",
					"{z:prod(num, D) | abelian_group_on(G(z, j)) ∧ finite(G(z, j).carrier)} ∩ "+
						"{z:prod(num, D) | "+
						"    probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j))} ⊆ "+
						"{z:prod(num, D) | "+
						"    abelian_group_on(G(z, j)) ∧ "+
						"    finite(G(z, j).carrier) ∧ "+
						"    probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j))}",
					BySets())
				b.Show(
					"which is large with it",
					By(meet, inside, ultra, ultrafilter.UltraOnDef))
			}))
		largeLegs := a.Have(
			"so at almost every index every value T taps lies in its group and is an argument of the body of T",
			"«legsT» ∈ rescaled_system(V, Z).filter",
			By(
				legT,
				ultra,
				num_segment.FiniteBelowStrict,
				ultrafilter.UltraFiniteMeet.At(
					filter,
					a.TermAs[Set[Nat]]("{j:num | j < T.legs}"),
					a.TermAs[Fun[Nat, Set[Prod[Nat, D]]]]("λj:num. "+
						"    {z:prod(num, D) | "+
						"        abelian_group_on(G(z, j)) ∧ "+
						"        finite(G(z, j).carrier) ∧ "+
						"        probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j))}"))))
		almostEvery := a.Have(
			"so almost every index carries all of them",
			"«good» ∈ rescaled_system(V, Z).filter",
			By(ultra, largeT, largeU, largeLegs, ultrafilter.UltraOnDef))
		pointwise := a.Have(
			"at such an index the read body of U is a context with the taps and "+
				"readings of T as probes, and T is at most U plus their joint cost",
			Statement{
				Binders:    "∀z:prod(num, D).",
				Hypotheses: []string{"z ∈ «good»"},
				Conclusion: "cone_context_on(«field»(z), «valuation»(z), window_test_read_body(V, Z, U, z)) ∧ " +
					"(∀j:num. " +
					"    j < T.legs + (T.masks + T.windows) ⇒ " +
					"    probe_on(«field»(z), " +
					"        «valuation»(z), " +
					"        «movedGroupsAt»(z, j), " +
					"        «movedSectorsAt»(z, j), " +
					"        «movedAt»(z, j)) ∧ " +
					"    probe_argument(window_test_read_body(V, Z, U, z), " +
					"        «movedGroupsAt»(z, j), " +
					"        «movedSectorsAt»(z, j), " +
					"        «movedValuesAt»(z, j))) ∧ " +
					"window_test_values(V, Z, T, z) ≤ " +
					"window_test_values(V, Z, U, z) + " +
					"probe_list_cost(«field»(z), " +
					"    «price»(z), " +
					"    window_test_read_body(V, Z, U, z), " +
					"    «movedAt»(z), " +
					"    «movedValuesAt»(z), " +
					"    T.legs + (T.masks + T.windows))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				member := b.Assume()
				field := b.TermAs[FieldOps[scalar]]("«field»(z)")
				valuation := b.TermAs[Fun[scalar, Real]]("«valuation»(z)")
				price := b.TermAs[Fun[SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»(z)")
				bodyU := b.TermAs[ConeContext[scalar]]("window_test_body(«field»(z), U)")
				facts := b.Conjuncts(
					b.Have(
						"there the functional, the two bodies, the readings and the legs are as they should be",
						"tensor_functional(«field»(z), «valuation»(z), «price»(z)) ∧ "+
							"cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), T)) ∧ "+
							"cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), U)) ∧ "+
							"(∀k:num. "+
							"    k < T.masks + T.windows ⇒ "+
							"    probe_on(«field»(z), «valuation»(z), X(z, k), I(k), window_test_probe(V, Z, T, z, k)) ∧ "+
							"    probe_argument(window_test_body(«field»(z), T), "+
							"        X(z, k), "+
							"        I(k), "+
							"        window_test_argument(V, Z, T, z, k))) ∧ "+
							"(∀k:num. "+
							"    k < U.masks + U.windows ⇒ "+
							"    probe_on(«field»(z), "+
							"        «valuation»(z), "+
							"        «groupsU»(z, k), "+
							"        «typesU»(k), "+
							"        window_test_probe(V, Z, U, z, k)) ∧ "+
							"    probe_argument(window_test_body(«field»(z), U), "+
							"        «groupsU»(z, k), "+
							"        «typesU»(k), "+
							"        window_test_argument(V, Z, U, z, k))) ∧ "+
							"(∀j:num. "+
							"    j < T.legs ⇒ "+
							"    abelian_group_on(G(z, j)) ∧ "+
							"    finite(G(z, j).carrier) ∧ "+
							"    probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j)))",
						BySets(member)),
					"the functional",
					"the body of T",
					"the body of U",
					"the readings of T",
					"the readings of U",
					"the legs of T")
				functional, bodyTOn, bodyUOn, readingsTAt, readingsUAt, legsAt :=
					facts[0], facts[1], facts[2], facts[3], facts[4], facts[5]
				extension := b.Have(
					"the read body of U, its body with all its readings attached, extends the body along the identity",
					"cone_extension(«field»(z), "+
						"    «valuation»(z), "+
						"    window_test_body(«field»(z), U), "+
						"    window_test_read_body(V, Z, U, z), "+
						"    λi:num. i)",
					Simp(Fwd(WindowTestReadBodyDef)),
					By(
						bodyUOn,
						readingsUAt,
						tensor_functional.TensorFunctionalValuation.Read(functional),
						At(
							probe_lattice.ProbeListAttachExtension,
							field,
							valuation,
							bodyU,
							b.TermAs[Fun[Nat, cone_probe.ConeProbe[scalar]]]("window_test_probe(V, Z, U, z)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, U, z)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("«groupsU»(z)"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("«typesU»"),
							b.TermAs[Nat]("U.masks + U.windows"))))
				tapped := b.Have(
					"each leg of T is tapped in a finite abelian group across a proper sector",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < T.legs"},
						Conclusion: "abelian_group_on(G(z, j)) ∧ " +
							"finite(G(z, j).carrier) ∧ " +
							"fst(L(j)) < snd(L(j)) ∧ " +
							"probe_argument(window_test_body(«field»(z), T), G(z, j), L(j), T.tapped(j))",
					},
					By(legsAt, legs))
				moved := b.Have(
					"so the taps and the readings of T are probes on values of the body of U",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < T.legs + (T.masks + T.windows)"},
						Conclusion: "probe_on(«field»(z), " +
							"    «valuation»(z), " +
							"    «movedGroupsAt»(z, j), " +
							"    «movedSectorsAt»(z, j), " +
							"    «movedAt»(z, j)) ∧ " +
							"probe_argument(window_test_body(«field»(z), U), " +
							"    «movedGroupsAt»(z, j), " +
							"    «movedSectorsAt»(z, j), " +
							"    «movedValuesAt»(z, j))",
					},
					By(
						functional,
						same,
						bodyTOn,
						readingsTAt,
						tapped,
						At(
							WindowTestMovedProbes,
							field,
							valuation,
							price,
							T,
							U,
							b.TermAs[Fun[Nat, cone_probe.ConeProbe[scalar]]]("window_test_probe(V, Z, T, z)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, T, z)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. G(z, j)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. X(z, k)"),
							L,
							I,
							b.TermAs[Nat]("T.masks + T.windows"))))
				wider := b.Have(
					"the body of U has the arity of U, which is that of T",
					"T.arity ≤ window_test_body(«field»(z), U).arity",
					Simp(Fwd(WindowTestBodyDef)),
					ByArith(same, WindowTestSameVariablesDef))
				readThrough := b.Have(
					"an assignment read on the variables of the body of U and then on those of T is read on those of T",
					"∀x:(num → num). "+
						"    cone_assignment_pull(T.arity, "+
						"        λi:num. i, "+
						"        cone_assignment_pull(window_test_body(«field»(z), U).arity, λi:num. i, x)) = "+
						"    cone_assignment_pull(T.arity, λi:num. i, x)",
					By(
						wider,
						At(
							cone_context.ConeAssignmentPullTwice,
							b.TermAs[Nat]("T.arity"),
							b.TermAs[Nat]("window_test_body(«field»(z), U).arity"))))
				b.Show(
					"a context, the taps and readings of T probes on values of it, and the bound on the value of T",
					SplitConj(
						Case(
							"the read body of U is a context, on which the taps and the readings of T are probes",
							SplitConj(
								Case(
									"it is a context, extending one",
									By(extension, cone_context.ConeExtensionDef)),
								Case(
									"an argument of the body of U, read at the old part, is one of the read body",
									Derive(func(c *Argument) {
										j := c.FixAs[Nat]("j")
										inside := c.Assume()
										c.Show(
											"and read at the old part it is the value itself",
											By(
												moved.At(j),
												inside,
												extension,
												readThrough,
												At(
													cone_probe.ProbeArgumentExtension,
													field,
													valuation,
													bodyU,
													c.TermAs[ConeContext[scalar]]("window_test_read_body(V, Z, U, z)"),
													c.TermAs[Fun[Nat, Nat]]("λi:num. i"),
													c.TermAs[GroupOps[Nat]]("«movedGroupsAt»(z, j)"),
													c.TermAs[Prod[Real, Real]]("«movedSectorsAt»(z, j)"),
													c.TermAs[Fun[Fun[Nat, Nat], Nat]]("«movedValuesAt»(z, j)"))))
									})))),
						Case(
							"the value of T is at most that of U plus the joint cost, at the field of the index",
							Simp(Fwd(WindowTestValuesDef), Fwd(WindowTestReadBodyDef)),
							By(
								functional,
								same,
								bodyTOn,
								bodyUOn,
								readingsTAt,
								readingsUAt,
								tapped,
								At(
									WindowTestIndexComparison,
									field,
									valuation,
									price,
									T,
									U,
									b.TermAs[Fun[Nat, cone_probe.ConeProbe[scalar]]]("window_test_probe(V, Z, T, z)"),
									b.TermAs[Fun[Nat, cone_probe.ConeProbe[scalar]]]("window_test_probe(V, Z, U, z)"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, T, z)"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, U, z)"),
									b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. G(z, j)"),
									b.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. X(z, k)"),
									b.TermAs[Fun[Nat, GroupOps[Nat]]]("«groupsU»(z)"),
									L,
									I,
									b.TermAs[Fun[Nat, Prod[Real, Real]]]("«typesU»"),
									b.TermAs[Nat]("T.masks + T.windows"),
									b.TermAs[Nat]("U.masks + U.windows"))))))
			}))
		contexts := a.Have(
			"so at almost every index the read body of U is a context",
			"«good» ⊆ "+
				"{z:prod(num, D) | cone_context_on(«field»(z), «valuation»(z), window_test_read_body(V, Z, U, z))}",
			BySets(pointwise))
		readContext := a.Have(
			"which is a context in the limit",
			"probe_limit_context(rescaled_system(V, Z).filter, "+
				"    «field», "+
				"    «valuation», "+
				"    window_test_read_body(V, Z, U))",
			By(contexts, almostEvery, ultra, probe_limit.ProbeLimitContextDef, ultrafilter.UltraOnDef))
		listed := a.Have(
			"each tap and each reading of T is a probe of the limit "+
				"on a value of the read body of U, which supplies it",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < T.legs + (T.masks + T.windows)"},
				Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
					"    «field», " +
					"    «valuation», " +
					"    λz:prod(num, D). «movedGroupsAt»(z, j), " +
					"    λz:prod(num, D). «movedSectorsAt»(z, j), " +
					"    λz:prod(num, D). «movedAt»(z, j)) ∧ " +
					"probe_limit_argument(rescaled_system(V, Z).filter, " +
					"    window_test_read_body(V, Z, U), " +
					"    λz:prod(num, D). «movedGroupsAt»(z, j), " +
					"    λz:prod(num, D). «movedSectorsAt»(z, j), " +
					"    λz:prod(num, D). «movedValuesAt»(z, j)) ∧ " +
					"probe_limit_supplied(rescaled_system(V, Z).filter, " +
					"    «field», " +
					"    «valuation», " +
					"    «price», " +
					"    window_test_read_body(V, Z, U), " +
					"    λz:prod(num, D). «movedAt»(z, j), " +
					"    λz:prod(num, D). «movedValuesAt»(z, j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				probes := b.Have(
					"at almost every index it is a probe",
					"«good» ⊆ "+
						"{z:prod(num, D) | "+
						"    probe_on(«field»(z), "+
						"        «valuation»(z), "+
						"        «movedGroupsAt»(z, j), "+
						"        «movedSectorsAt»(z, j), "+
						"        «movedAt»(z, j))}",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						x := c.FixAs[Prod[Nat, D]]("x")
						member := c.Assume()
						c.Show(
							"by the index's own facts",
							By(pointwise.At(x), inside, member))
					}))
				arguments := b.Have(
					"and its value is an argument of the read body of U",
					"«good» ⊆ "+
						"{z:prod(num, D) | "+
						"    probe_argument(window_test_read_body(V, Z, U, z), "+
						"        «movedGroupsAt»(z, j), "+
						"        «movedSectorsAt»(z, j), "+
						"        «movedValuesAt»(z, j))}",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						x := c.FixAs[Prod[Nat, D]]("x")
						member := c.Assume()
						c.Show(
							"by the index's own facts",
							By(pointwise.At(x), inside, member))
					}))
				b.Show(
					"in the limit, and supplied by hypothesis",
					SplitConj(
						Case(
							"a probe of the limit on a value of the read body of U",
							By(
								probes,
								arguments,
								almostEvery,
								ultra,
								probe_limit.ProbeLimitOnDef,
								probe_limit.ProbeLimitArgumentDef,
								ultrafilter.UltraOnDef)),
						Case(
							"supplied, as the tap of a leg of T or as a reading of T",
							Derive(func(c *Argument) {
								c.Cases(c.TermAs[Bool]("j < T.legs"))
								c.When(
									"the tap of a leg of T, supplied by hypothesis",
									func(d *Argument, early Fact) {
										d.Show(
											"the tap of its value at its site",
											By(legs.At(j), early))
									})
								c.Otherwise(
									"the reading j - T.legs of T, supplied by hypothesis",
									func(d *Argument, late Fact) {
										within := d.Have(
											"which is a reading of T",
											"j - T.legs < T.masks + T.windows",
											ByArith(late, inside))
										d.Show(
											"the reading on its value",
											By(late, readingsT.At(d.TermAs[Nat]("j - T.legs")), within))
									})
							}))))
			}))
		bounded := a.Have(
			"at almost every index the value of T is at most that of U plus the joint cost",
			"«good» ⊆ "+
				"{z:prod(num, D) | "+
				"    window_test_values(V, Z, T, z) ≤ "+
				"    window_test_values(V, Z, U, z) + "+
				"    probe_list_cost(«field»(z), "+
				"        «price»(z), "+
				"        window_test_read_body(V, Z, U, z), "+
				"        «movedAt»(z), "+
				"        «movedValuesAt»(z), "+
				"        T.legs + (T.masks + T.windows))}",
			BySets(pointwise))
		bound := a.Have(
			"so on a large set",
			"{z:prod(num, D) | "+
				"    window_test_values(V, Z, T, z) ≤ "+
				"    window_test_values(V, Z, U, z) + "+
				"    probe_list_cost(«field»(z), "+
				"        «price»(z), "+
				"        window_test_read_body(V, Z, U, z), "+
				"        «movedAt»(z), "+
				"        «movedValuesAt»(z), "+
				"        T.legs + (T.masks + T.windows))} ∈ "+
				"rescaled_system(V, Z).filter",
			By(bounded, almostEvery, ultra, ultrafilter.UltraOnDef))
		a.Show(
			"and the joint cost tends to zero, each tap and reading of T being supplied",
			By(
				system,
				readContext,
				listed,
				bound,
				At(
					probe_limit.ProbeLimitSuppliedBelow,
					filter,
					fields,
					valuations,
					prices,
					a.TermAs[Fun[Prod[Nat, D], ConeContext[scalar]]]("window_test_read_body(V, Z, U)"),
					a.TermAs[Fun2[Prod[Nat, D], Nat, cone_probe.ConeProbe[scalar]]]("«movedAt»"),
					a.TermAs[Fun3[Prod[Nat, D], Nat, Fun[Nat, Nat], Nat]]("«movedValuesAt»"),
					a.TermAs[Fun2[Prod[Nat, D], Nat, GroupOps[Nat]]]("«movedGroupsAt»"),
					a.TermAs[Fun2[Prod[Nat, D], Nat, Prod[Real, Real]]]("«movedSectorsAt»"),
					a.TermAs[Nat]("T.legs + (T.masks + T.windows)"),
					a.TermAs[Fun[Prod[Nat, D], Real]]("window_test_values(V, Z, T)"),
					a.TermAs[Fun[Prod[Nat, D], Real]]("window_test_values(V, Z, U)"))))
	}),
})}

// WindowTestReadingsAgree — two tests that agree in every field but the number
// of their windows and the tops of those windows, and in the tops of the
// windows below n, have one body and read
// the same probes on the same arguments at every reading below the masks and
// those n windows: the body is built from the variables, the legs and their
// taps, a mask from its own fields, and a window from its fields and its top.
var WindowTestReadingsAgree = windowTestReadingsAgreeThm{family.Add(registry.ProofEntry{
	Name: "WindowTestReadingsAgree",
	Key:  "prop_f55402f4313de4e5",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T U:window_test. ∀n:num.",
		Hypotheses: []string{
			"T.arity = U.arity",
			"T.alphabet = U.alphabet",
			"T.sector = U.sector",
			"T.legs = U.legs",
			"T.tapped = U.tapped",
			"T.site = U.site",
			"T.masks = U.masks",
			"T.mask_leg = U.mask_leg",
			"T.mask_group = U.mask_group",
			"T.mask_type = U.mask_type",
			"T.mask_across = U.mask_across",
			"T.mask_top = U.mask_top",
			"T.window_leg = U.window_leg",
			"T.number = U.number",
			"T.denominator = U.denominator",
			"T.window_type = U.window_type",
			"T.window_across = U.window_across",
			"T.band = U.band",
			"∀j:num. ∀ξ:(num → real). j < n ⇒ T.top(j, ξ) = U.top(j, ξ)",
		},
		Conclusion: "(∀K:field_ops(A). window_test_body(K, T) = window_test_body(K, U)) ∧ " +
			"(∀w:prod(num, D). ∀k:num. " +
			"    k < T.masks + n ⇒ " +
			"    window_test_probe(V, Z, T, w, k) = window_test_probe(V, Z, U, w, k) ∧ " +
			"    window_test_argument(V, Z, T, w, k) = window_test_argument(V, Z, U, w, k))",
	}, func(
		a *Argument,
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		T, U *Expr[WindowTest],
		n *Expr[Nat],
		arity, alphabet, sector, legs, tapped, site, masks, maskLeg, maskGroup, maskType, maskAcross, maskTop,
		windowLeg, number, denominator, windowType, windowAcross, band, tops Fact,
	) {
		bodies := a.Have(
			"the bodies are built from the same variables, legs and taps",
			"∀K:field_ops(A). window_test_body(K, T) = window_test_body(K, U)",
			Derive(func(b *Argument) {
				b.FixAs[FieldOps[A]]("K")
				b.Show(
					"read field by field",
					Simp(
						Fwd(WindowTestBodyDef),
						Fwd(arity),
						Fwd(alphabet),
						Fwd(sector),
						Fwd(legs),
						Fwd(site),
						Fwd(tapped)),
					Basic())
			}))
		readings := a.Have(
			"and every reading below the first n windows is built from the same fields",
			Statement{
				Binders:    "∀w:prod(num, D). ∀k:num.",
				Hypotheses: []string{"k < T.masks + n"},
				Conclusion: "window_test_probe(V, Z, T, w, k) = window_test_probe(V, Z, U, w, k) ∧ " +
					"window_test_argument(V, Z, T, w, k) = window_test_argument(V, Z, U, w, k)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("w")
				b.FixAs[Nat]("k")
				below := b.Assume()
				probes := b.Have(
					"the probes agree",
					"window_test_probe(V, Z, T, w, k) = window_test_probe(V, Z, U, w, k)",
					Derive(func(c *Argument) {
						c.Cases(c.TermAs[Bool]("k < T.masks"))
						c.When(
							"a mask is chosen from its own fields",
							func(d *Argument, mask Fact) {
								maskOfU := d.Have(
									"k numbers a mask of U too",
									"k < U.masks",
									By(Normalized, mask, masks))
								d.Show(
									"which the two tests share",
									Simp(
										Fwd(WindowTestProbeDef),
										Fwd(WindowTestMaskDef),
										Fwd(masks),
										Fwd(maskLeg),
										Fwd(site),
										Fwd(maskGroup),
										Fwd(maskType),
										Fwd(maskAcross),
										Fwd(maskTop),
										Fwd(maskOfU)),
									Basic())
							})
						c.Otherwise(
							"a window below n is read by its fields and its top",
							func(d *Argument, window Fact) {
								top := d.Have(
									"the window k less the masks lies below n, where the tops agree",
									"∀ξ:(num → real). T.top(k - U.masks, ξ) = U.top(k - U.masks, ξ)",
									Derive(func(e *Argument) {
										ξ := e.FixAs[Fun[Nat, Real]]("ξ")
										e.Show(
											"the window is one of the first n",
											ByArith(tops.At(e.TermAs[Nat]("k - U.masks"), ξ), window, below, masks))
									}))
								windowOfU := d.Have(
									"and k numbers a window of U too",
									"¬(k < U.masks)",
									By(Normalized, window, masks))
								d.Show(
									"so its profile is the same",
									Simp(
										Fwd(WindowTestProbeDef),
										Fwd(WindowTestProfileDef),
										Fwd(WindowTestRectangleDef),
										Fwd(masks),
										Fwd(site),
										Fwd(windowLeg),
										Fwd(windowType),
										Fwd(denominator),
										Fwd(windowAcross),
										Fwd(band),
										Fwd(windowOfU),
										Fwd(top)),
									Basic())
							})
					}))
				arguments := b.Have(
					"and so do the arguments",
					"window_test_argument(V, Z, T, w, k) = window_test_argument(V, Z, U, w, k)",
					Simp(
						Fwd(WindowTestArgumentDef),
						Fwd(masks),
						Fwd(maskLeg),
						Fwd(tapped),
						Fwd(number),
						Fwd(windowLeg)),
					Basic())
				b.Show(
					"both readings agree",
					By(probes, arguments))
			}))
		a.Show(
			"the body and the earlier readings agree",
			By(bodies, readings))
	}),
})}

// WindowTestLaterSuppliedBelow — a test T over a number field that is a test
// U over it with its tops moved to h, where h is the top of U at the first n
// windows, in a rescaled limit system: if the read body of U supplies in the
// limit each reading of T past those n windows, the values of T are below
// those of U. The move keeps every field of U but its tops
// (WindowTestMoveFields). Below the n windows a reading of T is one of U
// (WindowTestReadingsAgree), which the read body of U supplies
// (WindowTestReadingsSupplied), a leg of T is a leg of U, which it supplies too
// (WindowTestLegsSupplied), and WindowTestSuppliedBelow compares the two.
var WindowTestLaterSuppliedBelow = windowTestLaterSuppliedBelowThm{family.Add(registry.ProofEntry{
	Name: "WindowTestLaterSuppliedBelow",
	Key:  "prop_5ebcaeafc3aebe37",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T U:window_test. " +
			"∀h:(num → (num → real) → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_host(K)",
			"window_test_on(K, Θ, T)",
			"window_test_on(K, Θ, U)",
			"T = window_test_move(U, U.site, U.mask_top, h)",
			"∀j:num. ∀ξ:(num → real). j < n ⇒ h(j, ξ) = U.top(j, ξ)",
			"∀k:num. " +
				"    T.masks + n ≤ k ∧ k < T.masks + T.windows ⇒ " +
				"    probe_limit_supplied(rescaled_system(V, Z).filter, " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        window_test_read_body(V, Z, U), " +
				"        λz:prod(num, D). window_test_probe(V, Z, T, z, k), " +
				"        λz:prod(num, D). λx:(num → num). " +
				"            window_test_argument(V, Z, T, z, k, cone_assignment_pull(T.arity, λi:num. i, x)))",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    window_test_values(V, Z, T), " +
			"    window_test_values(V, Z, U))",
		Abbrev: Abbrev{
			// The groups and the types on which the readings of a test S are probes: a
			// mask on its own group, a window on the residue group of the index.
			{Name: "groups", Text: "λS:window_test. λz:prod(num, D). λk:num. " +
				"    COND(k < S.masks, S.mask_group(k), window_group(rescaled_system(V, Z), z))"},
			{Name: "types", Text: "λS:window_test. λk:num. " +
				"    COND(k < S.masks, S.mask_type(k), S.window_type(k - S.masks))"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T, U *Expr[WindowTest],
		h *Arrow2[Nat, Fun[Nat, Real], Real],
		n *Expr[Nat],
		rescaled, host, onT, onU, moved, tops, later Fact,
	) {
		groupsT := a.TermAs[Fun2[Prod[Nat, D], Nat, GroupOps[Nat]]]("«groups»(T)")
		groupsU := a.TermAs[Fun2[Prod[Nat, D], Nat, GroupOps[Nat]]]("«groups»(U)")
		typesT := a.TermAs[Fun[Nat, Prod[Real, Real]]]("«types»(T)")
		typesU := a.TermAs[Fun[Nat, Prod[Real, Real]]]("«types»(U)")
		limit := a.Have(
			"the rescaled system is a limit system of its fields, valuations and prices",
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			By(rescaled, tensor_window.RescaledSystemOn, tensor_window.WindowSystemLimit))
		ultra := a.Have(
			"its filter is an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(limit, probe_limit.ProbeLimitSystemDef))
		contextT := a.Have(
			"the body of T is a context in the limit",
			"probe_limit_context(rescaled_system(V, Z).filter, "+
				"    «field», "+
				"    «valuation», "+
				"    λz:prod(num, D). window_test_body(«field»(z), T))",
			By(rescaled, onT, WindowTestBodyLimitContext))
		contextU := a.Have(
			"and so is the body of U",
			"probe_limit_context(rescaled_system(V, Z).filter, "+
				"    «field», "+
				"    «valuation», "+
				"    λz:prod(num, D). window_test_body(«field»(z), U))",
			By(rescaled, onU, WindowTestBodyLimitContext))
		readingsT := a.Have(
			"every reading of T is a probe of the limit with an admissible argument",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < T.masks + T.windows"},
				Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
					"    «field», " +
					"    «valuation», " +
					"    λz:prod(num, D). «groups»(T, z, k), " +
					"    λz:prod(num, D). «types»(T, k), " +
					"    λz:prod(num, D). window_test_probe(V, Z, T, z, k)) ∧ " +
					"probe_limit_argument(rescaled_system(V, Z).filter, " +
					"    λz:prod(num, D). window_test_body(«field»(z), T), " +
					"    λz:prod(num, D). «groups»(T, z, k), " +
					"    λz:prod(num, D). «types»(T, k), " +
					"    λz:prod(num, D). window_test_argument(V, Z, T, z, k))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				reading := b.Assume()
				b.Show(
					"a reading of a test over the field",
					By(rescaled, host, onT, reading, WindowTestReadingsOn))
			}))
		readingsU := a.Have(
			"and so is every reading of U",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < U.masks + U.windows"},
				Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
					"    «field», " +
					"    «valuation», " +
					"    λz:prod(num, D). «groups»(U, z, k), " +
					"    λz:prod(num, D). «types»(U, k), " +
					"    λz:prod(num, D). window_test_probe(V, Z, U, z, k)) ∧ " +
					"probe_limit_argument(rescaled_system(V, Z).filter, " +
					"    λz:prod(num, D). window_test_body(«field»(z), U), " +
					"    λz:prod(num, D). «groups»(U, z, k), " +
					"    λz:prod(num, D). «types»(U, k), " +
					"    λz:prod(num, D). window_test_argument(V, Z, U, z, k))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				reading := b.Assume()
				b.Show(
					"a reading of a test over the field",
					By(rescaled, host, onU, reading, WindowTestReadingsOn))
			}))
		fieldsOfT := a.Simplified(
			At(
				WindowTestMoveFields,
				U,
				a.TermAs[Fun2[Nat, Nat, Real]]("U.site"),
				a.TermAs[Fun[Nat, Real]]("U.mask_top"),
				h),
			Rev(moved))
		parts := a.Conjuncts(
			fieldsOfT,
			"T has the arity of U",
			"its alphabets",
			"its sectors",
			"its legs",
			"the values they tap",
			"their sites",
			"its masks",
			"the legs of the masks",
			"the groups of the masks",
			"the types of the masks",
			"the sectors of the masks",
			"the tops of the masks",
			"its windows",
			"the legs of the windows",
			"the numbers of the windows",
			"the denominators of the windows",
			"the types of the windows",
			"the sectors of the windows",
			"the bands of the windows",
			"and the tops h of the windows")
		arity, alphabet, sector, legs, tapped, site :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
		masks, windows, top := parts[6], parts[12], parts[19]
		topsOfT := a.Have(
			"the tops of T at the first n windows are those of U",
			"∀j:num. ∀ξ:(num → real). j < n ⇒ T.top(j, ξ) = U.top(j, ξ)",
			Simp(Fwd(top)),
			By(tops))
		agree := a.Conjuncts(
			a.Have(
				"the two tests have one body and the same readings below the first n windows",
				"(∀z:prod(num, D). window_test_body(«field»(z), T) = window_test_body(«field»(z), U)) ∧ "+
					"(∀w:prod(num, D). ∀k:num. "+
					"    k < T.masks + n ⇒ "+
					"    window_test_probe(V, Z, T, w, k) = window_test_probe(V, Z, U, w, k) ∧ "+
					"    window_test_argument(V, Z, T, w, k) = window_test_argument(V, Z, U, w, k))",
				By(fieldsOfT, topsOfT, At(WindowTestReadingsAgree, V, Z, T, U, n))),
			"one body",
			"the same readings below the first n windows")
		bodies, earlier := agree[0], agree[1]
		supplied := a.Have(
			"every reading of T is supplied in the limit by the read body of U",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < T.masks + T.windows"},
				Conclusion: "probe_limit_supplied(rescaled_system(V, Z).filter, " +
					"    «field», " +
					"    «valuation», " +
					"    «price», " +
					"    window_test_read_body(V, Z, U), " +
					"    λz:prod(num, D). window_test_probe(V, Z, T, z, k), " +
					"    λz:prod(num, D). λx:(num → num). " +
					"        window_test_argument(V, Z, T, z, k, cone_assignment_pull(T.arity, λi:num. i, x)))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				reading := b.Assume()
				b.Cases(b.TermAs[Bool]("k < T.masks + n"))
				b.When(
					"a reading below the first n windows is a reading of U",
					func(c *Argument, below Fact) {
						probes := c.Have(
							"it reads the probe of U",
							"(λz:prod(num, D). window_test_probe(V, Z, T, z, k)) = "+
								"(λz:prod(num, D). window_test_probe(V, Z, U, z, k))",
							By(earlier, below))
						arguments := c.Have(
							"on the argument of U",
							"(λz:prod(num, D). λx:(num → num). "+
								"    window_test_argument(V, Z, T, z, k, cone_assignment_pull(T.arity, λi:num. i, x))) = "+
								"(λz:prod(num, D). λx:(num → num). "+
								"    window_test_argument(V, Z, U, z, k, cone_assignment_pull(U.arity, λi:num. i, x)))",
							By(earlier, below, arity))
						ofU := c.Have(
							"among the readings of U",
							"k < U.masks + U.windows",
							ByArith(reading, masks, windows))
						own := c.Have(
							"which the read body of U supplies",
							"probe_limit_supplied(rescaled_system(V, Z).filter, "+
								"    «field», "+
								"    «valuation», "+
								"    «price», "+
								"    window_test_read_body(V, Z, U), "+
								"    λz:prod(num, D). window_test_probe(V, Z, U, z, k), "+
								"    λz:prod(num, D). λx:(num → num). "+
								"        window_test_argument(V, Z, U, z, k, cone_assignment_pull(U.arity, λi:num. i, x)))",
							By(limit, contextU, readingsU, ofU, At(WindowTestReadingsSupplied, V, Z, U, groupsU, typesU, k)))
						c.Show(
							"so it supplies the reading of T",
							Simp(Fwd(probes), Fwd(arguments)),
							By(own))
					})
				b.Otherwise(
					"a later reading is supplied by hypothesis",
					func(c *Argument, notBelow Fact) {
						past := c.Have(
							"it lies past the first n windows",
							"T.masks + n ≤ k",
							ByArith(notBelow))
						c.Show(
							"the hypothesis on the later readings",
							By(later, past, reading))
					})
			}))
		shapeU := a.Conjuncts(
			a.Unfolded(onU, WindowTestOnDef),
			"the variables have finite nonempty alphabets and sectors of positive length",
			"the legs stand in the plane",
			"the taps tell the assignments apart",
			"the masks are read on legs of the test",
			"the windows are read on legs of the test")
		lettersU := a.Have(
			"in particular the variables of U have finite nonempty alphabets",
			"∀i:num. i < U.arity ⇒ finite(U.alphabet(i)) ∧ U.alphabet(i) ≠ ∅",
			By(shapeU[0]))
		G, L, legGroups := a.Unpack2As[Fun2[Prod[Nat, D], Nat, GroupOps[Nat]], Fun[Nat, Prod[Real, Real]]](
			GroupPremises(rescaled, lettersU, At(WindowTestLegGroups, H, p, t, V, Z, U)),
			"G",
			"L")
		legsT := a.Have(
			"every leg of T is a leg of U, supplied in the limit by the read body of U",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < T.legs"},
				Conclusion: "fst(L(j)) < snd(L(j)) ∧ " +
					"{z:prod(num, D) | abelian_group_on(G(z, j)) ∧ finite(G(z, j).carrier)} ∈ " +
					"rescaled_system(V, Z).filter ∧ " +
					"probe_limit_argument(rescaled_system(V, Z).filter, " +
					"    λz:prod(num, D). window_test_body(«field»(z), T), " +
					"    λz:prod(num, D). G(z, j), " +
					"    λz:prod(num, D). L(j), " +
					"    λz:prod(num, D). T.tapped(j)) ∧ " +
					"probe_limit_supplied(rescaled_system(V, Z).filter, " +
					"    «field», " +
					"    «valuation», " +
					"    «price», " +
					"    window_test_read_body(V, Z, U), " +
					"    λz:prod(num, D). probe_tap(«field»(z), G(z, j), L(j), T.site(j)), " +
					"    λz:prod(num, D). λx:(num → num). T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				leg := b.Assume()
				ofU := b.Have(
					"a leg of U",
					"j < U.legs",
					By(Normalized, leg, legs))
				group := legGroups.At(j)
				own := b.Have(
					"which the read body of U supplies",
					"probe_limit_supplied(rescaled_system(V, Z).filter, "+
						"    «field», "+
						"    «valuation», "+
						"    «price», "+
						"    window_test_read_body(V, Z, U), "+
						"    λz:prod(num, D). probe_tap(«field»(z), G(z, j), L(j), U.site(j)), "+
						"    λz:prod(num, D). λx:(num → num). U.tapped(j, cone_assignment_pull(U.arity, λi:num. i, x)))",
					By(
						limit,
						contextU,
						readingsU,
						ofU,
						group,
						At(
							WindowTestLegsSupplied,
							V, Z, U, groupsU, typesU,
							b.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). G(z, j)"),
							b.TermAs[Prod[Real, Real]]("L(j)"),
							j)))
				finite := b.Have(
					"where G(z, j) is a group on the values of the leg it is a finite abelian group",
					"{z:prod(num, D) | "+
						"    abelian_group_on(G(z, j)) ∧ "+
						"    finite(G(z, j).carrier) ∧ "+
						"    G(z, j).carrier = "+
						"    {U.tapped(j, y) | y | y ∈ cone_assignments(window_test_body(«field»(z), U))}} ⊆ "+
						"{z:prod(num, D) | abelian_group_on(G(z, j)) ∧ finite(G(z, j).carrier)}",
					BySets())
				b.Show(
					"read on the body of T, which is that of U",
					Simp(Fwd(bodies), Fwd(tapped), Fwd(site), Fwd(arity)),
					By(group, finite, ultra, ultrafilter.UltraOnDef, own))
			}))
		sameVariables := a.Have(
			"U has the variables of T: its arity and, at each variable, its alphabet and its sector",
			"window_test_same_variables(T, U)",
			Simp(Fwd(WindowTestSameVariablesDef)),
			By(Normalized, arity, alphabet, sector))
		a.Show(
			"so the values of T are below those of U",
			By(
				rescaled,
				host,
				onU,
				sameVariables,
				contextT,
				legsT,
				readingsT,
				supplied,
				At(WindowTestSuppliedBelow, H, p, t, V, Z, K, Θ, T, U, G, groupsT, L, typesT)))
	}),
})}
