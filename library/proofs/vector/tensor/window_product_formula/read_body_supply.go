// read_body_supply.go — what the read body of a test supplies in the limit:
// each leg the test taps, in the group of its values, each of its readings,
// and the tap at its floor of the value a window is read on.

package window_product_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestLegGroups — in a rescaled limit system every leg of a test whose
// variables have finite nonempty alphabets carries, on a large set of indices,
// a finite abelian group on the values it takes, and is an admissible argument
// in it of one interval type. The assignments of the body are those of the test, which
// read the alphabets alone (WindowTestBodyShape), finitely many and at least
// one, so the values of a leg are a finite nonempty set, which carries an
// abelian group (FiniteSetAbelianGroup). Let B be the greatest of
// |fst(I)| + |snd(I)| + 1 over the sectors I at the indices up to the arity:
// one index past the variables, so that the greatest is taken over a nonempty
// set, and is positive, also when the test has no variable. The interval
// (−B, B) holds the sector of every variable, so two assignments that agree on
// the variables of its type agree on every variable and are one: every function
// of the assignment has that type. Both hold at every index, so on every large
// set of indices, and the filter has one: where the price is a tensor
// functional.
var WindowTestLegGroups = windowTestLegGroupsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestLegGroups",
	Key:  "prop_a90d7ad97ce8ae53",
	Reading: "Each leg of a test whose variables have finite nonempty alphabets has, in a " +
		"rescaled limit system, a finite abelian group of its values and a sector type: the " +
		"values the leg takes on the assignments of the body form the carrier of the group on a " +
		"large set of indices, and the leg is an admissible argument of that type in the limit.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀U:window_test.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀i:num. i < U.arity ⇒ finite(U.alphabet(i)) ∧ U.alphabet(i) ≠ ∅",
		},
		Conclusion: "∃X:(prod(num, D) → num → group_ops(num)). ∃L:(num → prod(real, real)). ∀j:num. " +
			"    fst(L(j)) < snd(L(j)) ∧ " +
			"    {z:prod(num, D) | " +
			"        abelian_group_on(X(z, j)) ∧ " +
			"        finite(X(z, j).carrier) ∧ " +
			"        X(z, j).carrier = «values»(z, j)} ∈ " +
			"    rescaled_system(V, Z).filter ∧ " +
			"    probe_limit_argument(rescaled_system(V, Z).filter, " +
			"        λz:prod(num, D). window_test_body(«field»(z), U), " +
			"        λz:prod(num, D). X(z, j), " +
			"        λz:prod(num, D). L(j), " +
			"        λz:prod(num, D). U.tapped(j))",
		Abbrev: Abbrev{
			{Name: "functional", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z))}"},
			{Name: "assignments", Text: "indexed_functions({i:num | i < U.arity}, λi:num. 0, U.alphabet)"},
			{Name: "values", Text: "λz:prod(num, D). λj:num. " +
				"    {U.tapped(j, y) | y | y ∈ cone_assignments(window_test_body(«field»(z), U))}"},
			{Name: "size", Text: "λi:num. |fst(U.sector(i))| + |snd(U.sector(i))| + &1"},
			{Name: "B", Text: "sup(image(«size», {i:num | i < U.arity + 1}))"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		U *Expr[WindowTest],
		rescaled, variables Fact,
	) {
		ultra := a.Have(
			"the indices carry an ultrafilter, and at almost every index the price is a tensor functional",
			"ultra_on(rescaled_system(V, Z).filter) ∧ «functional» ∈ rescaled_system(V, Z).filter",
			By(
				rescaled,
				tensor_window.RescaledSystemOn,
				tensor_window.WindowSystemLimit,
				probe_limit.ProbeLimitSystemDef))
		indices := a.TermAs[Set[Nat]]("{i:num | i < U.arity}")
		zero := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		alphabets := a.TermAs[Fun2[Nat, Nat, Bool]]("U.alphabet")
		letters := a.Have(
			"there are finitely many variables, each with a finite alphabet that has a letter",
			"finite({i:num | i < U.arity}) ∧ "+
				"(∀i:num. i ∈ {i:num | i < U.arity} ⇒ finite(U.alphabet(i)) ∧ (∃u:num. u ∈ U.alphabet(i)))",
			BySets(variables, num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("U.arity"))))
		some := a.Have(
			"so some assignment picks a letter for each variable",
			"∃x:(num → num). x ∈ «assignments»",
			BySets(
				letters,
				indexed_functions.IndexedChoice.At(
					indices, zero, alphabets, a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λu:num. ⊤"))))
		finitelyMany := a.Have(
			"the test has finitely many assignments, and at least one",
			"finite(«assignments») ∧ «assignments» ≠ ∅",
			BySets(some, letters, indexed_functions.IndexedFunctionsFinite.At(indices, zero, alphabets)))
		everyField := a.Have(
			"they are the assignments of the body over the field of every index",
			"∀z:prod(num, D). cone_assignments(window_test_body(«field»(z), U)) = «assignments»",
			By(WindowTestBodyShape))
		finiteValues := a.Have(
			"so at every index the values of a leg are finitely many and at least one",
			"∀z:prod(num, D). ∀j:num. finite(«values»(z, j)) ∧ «values»(z, j) ≠ ∅",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				b.FixAs[Nat]("j")
				b.Show(
					"they are the image of the assignments under the leg",
					By(
						everyField,
						finitelyMany,
						set_image.SimpleImage,
						finite_set.FiniteImageNonempty.At(
							b.TermAs[Set[Fun[Nat, Nat]]]("«assignments»"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("U.tapped(j)"))))
			}))
		groups := a.Have(
			"and they carry an abelian group",
			"∀z:prod(num, D). ∀j:num. ∃G:group_ops(num). abelian_group_on(G) ∧ G.carrier = «values»(z, j)",
			By(finiteValues, abelian_torsion.FiniteSetAbelianGroup))
		X, chosen := a.Obtain(
			"choose one at every index for every leg",
			"∃X:(prod(num, D) → num → group_ops(num)). ∀z:prod(num, D). ∀j:num. "+
				"    abelian_group_on(X(z, j)) ∧ X(z, j).carrier = «values»(z, j)",
			By(groups))
		zeroIn := a.Have(
			"0 is an index up to the arity, one index past the variables, also when the test has no variable",
			"0 ∈ {i:num | i < U.arity + 1}",
			ByArith())
		upTo := a.Have(
			"so the indices up to the arity are finitely many and at least one",
			"finite({i:num | i < U.arity + 1}) ∧ {i:num | i < U.arity + 1} ≠ ∅",
			BySets(zeroIn, num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("U.arity + 1"))))
		below := a.Have(
			"and B, the greatest of |fst(I)| + |snd(I)| + 1 over "+
				"the sectors I at those indices, bounds each of them",
			"∀i:num. i < U.arity + 1 ⇒ |fst(U.sector(i))| + |snd(U.sector(i))| + &1 ≤ «B»",
			By(
				upTo,
				real_sup_inf.FiniteImageExtrema.At(
					a.TermAs[Set[Nat]]("{i:num | i < U.arity + 1}"),
					a.TermAs[Fun[Nat, Real]]("«size»"))))
		within := a.Have(
			"so the sector of every variable of the test lies within (−B, B)",
			"∀i:num. i < U.arity ⇒ sector_within(U.sector(i), (-«B», «B»))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				variable := b.Assume()
				b.Show(
					"its ends are less than B in absolute value",
					Simp(Fwd(plane_sector.SectorWithinDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					ByArith(variable, below.At(i)))
			}))
		typed := a.Have(
			"and at every index every function of the assignment has the type (−B, B)",
			"∀z:prod(num, D). ∀f:((num → num) → num). "+
				"    cone_type(window_test_body(«field»(z), U), (-«B», «B»), f)",
			Simp(Fwd(cone_context.ConeTypeDef), Fwd(cone_context.ConeAssignmentsDef), Fwd(WindowTestBodyDef)),
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				b.FixAs[Fun[Fun[Nat, Nat], Nat]]("f")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				given := b.Assume()
				agree := b.Have(
					"two assignments that agree on the variables of the type agree on every variable",
					"∀i:num. i < U.arity ⇒ x(i) = y(i)",
					By(given, within))
				same := b.Have(
					"so they are one assignment",
					"x = y",
					By(agree, given, indexed_functions.IndexedFunctionsExtensional.At(indices, zero, alphabets, x, y)))
				b.Show(
					"and the function takes one value at them",
					By(Normalized, same))
			}))
		a.Take(X)
		a.Take(a.TermAs[Fun[Nat, Prod[Real, Real]]]("λj:num. (-«B», «B»)"))
		a.FixAs[Nat]("j")
		carried := a.Have(
			"at every index X(z, j) is a finite abelian group on the values of the leg j",
			"∀z:prod(num, D). "+
				"    abelian_group_on(X(z, j)) ∧ finite(X(z, j).carrier) ∧ X(z, j).carrier = «values»(z, j)",
			By(chosen, finiteValues))
		admissible := a.Have(
			"in which the leg is an admissible argument of the type (−B, B)",
			"∀z:prod(num, D). "+
				"    probe_argument(window_test_body(«field»(z), U), X(z, j), (-«B», «B»), U.tapped(j))",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				b.Show(
					"a value of the type that takes its values in the carrier",
					Simp(Fwd(cone_probe.ProbeArgumentDef)),
					BySets(typed, chosen))
			}))
		everywhere := a.Have(
			"what holds at every index holds on the large set where the price is a tensor functional",
			"«functional» ⊆ "+
				"{z:prod(num, D) | "+
				"    abelian_group_on(X(z, j)) ∧ finite(X(z, j).carrier) ∧ X(z, j).carrier = «values»(z, j)} ∧ "+
				"«functional» ⊆ "+
				"{z:prod(num, D) | "+
				"    probe_argument(window_test_body(«field»(z), U), X(z, j), (-«B», «B»), U.tapped(j))}",
			BySets(carried, admissible))
		a.Show(
			"the leg j has a finite abelian group of its values and the type (−B, B) at almost every index",
			SplitConjAll(
				Case(
					"the interval (−B, B) has positive length",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					ByArith(below.At(a.TermAs[Nat]("0")))),
				Case(
					"the indices where X(z, j) is a finite abelian group on the values of the leg contain a large set",
					By(ultra, everywhere, ultrafilter.UltraOnDef)),
				Case(
					"and so do the indices where the leg is an admissible argument of the type (−B, B)",
					By(ultra, everywhere, ultrafilter.UltraOnDef, probe_limit.ProbeLimitArgumentDef))))
	}),
})}

// WindowTestTapOccurs — the body of a test holds the taps of its own legs: in
// a group whose elements are the values the leg j takes, the tap at the site of
// the leg occurs in the body at the tapped value. The leg carries the labels of
// those values, and at an assignment the body is the word of the tapped values,
// so a nonzero coefficient sits at that word (WindowTestBodyNonzeroCoefficient)
// and reads on the leg the label of the value tapped there (ProbeTapOccurs).
var WindowTestTapOccurs = windowTestTapOccursThm{family.Add(registry.ProofEntry{
	Name: "WindowTestTapOccurs",
	Key:  "prop_9cd04f21820132bb",
	Reading: "The body of a test holds the tap of each of its legs: in " +
		"a group whose elements are the values the leg takes, the tap at " +
		"the site of the leg occurs in the body at the value tapped there.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀U:window_test. " +
			"∀j:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, window_test_body(K, U))",
			"j < U.legs",
			"X.carrier = {U.tapped(j, y) | y | y ∈ cone_assignments(window_test_body(K, U))}",
		},
		Conclusion: "probe_occurs(K, window_test_body(K, U), probe_tap(K, X, I, U.site(j)), U.tapped(j))",
		Abbrev: Abbrev{
			{Name: "assignments", Text: "indexed_functions({i:num | i < U.arity}, λi:num. 0, U.alphabet)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		U *Expr[WindowTest],
		j *Expr[Nat],
		context, leg, values Fact,
	) {
		shape := a.Have(
			"the body has the assignments, the legs and the sites of the test",
			"cone_assignments(window_test_body(K, U)) = «assignments» ∧ "+
				"window_test_body(K, U).legs = U.legs ∧ "+
				"window_test_body(K, U).site = U.site",
			Simp(
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(WindowTestBodyDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef)),
			Basic())
		carrier := a.Have(
			"the elements of X are the values the leg takes at the assignments of the test",
			"X.carrier = {U.tapped(j, y) | y | y ∈ «assignments»}",
			By(values, shape))
		labels := a.Have(
			"at an assignment the leg j carries the labels of the elements of X",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(window_test_body(K, U))"},
				Conclusion: "window_test_body(K, U).body(x).labels(j) = {number_label(c) | c | c ∈ X.carrier}",
			},
			Simp(
				Fwd(WindowTestBodyDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(site_tensor.SiteLabelsDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.Assume()
				b.Show(
					"those are the labels of the values the leg takes",
					carrier.Rw(),
					BySets())
			}))
		reads := a.Have(
			"a nonzero coefficient of the body reads on the leg j the label of the value tapped there",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(window_test_body(K, U))",
					"window_test_body(K, U).body(x).coeff(y) ≠ K.zero",
				},
				Conclusion: "y(j) = number_label(U.tapped(j, x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				nonzero := b.Assume()
				b.Show(
					"it sits at the word of the letters at x, whose letter on the leg j is that label",
					By(leg, nonzero, At(WindowTestBodyNonzeroCoefficient, K, U, x, y)))
			}))
		a.Show(
			"so the tap of the leg occurs in the body",
			By(
				isField,
				context,
				leg,
				labels,
				reads,
				shape,
				cone_probe.ProbeTapOccurs.At(
					K,
					ν,
					a.TermAs[ConeContext[A]]("window_test_body(K, U)"),
					X,
					I,
					a.TermAs[Fun[Fun[Nat, Nat], Nat]]("U.tapped(j)"),
					j)))
	}),
})}

// WindowTestLegsSupplied — the read body of a test, its body with all its
// readings attached, supplies in the limit the tap of each of the test's own
// legs, in a finite abelian group on the values the leg takes. At almost every
// index the price is a tensor functional, the body a context, every reading a
// probe on an admissible value (ProbeLimitReadingsTogether), X a finite abelian
// group on the values of the leg and the tapped value admissible; there the tap
// is a probe (ProbeTapOn) that occurs in the body (WindowTestTapOccurs), and so
// in the read body, which extends the body (ProbeListAttachExtension,
// ProbeOccurrencePull), and a context supplies what occurs in it
// (ProbeOccurrenceSupplied). Supplied at almost every index, the tap is supplied
// in the limit.
var WindowTestLegsSupplied = windowTestLegsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowTestLegsSupplied",
	Key:  "prop_5256aeb50b0050bd",
	Reading: "A leg a test taps itself is supplied in the limit by its read body: the tap of the " +
		"leg's value at its site, in a finite abelian group whose elements are the values the leg " +
		"takes, costs nothing in the limit in the body of the test with all its readings attached.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀U:window_test. " +
			"∀Y:(prod(num, D) → num → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀X:(prod(num, D) → group_ops(num)). " +
			"∀L:prod(real, real). " +
			"∀j:num.",
		Hypotheses: []string{
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			"probe_limit_context(rescaled_system(V, Z).filter, " +
				"    «field», " +
				"    «valuation», " +
				"    λz:prod(num, D). window_test_body(«field»(z), U))",
			"∀k:num. " +
				"    k < U.masks + U.windows ⇒ " +
				"    probe_limit_on(rescaled_system(V, Z).filter, " +
				"        «field», " +
				"        «valuation», " +
				"        λz:prod(num, D). Y(z, k), " +
				"        λz:prod(num, D). J(k), " +
				"        λz:prod(num, D). window_test_probe(V, Z, U, z, k)) ∧ " +
				"    probe_limit_argument(rescaled_system(V, Z).filter, " +
				"        λz:prod(num, D). window_test_body(«field»(z), U), " +
				"        λz:prod(num, D). Y(z, k), " +
				"        λz:prod(num, D). J(k), " +
				"        λz:prod(num, D). window_test_argument(V, Z, U, z, k))",
			"j < U.legs",
			"fst(L) < snd(L)",
			"{z:prod(num, D) | " +
				"    abelian_group_on(X(z)) ∧ " +
				"    finite(X(z).carrier) ∧ " +
				"    X(z).carrier = " +
				"    {U.tapped(j, y) | y | y ∈ cone_assignments(window_test_body(«field»(z), U))}} ∈ " +
				"rescaled_system(V, Z).filter",
			"probe_limit_argument(rescaled_system(V, Z).filter, " +
				"    λz:prod(num, D). window_test_body(«field»(z), U), " +
				"    X, " +
				"    λz:prod(num, D). L, " +
				"    λz:prod(num, D). U.tapped(j))",
		},
		Conclusion: "probe_limit_supplied(rescaled_system(V, Z).filter, " +
			"    «field», " +
			"    «valuation», " +
			"    «price», " +
			"    window_test_read_body(V, Z, U), " +
			"    λz:prod(num, D). probe_tap(«field»(z), X(z), L, U.site(j)), " +
			"    λz:prod(num, D). λx:(num → num). U.tapped(j, cone_assignment_pull(U.arity, λi:num. i, x)))",
		Abbrev: Abbrev{
			{Name: "good", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z)) ∧ " +
				"    cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), U)) ∧ " +
				"    (∀q:num. " +
				"        q < U.masks + U.windows ⇒ " +
				"        probe_on(«field»(z), «valuation»(z), Y(z, q), J(q), window_test_probe(V, Z, U, z, q)) ∧ " +
				"        probe_argument(window_test_body(«field»(z), U), " +
				"            Y(z, q), " +
				"            J(q), " +
				"            window_test_argument(V, Z, U, z, q)))}"},
			{Name: "grouped", Text: "{z:prod(num, D) | " +
				"    abelian_group_on(X(z)) ∧ " +
				"    finite(X(z).carrier) ∧ " +
				"    X(z).carrier = {U.tapped(j, y) | y | y ∈ cone_assignments(window_test_body(«field»(z), U))}}"},
			{Name: "admissible", Text: "{z:prod(num, D) | " +
				"    probe_argument(window_test_body(«field»(z), U), X(z), L, U.tapped(j))}"},
			{Name: "supplied", Text: "{z:prod(num, D) | " +
				"    probe_supplied(«field»(z), " +
				"        «valuation»(z), " +
				"        «price»(z), " +
				"        window_test_read_body(V, Z, U, z), " +
				"        probe_tap(«field»(z), X(z), L, U.site(j)), " +
				"        λx:(num → num). U.tapped(j, cone_assignment_pull(U.arity, λi:num. i, x)))}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		U *Expr[WindowTest],
		Y *Arrow2[Prod[Nat, D], Nat, GroupOps[Nat]],
		J *Arrow[Nat, Prod[Real, Real]],
		X *Arrow[Prod[Nat, D], GroupOps[Nat]],
		L *Expr[Prod[Real, Real]],
		j *Expr[Nat],
		system, context, readings, leg, port, groups, argument Fact,
	) {
		// An index of the rescaled system, a scalar of its fields, and an assignment of the test.
		type index = Prod[Nat, D]
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		type assignment = Fun[Nat, Nat]

		ultra := a.Have(
			"the indices of the system carry an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(system, probe_limit.ProbeLimitSystemDef))
		together := a.Have(
			"at almost every index the price is a tensor functional, the "+
				"body a context, and every reading a probe on an admissible value",
			"«good» ∈ rescaled_system(V, Z).filter",
			By(
				system,
				context,
				readings,
				probe_limit.ProbeLimitReadingsTogether.At(
					a.TermAs[Set[Set[index]]]("rescaled_system(V, Z).filter"),
					a.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
					a.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
					a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"),
					a.TermAs[Fun[index, ConeContext[scalar]]]("λz:prod(num, D). window_test_body(«field»(z), U)"),
					a.TermAs[Fun2[index, Nat, ConeProbe[scalar]]]("window_test_probe(V, Z, U)"),
					a.TermAs[Fun3[index, Nat, assignment, Nat]]("window_test_argument(V, Z, U)"),
					Y,
					a.TermAs[Fun2[index, Nat, Prod[Real, Real]]]("λz:prod(num, D). λq:num. J(q)"),
					a.TermAs[Nat]("U.masks + U.windows"))))
		tapped := a.Have(
			"and the value the leg taps is an admissible argument of the tap",
			"«admissible» ∈ rescaled_system(V, Z).filter",
			By(argument, probe_limit.ProbeLimitArgumentDef))
		meet := a.Have(
			"so all of it holds together at almost every index",
			"«good» ∩ «grouped» ∩ «admissible» ∈ rescaled_system(V, Z).filter",
			By(ultra, together, groups, tapped, ultrafilter.UltraOnDef))
		pointwise := a.Have(
			"at such an index the read body supplies the tap of the leg",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"tensor_functional(«field»(z), «valuation»(z), «price»(z))",
					"cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), U))",
					"∀q:num. " +
						"    q < U.masks + U.windows ⇒ " +
						"    probe_on(«field»(z), «valuation»(z), Y(z, q), J(q), window_test_probe(V, Z, U, z, q)) ∧ " +
						"    probe_argument(window_test_body(«field»(z), U), " +
						"        Y(z, q), " +
						"        J(q), " +
						"        window_test_argument(V, Z, U, z, q))",
					"abelian_group_on(X(z))",
					"finite(X(z).carrier)",
					"X(z).carrier = {U.tapped(j, y) | y | y ∈ cone_assignments(window_test_body(«field»(z), U))}",
					"probe_argument(window_test_body(«field»(z), U), X(z), L, U.tapped(j))",
				},
				Conclusion: "probe_supplied(«field»(z), " +
					"    «valuation»(z), " +
					"    «price»(z), " +
					"    window_test_read_body(V, Z, U, z), " +
					"    probe_tap(«field»(z), X(z), L, U.site(j)), " +
					"    λx:(num → num). U.tapped(j, cone_assignment_pull(U.arity, λi:num. i, x)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[index]("z")
				facts := b.Conjuncts(
					b.Assume(),
					"the price is a tensor functional",
					"the body is a context",
					"every reading is a probe on an admissible value",
					"X is abelian",
					"X is finite",
					"X holds the values of the leg",
					"the tapped value is admissible")
				functional, body, here := facts[0], facts[1], facts[2]
				abelian, finite, values, admissible := facts[3], facts[4], facts[5], facts[6]
				ultrametric := tensor_functional.TensorFunctionalValuation.Read(functional)
				isField := ultrametric_log_abs.LogAbsField.Read(ultrametric)
				field := b.TermAs[FieldOps[scalar]]("«field»(z)")
				valuation := b.TermAs[Fun[scalar, Real]]("«valuation»(z)")
				price := b.TermAs[Fun[SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»(z)")
				group := b.TermAs[GroupOps[Nat]]("X(z)")
				bodyU := b.TermAs[ConeContext[scalar]]("window_test_body(«field»(z), U)")
				tapProbe := b.TermAs[ConeProbe[scalar]]("probe_tap(«field»(z), X(z), L, U.site(j))")
				shape := b.Have(
					"the body has the variables, the legs and the sites of the test",
					"window_test_body(«field»(z), U).arity = U.arity ∧ "+
						"window_test_body(«field»(z), U).legs = U.legs ∧ "+
						"window_test_body(«field»(z), U).site = U.site",
					Simp(
						Fwd(WindowTestBodyDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef)),
					Basic())
				plane := b.Have(
					"the leg j stands in the plane",
					"U.site(j) ∈ vec_plane",
					By(body, shape, leg, cone_context.ConeLegsInPlane))
				tap := b.Have(
					"the tap of X at the site of the leg is a probe on X with the port sector L",
					"probe_on(«field»(z), «valuation»(z), X(z), L, probe_tap(«field»(z), X(z), L, U.site(j)))",
					By(
						functional,
						abelian,
						finite,
						port,
						plane,
						cone_probe.ProbeTapOn.At(
							field,
							valuation,
							price,
							group,
							L,
							b.TermAs[Fun[Nat, Real]]("U.site(j)"))))
				occurs := b.Have(
					"the tap occurs in the body at the value the leg taps",
					"probe_occurs(«field»(z), "+
						"    window_test_body(«field»(z), U), "+
						"    probe_tap(«field»(z), X(z), L, U.site(j)), "+
						"    U.tapped(j))",
					By(isField, body, leg, values, WindowTestTapOccurs.At(field, valuation, group, L, U, j)))
				extension := b.Have(
					"the read body, the body with all the readings attached, extends the body along the identity",
					"cone_extension(«field»(z), "+
						"    «valuation»(z), "+
						"    window_test_body(«field»(z), U), "+
						"    window_test_read_body(V, Z, U, z), "+
						"    λi:num. i)",
					Simp(Fwd(WindowTestReadBodyDef)),
					By(
						ultrametric,
						body,
						here,
						probe_lattice.ProbeListAttachExtension.At(
							field,
							valuation,
							bodyU,
							b.TermAs[Fun[Nat, ConeProbe[scalar]]]("window_test_probe(V, Z, U, z)"),
							b.TermAs[Fun2[Nat, assignment, Nat]]("window_test_argument(V, Z, U, z)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λq:num. Y(z, q)"),
							J,
							b.TermAs[Nat]("U.masks + U.windows"))))
				pulled := b.Have(
					"so the tap occurs in the read body, at the tapped value "+
						"read on the variables of the body, which is admissible there",
					"probe_occurs(«field»(z), "+
						"    window_test_read_body(V, Z, U, z), "+
						"    probe_tap(«field»(z), X(z), L, U.site(j)), "+
						"    λx:(num → num). U.tapped(j, cone_assignment_pull(U.arity, λi:num. i, x))) ∧ "+
						"probe_argument(window_test_read_body(V, Z, U, z), "+
						"    X(z), "+
						"    L, "+
						"    λx:(num → num). U.tapped(j, cone_assignment_pull(U.arity, λi:num. i, x)))",
					By(
						isField,
						tap,
						admissible,
						occurs,
						extension,
						shape,
						probe_lattice.ProbeOccurrencePull.At(
							field,
							valuation,
							group,
							L,
							bodyU,
							tapProbe,
							b.TermAs[Fun[assignment, Nat]]("U.tapped(j)"),
							b.TermAs[ConeContext[scalar]]("window_test_read_body(V, Z, U, z)"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
				b.Show(
					"a context supplies what occurs in it",
					By(functional, tap, pulled, probe_lattice.ProbeOccurrenceSupplied))
			}))
		inside := a.Have(
			"so the indices where all of it holds are indices where the tap is supplied",
			"«good» ∩ «grouped» ∩ «admissible» ⊆ «supplied»",
			BySets(pointwise))
		large := a.Have(
			"and these are almost all",
			"«supplied» ∈ rescaled_system(V, Z).filter",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
		a.Show(
			"supplied at almost every index, the tap is supplied in the limit",
			By(ultra, large, probe_limit.ProbeLimitPointwiseSupplied))
	}),
})}

// WindowTestReadingsSupplied — the read body of a test, its body with all its
// readings attached, supplies in the limit each of the test's own readings, on
// its value read on the variables of the body. At almost every index the price
// is a tensor functional, the body a context and every reading a probe on an
// admissible value (ProbeLimitReadingsTogether); there the reading occurs in
// the read body (ProbeListAttachOccurs), and a context supplies what occurs in
// it (ProbeOccurrenceSupplied). Supplied at almost every index, the reading is
// supplied in the limit.
var WindowTestReadingsSupplied = windowTestReadingsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowTestReadingsSupplied",
	Key:  "prop_4d123d1ffd86ddb1",
	Reading: "A reading of a test is supplied in the limit by the read body of the test, " +
		"its body with all its readings attached, on its value read on the variables of the body.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀U:window_test. " +
			"∀Y:(prod(num, D) → num → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			"probe_limit_context(rescaled_system(V, Z).filter, " +
				"    «field», " +
				"    «valuation», " +
				"    λz:prod(num, D). window_test_body(«field»(z), U))",
			"∀q:num. " +
				"    q < U.masks + U.windows ⇒ " +
				"    probe_limit_on(rescaled_system(V, Z).filter, " +
				"        «field», " +
				"        «valuation», " +
				"        λz:prod(num, D). Y(z, q), " +
				"        λz:prod(num, D). J(q), " +
				"        λz:prod(num, D). window_test_probe(V, Z, U, z, q)) ∧ " +
				"    probe_limit_argument(rescaled_system(V, Z).filter, " +
				"        λz:prod(num, D). window_test_body(«field»(z), U), " +
				"        λz:prod(num, D). Y(z, q), " +
				"        λz:prod(num, D). J(q), " +
				"        λz:prod(num, D). window_test_argument(V, Z, U, z, q))",
			"k < U.masks + U.windows",
		},
		Conclusion: "probe_limit_supplied(rescaled_system(V, Z).filter, " +
			"    «field», " +
			"    «valuation», " +
			"    «price», " +
			"    window_test_read_body(V, Z, U), " +
			"    λz:prod(num, D). window_test_probe(V, Z, U, z, k), " +
			"    λz:prod(num, D). λx:(num → num). " +
			"        window_test_argument(V, Z, U, z, k, cone_assignment_pull(U.arity, λi:num. i, x)))",
		Abbrev: Abbrev{
			{Name: "good", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z)) ∧ " +
				"    cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), U)) ∧ " +
				"    (∀q:num. " +
				"        q < U.masks + U.windows ⇒ " +
				"        probe_on(«field»(z), «valuation»(z), Y(z, q), J(q), window_test_probe(V, Z, U, z, q)) ∧ " +
				"        probe_argument(window_test_body(«field»(z), U), " +
				"            Y(z, q), " +
				"            J(q), " +
				"            window_test_argument(V, Z, U, z, q)))}"},
			{Name: "supplied", Text: "{z:prod(num, D) | " +
				"    probe_supplied(«field»(z), " +
				"        «valuation»(z), " +
				"        «price»(z), " +
				"        window_test_read_body(V, Z, U, z), " +
				"        window_test_probe(V, Z, U, z, k), " +
				"        λx:(num → num). " +
				"            window_test_argument(V, Z, U, z, k, cone_assignment_pull(U.arity, λi:num. i, x)))}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		U *Expr[WindowTest],
		Y *Arrow2[Prod[Nat, D], Nat, GroupOps[Nat]],
		J *Arrow[Nat, Prod[Real, Real]],
		k *Expr[Nat],
		system, context, readings, reading Fact,
	) {
		// An index of the rescaled system, a scalar of its fields, and an assignment of the test.
		type index = Prod[Nat, D]
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		type assignment = Fun[Nat, Nat]

		ultra := a.Have(
			"the indices of the system carry an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(system, probe_limit.ProbeLimitSystemDef))
		together := a.Have(
			"at almost every index the price is a tensor functional, the "+
				"body a context, and every reading a probe on an admissible value",
			"«good» ∈ rescaled_system(V, Z).filter",
			By(
				system,
				context,
				readings,
				probe_limit.ProbeLimitReadingsTogether.At(
					a.TermAs[Set[Set[index]]]("rescaled_system(V, Z).filter"),
					a.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
					a.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
					a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"),
					a.TermAs[Fun[index, ConeContext[scalar]]]("λz:prod(num, D). window_test_body(«field»(z), U)"),
					a.TermAs[Fun2[index, Nat, ConeProbe[scalar]]]("window_test_probe(V, Z, U)"),
					a.TermAs[Fun3[index, Nat, assignment, Nat]]("window_test_argument(V, Z, U)"),
					Y,
					a.TermAs[Fun2[index, Nat, Prod[Real, Real]]]("λz:prod(num, D). λq:num. J(q)"),
					a.TermAs[Nat]("U.masks + U.windows"))))
		pointwise := a.Have(
			"at such an index the read body supplies the reading k",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"tensor_functional(«field»(z), «valuation»(z), «price»(z))",
					"cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), U))",
					"∀q:num. " +
						"    q < U.masks + U.windows ⇒ " +
						"    probe_on(«field»(z), «valuation»(z), Y(z, q), J(q), window_test_probe(V, Z, U, z, q)) ∧ " +
						"    probe_argument(window_test_body(«field»(z), U), " +
						"        Y(z, q), " +
						"        J(q), " +
						"        window_test_argument(V, Z, U, z, q))",
				},
				Conclusion: "probe_supplied(«field»(z), " +
					"    «valuation»(z), " +
					"    «price»(z), " +
					"    window_test_read_body(V, Z, U, z), " +
					"    window_test_probe(V, Z, U, z, k), " +
					"    λx:(num → num). " +
					"        window_test_argument(V, Z, U, z, k, cone_assignment_pull(U.arity, λi:num. i, x)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[index]("z")
				facts := b.Conjuncts(
					b.Assume(),
					"the price is a tensor functional",
					"the body is a context",
					"every reading is a probe on an admissible value")
				functional, body, here := facts[0], facts[1], facts[2]
				arity := b.Have(
					"the body has the variables of the test",
					"window_test_body(«field»(z), U).arity = U.arity",
					Simp(Fwd(WindowTestBodyDef), Fwd(cone_context.ConeArityDef)),
					Refl())
				occurs := b.Have(
					"the reading k occurs in the read body, on its value read "+
						"on the variables of the body, which is admissible there",
					"probe_occurs(«field»(z), "+
						"    window_test_read_body(V, Z, U, z), "+
						"    window_test_probe(V, Z, U, z, k), "+
						"    λx:(num → num). "+
						"        window_test_argument(V, Z, U, z, k, cone_assignment_pull(U.arity, λi:num. i, x))) ∧ "+
						"probe_argument(window_test_read_body(V, Z, U, z), "+
						"    Y(z, k), "+
						"    J(k), "+
						"    λx:(num → num). "+
						"        window_test_argument(V, Z, U, z, k, cone_assignment_pull(U.arity, λi:num. i, x)))",
					Simp(Fwd(WindowTestReadBodyDef)),
					By(
						here,
						reading,
						arity,
						body,
						tensor_functional.TensorFunctionalValuation.Read(functional),
						probe_lattice.ProbeListAttachOccurs.At(
							b.TermAs[FieldOps[scalar]]("«field»(z)"),
							b.TermAs[Fun[scalar, Real]]("«valuation»(z)"),
							b.TermAs[ConeContext[scalar]]("window_test_body(«field»(z), U)"),
							b.TermAs[Fun[Nat, ConeProbe[scalar]]]("window_test_probe(V, Z, U, z)"),
							b.TermAs[Fun2[Nat, assignment, Nat]]("window_test_argument(V, Z, U, z)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λq:num. Y(z, q)"),
							J,
							b.TermAs[Nat]("U.masks + U.windows"),
							k)))
				b.Show(
					"a context supplies what occurs in it",
					By(here, reading, occurs, functional, probe_lattice.ProbeOccurrenceSupplied))
			}))
		inside := a.Have(
			"so the indices where all of it holds are indices where the reading is supplied",
			"«good» ⊆ «supplied»",
			BySets(pointwise))
		large := a.Have(
			"and these are almost all",
			"«supplied» ∈ rescaled_system(V, Z).filter",
			By(ultra, together, inside, ultrafilter.UltraOnDef))
		a.Show(
			"supplied at almost every index, the reading is supplied in the limit",
			By(ultra, large, probe_limit.ProbeLimitPointwiseSupplied))
	}),
})}

// WindowTestAttachedAssignments — at every index of the rescaled system of a
// sequence of window systems, an assignment of the read body of a test, read
// on the variables of the test, is an assignment of the body of the test over
// the field of the index. The read body is the body with the readings of the
// test attached, attaching readings keeps the alphabets of the old variables
// (ProbeListAttachOldVariables), and the body has the arity of the test
// (WindowTestBodyShape). Nothing is asked of the systems or of the test.
var WindowTestAttachedAssignments = windowTestAttachedAssignmentsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestAttachedAssignments",
	Key:  "prop_c087343928369086",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀T:window_test. " +
			"∀z:prod(num, D). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"x ∈ cone_assignments(window_test_read_body(V, Z, T, z))",
		},
		Conclusion: "cone_assignment_pull(T.arity, λi:num. i, x) ∈ " +
			"cone_assignments(window_test_body(«field»(z), T))",
	}, func(
		a *Argument,
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		T *Expr[WindowTest],
		z *Expr[Prod[Nat, D]],
		x *Arrow[Nat, Nat],
		assigned Fact,
	) {
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		field := a.TermAs[FieldOps[scalar]]("«field»(z)")
		shape := bodyShapeClauses(a, At(WindowTestBodyShape, field, T))
		attached := a.Simplified(assigned, Fwd(WindowTestReadBodyDef))
		a.Show(
			"an assignment of a context with readings attached, read on "+
				"the variables of the context, is an assignment of the context",
			By(
				attached,
				shape.arity,
				At(
					probe_lattice.ProbeListAttachOldVariables,
					field,
					a.TermAs[ConeContext[scalar]]("window_test_body(«field»(z), T)"),
					a.TermAs[Fun[Nat, ConeProbe[scalar]]]("window_test_probe(V, Z, T, z)"),
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, T, z)"),
					a.TermAs[Nat]("T.masks + T.windows"))))
	}),
})}

// WindowTestReadingTapSupplied — in a rescaled limit system, for a test over
// a number field and a reading k of the test that is no mask, the window
// k - T.masks: the read body of the test is a context of the system; the
// argument of the window, read on the variables of the body, is a value of
// the read body on the type of the window; and the read body supplies the tap
// of that argument at the floor of the window. At almost every index every
// reading is a probe on an admissible argument of the body, so the read body
// extends the body along the identity (ProbeListAttachExtension) and the
// argument of the window carries over to it (ProbeArgumentExtension). The
// read body supplies the probe of the reading (WindowTestReadingsSupplied),
// which is the window probe of a momentum window over the floor
// (WindowTestProfileWindow) and so lies above the tap at the floor
// (WindowProbeOn), and supply passes down the order of probes
// (WindowOrderSupplied).
var WindowTestReadingTapSupplied = windowTestReadingTapSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowTestReadingTapSupplied",
	Key:  "prop_f942588b8e7e051",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀k:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_host(K)",
			"window_test_on(K, Θ, T)",
			"T.masks ≤ k",
			"k < T.masks + T.windows",
		},
		Conclusion: "window_context(rescaled_system(V, Z), window_test_read_body(V, Z, T)) ∧ " +
			"window_value(rescaled_system(V, Z), window_test_read_body(V, Z, T), «type», «argument») ∧ " +
			"window_supplied(rescaled_system(V, Z), window_test_read_body(V, Z, T), «tap», «argument»)",
		Abbrev: Abbrev{
			// The window the reading k reads: its type, its floor, the height of the leg it names,
			// the tap of the system at that floor, the probe of the reading and its profile.
			{Name: "type", Text: "T.window_type(k - T.masks)"},
			{Name: "floor", Text: "T.site(T.window_leg(k - T.masks), 1)"},
			{Name: "tap", Text: "window_tap(rescaled_system(V, Z), «type», depth_site(«floor»))"},
			{Name: "probe", Text: "λz:prod(num, D). window_test_probe(V, Z, T, z, k)"},
			{Name: "profile", Text: "window_test_profile(T, " +
				"    k - T.masks, " +
				"    rescaled_valuation(V, Z, T.denominator(k - T.masks)))"},
			// The body of the test at each index, and the argument of the window read on its variables.
			{Name: "body", Text: "λz:prod(num, D). window_test_body(«field»(z), T)"},
			{Name: "argument", Text: "λz:prod(num, D). λx:(num → num). " +
				"    window_test_argument(V, Z, T, z, k, cone_assignment_pull(T.arity, λi:num. i, x))"},
			// The group and the type each reading is a probe on, and the indices where all of them are.
			{Name: "groups", Text: "λz:prod(num, D). λq:num. " +
				"    COND(q < T.masks, T.mask_group(q), window_group(rescaled_system(V, Z), z))"},
			{Name: "types", Text: "λq:num. COND(q < T.masks, T.mask_type(q), T.window_type(q - T.masks))"},
			{Name: "good", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z)) ∧ " +
				"    cone_context_on(«field»(z), «valuation»(z), «body»(z)) ∧ " +
				"    (∀q:num. " +
				"        q < T.masks + T.windows ⇒ " +
				"        probe_on(«field»(z), " +
				"            «valuation»(z), " +
				"            «groups»(z, q), " +
				"            «types»(q), " +
				"            window_test_probe(V, Z, T, z, q)) ∧ " +
				"        probe_argument(«body»(z), " +
				"            «groups»(z, q), " +
				"            «types»(q), " +
				"            window_test_argument(V, Z, T, z, q)))}"},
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
		T *Expr[WindowTest],
		k *Expr[Nat],
		system, host, testOn, past, inRange Fact,
	) {
		// An index of the rescaled system and a scalar of its fields.
		type index = Prod[Nat, D]
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]

		rescaled := a.TermAs[WindowSystem[index]]("rescaled_system(V, Z)")
		readBody := a.TermAs[Fun[index, ConeContext[scalar]]]("window_test_read_body(V, Z, T)")
		count := a.TermAs[Nat]("T.masks + T.windows")
		groups := a.TermAs[Fun2[index, Nat, GroupOps[Nat]]]("«groups»")
		types := a.TermAs[Fun[Nat, Prod[Real, Real]]]("«types»")
		window := a.TermAs[Nat]("k - T.masks")
		windowType := a.TermAs[Prod[Real, Real]]("«type»")
		floor := a.TermAs[Real]("«floor»")
		tap := a.TermAs[Fun[index, ConeProbe[scalar]]]("«tap»")
		probe := a.TermAs[Fun[index, ConeProbe[scalar]]]("«probe»")
		profile := a.TermAs[Fun[Fun[Nat, Real], Real]]("«profile»")
		correction := a.TermAs[Real]("rescaled_valuation(V, Z, T.denominator(k - T.masks))")
		argument := a.TermAs[Fun2[index, Fun[Nat, Nat], Nat]]("«argument»")

		systemOn := a.Have(
			"the rescaled system is a window system",
			"window_system_on(H, p, rescaled_system(V, Z))",
			By(system, tensor_window.RescaledSystemOn.At(H, p, t, V, Z)))
		limitSystem := a.Have(
			"so its filter carries a system of probe limits",
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			By(systemOn, tensor_window.WindowSystemLimit.At(H, p, rescaled)))
		ultra := a.Have(
			"and the filter is an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(limitSystem, probe_limit.ProbeLimitSystemDef))
		bodyContext := a.Have(
			"the body of the test is a context of the limit",
			"probe_limit_context(rescaled_system(V, Z).filter, «field», «valuation», «body»)",
			By(system, testOn, WindowTestBodyLimitContext.At(H, p, t, V, Z, K, Θ, T)))
		readingsOn := a.Have(
			"every reading of the test is a probe of the limit on an admissible argument of the body",
			Statement{
				Binders:    "∀q:num.",
				Hypotheses: []string{"q < T.masks + T.windows"},
				Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
					"    «field», " +
					"    «valuation», " +
					"    λz:prod(num, D). «groups»(z, q), " +
					"    λz:prod(num, D). «types»(q), " +
					"    λz:prod(num, D). window_test_probe(V, Z, T, z, q)) ∧ " +
					"probe_limit_argument(rescaled_system(V, Z).filter, " +
					"    «body», " +
					"    λz:prod(num, D). «groups»(z, q), " +
					"    λz:prod(num, D). «types»(q), " +
					"    λz:prod(num, D). window_test_argument(V, Z, T, z, q))",
			},
			Derive(func(b *Argument) {
				q := b.FixAs[Nat]("q")
				below := b.Assume()
				b.Show(
					"a mask reads its group on its type, a window the group of the index on its type",
					By(system, host, testOn, below, WindowTestReadingsOn.At(H, p, t, V, Z, K, Θ, T, q)))
			}))
		goodLarge := a.Have(
			"at almost every index the price is a tensor functional, the body "+
				"a context and every reading a probe on an admissible argument",
			"«good» ∈ rescaled_system(V, Z).filter",
			By(
				limitSystem,
				bodyContext,
				readingsOn,
				probe_limit.ProbeLimitReadingsTogether.At(
					a.TermAs[Set[Set[index]]]("rescaled_system(V, Z).filter"),
					a.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
					a.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
					a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"),
					a.TermAs[Fun[index, ConeContext[scalar]]]("«body»"),
					a.TermAs[Fun2[index, Nat, ConeProbe[scalar]]]("window_test_probe(V, Z, T)"),
					a.TermAs[Fun3[index, Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, T)"),
					groups,
					a.TermAs[Fun2[index, Nat, Prod[Real, Real]]]("λz:prod(num, D). «types»"),
					count)))
		noMask := a.Have(
			"the reading k is no mask",
			"¬(k < T.masks)",
			ByArith(past))
		windowIndex := a.Have(
			"and k - T.masks is a window of the test",
			"k - T.masks < T.windows",
			ByArith(past, inRange))
		pointwise := a.Have(
			"at such an index the read body extends the body, and the argument of "+
				"the window, read on the variables of the body, is an argument of it",
			Statement{
				Binders:    "∀z:prod(num, D).",
				Hypotheses: []string{"z ∈ «good»"},
				Conclusion: "cone_extension(«field»(z), " +
					"    «valuation»(z), " +
					"    «body»(z), " +
					"    window_test_read_body(V, Z, T, z), " +
					"    λi:num. i) ∧ " +
					"probe_argument(window_test_read_body(V, Z, T, z), " +
					"    window_group(rescaled_system(V, Z), z), " +
					"    «type», " +
					"    «argument»(z))",
			},
			Derive(func(b *Argument) {
				b.FixAs[index]("z")
				facts := b.Conjuncts(
					b.Assume(),
					"the price is a tensor functional",
					"the body is a context",
					"every reading is a probe on an admissible argument")
				functional, bodyOn, probesHere := facts[0], facts[1], facts[2]
				field := b.TermAs[FieldOps[scalar]]("«field»(z)")
				valuation := b.TermAs[Fun[scalar, Real]]("«valuation»(z)")
				body := b.TermAs[ConeContext[scalar]]("«body»(z)")
				extension := b.Have(
					"the read body, the body with the readings attached, extends the body along the identity",
					"cone_extension(«field»(z), "+
						"    «valuation»(z), "+
						"    «body»(z), "+
						"    window_test_read_body(V, Z, T, z), "+
						"    λi:num. i)",
					Simp(Fwd(WindowTestReadBodyDef)),
					By(
						tensor_functional.TensorFunctionalValuation.Read(functional),
						bodyOn,
						probesHere,
						probe_lattice.ProbeListAttachExtension.At(
							field,
							valuation,
							body,
							b.TermAs[Fun[Nat, ConeProbe[scalar]]]("window_test_probe(V, Z, T, z)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, T, z)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("«groups»(z)"),
							types,
							count)))
				shape := bodyShapeClauses(b, At(WindowTestBodyShape, field, T))
				admissible := b.Have(
					"the argument of the window is an argument of the body "+
						"on the group of the index and the type of the window",
					"probe_argument(«body»(z), "+
						"    window_group(rescaled_system(V, Z), z), "+
						"    «type», "+
						"    window_test_argument(V, Z, T, z, k))",
					By(probesHere.At(k), inRange, noMask))
				b.Show(
					"an argument of the body, read on the variables of the body, is an argument of an extension of it",
					By(
						extension,
						shape.arity,
						admissible,
						cone_probe.ProbeArgumentExtension.At(
							field,
							valuation,
							body,
							b.TermAs[ConeContext[scalar]]("window_test_read_body(V, Z, T, z)"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. i"),
							b.TermAs[GroupOps[Nat]]("window_group(rescaled_system(V, Z), z)"),
							windowType,
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("window_test_argument(V, Z, T, z, k)"))))
			}))
		contextAt := a.Have(
			"so at such an index the read body is a context",
			Statement{
				Binders:    "∀z:prod(num, D).",
				Hypotheses: []string{"z ∈ «good»"},
				Conclusion: "cone_context_on(«field»(z), «valuation»(z), window_test_read_body(V, Z, T, z))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[index]("z")
				member := b.Assume()
				b.Show(
					"the target of an extension is a context",
					By(pointwise.At(z), member, cone_context.ConeExtensionDef))
			}))
		goodContexts := a.Have(
			"these indices are indices where the read body is a context",
			"«good» ⊆ "+
				"{z:prod(num, D) | cone_context_on(«field»(z), «valuation»(z), window_test_read_body(V, Z, T, z))}",
			BySets(contextAt))
		readBodyContext := a.Have(
			"so the read body is a context of the system",
			"window_context(rescaled_system(V, Z), window_test_read_body(V, Z, T))",
			Simp(Fwd(tensor_window.WindowContextDef), Fwd(probe_limit.ProbeLimitContextDef)),
			By(ultra, goodLarge, goodContexts, ultrafilter.UltraOnDef))
		goodArguments := a.Have(
			"and indices where the argument of the window, read on "+
				"the variables of the body, is an argument of the read body",
			"«good» ⊆ "+
				"{z:prod(num, D) | "+
				"    probe_argument(window_test_read_body(V, Z, T, z), "+
				"        window_group(rescaled_system(V, Z), z), "+
				"        «type», "+
				"        «argument»(z))}",
			BySets(pointwise))
		argumentValue := a.Have(
			"so that argument is a value of the read body on the type of the window",
			"window_value(rescaled_system(V, Z), window_test_read_body(V, Z, T), «type», «argument»)",
			Simp(Fwd(tensor_window.WindowValueDef), Fwd(probe_limit.ProbeLimitArgumentDef)),
			By(ultra, goodLarge, goodArguments, ultrafilter.UltraOnDef))
		supplied := a.Have(
			"the read body supplies the probe of the reading k on that argument",
			"window_supplied(rescaled_system(V, Z), window_test_read_body(V, Z, T), «probe», «argument»)",
			By(
				limitSystem,
				bodyContext,
				readingsOn,
				inRange,
				WindowTestReadingsSupplied.At(V, Z, T, groups, types, k),
				tensor_window.WindowSuppliedDef.At(rescaled, readBody, probe, argument)))
		clauses := a.Conjuncts(
			a.Unfolded(testOn, WindowTestOnDef),
			"the variables have finite nonempty alphabets and sectors of positive length in Θ",
			"the legs stand in the plane",
			"the taps tell the assignments apart",
			"the masks are read on legs of the vertical axis in their groups across their sectors",
			"the windows are read on legs of the vertical axis across their sectors on their bands")
		windowsRead := clauses[4]
		sector := a.Have(
			"the type of the window is a sector of positive length",
			"fst(«type») < snd(«type»)",
			ByArith(windowsRead.At(window), windowIndex, plane_sector.SectorWithinDef))
		tapOn := a.Have(
			"the tap at the floor of the window is a probe of the system on the type of the window",
			"window_probe_on(rescaled_system(V, Z), «type», «tap»)",
			By(
				systemOn,
				sector,
				tensor_window.WindowTapProbeOn.At(
					H, p, rescaled, windowType, a.TermAs[Fun[Nat, Real]]("depth_site(«floor»)")),
				plane_sector.DepthSiteInPlane.At(floor)))
		probeWindow := a.Have(
			"the probe of the reading k is the window probe of its profile over its floor on its type",
			"«probe» = window_probe(Z, «type», «floor», «profile»)",
			Simp(Fwd(WindowTestProbeDef), Fwd(noMask)),
			StripQuant(),
			Refl())
		momentum := a.Have(
			"the profile is a momentum window over the floor on the type",
			"momentum_window(«type», «floor», «profile»)",
			By(windowIndex, windowsRead.At(window), At(WindowTestProfileWindow, T, window, correction)))
		above := a.Have(
			"so the probe of the reading k is a probe of the system on "+
				"the type of the window, and the tap at the floor lies below it",
			"window_probe_on(rescaled_system(V, Z), «type», «probe») ∧ "+
				"window_below(rescaled_system(V, Z), «tap», «probe»)",
			probeWindow.Rw(),
			By(
				system,
				sector,
				momentum,
				momentum_profile.WindowProbeOn.At(H, p, t, V, Z, windowType, floor, profile)))
		suppliedTap := a.Have(
			"a probe below a supplied probe is supplied on the same value",
			"window_supplied(rescaled_system(V, Z), window_test_read_body(V, Z, T), «tap», «argument»)",
			By(
				systemOn,
				readBodyContext,
				argumentValue,
				above,
				tapOn,
				supplied,
				tensor_window.WindowOrderSupplied.At(H, p, rescaled, readBody, windowType, argument, probe, tap)))
		a.Show(
			"the read body is a context of the system, the argument a value "+
				"of it, and the tap of the argument at the floor supplied by it",
			By(readBodyContext, argumentValue, suppliedTap))
	}),
})}
