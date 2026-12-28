package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshGateTest realizes any Y-valued function of the two letters at the
// origin. The coordinate legs distinguish assignments. A single mask reads
// the function across J without changing the body of the tapped context.
var FreshGateTest = freshGateTestThm{family.Add(registry.ProofEntry{
	Name: "FreshGateTest",
	Key:  "prop_2adb704990959279",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀X:(num → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀Y:group_ops(num). " +
			"∀b:(num → num → num). " +
			"∀J:prod(real, real). " +
			"∀h:real.",
		Hypotheses: []string{
			"∀a:num. " +
				"    a < 2 ⇒ " +
				"    abelian_group_on(X(a)) ∧ " +
				"    finite(«letters»(a)) ∧ " +
				"    fst(S(a)) < snd(S(a)) ∧ " +
				"    fst(S(a)) ∈ Θ ∧ " +
				"    snd(S(a)) ∈ Θ",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"∀x y:num. x ∈ X(0).carrier ∧ y ∈ X(1).carrier ⇒ b(x, y) ∈ Y.carrier",
			"sector_between(S(0), J, S(1))",
			"fst(J) ∈ Θ",
			"snd(J) ∈ Θ",
		},
		Conclusion: "∃T:window_test. " +
			"    window_test_on(K, Θ, T) ∧ " +
			"    T.arity = 2 ∧ " +
			"    T.alphabet = «letters» ∧ " +
			"    T.sector = S ∧ " +
			"    T.legs = 3 ∧ " +
			"    T.tapped(0) = (λy:(num → num). y(0)) ∧ " +
			"    T.tapped(1) = (λy:(num → num). y(1)) ∧ " +
			"    T.tapped(2) = «product» ∧ " +
			"    (∀j:num. j < 3 ⇒ T.site(j) = λi:num. &0) ∧ " +
			"    T.masks = 1 ∧ " +
			"    T.windows = 0 ∧ " +
			"    T.mask_leg(0) = 2 ∧ " +
			"    T.mask_group(0) = Y ∧ " +
			"    T.mask_type(0) = «hull» ∧ " +
			"    T.mask_across(0) = J ∧ " +
			"    T.mask_top = (λj:num. h) ∧ " +
			"    (∀L:field_ops(A). " +
			"        comm_ring_on(field_ring(L)) ⇒ " +
			"        window_test_body(L, T) = " +
			"        cone_tap(L, fresh_context(L, 2, «letters», S), «product», depth_site(&0)))",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λa:num. X(a).carrier"},
			{Name: "product", Text: "λy:(num → num). b(y(0), y(1))"},
			{Name: "hull", Text: "sector_hull(S(0), S(1))"},
			{Name: "test", Text: "window_test_of(2, " +
				"    «letters», " +
				"    S, " +
				"    3, " +
				"    λj:num. COND(j < 2, λy:(num → num). y(j), «product»), " +
				"    λj:num. λi:num. &0, " +
				"    1, " +
				"    λj:num. 2, " +
				"    λj:num. Y, " +
				"    λj:num. «hull», " +
				"    λj:num. J, " +
				"    λj:num. h, " +
				"    0, " +
				"    λj:num. 0, " +
				"    λj n:num. complex_of_real(&0), " +
				"    λj:num. complex_of_real(&0), " +
				"    S, " +
				"    S, " +
				"    S, " +
				"    λj:num. λξ:(num → real). &0)"},

			{Name: "tap", Text: "λP:window_test. window_test_taps(P, 1, λj:num. «product», λj:num. &0)"},
		},
	},
		func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			X *Arrow[Nat, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			Y *Expr[GroupOps[Nat]],
			b *Arrow2[Nat, Nat, Nat],
			J *Expr[Prod[Real, Real]],
			h *Expr[Real],
			inputs, output, finite, closure, between, left, right Fact,
		) {
			nonempty := arg.Have(
				"Each input alphabet contains its group identity",
				"∀a:num. a < 2 ⇒ «letters»(a) ≠ ∅",
				Derive(func(d *Argument) {
					a := d.FixAs[Nat]("a")
					active := d.Assume()
					d.Do(BySets(inputs.At(a), active, abelian_group.GroupOn.At(X.Apply(a)), group.OneIn.At(X.Apply(a))))
				}))
			arg.Take(arg.TermAs[WindowTest]("«test»"))
			valid := arg.Have(
				"The product leg supports the only mask",
				"window_test_on(K, Θ, «test»)",
				Unfold(window_product_formula.WindowTestOnDef),
				SplitConjAll(
					Case(
						"The two original sectors and alphabets are admissible",
						By(nonempty, inputs)),
					Case(
						"All three legs stand at the origin",
						By(euclidean.OriginInPlane)),
					Case(
						"The coordinate legs separate assignments",
						Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
						Derive(func(d *Argument) {
							x, y := d.FixAs[Fun[Nat, Nat]](), d.FixAs[Fun[Nat, Nat]]()
							agree := d.Conjuncts(
								d.Assume(),
								"The first word is an assignment",
								"The second word is an assignment",
								"The taps agree at every leg")
							same := d.Have(
								"The first two taps read the active coordinates",
								"∀i:num. i < 2 ⇒ x(i) = y(i)",
								Derive(func(e *Argument) {
									i := e.FixAs[Nat]("i")
									active := e.Assume()
									e.Do(ByArith(active, agree[2].At(i)))
								}))
							d.Show(
								"The two words have the same padding outside the inputs",
								BySets(
									agree[0],
									agree[1],
									same,
									indexed_functions.IndexedFunctionsExtensional.At(
										d.TermAs[Set[Nat]]("{i:num | i < 2}"),
										d.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
										d.TermAs[Fun2[Nat, Nat, Bool]]("«letters»"), x, y)))
						})),
					Case(
						"The product has the hull as a type and J as its intervening sector",
						Derive(func(d *Argument) {
							legs := d.Have(
								"The two coordinate legs precede the product leg",
								"0 < 2 ∧ 1 < 2 ∧ ¬(2 < 2) ∧ 2 < 3",
								ByArith())
							first, second := inputs.At(d.TermAs[Nat]("0")), inputs.At(d.TermAs[Nat]("1"))
							endpoints := d.Have(
								"Each endpoint of the hull comes from an input",
								"fst(«hull») ∈ Θ ∧ snd(«hull») ∈ Θ",
								Simp(
									Fwd(term_circuit.SectorHullDef),
									Fwd(pairs.Fst),
									Fwd(pairs.Snd),
									Fwd(real_sup_inf.RealMinDef),
									Fwd(real_sup_inf.RealMaxDef)),
								By(legs, first, second))
							bounds := d.Have(
								"The hull contains both inputs and the intervening sector in either order",
								"sector_within(S(0), «hull») ∧ "+
									"sector_within(S(1), «hull») ∧ "+
									"fst(J) < snd(J) ∧ "+
									"sector_within(J, «hull»)",
								Simp(
									Fwd(plane_sector.SectorWithinDef),
									Fwd(term_circuit.SectorHullDef),
									Fwd(pairs.Fst),
									Fwd(pairs.Snd),
									Fwd(real_sup_inf.RealMinDef),
									Fwd(real_sup_inf.RealMaxDef)),
								ByArith(d.Unfolded(between, term_circuit.SectorBetweenDef), first, second))
							probe := d.Have(
								"The product is a Y-valued argument on the hull",
								"probe_argument(window_test_body(K, «test»), Y, «hull», «product»)",
								Simp(Fwd(cone_probe.ProbeArgumentDef)),
								SplitConj(
									Case(
										"Agreement on the hull fixes both factors",
										Simp(
											Fwd(cone_context.ConeTypeDef),
											Fwd(cone_context.ConeAssignmentsDef),
											Fwd(window_product_formula.WindowTestBodyDef)),
										Derive(func(e *Argument) {
											e.FixAs[Fun[Nat, Nat]]()
											e.FixAs[Fun[Nat, Nat]]()
											agree := e.Assume()
											e.Do(By(agree, legs, bounds))
										})),
									Case(
										"The gate sends admissible inputs into the output group",
										Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
										Derive(func(e *Argument) {
											e.FixAs[Fun[Nat, Nat]]("x")
											word := e.Assume()
											factors := e.Have(
												"The two letters lie in their respective carriers",
												"x(0) ∈ «letters»(0) ∧ x(1) ∈ «letters»(1)",
												ByIndex(word, legs))
											e.Do(By(factors, closure))
										}))))
							d.Show(
								"The mask reads the third leg across J",
								By(output, finite, left, right, endpoints, legs, bounds, probe))
						})),
					Case(
						"There are no windows",
						By(nat_order.LessThanZeroClause))))
			arg.Do(SplitConj(
				Case(
					"The test has the prescribed taps, sites and mask",
					ByArith(Normalized, valid)),
				Case(
					"The same test realizes the tapped fresh context over every coefficient field",
					Derive(func(d *Argument) {
						d.FixAs[FieldOps[A]]("L")
						d.Assume()
						_, window := d.UnpackAs[WindowTest](GroupPremises(nonempty, FreshContextWindow.At[A](
							d.TermAs[Nat]("2"), d.TermAs[Fun2[Nat, Nat, Bool]]("«letters»"), S)), "T")
						data := d.Conjuncts(
							window,
							"The fresh context has two variables",
							"Its alphabets are the input carriers",
							"It keeps the two input sectors",
							"There are two legs",
							"Each leg reads one coordinate",
							"Both sites are at depth zero",
							"There are no masks",
							"There are no windows",
							"The body is the fresh context")
						d.Do(CalcEq(
							Leg(
								d.TermAs[ConeContext[A]]("window_test_body(L, «tap»(T))"),
								"The mask leaves the three legs of the tapped body unchanged",
								Simp(
									Fwd(window_product_formula.WindowTestBodyDef),
									Fwd(WindowTestTapsDef),
									Fwd(data[0]),
									Fwd(data[1]),
									Fwd(data[2]),
									Fwd(data[3]),
									Fwd(data[4]),
									Fwd(data[5]),
									Fwd(plane_sector.DepthSiteDef)),
								ByArith(Normalized)),
							FinalLeg(
								"Appending the product leg realizes the cone tap",
								Simp(Fwd(WindowTestTapBody), Fwd(data[8])),
								Refl())))
					}))))
		}),
})}
