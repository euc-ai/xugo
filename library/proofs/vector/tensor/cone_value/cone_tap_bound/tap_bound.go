// tap_bound.go — the copies bound: N copies of a tapped context against N times the value of the
// context at a radius, with the entropy of the tapped value for rate.
//
// One more tap of a value raises the cone value by at most the width the tap adds in the value's
// sector times the entropy of the value.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapCopiesBound — for every ε > 0, past some radius ρ, N copies of a context tapped at b are
// worth at most N times the value of the context at the radius r plus the width b adds there times
// the entropy and ε, up to an error E(r) that does not depend on N. The N copies of the tapped
// context are worth the copies with one tap of a code F of the N values of f (cone_copies.ConeCopiesValue,
// cone_copies.ConeCopiesTap), and F has a coarser code G below q, with log q ≤ N·(H + ε) + log 2, that is 0 on
// a share of at most exp(−cN) of the assignments (cone_copies.ConeCopiesTypicalCode). ConeTapCoarseBound, read
// on the copies at the radius 1, gives one of two bounds. The first is the value of the copies at
// r, N times that of the context beside the value of no copy (cone_copies.ConeCopiesRearValue), plus the added
// width times log q. In the second the assignments with G = 0 are few, so the bound falls by r·c·N
// while its other terms grow by a constant times N: past ρ it lies below N times the cone value of
// the context, which is below its value at r (cone_value.ConeValueLimit). E(r) collects the values of no copy
// at r and at 1 and the terms with log 2.
var ConeTapCopiesBound = coneTapCopiesBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapCopiesBound",
	Key:  "prop_d6e4d755008b0d91",
	Reading: "The radius ρ and the error E depend on ε, through the rate of the typical " +
		"code, and not on N. E(r) takes the value of no copy at r and at 1 in absolute " +
		"value, so that value needs no sign. Z ≠ ∅ serves only the sign of the width b adds.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀b:(num → real). " +
			"∀ε:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_type(C, I, f)",
			"finite(Z)",
			"Z ≠ ∅",
			"∀a:(num → real). a ∈ Z ⇒ cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
			"&0 < ε",
		},
		Conclusion: "∃ρ:real. ∃E:(real → real). ∀r:real. ∀N:num. " +
			"    ρ < r ∧ 0 < N ⇒ " +
			"    &N * cone_value(K, p, cone_tap(K, C, f, b)) ≤ " +
			"    &N * " +
			"    (cone_rear_value(K, p, C, r) + " +
			"        (plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - " +
			"            plane_width(Z ∪ sector_rear_points(I, r))) * " +
			"        (cone_entropy(C, f) + ε)) + " +
			"    E(r)",
		Abbrev: Abbrev{
			// The assignments of n copies of the context.
			{Name: "all", Text: "λn:num. cone_assignments(cone_copies(K, C, n))"},
			// The part of an assignment of copies that the copy i reads.
			{Name: "part", Text: "λi:num. λx:(num → num). λj:num. COND(j < C.arity, x(i * C.arity + j), 0)"},
			// The assignments of n copies at which a code G is 0.
			{Name: "rare", Text: "λn:num. λG:((num → num) → num). {x:num → num | x ∈ «all»(n) ∧ G(x) = 0}"},
			// The width that b adds to Z beside the rear points of I at r.
			{Name: "added", Text: "λr:real. " +
				"    plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - plane_width(Z ∪ sector_rear_points(I, r))"},
			// The sites of the context at r and b.
			{Name: "sites", Text: "λr:real. cone_sites(C, r) ∪ {b}"},
			// What the second bound holds for one copy at the radius 1, beyond the cone value of the context.
			{Name: "excess", Text: "cone_rear_value(K, p, C, &1) + " +
				"cone_rear_reference(C, &1) + " +
				"plane_width({λk:num. &0, b}) * log(&card(cone_assignments(C))) - " +
				"cone_value(K, p, C)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A set R of assignments of N copies that holds a share of at most exp(−cN) of them: the
		// logarithm of the count of all is N times that of the context's, and that of R, below it,
		// is below it by c·N at least.
		shares := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. ∀R:set(num → num). ∀c:real.",
			Hypotheses: []string{
				"finite(cone_assignments(C))",
				"cone_assignments(C) ≠ ∅",
				"R ⊆ «all»(N)",
				"R ≠ ∅",
				"&card(R) ≤ exp(-(c * &N)) * &card(«all»(N))",
			},
			Conclusion: "log(&card(«all»(N))) = &N * log(&card(cone_assignments(C))) ∧ " +
				"log(&card(R)) ≤ log(&card(«all»(N))) ∧ " +
				"c * &N ≤ log(&card(«all»(N))) - log(&card(R))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			finiteC, inhabited Fact,
			N *Expr[Nat],
			R *Expr[Set[Fun[Nat, Nat]]],
			inside, nonempty Fact,
			c *Expr[Real],
			share Fact,
		) {
			all := a.TermAs[Set[Fun[Nat, Nat]]]("«all»(N)")
			count := a.Have(
				"the assignments of N copies are finitely many, the N-th power of those of the context in number",
				"finite(«all»(N)) ∧ card(«all»(N)) = card(cone_assignments(C)) ^ N",
				By(finiteC, At(cone_copies.ConeCopiesAssignmentsCard, K, C, N)))
			some := a.Have(
				"the context has an assignment",
				"0 < card(cone_assignments(C))",
				ByArith(
					finiteC,
					inhabited,
					cardinality.CardEqZero.At(a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"))))
			counted := a.Have(
				"R, not empty and among the assignments of the copies, counts between one and all of them",
				"0 < card(R) ∧ card(R) ≤ card(«all»(N))",
				ByArith(
					nonempty,
					inside,
					count,
					finite_set.FiniteSubset.At(R, all),
					cardinality.CardEqZero.At(R),
					cardinality.CardSubset.At(R, all)))
			a.Show(
				"the logarithms of the counts",
				SplitConjAll(
					Case(
						"the logarithm of the N-th power is N times the logarithm",
						ByArith(
							some,
							count,
							real_pow.OfNumPow.At(a.TermAs[Nat]("card(cone_assignments(C))"), N),
							real_exp_log.LogPow.At(a.TermAs[Real]("&card(cone_assignments(C))"), N))),
					Case(
						"the logarithm keeps the order of the two counts",
						ByArith(
							counted,
							real_exp_log.LogLessIff.At(a.TermAs[Real]("&card(«all»(N))"), a.TermAs[Real]("&card(R)")))),
					Case(
						"and a share of at most exp(−cN) lowers it by c·N at least",
						ByArith(
							share,
							counted,
							real_exp_log.ExpPositive.At(a.TermAs[Real]("-(c * &N)")),
							real_exp_log.LogExp.At(a.TermAs[Real]("-(c * &N)")),
							real_exp_log.LogMul.At(a.TermAs[Real]("exp(-(c * &N))"), a.TermAs[Real]("&card(«all»(N))")),
							real_exp_log.LogLessIff.At(
								a.TermAs[Real]("exp(-(c * &N)) * &card(«all»(N))"),
								a.TermAs[Real]("&card(R)"))))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			I *Expr[Prod[Real, Real]],
			f *Arrow[Fun[Nat, Nat], Nat],
			typed Fact,
			Z *Expr[Set[Fun[Nat, Real]]],
			finitelyMany, nonempty, taps Fact,
			b *Arrow[Nat, Real],
			inPlane Fact,
			ε *Expr[Real],
			εPositive Fact,
		) {
			one := arg.TermAs[Real]("&1")
			tapped := arg.TermAs[ConeContext[A]]("cone_tap(K, C, f, b)")
			isField := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			inhabited := arg.Have(
				"the context has finitely many assignments, at least one",
				"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
				By(cone_context.ConeAssignmentsFinite.Read(context)))

			// The constants, chosen before r and N: the rate c of the typical code and the radius ρ.
			c, rated := arg.UnpackAs[Real](
				GroupPremises(inhabited, εPositive, At(cone_copies.ConeCopiesTypicalCode, K, C, f, ε)), "c")
			rate := arg.Conjuncts(
				rated,
				"the rate c is positive",
				"every code of the N values of f has a coarser code, at most N·(H + ε) + log "+
					"2 in logarithm, that is 0 on a share of at most exp(−cN) of the assignments")
			cPositive, typical := rate[0], rate[1]
			ρ, radius := arg.ObtainAs[Real](
				"a radius ρ ≥ 1 at which c·ρ is above the excess of the second bound",
				"∃ρ:real. &1 ≤ ρ ∧ «excess» ≤ c * ρ",
				Witness(arg.TermAs[Real]("&1 + |«excess»| / c")),
				ByArith(cPositive))
			tapContext := arg.Have(
				"the context with the tap of f at b is a context",
				"cone_context_on(K, ν, cone_tap(K, C, f, b))",
				By(isField, context, inPlane, At(cone_tap.ConeTapStructure, K, ν, C, f, b)))
			origin := arg.TermAs[Fun[Nat, Real]]("λk:num. &0")
			single := arg.TermAs[Set[Fun[Nat, Real]]]("{b}")
			plane := arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
			pair := arg.Have(
				"the origin and b are two points of the plane",
				"finite({λk:num. &0, b}) ∧ {λk:num. &0, b} ⊆ vec_plane ∧ {λk:num. &0, b} ≠ ∅",
				SplitConjAll(
					Case(
						"finitely many",
						By(finite_set.FiniteSing.At(b), finite_set.FiniteInsert.At(origin, single))),
					Case(
						"in the plane",
						By(
							inPlane,
							euclidean.OriginInPlane,
							set_order.SingSubset.At(plane, b),
							set_order.InsertSubset.At(single, plane, origin))),
					Case(
						"and not none",
						BySets())))
			pairWidth := arg.Have(
				"so their width is not negative",
				"&0 ≤ plane_width({λk:num. &0, b})",
				By(
					functional,
					pair,
					tensor_functional.PlaneWidthNonneg.At(K, ν, p, arg.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0, b}"))))

			// The radius ρ, and the error: the values of no copy at r and at 1, and the terms with log 2.
			arg.Take(ρ)
			arg.Take(arg.TermAs[Fun[Real, Real]](
				"λr:real. " +
					"    |cone_rear_value(K, p, cone_copies(K, C, 0), r)| + " +
					"    |cone_rear_value(K, p, cone_copies(K, C, 0), &1)| + " +
					"    «added»(r) * log(&2) + " +
					"    plane_width(«sites»(r)) * log(&2)"))
			r := arg.FixAs[Real]("r")
			N := arg.FixAs[Nat]("N")
			beyond := arg.Assume()
			large := arg.Have(
				"r is at least 1, and positive",
				"&1 ≤ r ∧ &0 < r",
				ByArith(radius, beyond))

			// N copies of the tapped context are the copies with one tap of a code F, which has a
			// coarser code G below q.
			F, code := arg.UnpackAs[Fun[Fun[Nat, Nat], Nat]](
				GroupPremises(inhabited, At(cone_copies.ConeCopiesCodeExists, K, C, f, N)), "F")
			worth := arg.Have(
				"N copies of the tapped context are worth N times "+
					"it, and are worth the copies with one tap of F at b",
				"&N * cone_value(K, p, cone_tap(K, C, f, b)) = "+
					"cone_value(K, p, cone_tap(K, cone_copies(K, C, N), F, b))",
				By(
					functional,
					tapContext,
					context,
					inPlane,
					code,
					At(cone_copies.ConeCopiesValue, K, ν, p, tapped, N),
					At(cone_copies.ConeCopiesTap, K, ν, p, C, f, F, b, N)))
			G, q, coarse := arg.Unpack2As[Fun[Fun[Nat, Nat], Nat], Nat](
				GroupPremises(code, typical.At(N, F)), "G", "q")
			coarser := arg.Conjuncts(
				coarse,
				"q is positive",
				"its logarithm is at most N·(H + ε) + log 2",
				"G is below q",
				"G is a function of F",
				"which it determines where it is not 0",
				"and it is 0 on a share of at most exp(−cN) of the assignments")
			logBound, below, ofF, keepsF, share := coarser[1], coarser[2], coarser[3], coarser[4], coarser[5]

			// The premises of the coarse bound, on the copies.
			contextSites := arg.TermAs[Set[Fun[Nat, Real]]]("cone_sites(C, r)")
			copiesOnSites := arg.Have(
				"the legs of the copies stand at sites of the context "+
					"at r, and so do the rear points of their sectors",
				"(∀j:num. j < cone_copies(K, C, N).legs ⇒ cone_copies(K, C, N).site(j) ∈ cone_sites(C, r)) ∧ "+
					"(∀i:num. "+
					"    i < cone_copies(K, C, N).arity ⇒ "+
					"    sector_rear_points(cone_copies(K, C, N).sector(i), r) ⊆ cone_sites(C, r))",
				BySets(
					At(cone_copies.ConeCopiesSitesWithin, K, C, N, r),
					cone_value.ConeSitesDef.At(arg.TermAs[ConeContext[A]]("cone_copies(K, C, N)"), r),
					cone_value.ConeRearSitesDef.At(arg.TermAs[ConeContext[A]]("cone_copies(K, C, N)"), r)))
			frame := arg.Have(
				"so the sites of the context at r with b are finitely many points "+
					"of the plane holding the copies' legs, b and their rear points",
				"finite(«sites»(r)) ∧ "+
					"«sites»(r) ⊆ vec_plane ∧ "+
					"(∀j:num. j < cone_copies(K, C, N).legs ⇒ cone_copies(K, C, N).site(j) ∈ «sites»(r)) ∧ "+
					"b ∈ «sites»(r) ∧ "+
					"(∀i:num. "+
					"    i < cone_copies(K, C, N).arity ⇒ "+
					"    sector_rear_points(cone_copies(K, C, N).sector(i), r) ⊆ «sites»(r))",
				BySets(
					copiesOnSites,
					inPlane,
					context,
					cone_value.ConeSitesFinite.At(K, ν, C, r),
					finite_set.FiniteSing.At(b),
					finite_set.FiniteUnion.At(contextSites, single)))
			reads := arg.Have(
				"at each point of Z the copies have N distinct legs, the "+
					"i-th with the label of f at the part the copy i reads",
				Statement{
					Binders:    "∀a:(num → real).",
					Hypotheses: []string{"a ∈ Z"},
					Conclusion: "∃w:(num → num). " +
						"    injective_on({i:num | i < N}, w) ∧ " +
						"    (∀i:num. " +
						"        i < N ⇒ " +
						"        w(i) < cone_copies(K, C, N).legs ∧ " +
						"        cone_copies(K, C, N).site(w(i)) = a ∧ " +
						"        (∀x:(num → num). ∀y:(num → num → num). " +
						"            x ∈ «all»(N) ∧ cone_copies(K, C, N).body(x).coeff(y) ≠ K.zero ⇒ " +
						"            y(w(i)) = number_label(f(«part»(i, x)))))",
				},
				Derive(func(d *Argument) {
					a := d.FixAs[Fun[Nat, Real]]("a")
					inZ := d.Assume()
					d.Show(
						"the explicit tap of f at a, read on the copies",
						By(isField, context, inZ, taps.At(a), At(cone_copies.ConeCopiesExplicitTap, K, ν, C, f, a, N)))
				}))
			determined := arg.Have(
				"the N values of f determine the code F",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ «all»(N)",
						"y ∈ «all»(N)",
						"∀i:num. i < N ⇒ f(«part»(i, x)) = f(«part»(i, y))",
					},
					Conclusion: "F(x) = F(y)",
				},
				By(code))
			typeOfG := arg.Have(
				"G, a function of the N values of f, has the type I on the copies",
				"cone_type(cone_copies(K, C, N), I, G)",
				By(typed, determined, ofF, At(cone_copies.ConeCopiesType, K, C, I, f, G, N)))
			bounds := arg.Have(
				"the coarse bound for the tap of F in the copies, with the values "+
					"of f on the copies, the sites of the context and b, and the radius 1",
				"cone_value(K, p, cone_tap(K, cone_copies(K, C, N), F, b)) ≤ "+
					"cone_rear_value(K, p, cone_copies(K, C, N), r) + "+
					"«added»(r) * log(&q) + "+
					"plane_width(«sites»(r)) * log(&2) ∨ "+
					"«rare»(N, G) ≠ ∅ ∧ "+
					"cone_value(K, p, cone_tap(K, cone_copies(K, C, N), F, b)) ≤ "+
					"cone_rear_value(K, p, cone_copies(K, C, N), &1) + "+
					"cone_rear_reference(cone_copies(K, C, N), &1) + "+
					"plane_width({λk:num. &0, b}) * log(&card(«rare»(N, G))) - "+
					"r * (log(&card(«all»(N))) - log(&card(«rare»(N, G)))) + "+
					"plane_width(«sites»(r)) * log(&2)",
				By(
					functional,
					context,
					At(cone_copies.ConeCopiesValue, K, ν, p, C, N),
					finitelyMany,
					nonempty,
					inPlane,
					reads,
					determined,
					ofF,
					keepsF,
					typeOfG,
					below,
					large,
					frame,
					At(
						ConeTapCoarseBound,
						K,
						ν,
						p,
						arg.TermAs[ConeContext[A]]("cone_copies(K, C, N)"),
						I,
						N,
						arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λi:num. λx:(num → num). f(«part»(i, x))"),
						F,
						G,
						Z,
						b,
						q,
						arg.TermAs[Set[Fun[Nat, Real]]]("«sites»(r)"),
						r,
						one)))

			// The width b adds is not negative.
			compared := arg.Have(
				"Z with the rear points of I at r is not empty, and lies in the finite set that holds b as well",
				"finite(Z ∪ {b} ∪ sector_rear_points(I, r)) ∧ "+
					"Z ∪ sector_rear_points(I, r) ⊆ Z ∪ {b} ∪ sector_rear_points(I, r) ∧ "+
					"Z ∪ sector_rear_points(I, r) ≠ ∅",
				SplitConjAll(
					Case(
						"Z, b and the rear points are finitely many",
						By(
							finitelyMany,
							finite_set.FiniteSing.At(b),
							plane_sector.SectorRearPointsFinite.At(I, r),
							finite_set.FiniteUnion.At(Z, single),
							finite_set.FiniteUnion.At(
								arg.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {b}"),
								arg.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, r)")))),
					Case(
						"the smaller set lies in the larger",
						BySets()),
					Case(
						"and Z is not empty",
						BySets(nonempty))))
			gain := arg.Have(
				"so the width that b adds is not negative",
				"&0 ≤ «added»(r)",
				ByArith(
					compared,
					At(
						tensor_mean_width.PlaneWidthMonotone,
						arg.TermAs[Set[Fun[Nat, Real]]]("Z ∪ sector_rear_points(I, r)"),
						arg.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {b} ∪ sector_rear_points(I, r)"))))

			arg.Show(
				"either bound is at most N times the value at r with the added width times H + ε, up to E(r)",
				bounds.SplitDisj(
					LeftHolds(
						"the first bound: the value of the copies at r and the added width times log q",
						Given(func(d *Argument, atRadius Fact) {
							d.Show(
								"the copies at r are worth no copy and N times the context, and log q is at most N·(H + ε) + log 2",
								ByArith(
									worth,
									atRadius,
									logBound,
									gain,
									functional,
									context,
									large,
									At(cone_copies.ConeCopiesRearValue, K, ν, p, C, r, N),
									real_order_ring.LessEqMulLeft.At(
										d.TermAs[Real]("«added»(r)"),
										d.TermAs[Real]("log(&q)"),
										d.TermAs[Real]("&N * (cone_entropy(C, f) + ε) + log(&2)"))))
						})),
					RightHolds(
						"the second bound: the assignments with G = 0 are few, and past ρ they pay for it",
						Given(func(d *Argument, atOne Fact) {
							second := d.Conjuncts(
								atOne,
								"some assignment has G = 0",
								"and the tap is below the bound at the radius 1")
							someRare, secondBound := second[0], second[1]
							count := d.TermAs[Real]("&N")
							inContext := d.Have(
								"the second bound in terms of the context: at the radius 1 the copies "+
									"are worth no copy and N times the context, in value and in reference",
								"&N * cone_value(K, p, cone_tap(K, C, f, b)) ≤ "+
									"cone_rear_value(K, p, cone_copies(K, C, 0), &1) + "+
									"&N * cone_rear_value(K, p, C, &1) + "+
									"&N * cone_rear_reference(C, &1) + "+
									"plane_width({λk:num. &0, b}) * log(&card(«rare»(N, G))) - "+
									"r * (log(&card(«all»(N))) - log(&card(«rare»(N, G)))) + "+
									"plane_width(«sites»(r)) * log(&2)",
								ByArith(
									worth,
									secondBound,
									functional,
									context,
									At(cone_copies.ConeCopiesRearValue, K, ν, p, C, one, N),
									At(cone_copies.ConeCopiesRearReference, K, C, N, one)))
							rareInside := d.Have(
								"the assignments with G = 0 are assignments of the copies",
								"«rare»(N, G) ⊆ «all»(N)",
								BySets())
							counts := d.Have(
								"in logarithm all the assignments count N times those of the "+
									"context, and those with G = 0 count less, by c·N at least",
								"log(&card(«all»(N))) = &N * log(&card(cone_assignments(C))) ∧ "+
									"log(&card(«rare»(N, G))) ≤ log(&card(«all»(N))) ∧ "+
									"c * &N ≤ log(&card(«all»(N))) - log(&card(«rare»(N, G)))",
								By(
									inhabited,
									rareInside,
									someRare,
									share,
									At(shares, K, C, N, d.TermAs[Set[Fun[Nat, Nat]]]("«rare»(N, G)"), c)))
							pay := d.Have(
								"so the two terms with their count are at most N times the first at the context, less r·c",
								"plane_width({λk:num. &0, b}) * log(&card(«rare»(N, G))) - "+
									"r * (log(&card(«all»(N))) - log(&card(«rare»(N, G)))) ≤ "+
									"&N * (plane_width({λk:num. &0, b}) * log(&card(cone_assignments(C))) - r * c)",
								ByArith(
									counts,
									pairWidth,
									large,
									real_order_ring.LessEqMulLeft.At(
										d.TermAs[Real]("plane_width({λk:num. &0, b})"),
										d.TermAs[Real]("log(&card(«rare»(N, G)))"),
										d.TermAs[Real]("log(&card(«all»(N)))")),
									real_order_ring.LessEqMulLeft.At(
										r,
										d.TermAs[Real]("c * &N"),
										d.TermAs[Real]("log(&card(«all»(N))) - log(&card(«rare»(N, G)))"))))
							far := d.Have(
								"past ρ the fall c·r is above the excess",
								"&N * «excess» ≤ &N * (c * r)",
								ByArith(
									cPositive,
									radius,
									beyond,
									real_order_ring.LessEqMulLeft.At(c, ρ, r),
									real_order_ring.LessEqMulLeft.At(count, d.TermAs[Real]("«excess»"), d.TermAs[Real]("c * r"))))
							limit := d.Have(
								"the cone value of the context is below its value at r",
								"&N * cone_value(K, p, C) ≤ &N * cone_rear_value(K, p, C, r)",
								ByArith(
									functional,
									context,
									large,
									cone_value.ConeValueLimit.At(K, ν, p, C),
									real_order_ring.LessEqMulLeft.At(
										count,
										d.TermAs[Real]("cone_value(K, p, C)"),
										d.TermAs[Real]("cone_rear_value(K, p, C, r)"))))
							atContext := d.Have(
								"which leaves N times the value of the context at r, "+
									"beside the value of no copy and the width of the sites",
								"&N * cone_value(K, p, cone_tap(K, C, f, b)) ≤ "+
									"&N * cone_rear_value(K, p, C, r) + "+
									"cone_rear_value(K, p, cone_copies(K, C, 0), &1) + "+
									"plane_width(«sites»(r)) * log(&2)",
								ByArith(inContext, pay, far, limit))
							slack := d.Have(
								"the term of the entropy and the error at b are not negative",
								"&0 ≤ &N * («added»(r) * (cone_entropy(C, f) + ε)) ∧ &0 ≤ «added»(r) * log(&2)",
								ByArith(
									gain,
									εPositive,
									inhabited,
									At(cone_copies.ConeEntropyNonneg, C, f),
									real_exp_log.LogNonneg.At(d.TermAs[Real]("&2")),
									real_order_ring.LessEqMulLeft.At(
										d.TermAs[Real]("«added»(r)"),
										d.TermAs[Real]("&0"),
										d.TermAs[Real]("cone_entropy(C, f) + ε")),
									real_order_ring.LessEqMulLeft.At(
										count,
										d.TermAs[Real]("&0"),
										d.TermAs[Real]("«added»(r) * (cone_entropy(C, f) + ε)")),
									real_order_ring.LessEqMulLeft.At(
										d.TermAs[Real]("«added»(r)"),
										d.TermAs[Real]("&0"),
										d.TermAs[Real]("log(&2)"))))
							d.Show(
								"and the rest lies inside E(r)",
								ByArith(atContext, slack))
						}))))
		})
	}),
})}

// ConeTapBound — one more tap of f at b raises the cone value by at most the width b adds to Z in I
// times the entropy of f. Fix ε > 0. Past a radius ρ, N copies
// of the tapped context are worth at most N times the value of the context at the radius r plus
// the width b adds beside the rear points of I at r times the entropy and ε, up to an error E(r)
// that does not grow with N (ConeTapCopiesBound). So the multiples of the excess of the tapped cone
// value over that bound stay below E(r), and the excess is not positive
// (real_archimedean.NonposOfBoundedMultiples). As r grows the value at the radius tends to the
// cone value (cone_value.ConeValueLimit) and the width added tends to the width added in I
// (plane_sector.RearWidthIncreaseLimit), so the bound holds in the limit; and it holds for every ε > 0, which
// leaves the entropy alone.
var ConeTapBound = coneTapBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapBound",
	Key:  "prop_576cf5d6762bb0b",
	Reading: "In a context with explicit taps of a value f of type I at a finite nonempty set Z " +
		"of sites, one more tap of f at a site b raises the cone value by at most the increase of " +
		"the width in I from Z to Z with b, times the entropy of f. The increase of the width is not " +
		"assumed nonnegative. That the tap does not lower the cone value is cone_tap.ConeTapMonotone.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"fst(I) < snd(I)",
			"cone_type(C, I, f)",
			"finite(Z)",
			"Z ≠ ∅",
			"∀a:(num → real). a ∈ Z ⇒ cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, cone_tap(K, C, f, b)) ≤ " +
			"cone_value(K, p, C) + «added» * cone_entropy(C, f)",
		Abbrev: Abbrev{
			// The width b adds to Z in I.
			{Name: "added", Text: "sector_width(I, Z ∪ {b}) - sector_width(I, Z)"},
			// The width b adds to Z beside the rear points of I at the radius r.
			{Name: "addedAt", Text: "λr:real. " +
				"    plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - plane_width(Z ∪ sector_rear_points(I, r))"},
			// The bound at the radius r with the slack ε: the value of the context at r plus the entropy
			// and ε times the width added there.
			{Name: "boundAt", Text: "λr ε:real. " +
				"    cone_rear_value(K, p, C, r) + (cone_entropy(C, f) + ε) * «addedAt»(r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		b *Arrow[Nat, Real],
		functional, context, ordered, typed, finite, nonempty, taps, inPlane Fact,
	) {
		tapped := a.TermAs[Real]("cone_value(K, p, cone_tap(K, C, f, b))")
		valueLimit := a.Have(
			"the value of the context at the radius r tends to its cone value",
			"(λr:real. cone_rear_value(K, p, C, r)) ⟶ cone_value(K, p, C) (at +∞)",
			By(functional, context, At(cone_value.ConeValueLimit, K, ν, p, C)))
		widthLimit := a.Have(
			"the width b adds to Z beside the rear points of I at r tends to the width it adds in I",
			"«addedAt» ⟶ «added» (at +∞)",
			By(ordered, finite, nonempty, At(plane_sector.RearWidthIncreaseLimit, I, Z, b)))
		slack := a.Have(
			"for every ε > 0 the tap raises the cone value by at "+
				"most the width b adds in I times the entropy and ε",
			Statement{
				Binders:    "∀ε:real.",
				Hypotheses: []string{"&0 < ε"},
				Conclusion: "cone_value(K, p, cone_tap(K, C, f, b)) ≤ " +
					"cone_value(K, p, C) + (cone_entropy(C, f) + ε) * «added»",
			},
			Derive(func(d *Argument) {
				ε := d.FixAs[Real]("ε")
				positive := d.Assume()
				ρ, _, copies := d.Unpack2As[Real, Fun[Real, Real]](
					GroupPremises(
						functional,
						context,
						typed,
						finite,
						nonempty,
						taps,
						inPlane,
						positive,
						At(ConeTapCopiesBound, K, ν, p, C, I, f, Z, b, ε)),
					"ρ",
					"E")
				atRadius := d.Have(
					"past the radius ρ the tapped cone value is at most the value at "+
						"the radius r plus the width b adds there times the entropy and ε",
					"∀r:real. ρ < r ⇒ cone_value(K, p, cone_tap(K, C, f, b)) ≤ «boundAt»(r, ε)",
					Derive(func(e *Argument) {
						r := e.FixAs[Real]("r")
						beyond := e.Assume()
						excess := e.TermAs[Real]("cone_value(K, p, cone_tap(K, C, f, b)) - «boundAt»(r, ε)")
						multiples := e.Have(
							"every multiple of the excess over that bound is at most E(r), the copies' error",
							"∀n:num. 1 ≤ n ⇒ &n * (cone_value(K, p, cone_tap(K, C, f, b)) - «boundAt»(r, ε)) ≤ E(r)",
							Derive(func(g *Argument) {
								n := g.FixAs[Nat]("n")
								atLeastOne := g.Assume()
								g.Show(
									"n copies of the tapped context against n times the bound",
									ByArith(atLeastOne, beyond, copies.At(r, n)))
							}))
						e.Show(
							"an excess with bounded multiples is not positive",
							ByArith(multiples, At(real_archimedean.NonposOfBoundedMultiples, excess, e.TermAs[Real]("E(r)"))))
					}))
				added := d.TermAs[Fun[Real, Real]]("«addedAt»")
				increase := d.TermAs[Real]("«added»")
				rate := d.TermAs[Real]("cone_entropy(C, f) + ε")
				bound := d.Have(
					"as r grows that bound tends to the cone value plus the width b adds in I times the entropy and ε",
					"(λr:real. «boundAt»(r, ε)) ⟶ cone_value(K, p, C) + (cone_entropy(C, f) + ε) * «added» (at +∞)",
					By(
						valueLimit,
						widthLimit,
						At(real_function_limits.LimitAtPosInfinityScale, added, increase, rate),
						At(
							real_function_limits.LimitAtPosInfinityAdd,
							d.TermAs[Fun[Real, Real]]("λr:real. cone_rear_value(K, p, C, r)"),
							d.TermAs[Fun[Real, Real]]("λr:real. (cone_entropy(C, f) + ε) * «addedAt»(r)"),
							d.TermAs[Real]("cone_value(K, p, C)"),
							d.TermAs[Real]("(cone_entropy(C, f) + ε) * «added»"))))
				d.Show(
					"a bound that holds past ρ holds for the limits",
					By(
						atRadius,
						bound,
						At(real_function_limits.LimitAtPosInfinityConst, tapped),
						At(
							real_function_limits.LimitAtPosInfinityLessEq,
							d.TermAs[Fun[Real, Real]]("λr:real. cone_value(K, p, cone_tap(K, C, f, b))"),
							d.TermAs[Fun[Real, Real]]("λr:real. «boundAt»(r, ε)"),
							ρ,
							tapped,
							d.TermAs[Real]("cone_value(K, p, C) + (cone_entropy(C, f) + ε) * «added»"))))
			}))
		shrinking := a.Have(
			"where b adds no width in I, the bound at ε = 1 already gives the bound with the entropy alone",
			Statement{
				Hypotheses: []string{"«added» ≤ &0"},
				Conclusion: "cone_value(K, p, cone_tap(K, C, f, b)) ≤ " +
					"cone_value(K, p, C) + «added» * cone_entropy(C, f)",
			},
			ByArith(slack.At(a.TermAs[Real]("&1"))))
		growing := a.Have(
			"where b adds width in I, ε = gap / (2 · width added) gives "+
				"gap ≤ gap / 2, gap being the excess over the bound sought",
			Statement{
				Hypotheses: []string{"&0 < «added»"},
				Conclusion: "cone_value(K, p, cone_tap(K, C, f, b)) ≤ " +
					"cone_value(K, p, C) + «added» * cone_entropy(C, f)",
			},
			ByArith(
				slack.At(
					a.TermAs[Real](
						"(cone_value(K, p, cone_tap(K, C, f, b)) - "+
							"    (cone_value(K, p, C) + «added» * cone_entropy(C, f))) / "+
							"(&2 * «added»)"))))
		a.Show(
			"either way the tap raises the cone value by at most the width b adds in I times the entropy",
			ByArith(shrinking, growing))
	}),
})}
