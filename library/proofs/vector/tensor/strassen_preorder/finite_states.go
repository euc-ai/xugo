// finite_states.go — on a finite part S of the carrier, a normalized state:
// the comparisons between natural combinations of the points of S with
// bounded coefficients form a finite system of rows, which has a real
// solution, and the solution evaluated on single points and on pairs is a
// state on S.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteNormalizedState — on a finite part S of the carrier holding 0 and
// u, under a relation r that holds at zero, adds, absorbs no copies of u,
// and puts every x ∈ S between 0 and K(x) copies of u, some f vanishes at
// 0, is 1 at u, lies between 0 and K, and is additive and monotone on S.
// The comparisons r(Σ F(x)·x, Σ G(x)·x) with coefficients at most N have a
// real solution f; evaluated at single points it gives the bounds and
// monotonicity, and at x + y against x and y it gives additivity.
var FiniteNormalizedState = finiteNormalizedStateThm{family.Add(registry.ProofEntry{
	Name: "FiniteNormalizedState",
	Key:  "prop_2c8cea8676fa3b1e",
	Build: family.Sections(Statement{
		Binders: "∀M:set(A). ∀a:(A → A → A). ∀z u:A. ∀S:set(A). ∀r:(A → A → bool). ∀K:(A → num).",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"u ∈ M",
			"finite(S)",
			"S ⊆ M",
			"u ∈ S",
			"z ∈ S",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"∀h:A. ∀k:num. h ∈ M ∧ 0 < k ⇒ ¬r(a(«times»(k, u), h), h)",
			"∀x:A. x ∈ S ⇒ r(z, x) ∧ r(x, «times»(K(x), u)) ∧ r(x, x)",
		},
		Conclusion: "∃f:(A → real). " +
			"    f(z) = &0 ∧ " +
			"    f(u) = &1 ∧ " +
			"    (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ real_of_num(K(x))) ∧ " +
			"    (∀x y:A. x ∈ S ∧ y ∈ S ∧ a(x, y) ∈ S ⇒ f(a(x, y)) = f(x) + f(y)) ∧ " +
			"    (∀x y:A. x ∈ S ∧ y ∈ S ∧ r(x, y) ⇒ f(x) ≤ f(y))",
		Abbrev: Abbrev{
			{Name: "times", Text: "λk:num. λx:A. monoid_pow(a, z, x, k)"},
			{Name: "element", Text: "λT:set(A). λF:(A → num). " +
				"    module_sum(a, z, T, λx:A. monoid_pow(a, z, x, F(x)))"},
			{Name: "value", Text: "λT:set(A). λF:(A → num). λg:(A → real). Σ_{x∈T} real_of_num(F(x)) * g(x)"},
			{Name: "bounded", Text: "λN:num. indexed_functions(S, λx:A. 0, λx:A. {j:num | j ≤ N})"},
			{Name: "basis", Text: "λx:A. λk:num. λt:A. COND(t = x, k, 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		offUnit := rowsOffUnit(ctx)
		insertUnit := foldWithUnit(ctx)
		evaluateUnit := evaluateWithUnit(ctx)
		withUnit := rowsWithUnit(ctx, offUnit, insertUnit, evaluateUnit)
		boundedRows := boundedVectorRows(ctx, withUnit)
		coordinates := boundedVectorCoordinates(ctx)
		basisBounded := boundedBasis(ctx, coordinates)
		addBounded := addBoundedVectors(ctx, coordinates)
		enlarge := enlargeVectorBound(ctx, coordinates)
		elementBasis := semiringBasis(ctx)
		addElements := addSemiringVectors(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			M *Expr[Set[A]],
			a *Arrow2[A, A, A],
			z, u *Expr[A],
			S *Expr[Set[A]],
			r *Arrow2[A, A, Bool],
			K *Arrow[A, Nat],
			monoid, uIn, finite, included, uInS, zInS, reflexiveZero, additive, unabsorbed, bounds Fact,
		) {
			zero := arg.TermAs[Nat]("0")
			one := arg.TermAs[Nat]("1")
			two := arg.TermAs[Nat]("2")
			boundSet := arg.TermAs[Set[Nat]]("insert(2, image(K, S))")
			boundSetFinite := arg.Have(
				"2 and the values of K on S form a finite set",
				"finite(insert(2, image(K, S)))",
				By(
					finite,
					finite_set.FiniteImage.At(K, S),
					finite_set.FiniteInsert.At(two, arg.TermAs[Set[Nat]]("image(K, S)"))))
			N, bounding := arg.ObtainAs[Nat](
				"so one N bounds them",
				"∃N:num. insert(2, image(K, S)) ⊆ 0 .. N",
				Named("N"),
				By(boundSetFinite, num_segment.FiniteIffBounded.At(boundSet)))
			twoBelow := arg.Have(
				"2 ≤ N",
				"2 ≤ N",
				BySets(bounding))
			oneBelow := arg.Have(
				"so 1 ≤ N",
				"1 ≤ N",
				ByArith(twoBelow))
			zeroBelow := arg.Have(
				"and 0 ≤ N",
				"0 ≤ N",
				ByArith())
			kBelow := arg.Have(
				"K(x) ≤ N on S",
				"∀x:A. x ∈ S ⇒ K(x) ≤ N",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					xInS := b.Assume()
					b.Show(
						"K(x) is one of the bounded values",
						BySets(xInS, bounding))
				}))
			f, solution := arg.UnpackAs[Fun[A, Real]](
				GroupPremises(
					monoid,
					uIn,
					finite,
					included,
					uInS,
					reflexiveZero,
					additive,
					unabsorbed,
					At(boundedRows, M, a, z, u, S, r, N)),
				"f")
			solved := arg.Conjuncts(
				solution,
				"f(u) = 1",
				"f vanishes off S",
				"f is monotone on the comparisons with coefficients at most N")
			multiples := arg.Have(
				"a comparison of multiples of two points of S carries over to f",
				Statement{
					Binders:    "∀x y:A. ∀i j:num.",
					Hypotheses: []string{"x ∈ S", "y ∈ S", "i ≤ N", "j ≤ N", "r(«times»(i, x), «times»(j, y))"},
					Conclusion: "real_of_num(i) * f(x) ≤ real_of_num(j) * f(y)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"x lies in S",
						"y lies in S",
						"i ≤ N",
						"j ≤ N",
						"r(i·x, j·y)")
					vectors := b.Have(
						"the coefficient vectors of i·x and j·y are bounded by N",
						"«basis»(x, i) ∈ «bounded»(N) ∧ «basis»(y, j) ∈ «bounded»(N)",
						By(
							given[0],
							given[1],
							given[2],
							given[3],
							At(basisBounded, S, x, i, N),
							At(basisBounded, S, y, j, N)))
					elements := b.Have(
						"they combine to i·x and j·y",
						"«element»(S, «basis»(x, i)) = «times»(i, x) ∧ «element»(S, «basis»(y, j)) = «times»(j, y)",
						By(
							monoid,
							finite,
							included,
							given[0],
							given[1],
							At(elementBasis, M, a, z, S, x, i),
							At(elementBasis, M, a, z, S, y, j)))
					values := b.Have(
						"and evaluate to i·f(x) and j·f(y)",
						"«value»(S, «basis»(x, i), f) = real_of_num(i) * f(x) ∧ "+
							"«value»(S, «basis»(y, j), f) = real_of_num(j) * f(y)",
						By(
							given[0],
							given[1],
							At(real_sum.RealOfNatDelta, S, x, i, f),
							At(real_sum.RealOfNatDelta, S, y, j, f)))
					b.Show(
						"f is monotone on the bounded comparison",
						By(
							given[4],
							vectors,
							elements,
							values,
							solved[2].At(
								b.TermAs[Fun[A, Nat]]("«basis»(x, i)"),
								b.TermAs[Fun[A, Nat]]("«basis»(y, j)"))))
				}))
			zeroInM := arg.Have(
				"zero lies in M",
				"z ∈ M",
				BySets(zInS, included))
			zeroCopies := arg.Have(
				"no copies and one copy of zero are zero",
				"«times»(0, z) = z ∧ «times»(1, z) = z",
				By(zeroInM, comm_monoid.MonoidPowDef, At(comm_monoid.PowOneOn.Read(monoid), z)))
			bothWays := arg.Have(
				"r(0, 0) compares no copy and one copy of zero both ways",
				"real_of_num(0) * f(z) ≤ real_of_num(1) * f(z) ∧ real_of_num(1) * f(z) ≤ real_of_num(0) * f(z)",
				By(
					reflexiveZero,
					zeroCopies,
					zInS,
					zeroBelow,
					oneBelow,
					multiples.At(z, z, zero, one),
					multiples.At(z, z, one, zero)))
			atZero := arg.Have(
				"so f(0) = 0",
				"f(z) = &0",
				ByArith(bothWays))
			arg.Take(f)
			arg.Show(
				"f is a normalized state on S",
				SplitConjAll(
					Case(
						"f(0) = 0",
						By(atZero)),
					Case(
						"f(u) = 1",
						By(solved[0])),
					Case(
						"0 ≤ f(x) ≤ K(x)",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							b.Cases(b.TermAs[Bool]("x ∈ S"))
							b.When(
								"on S, from 0 ≤ x ≤ K(x)·u",
								func(c *Argument, xInS Fact) {
									xBounds := c.Conjuncts(
										GroupPremises(xInS, bounds.At(x)),
										"r(0, x)",
										"r(x, K(x)·u)",
										"r(x, x)")
									xInM := c.Have(
										"x lies in M",
										"x ∈ M",
										BySets(xInS, included))
									oneCopy := c.Have(
										"one copy of x is x",
										"«times»(1, x) = x",
										By(xInM, At(comm_monoid.PowOneOn.Read(monoid), x)))
									nonnegative := c.Have(
										"f(x) ≥ 0, comparing no copy of 0 with one copy of x",
										"&0 ≤ f(x)",
										ByArith(
											xBounds[0],
											zeroCopies,
											oneCopy,
											zeroBelow,
											oneBelow,
											zInS,
											xInS,
											multiples.At(z, x, zero, one)))
									c.Show(
										"f(x) ≤ K(x)·f(u) = K(x)",
										ByArith(
											nonnegative,
											xBounds[1],
											oneCopy,
											oneBelow,
											uInS,
											xInS,
											solved[0],
											kBelow.At(x),
											multiples.At(x, u, one, K.Apply(x))))
								})
							b.Otherwise(
								"off S, f(x) = 0",
								func(c *Argument, notInS Fact) {
									c.Show(
										"f vanishes off S",
										ByArith(notInS, solved[1].At(x)))
								})
						})),
					Case(
						"f is additive on S",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							given := b.Conjuncts(
								b.Assume(),
								"x lies in S",
								"y lies in S",
								"x + y lies in S")
							sum := a.Apply(x, y)
							pairVector := b.TermAs[Fun[A, Nat]]("λt:A. COND(t = x, 1, 0) + COND(t = y, 1, 0)")
							sumVector := b.TermAs[Fun[A, Nat]]("«basis»(a(x, y), 1)")
							xVector := b.TermAs[Fun[A, Nat]]("«basis»(x, 1)")
							yVector := b.TermAs[Fun[A, Nat]]("«basis»(y, 1)")
							unitVectors := b.Have(
								"the unit vectors at x and y are bounded by 1",
								"«basis»(x, 1) ∈ «bounded»(1) ∧ «basis»(y, 1) ∈ «bounded»(1)",
								ByArith(given[0], given[1], At(basisBounded, S, x, one, one), At(basisBounded, S, y, one, one)))
							pairBounded := b.Have(
								"their sum is bounded by 2, hence by N",
								"(λt:A. COND(t = x, 1, 0) + COND(t = y, 1, 0)) ∈ «bounded»(N)",
								By(
									unitVectors,
									twoBelow,
									At(addBounded, S, one, one, xVector, yVector),
									At(enlarge, S, two, N, pairVector)))
							sumBounded := b.Have(
								"the unit vector at x + y is bounded by N",
								"«basis»(a(x, y), 1) ∈ «bounded»(N)",
								By(given[2], oneBelow, At(basisBounded, S, sum, one, N)))
							inM := b.Have(
								"x, y and x + y lie in M",
								"x ∈ M ∧ y ∈ M ∧ a(x, y) ∈ M",
								BySets(given[0], given[1], given[2], included))
							oneCopies := b.Have(
								"one copy of each is itself",
								"«times»(1, x) = x ∧ «times»(1, y) = y ∧ «times»(1, a(x, y)) = a(x, y)",
								By(
									inM,
									At(comm_monoid.PowOneOn.Read(monoid), x),
									At(comm_monoid.PowOneOn.Read(monoid), y),
									At(comm_monoid.PowOneOn.Read(monoid), sum)))
							elements := b.Have(
								"the two vectors combine to x + y",
								"«element»(S, λt:A. COND(t = x, 1, 0) + COND(t = y, 1, 0)) = a(x, y) ∧ "+
									"«element»(S, «basis»(a(x, y), 1)) = a(x, y)",
								By(
									monoid,
									finite,
									included,
									given[0],
									given[1],
									given[2],
									oneCopies,
									At(addElements, M, a, z, S, xVector, yVector),
									At(elementBasis, M, a, z, S, x, one),
									At(elementBasis, M, a, z, S, y, one),
									At(elementBasis, M, a, z, S, sum, one)))
							values := b.Have(
								"and evaluate to f(x) + f(y) and f(x + y)",
								"«value»(S, λt:A. COND(t = x, 1, 0) + COND(t = y, 1, 0), f) = f(x) + f(y) ∧ "+
									"«value»(S, «basis»(a(x, y), 1), f) = f(a(x, y))",
								ByArith(
									finite,
									given[0],
									given[1],
									given[2],
									At(real_sum.RealOfNatWeightsAdd, S, xVector, yVector, f),
									At(real_sum.RealOfNatDelta, S, x, one, f),
									At(real_sum.RealOfNatDelta, S, y, one, f),
									At(real_sum.RealOfNatDelta, S, sum, one, f)))
							reflexive := b.Have(
								"x + y is below itself",
								"r(a(x, y), a(x, y))",
								By(given[2], bounds.At(sum)))
							b.Show(
								"the two comparisons of x + y with itself give both inequalities",
								ByArith(
									reflexive,
									elements,
									values,
									pairBounded,
									sumBounded,
									solved[2].At(pairVector, sumVector),
									solved[2].At(sumVector, pairVector)))
						})),
					Case(
						"f is monotone on S",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							given := b.Conjuncts(
								b.Assume(),
								"x lies in S",
								"y lies in S",
								"r(x, y)")
							inM := b.Have(
								"x and y lie in M",
								"x ∈ M ∧ y ∈ M",
								BySets(given[0], given[1], included))
							oneCopies := b.Have(
								"one copy of x is x, and of y is y",
								"«times»(1, x) = x ∧ «times»(1, y) = y",
								By(inM, At(comm_monoid.PowOneOn.Read(monoid), x), At(comm_monoid.PowOneOn.Read(monoid), y)))
							b.Show(
								"compare one copy of x with one copy of y",
								ByArith(given[0], given[1], given[2], oneCopies, oneBelow, multiples.At(x, y, one, one)))
						}))))
		})
	}),
})}

// rowsOffUnit — finitely many comparisons
// L(e, u)·u + Σ_{x∈S} L(e, x)·x ≤ R(e, u)·u + Σ_{x∈S} R(e, x)·x, with u ∉ S,
// are satisfied by an f with f(u) = 1: enumerate S and the rows, solve the
// resulting finite system, and read the solution back on S.
func rowsOffUnit(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:set(A). " +
			"∀a:(A → A → A). " +
			"∀z u:A. " +
			"∀r:(A → A → bool). " +
			"∀S:set(A). " +
			"∀D:set(B). " +
			"∀L R:(B → A → num).",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"u ∈ M",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"∀h:A. ∀k:num. h ∈ M ∧ 0 < k ⇒ ¬r(a(«times»(k, u), h), h)",
			"finite(S)",
			"finite(D)",
			"S ⊆ M",
			"u ∉ S",
			"∀e:B. " +
				"    e ∈ D ⇒ " +
				"    r(a(«times»(L(e, u), u), «element»(S, L(e))), a(«times»(R(e, u), u), «element»(S, R(e))))",
		},
		Conclusion: "∃f:(A → real). " +
			"    f(u) = &1 ∧ " +
			"    (∀x:A. x ≠ u ∧ x ∉ S ⇒ f(x) = &0) ∧ " +
			"    (∀e:B. " +
			"        e ∈ D ⇒ " +
			"        «value»(S, L(e), f) + real_of_num(L(e, u)) ≤ «value»(S, R(e), f) + real_of_num(R(e, u)))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z, u *Expr[A],
		r *Arrow2[A, A, Bool],
		S *Expr[Set[A]],
		D *Expr[Set[B]],
		L, R *Arrow2[B, A, Nat],
		monoid, uIn, reflexiveZero, additive, unabsorbed, finiteS, finiteD, included, uOutside, rows Fact,
	) {
		indices := arg.TermAs[Set[Nat]]("{j:num | j < card(S)}")
		s, sEnumeration := arg.UnpackAs[Fun[Nat, A]](
			GroupPremises(finiteS, num_segment.FiniteEnumeration.At(S)), "s")
		sParts := arg.Conjuncts(
			sEnumeration,
			"s(j) lies in S for j < card(S)",
			"every point of S is some s(j)",
			"s is one-to-one below card(S)")
		_, dEnumeration := arg.UnpackAs[Fun[Nat, B]](
			GroupPremises(finiteD, num_segment.FiniteEnumeration.At(D)), "d")
		dParts := arg.Conjuncts(
			dEnumeration,
			"d(i) lies in D for i < card(D)",
			"every row of D is some d(i)",
			"d is one-to-one below card(D)")
		sImage := arg.Have(
			"s enumerates S",
			"image(s, {j:num | j < card(S)}) = S",
			BySets(sParts[0], sParts[1]))
		columnsIn := arg.Have(
			"each s(j) lies in M",
			"∀j:num. j < card(S) ⇒ s(j) ∈ M",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				isColumn := b.Assume()
				b.Show(
					"S lies in M",
					BySets(isColumn, sParts[0], included))
			}))
		asColumns := arg.Have(
			"a combination of the points of S is a combination of the s(j)",
			"∀F:(A → num). "+
				"    «element»(S, F) = module_sum(a, z, {j:num | j < card(S)}, λj:num. «times»(F(s(j)), s(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, Nat]]("F")
				termsIn := b.Have(
					"each term F(s(j))·s(j) lies in M",
					"∀j:num. j ∈ {j:num | j < card(S)} ⇒ «times»(F(s(j)), s(j)) ∈ M",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						isColumn := c.Assume()
						c.Show(
							"a multiple of s(j)",
							By(
								isColumn,
								columnsIn.At(j),
								At(comm_monoid.PowIn.Read(monoid), c.TermAs[A]("s(j)"), c.TermAs[Nat]("F(s(j))"))))
					}))
				b.Show(
					"sum over the image of s",
					By(
						sImage,
						sParts[2],
						termsIn,
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("card(S)")),
						At(
							finite_sum.ModuleSumImage.Read(monoid),
							indices,
							s,
							b.TermAs[Fun[A, A]]("λx:A. «times»(F(x), x)"))))
			}))
		enumeratedRows := arg.Have(
			"the rows, enumerated, compare combinations of u and the s(j)",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < card(D)"},
				Conclusion: "r(a(«times»(L(d(i), u), u), " +
					"        module_sum(a, z, {j:num | j < card(S)}, λj:num. «times»(L(d(i), s(j)), s(j)))), " +
					"    a(«times»(R(d(i), u), u), " +
					"        module_sum(a, z, {j:num | j < card(S)}, λj:num. «times»(R(d(i), s(j)), s(j)))))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				isRow := b.Assume()
				b.Show(
					"row d(i) of D",
					By(
						isRow,
						dParts[0].At(i),
						rows.At(b.TermAs[B]("d(i)")),
						asColumns.At(b.TermAs[Fun[A, Nat]]("L(d(i))")),
						asColumns.At(b.TermAs[Fun[A, Nat]]("R(d(i))"))))
			}))
		y, solution := arg.ObtainAs[Fun[Nat, Real]](
			"the finite system has a real solution y",
			"∃y:(num → real). ∀i:num. "+
				"    i < card(D) ⇒ "+
				"    Σ_{j<card(S)} (real_of_num(L(d(i), s(j))) - real_of_num(R(d(i), s(j)))) * y(j) ≤ "+
				"    real_of_num(R(d(i), u)) - real_of_num(L(d(i), u))",
			Named("y"),
			By(
				monoid,
				uIn,
				columnsIn,
				reflexiveZero,
				additive,
				unabsorbed,
				enumeratedRows,
				RowComparisonsFeasible.At(
					M,
					a,
					z,
					u,
					s,
					arg.TermAs[Nat]("card(D)"),
					arg.TermAs[Nat]("card(S)"),
					r,
					arg.TermAs[Fun[Nat, Nat]]("λi:num. L(d(i), u)"),
					arg.TermAs[Fun[Nat, Nat]]("λi:num. R(d(i), u)"),
					arg.TermAs[Fun2[Nat, Nat, Nat]]("λi j:num. L(d(i), s(j))"),
					arg.TermAs[Fun2[Nat, Nat, Nat]]("λi j:num. R(d(i), s(j))"))))
		f, fDefinition := arg.LetAs[Fun[A, Real]](
			"f",
			"λx:A. COND(x = u, &1, COND(x ∈ S, y(inverse_on({j:num | j < card(S)}, s, x)), &0))")
		atColumns := arg.Have(
			"f(s(j)) = y(j)",
			"∀j:num. j < card(S) ⇒ f(s(j)) = y(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				isColumn := b.Assume()
				inS := b.Have(
					"s(j) lies in S, so it is not u",
					"s(j) ∈ S ∧ s(j) ≠ u",
					BySets(isColumn, sParts[0], uOutside))
				inIndices := b.Have(
					"j is an index",
					"j ∈ {j:num | j < card(S)}",
					BySets(isColumn))
				b.Show(
					"s is inverted on its indices",
					By(inS, inIndices, fDefinition, sParts[2], functions.InverseOnLeft.At(indices, s, j)))
			}))
		valuesAsColumns := arg.Have(
			"an evaluation of f on S is the same evaluation of y on the indices",
			"∀F:(A → num). «value»(S, F, f) = Σ_{j<card(S)} real_of_num(F(s(j))) * y(j)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, Nat]]("F")
				term := b.TermAs[Fun[A, Real]]("λx:A. real_of_num(F(x)) * f(x)")
				overImage := b.Have(
					"sum over the image of s",
					"«value»(S, F, f) = Σ_{j<card(S)} real_of_num(F(s(j))) * f(s(j))",
					By(sImage, sParts[2], real_sum.Image.At(indices, s, term), functions.ComposeApply.At(term, s)))
				termwise := b.Have(
					"termwise f(s(j)) = y(j)",
					"∀j:num. j ∈ {j:num | j < card(S)} ⇒ real_of_num(F(s(j))) * f(s(j)) = real_of_num(F(s(j))) * y(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						isColumn := c.Have(
							"j < card(S)",
							"j < card(S)",
							BySets(c.Assume()))
						c.Show(
							"substitute y(j)",
							By(Normalized, isColumn, atColumns.At(j)))
					}))
				b.Show(
					"the sums agree",
					By(
						overImage,
						termwise,
						real_sum.Congruence.At(
							indices,
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_num(F(s(j))) * f(s(j))"),
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_num(F(s(j))) * y(j)"))))
			}))
		arg.Take(f)
		arg.Show(
			"f satisfies every row",
			SplitConjAll(
				Case(
					"f(u) = 1",
					By(fDefinition)),
				Case(
					"f vanishes off S and u",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						outside := b.Conjuncts(
							b.Assume(),
							"x is not u",
							"x is not in S")
						b.Show(
							"the definition of f",
							By(fDefinition, outside[0], outside[1]))
					})),
				Case(
					"f satisfies every row",
					Derive(func(b *Argument) {
						b.FixAs[B]("e")
						isRow := b.Assume()
						i, indexed := b.ObtainAs[Nat](
							"e is the row d(i)",
							"∃i:num. i < card(D) ∧ d(i) = e",
							Named("i"),
							BySets(isRow, dParts[1]))
						iParts := b.Conjuncts(
							indexed,
							"i < card(D)",
							"d(i) = e")
						b.Show(
							"the solution y on row i, rearranged",
							ByArith(
								valuesAsColumns.At(b.TermAs[Fun[A, Nat]]("L(e)")),
								valuesAsColumns.At(b.TermAs[Fun[A, Nat]]("R(e)")),
								iParts[0],
								iParts[1],
								solution.At(i),
								At(
									real_sum.WeightedDifferenceBound,
									b.TermAs[Nat]("card(S)"),
									b.TermAs[Real]("real_of_num(L(d(i), u))"),
									b.TermAs[Real]("real_of_num(R(d(i), u))"),
									b.TermAs[Fun[Nat, Real]]("λj:num. real_of_num(L(d(i), s(j)))"),
									b.TermAs[Fun[Nat, Real]]("λj:num. real_of_num(R(d(i), s(j)))"),
									y)))
					}))))
	})
}

// foldWithUnit — a combination over insert(u, T), with u ∉ T, splits off
// its u-term.
func foldWithUnit(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀M:set(A). ∀a:(A → A → A). ∀z u:A. ∀T:set(A). ∀F:(A → num).",
		Hypotheses: []string{"comm_monoid_on(M, a, z)", "u ∈ M", "finite(T)", "T ⊆ M", "u ∉ T"},
		Conclusion: "«element»(insert(u, T), F) = a(«times»(F(u), u), «element»(T, F))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z, u *Expr[A],
		T *Expr[Set[A]],
		F *Arrow[A, Nat],
		monoid, uIn, finite, included, uOutside Fact,
	) {
		termsIn := arg.Have(
			"each term F(x)·x lies in M",
			"∀x:A. x ∈ T ⇒ «times»(F(x), x) ∈ M",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xInT := b.Assume()
				xInM := b.Have(
					"x lies in M",
					"x ∈ M",
					BySets(xInT, included))
				b.Show(
					"a multiple of x",
					By(xInM, At(comm_monoid.PowIn.Read(monoid), x, F.Apply(x))))
			}))
		arg.Show(
			"insert the fresh index u",
			By(
				finite,
				uOutside,
				termsIn,
				uIn,
				At(comm_monoid.PowIn.Read(monoid), u, F.Apply(u)),
				At(finite_sum.ModuleSumInsert.Read(monoid), T, u, arg.TermAs[Fun[A, A]]("λx:A. «times»(F(x), x)"))))
	})
}

// evaluateWithUnit — with f(u) = 1 and u ∉ T, an evaluation over
// insert(u, T) is the evaluation over T plus F(u).
func evaluateWithUnit(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀T:set(A). ∀u:A. ∀F:(A → num). ∀f:(A → real).",
		Hypotheses: []string{"finite(T)", "u ∉ T", "f(u) = &1"},
		Conclusion: "«value»(insert(u, T), F, f) = «value»(T, F, f) + real_of_num(F(u))",
	}, func(
		arg *Argument,
		T *Expr[Set[A]],
		u *Expr[A],
		F *Arrow[A, Nat],
		f *Arrow[A, Real],
		finite, uOutside, unit Fact,
	) {
		insertion := arg.Have(
			"a sum over insert(x, s) adds the term at a fresh x",
			Statement{
				Binders:    "∀g:(A → real). ∀x:A. ∀s:set(A).",
				Hypotheses: []string{"finite(s)"},
				Conclusion: "sum(insert(x, s), g) = COND(x ∈ s, sum(s, g), g(x) + sum(s, g))",
			},
			By(real_sum.Clauses.Inst(TypeBinder.BindA[A](), TypeBinder.BindC[A]())))
		arg.Show(
			"insert the fresh index u",
			ByArith(
				Normalized,
				unit,
				finite,
				uOutside,
				insertion.At(arg.TermAs[Fun[A, Real]]("λx:A. real_of_num(F(x)) * f(x)"), u, T)))
	})
}

// rowsWithUnit — finitely many comparisons of combinations over S, with
// u ∈ S, are satisfied by an f with f(u) = 1 vanishing off S: split the
// u-term off each side and solve on S without u.
func rowsWithUnit(ctx *Script, offUnit, insertUnit, evaluateUnit *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:set(A). " +
			"∀a:(A → A → A). " +
			"∀z u:A. " +
			"∀r:(A → A → bool). " +
			"∀S:set(A). " +
			"∀D:set(B). " +
			"∀L R:(B → A → num).",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"u ∈ M",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"∀h:A. ∀k:num. h ∈ M ∧ 0 < k ⇒ ¬r(a(«times»(k, u), h), h)",
			"finite(S)",
			"finite(D)",
			"S ⊆ M",
			"u ∈ S",
			"∀e:B. e ∈ D ⇒ r(«element»(S, L(e)), «element»(S, R(e)))",
		},
		Conclusion: "∃f:(A → real). " +
			"    f(u) = &1 ∧ " +
			"    (∀x:A. x ∉ S ⇒ f(x) = &0) ∧ " +
			"    (∀e:B. e ∈ D ⇒ «value»(S, L(e), f) ≤ «value»(S, R(e), f))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z, u *Expr[A],
		r *Arrow2[A, A, Bool],
		S *Expr[Set[A]],
		D *Expr[Set[B]],
		L, R *Arrow2[B, A, Nat],
		monoid, uIn, reflexiveZero, additive, unabsorbed, finiteS, finiteD, included, uInS, rows Fact,
	) {
		T, tDefinition := arg.LetAs[Set[A]]("T", "delete(S, u)")
		tFacts := arg.Have(
			"T = S ∖ {u} lies in S and in M and misses u, and S = insert(u, T)",
			"T ⊆ S ∧ T ⊆ M ∧ u ∉ T ∧ insert(u, T) = S",
			BySets(tDefinition, included, uInS))
		tFinite := arg.Have(
			"T is finite",
			"finite(T)",
			By(tFacts, finiteS, finite_set.FiniteSubset.At(T, S)))
		splitElements := arg.Have(
			"a combination over S splits off its u-term",
			"∀F:(A → num). «element»(S, F) = a(«times»(F(u), u), «element»(T, F))",
			Derive(func(b *Argument) {
				F := b.FixAs[Fun[A, Nat]]("F")
				b.Show(
					"S is T with u inserted",
					By(monoid, uIn, tFinite, tFacts, At(insertUnit, M, a, z, u, T, F)))
			}))
		rowsOnT := arg.Have(
			"so the rows compare u-terms and combinations over T",
			Statement{
				Binders:    "∀e:B.",
				Hypotheses: []string{"e ∈ D"},
				Conclusion: "r(a(«times»(L(e, u), u), «element»(T, L(e))), " +
					"    a(«times»(R(e, u), u), «element»(T, R(e))))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				isRow := b.Assume()
				b.Show(
					"split both sides of row e",
					By(
						isRow,
						rows.At(e),
						splitElements.At(b.TermAs[Fun[A, Nat]]("L(e)")),
						splitElements.At(b.TermAs[Fun[A, Nat]]("R(e)"))))
			}))
		f, solution := arg.ObtainAs[Fun[A, Real]](
			"they are satisfied by an f with f(u) = 1",
			"∃f:(A → real). "+
				"    f(u) = &1 ∧ "+
				"    (∀x:A. x ≠ u ∧ x ∉ T ⇒ f(x) = &0) ∧ "+
				"    (∀e:B. "+
				"        e ∈ D ⇒ "+
				"        «value»(T, L(e), f) + real_of_num(L(e, u)) ≤ «value»(T, R(e), f) + real_of_num(R(e, u)))",
			Named("f"),
			By(
				monoid,
				uIn,
				reflexiveZero,
				additive,
				unabsorbed,
				tFinite,
				finiteD,
				tFacts,
				rowsOnT,
				At(offUnit, M, a, z, u, r, T, D, L, R)))
		solved := arg.Conjuncts(
			solution,
			"f(u) = 1",
			"f vanishes off T and u",
			"f satisfies the rows over T")
		splitValues := arg.Have(
			"an evaluation over S is the evaluation over T plus the u-coefficient",
			"∀F:(A → num). «value»(S, F, f) = «value»(T, F, f) + real_of_num(F(u))",
			Derive(func(b *Argument) {
				F := b.FixAs[Fun[A, Nat]]("F")
				b.Show(
					"S is T with u inserted, and f(u) = 1",
					By(tFacts, tFinite, solved[0], At(evaluateUnit, T, u, F, f)))
			}))
		arg.Take(f)
		arg.Show(
			"f satisfies every row over S",
			SplitConjAll(
				Case(
					"f(u) = 1",
					By(solved[0])),
				Case(
					"f vanishes off S",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						outside := b.Assume()
						b.Show(
							"off S means off T and not u",
							BySets(outside, tFacts, solved[1].At(x)))
					})),
				Case(
					"f satisfies every row",
					Derive(func(b *Argument) {
						e := b.FixAs[B]("e")
						isRow := b.Assume()
						b.Show(
							"split the evaluations of row e",
							By(
								isRow,
								solved[2].At(e),
								splitValues.At(b.TermAs[Fun[A, Nat]]("L(e)")),
								splitValues.At(b.TermAs[Fun[A, Nat]]("R(e)"))))
					}))))
	})
}

// boundedVectorRows — the comparisons between combinations over S with
// coefficients at most N are finitely many, so some f with f(u) = 1,
// vanishing off S, satisfies all of them.
func boundedVectorRows(ctx *Script, withUnit *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:set(A). ∀a:(A → A → A). ∀z u:A. ∀S:set(A). ∀r:(A → A → bool). ∀N:num.",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"u ∈ M",
			"finite(S)",
			"S ⊆ M",
			"u ∈ S",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"∀h:A. ∀k:num. h ∈ M ∧ 0 < k ⇒ ¬r(a(«times»(k, u), h), h)",
		},
		Conclusion: "∃f:(A → real). " +
			"    f(u) = &1 ∧ " +
			"    (∀x:A. x ∉ S ⇒ f(x) = &0) ∧ " +
			"    (∀F G:(A → num). " +
			"        F ∈ «bounded»(N) ∧ G ∈ «bounded»(N) ∧ r(«element»(S, F), «element»(S, G)) ⇒ " +
			"        «value»(S, F, f) ≤ «value»(S, G, f))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z, u *Expr[A],
		S *Expr[Set[A]],
		r *Arrow2[A, A, Bool],
		N *Expr[Nat],
		monoid, uIn, finiteS, included, uInS, reflexiveZero, additive, unabsorbed Fact,
	) {
		vectors := arg.TermAs[Set[Fun[A, Nat]]]("«bounded»(N)")
		pairsOfVectors := arg.TermAs[Set[Prod[Fun[A, Nat], Fun[A, Nat]]]](
			"set_cross(«bounded»(N), «bounded»(N))")
		D, dDefinition := arg.LetAs[Set[Prod[Fun[A, Nat], Fun[A, Nat]]]](
			"D",
			"{p:prod(A → num, A → num) | "+
				"    p ∈ set_cross(«bounded»(N), «bounded»(N)) ∧ r(«element»(S, fst(p)), «element»(S, snd(p)))}")
		vectorsFinite := arg.Have(
			"there are finitely many vectors on S with entries at most N",
			"finite(«bounded»(N))",
			By(
				finiteS,
				num_segment.FiniteBelow.At(N),
				indexed_functions.IndexedFunctionsFinite.At(
					S,
					arg.TermAs[Fun[A, Nat]]("λx:A. 0"),
					arg.TermAs[Fun[A, Set[Nat]]]("λx:A. {j:num | j ≤ N}"))))
		dPairs := arg.Have(
			"the comparable pairs are pairs of such vectors",
			"D ⊆ set_cross(«bounded»(N), «bounded»(N))",
			BySets(dDefinition))
		dFinite := arg.Have(
			"so there are finitely many comparable pairs",
			"finite(D)",
			By(
				vectorsFinite,
				finite_set.FiniteProduct.At(vectors, vectors),
				dPairs,
				finite_set.FiniteSubset.At(D, pairsOfVectors)))
		dRows := arg.Have(
			"each pair of D is a comparison",
			"∀p:prod(A → num, A → num). p ∈ D ⇒ r(«element»(S, fst(p)), «element»(S, snd(p)))",
			BySets(dDefinition))
		f, solution := arg.UnpackAs[Fun[A, Real]](
			GroupPremises(
				monoid,
				uIn,
				reflexiveZero,
				additive,
				unabsorbed,
				finiteS,
				dFinite,
				included,
				uInS,
				dRows,
				At(
					withUnit,
					M,
					a,
					z,
					u,
					r,
					S,
					D,
					arg.TermAs[Fun2[Prod[Fun[A, Nat], Fun[A, Nat]], A, Nat]]("λp:prod(A → num, A → num). fst(p)"),
					arg.TermAs[Fun2[Prod[Fun[A, Nat], Fun[A, Nat]], A, Nat]]("λp:prod(A → num, A → num). snd(p)"))),
			"f")
		solved := arg.Conjuncts(
			solution,
			"f(u) = 1",
			"f vanishes off S",
			"f satisfies every pair of D")
		arg.Take(f)
		arg.Show(
			"f satisfies every bounded comparison",
			SplitConjAll(
				Case(
					"f(u) = 1",
					By(solved[0])),
				Case(
					"f vanishes off S",
					By(solved[1])),
				Case(
					"f satisfies every bounded comparison",
					Derive(func(b *Argument) {
						F := b.FixAs[Fun[A, Nat]]("F")
						G := b.FixAs[Fun[A, Nat]]("G")
						given := b.Conjuncts(
							b.Assume(),
							"F is bounded by N",
							"G is bounded by N",
							"r(Σ F, Σ G)")
						inD := b.Have(
							"(F, G) is a pair of D",
							"(F, G) ∈ D",
							BySets(
								dDefinition,
								given[0],
								given[1],
								given[2],
								set_product.InCross.At(vectors, vectors, F, G),
								pairs.Fst.At(F, G),
								pairs.Snd.At(F, G)))
						b.Show(
							"f satisfies the pair (F, G)",
							By(b.Simplified(
								GroupPremises(inD, solved[2].At(b.Term("(F, G)"))),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd))))
					}))))
	})
}

// boundedVectorCoordinates — a vector lies in «bounded»(N) exactly when its
// entries on S are at most N and vanish off S.
func boundedVectorCoordinates(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀S:set(A). ∀N:num. ∀F:(A → num). "+
		"    F ∈ «bounded»(N) ⇔ (∀t:A. t ∈ S ⇒ F(t) ≤ N) ∧ (∀t:A. t ∉ S ⇒ F(t) = 0)", func(
		arg *Argument,
		S *Expr[Set[A]],
		N *Expr[Nat],
		F *Arrow[A, Nat],
	) {
		arg.Show(
			"read the indexed functions pointwise",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
	})
}

// boundedBasis — the vector with entry k ≤ N at one point x of S lies in
// «bounded»(N).
func boundedBasis(ctx *Script, coordinates *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(A). ∀x:A. ∀k N:num.",
		Hypotheses: []string{"x ∈ S", "k ≤ N"},
		Conclusion: "«basis»(x, k) ∈ «bounded»(N)",
	}, func(arg *Argument, S *Expr[Set[A]], x *Expr[A], k, N *Expr[Nat], xInS, kBelow Fact) {
		entries := arg.Have(
			"its entries are at most N on S and vanish off S",
			"(∀t:A. t ∈ S ⇒ COND(t = x, k, 0) ≤ N) ∧ (∀t:A. t ∉ S ⇒ COND(t = x, k, 0) = 0)",
			SplitConj(
				Case(
					"k at x and 0 elsewhere are at most N",
					Derive(func(b *Argument) {
						b.FixAs[A]("t")
						b.Assume()
						b.Cases(b.TermAs[Bool]("t = x"))
						b.When(
							"at x the entry is k",
							func(c *Argument, atX Fact) {
								c.Show(
									"k ≤ N",
									ByArith(kBelow, atX))
							})
						b.Otherwise(
							"elsewhere the entry is 0",
							func(c *Argument, notX Fact) {
								c.Show(
									"0 ≤ N",
									ByArith(notX))
							})
					})),
				Case(
					"off S the point is not x",
					Derive(func(b *Argument) {
						b.FixAs[A]("t")
						outside := b.Assume()
						notX := b.Have(
							"t is not x",
							"t ≠ x",
							BySets(xInS, outside))
						b.Show(
							"so its entry is 0",
							By(notX))
					}))))
		arg.Show(
			"so the vector is bounded",
			By(entries, At(coordinates, S, N, arg.TermAs[Fun[A, Nat]]("«basis»(x, k)"))))
	})
}

// addBoundedVectors — the sum of a vector bounded by m and one bounded by n
// is bounded by m + n.
func addBoundedVectors(ctx *Script, coordinates *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(A). ∀m n:num. ∀F G:(A → num).",
		Hypotheses: []string{"F ∈ «bounded»(m)", "G ∈ «bounded»(n)"},
		Conclusion: "(λt:A. F(t) + G(t)) ∈ «bounded»(m + n)",
	}, func(
		arg *Argument,
		S *Expr[Set[A]],
		m, n *Expr[Nat],
		F, G *Arrow[A, Nat],
		fBounded, gBounded Fact,
	) {
		fEntries := arg.Conjuncts(
			arg.Have(
				"F is at most m on S and vanishes off S",
				"(∀t:A. t ∈ S ⇒ F(t) ≤ m) ∧ (∀t:A. t ∉ S ⇒ F(t) = 0)",
				By(fBounded, At(coordinates, S, m, F))),
			"F is at most m on S",
			"F vanishes off S")
		gEntries := arg.Conjuncts(
			arg.Have(
				"G is at most n on S and vanishes off S",
				"(∀t:A. t ∈ S ⇒ G(t) ≤ n) ∧ (∀t:A. t ∉ S ⇒ G(t) = 0)",
				By(gBounded, At(coordinates, S, n, G))),
			"G is at most n on S",
			"G vanishes off S")
		entries := arg.Have(
			"the entries of the sum are at most m + n on S and vanish off S",
			"(∀t:A. t ∈ S ⇒ F(t) + G(t) ≤ m + n) ∧ (∀t:A. t ∉ S ⇒ F(t) + G(t) = 0)",
			SplitConj(
				Case(
					"add the bounds",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						inS := b.Assume()
						b.Show(
							"F(t) ≤ m and G(t) ≤ n",
							ByArith(inS, fEntries[0].At(t), gEntries[0].At(t)))
					})),
				Case(
					"both vanish off S",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						outside := b.Assume()
						b.Show(
							"F(t) = G(t) = 0",
							ByArith(outside, fEntries[1].At(t), gEntries[1].At(t)))
					}))))
		arg.Show(
			"so the sum is bounded by m + n",
			By(
				entries,
				At(
					coordinates,
					S,
					arg.TermAs[Nat]("m + n"),
					arg.TermAs[Fun[A, Nat]]("λt:A. F(t) + G(t)"))))
	})
}

// enlargeVectorBound — a vector bounded by m is bounded by any n ≥ m.
func enlargeVectorBound(ctx *Script, coordinates *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(A). ∀m n:num. ∀F:(A → num).",
		Hypotheses: []string{"F ∈ «bounded»(m)", "m ≤ n"},
		Conclusion: "F ∈ «bounded»(n)",
	}, func(arg *Argument, S *Expr[Set[A]], m, n *Expr[Nat], F *Arrow[A, Nat], bounded, mBelow Fact) {
		fEntries := arg.Conjuncts(
			arg.Have(
				"F is at most m on S and vanishes off S",
				"(∀t:A. t ∈ S ⇒ F(t) ≤ m) ∧ (∀t:A. t ∉ S ⇒ F(t) = 0)",
				By(bounded, At(coordinates, S, m, F))),
			"F is at most m on S",
			"F vanishes off S")
		entries := arg.Have(
			"its entries are at most n on S and vanish off S",
			"(∀t:A. t ∈ S ⇒ F(t) ≤ n) ∧ (∀t:A. t ∉ S ⇒ F(t) = 0)",
			SplitConj(
				Case(
					"F(t) ≤ m ≤ n",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						inS := b.Assume()
						b.Show(
							"chain the bounds",
							ByArith(inS, fEntries[0].At(t), mBelow))
					})),
				Case(
					"F vanishes off S",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						outside := b.Assume()
						b.Show(
							"as before",
							ByArith(outside, fEntries[1].At(t)))
					}))))
		arg.Show(
			"so F is bounded by n",
			By(entries, At(coordinates, S, n, F)))
	})
}

// semiringBasis — the combination over S of the vector with entry k at a
// point x of S, and 0 elsewhere, is k·x.
func semiringBasis(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀M:set(A). ∀a:(A → A → A). ∀z:A. ∀S:set(A). ∀x:A. ∀k:num.",
		Hypotheses: []string{"comm_monoid_on(M, a, z)", "finite(S)", "S ⊆ M", "x ∈ S"},
		Conclusion: "«element»(S, «basis»(x, k)) = «times»(k, x)",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z *Expr[A],
		S *Expr[Set[A]],
		x *Expr[A],
		k *Expr[Nat],
		monoid, finite, included, xInS Fact,
	) {
		termsIn := arg.Have(
			"each term lies in M",
			"∀t:A. t ∈ S ⇒ «times»(COND(t = x, k, 0), t) ∈ M",
			Derive(func(b *Argument) {
				t := b.FixAs[A]("t")
				tInS := b.Assume()
				tInM := b.Have(
					"t lies in M",
					"t ∈ M",
					BySets(tInS, included))
				b.Show(
					"a multiple of t",
					By(tInM, At(comm_monoid.PowIn.Read(monoid), t, b.TermAs[Nat]("COND(t = x, k, 0)"))))
			}))
		othersVanish := arg.Have(
			"every term but the one at x is zero",
			"∀t:A. t ∈ S ∧ t ≠ x ⇒ «times»(COND(t = x, k, 0), t) = z",
			Derive(func(b *Argument) {
				b.FixAs[A]("t")
				given := b.Conjuncts(
					b.Assume(),
					"t lies in S",
					"t is not x")
				b.Show(
					"no copies of t",
					By(Normalized, given[1], comm_monoid.MonoidPowDef))
			}))
		arg.Show(
			"the sum is its one term at x",
			By(
				finite,
				xInS,
				termsIn,
				othersVanish,
				At(
					finite_sum.ModuleSumAtOneIndex.Read(monoid),
					S,
					x,
					arg.TermAs[Fun[A, A]]("λt:A. «times»(COND(t = x, k, 0), t)"))))
	})
}

// addSemiringVectors — the combination of a sum of vectors is the sum of
// their combinations.
func addSemiringVectors(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀M:set(A). ∀a:(A → A → A). ∀z:A. ∀S:set(A). ∀F G:(A → num).",
		Hypotheses: []string{"comm_monoid_on(M, a, z)", "finite(S)", "S ⊆ M"},
		Conclusion: "«element»(S, λt:A. F(t) + G(t)) = a(«element»(S, F), «element»(S, G))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z *Expr[A],
		S *Expr[Set[A]],
		F, G *Arrow[A, Nat],
		monoid, finite, included Fact,
	) {
		termsIn := arg.Have(
			"the terms of both combinations lie in M",
			"∀t:A. t ∈ S ⇒ «times»(F(t), t) ∈ M ∧ «times»(G(t), t) ∈ M",
			Derive(func(b *Argument) {
				t := b.FixAs[A]("t")
				tInS := b.Assume()
				tInM := b.Have(
					"t lies in M",
					"t ∈ M",
					BySets(tInS, included))
				b.Show(
					"multiples of t",
					By(
						tInM,
						At(comm_monoid.PowIn.Read(monoid), t, F.Apply(t)),
						At(comm_monoid.PowIn.Read(monoid), t, G.Apply(t))))
			}))
		termwise := arg.Have(
			"termwise, (F(t) + G(t))·t = F(t)·t + G(t)·t",
			"∀t:A. t ∈ S ⇒ «times»(F(t) + G(t), t) = a(«times»(F(t), t), «times»(G(t), t))",
			Derive(func(b *Argument) {
				t := b.FixAs[A]("t")
				tInS := b.Assume()
				tInM := b.Have(
					"t lies in M",
					"t ∈ M",
					BySets(tInS, included))
				b.Show(
					"copies add",
					By(tInM, At(comm_monoid.PowAddOn.Read(monoid), t, F.Apply(t), G.Apply(t))))
			}))
		congruent := arg.Have(
			"so the combination of the sum is the sum of the termwise sums",
			"«element»(S, λt:A. F(t) + G(t)) = "+
				"module_sum(a, z, S, λt:A. a(«times»(F(t), t), «times»(G(t), t)))",
			By(
				termwise,
				finite_sum.ModuleSumCongruence.At(
					a,
					z,
					S,
					arg.TermAs[Fun[A, A]]("λt:A. «times»(F(t) + G(t), t)"),
					arg.TermAs[Fun[A, A]]("λt:A. a(«times»(F(t), t), «times»(G(t), t))"))))
		arg.Show(
			"and a sum of termwise sums splits",
			By(
				congruent,
				termsIn,
				finite,
				At(
					finite_sum.ModuleSumAdd.Read(monoid),
					S,
					arg.TermAs[Fun[A, A]]("λt:A. «times»(F(t), t)"),
					arg.TermAs[Fun[A, A]]("λt:A. «times»(G(t), t)"))))
	})
}
