package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedFunctionsDisjointUnion — over two disjoint index sets, an assignment
// on the union is the gluing of its restrictions to the two parts, and two
// assignments on the parts glue to an assignment on the union that restricts
// back to each of them: both read coordinatewise.
var IndexedFunctionsDisjointUnion = indexedFunctionsDisjointUnionThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsDisjointUnion",
	Key:  "prop_77bd7586d561a939",
	Build: family.Theorem(Statement{
		Binders: "∀S T:set(A). ∀X:(A → set(num)).",
		Hypotheses: []string{
			"disjoint(S, T)",
		},
		Conclusion: "(∀y:(A → num). " +
			"    y ∈ «assignments on S ∪ T» ⇒ " +
			"    normalize_on(S, 0, y) ∈ «assignments on S» ∧ " +
			"    normalize_on(T, 0, y) ∈ «assignments on T» ∧ " +
			"    (λi:A. COND(i ∈ S, normalize_on(S, 0, y, i), normalize_on(T, 0, y, i))) = y) ∧ " +
			"(∀f g:(A → num). " +
			"    f ∈ «assignments on S» ∧ g ∈ «assignments on T» ⇒ " +
			"    (λi:A. COND(i ∈ S, f(i), g(i))) ∈ «assignments on S ∪ T» ∧ " +
			"    normalize_on(S, 0, λi:A. COND(i ∈ S, f(i), g(i))) = f ∧ " +
			"    normalize_on(T, 0, λi:A. COND(i ∈ S, f(i), g(i))) = g)",
		Abbrev: Abbrev{
			{Name: "assignments on S", Text: "indexed_functions(S, λi:A. 0, X)"},
			{Name: "assignments on T", Text: "indexed_functions(T, λi:A. 0, X)"},
			{Name: "assignments on S ∪ T", Text: "indexed_functions(S ∪ T, λi:A. 0, X)"},
		},
	},
		func(a *Argument, S, T *Expr[Set[A]], X *Arrow2[A, Nat, Bool], disjointST Fact) {
			a.Show(
				"restriction and gluing are inverse between the two kinds of assignments",
				SplitConj(
					Case(
						"an assignment on S ∪ T restricts to assignments on S and on T that glue back to it",
						Derive(func(b *Argument) {
							b.FixAs[Fun[A, Nat]]("y")
							onUnion := b.Assume()
							b.Show(
								"read the restrictions and the gluing coordinatewise",
								Unfold(indexed_functions.IndexedFunctionsDef),
								Unfold(functions.NormalizeOnDef),
								BySets(onUnion))
						})),
					Case(
						"assignments on S and on T glue to one on S ∪ T that restricts back to them",
						Derive(func(b *Argument) {
							b.FixAs[Fun[A, Nat]]("f")
							b.FixAs[Fun[A, Nat]]("g")
							parts := b.Conjuncts(
								b.Assume(),
								"f is an assignment on S",
								"g is an assignment on T")
							b.Show(
								"read the gluing and its restrictions coordinatewise, S and T being disjoint",
								Unfold(indexed_functions.IndexedFunctionsDef),
								Unfold(functions.NormalizeOnDef),
								BySets(parts[0], parts[1], disjointST))
						}))))
		}),
})}

// AssignmentSumFactors — over two disjoint finite index sets with finitely many
// values at each point, summing a product of a function of the restriction to
// one part and a function of the restriction to the other is the product of the
// two sums: restriction is a bijection onto the pairs of assignments on the
// parts, and a sum over pairs of a product factors.
var AssignmentSumFactors = assignmentSumFactorsThm{family.Add(registry.ProofEntry{
	Name: "AssignmentSumFactors",
	Key:  "prop_887831b3c5bf4ffe",
	Build: family.Theorem(Statement{
		Binders: "∀S T:set(A). ∀X:(A → set(num)). ∀f g:((A → num) → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
			"disjoint(S, T)",
			"∀i:A. i ∈ S ∪ T ⇒ finite(X(i))",
		},
		Conclusion: "Σ_{y∈«assignments on S ∪ T»} f(normalize_on(S, 0, y)) * g(normalize_on(T, 0, y)) = " +
			"sum(«assignments on S», f) * sum(«assignments on T», g)",
		Abbrev: Abbrev{
			{Name: "assignments on S", Text: "indexed_functions(S, λi:A. 0, X)"},
			{Name: "assignments on T", Text: "indexed_functions(T, λi:A. 0, X)"},
			{Name: "assignments on S ∪ T", Text: "indexed_functions(S ∪ T, λi:A. 0, X)"},
		},
	},
		func(
			a *Argument,
			S, T *Expr[Set[A]],
			X *Arrow2[A, Nat, Bool],
			f, g *Arrow[Fun[A, Nat], Int],
			finiteS, finiteT, disjointST, finiteValues Fact,
		) {
			onS := a.TermAs[Set[Fun[A, Nat]]]("«assignments on S»")
			onT := a.TermAs[Set[Fun[A, Nat]]]("«assignments on T»")
			zero := a.TermAs[Fun[A, Nat]]("λi:A. 0")
			splitting := At(a.Ctx().AtTypeVars(IndexedFunctionsDisjointUnion, TypeBinder.BindA[A]()), S, T, X)
			restrictions := a.Have(
				"an assignment on S ∪ T restricts to a pair of assignments that glues back to it",
				Statement{
					Binders: "∀y:(A → num).",
					Hypotheses: []string{
						"y ∈ «assignments on S ∪ T»",
					},
					Conclusion: "(normalize_on(S, 0, y), normalize_on(T, 0, y)) ∈ " +
						"set_cross(«assignments on S», «assignments on T») ∧ " +
						"(λi:A. " +
						"    COND(i ∈ S, " +
						"        fst((normalize_on(S, 0, y), normalize_on(T, 0, y)), i), " +
						"        snd((normalize_on(S, 0, y), normalize_on(T, 0, y)), i))) = " +
						"y ∧ " +
						"f(fst((normalize_on(S, 0, y), normalize_on(T, 0, y)))) * " +
						"g(snd((normalize_on(S, 0, y), normalize_on(T, 0, y)))) = " +
						"f(normalize_on(S, 0, y)) * g(normalize_on(T, 0, y))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, Nat]]("y")
					onUnion := b.Assume()
					restrictedS := b.TermAs[Fun[A, Nat]]("normalize_on(S, 0, y)")
					restrictedT := b.TermAs[Fun[A, Nat]]("normalize_on(T, 0, y)")
					first := pairs.Fst.At(restrictedS, restrictedT)
					second := pairs.Snd.At(restrictedS, restrictedT)
					pair := b.Have(
						"the two restrictions are assignments on S and on T",
						"(normalize_on(S, 0, y), normalize_on(T, 0, y)) ∈ "+
							"set_cross(«assignments on S», «assignments on T»)",
						By(disjointST, onUnion, splitting, set_product.InCross.At(onS, onT, restrictedS, restrictedT)))
					glued := b.Have(
						"the components of the pair glue back to y",
						"(λi:A. "+
							"    COND(i ∈ S, "+
							"        fst((normalize_on(S, 0, y), normalize_on(T, 0, y)), i), "+
							"        snd((normalize_on(S, 0, y), normalize_on(T, 0, y)), i))) = "+
							"y",
						By(disjointST, onUnion, splitting, first, second))
					weight := b.Have(
						"the summand read at the pair is the summand at y",
						"f(fst((normalize_on(S, 0, y), normalize_on(T, 0, y)))) * "+
							"g(snd((normalize_on(S, 0, y), normalize_on(T, 0, y)))) = "+
							"f(normalize_on(S, 0, y)) * g(normalize_on(T, 0, y))",
						By(first, second))
					b.Show(
						"the three facts together",
						By(pair, glued, weight))
				}))
			gluings := a.Have(
				"a pair of assignments on S and on T glues to an assignment on S ∪ T restricting back to the pair",
				Statement{
					Binders: "∀p:prod(A → num, A → num).",
					Hypotheses: []string{
						"p ∈ set_cross(«assignments on S», «assignments on T»)",
					},
					Conclusion: "(λi:A. COND(i ∈ S, fst(p, i), snd(p, i))) ∈ «assignments on S ∪ T» ∧ " +
						"(normalize_on(S, 0, λi:A. COND(i ∈ S, fst(p, i), snd(p, i))), " +
						"    normalize_on(T, 0, λi:A. COND(i ∈ S, fst(p, i), snd(p, i)))) = " +
						"p",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[Fun[A, Nat], Fun[A, Nat]]]("p")
					inPairs := b.Assume()
					components := b.Have(
						"the components of p are assignments on S and on T",
						"fst(p) ∈ «assignments on S» ∧ snd(p) ∈ «assignments on T»",
						By(inPairs, set_product.InCrossProjections.At(onS, onT, p)))
					b.Show(
						"glue the components and restrict back",
						By(components, disjointST, splitting, pairs.PairEta.At(p)))
				}))
			reindexed := a.Have(
				"restriction is a bijection onto the pairs, so the sum is reindexed over them",
				"Σ_{y∈«assignments on S ∪ T»} f(normalize_on(S, 0, y)) * g(normalize_on(T, 0, y)) = "+
					"Σ_{p∈set_cross(«assignments on S», «assignments on T»)} f(fst(p)) * g(snd(p))",
				Unfold(int_sum.IntSumDef),
				By(
					restrictions,
					gluings,
					int_ring.MonoidalAdd,
					monoidal.Reindex.At(
						a.TermAs[Op[Int]]("int_add"),
						a.TermAs[Set[Fun[A, Nat]]]("«assignments on S ∪ T»"),
						a.TermAs[Set[Prod[Fun[A, Nat], Fun[A, Nat]]]]("set_cross(«assignments on S», «assignments on T»)"),
						a.TermAs[Fun[Fun[A, Nat], Int]](
							"λy:(A → num). f(normalize_on(S, 0, y)) * g(normalize_on(T, 0, y))"),
						a.TermAs[Fun[Prod[Fun[A, Nat], Fun[A, Nat]], Int]](
							"λp:prod(A → num, A → num). f(fst(p)) * g(snd(p))"),
						a.TermAs[Fun[Fun[A, Nat], Prod[Fun[A, Nat], Fun[A, Nat]]]](
							"λy:(A → num). (normalize_on(S, 0, y), normalize_on(T, 0, y))"),
						a.TermAs[Fun2[Prod[Fun[A, Nat], Fun[A, Nat]], A, Nat]](
							"λp:prod(A → num, A → num). λi:A. COND(i ∈ S, fst(p, i), snd(p, i))"))))
			finiteParts := a.Have(
				"the values at the points of S and of T form finite sets",
				"(∀i:A. i ∈ S ⇒ finite(X(i))) ∧ (∀i:A. i ∈ T ⇒ finite(X(i)))",
				BySets(finiteValues))
			finiteAssignments := a.Have(
				"so there are finitely many assignments on S and on T",
				"finite(«assignments on S») ∧ finite(«assignments on T»)",
				By(
					finiteParts,
					finiteS,
					finiteT,
					indexed_functions.IndexedFunctionsFinite.At(S, zero, X),
					indexed_functions.IndexedFunctionsFinite.At(T, zero, X)))
			a.Show(
				"a sum over pairs of a product of their components factors",
				By(finiteAssignments, reindexed, IntSumCrossProduct.At(onS, onT, f, g)))
		}),
})}

// AssignmentSumInsert — over a finite index set with a fresh point a added, the
// sum over assignments is the sum over the values at a of the sums over the
// assignments of the rest, with that value put at a.
var AssignmentSumInsert = assignmentSumInsertThm{family.Add(registry.ProofEntry{
	Name: "AssignmentSumInsert",
	Key:  "prop_fff183b40b93918b",
	Build: family.Theorem(Statement{
		Binders: "∀K:set(A). ∀a:A. ∀X:(A → set(num)). ∀F:((A → num) → int).",
		Hypotheses: []string{
			"finite(K)",
			"a ∉ K",
			"∀i:A. i ∈ insert(a, K) ⇒ finite(X(i))",
		},
		Conclusion: "sum(«assignments on insert(a, K)», F) = " +
			"Σ_{v∈X(a)} Σ_{y∈«assignments on K»} F(λi:A. COND(i = a, v, y(i)))",
		Abbrev: Abbrev{
			{Name: "assignments on K", Text: "indexed_functions(K, λi:A. 0, X)"},
			{Name: "assignments on insert(a, K)", Text: "indexed_functions(insert(a, K), λi:A. 0, X)"},
		},
	},
		func(
			arg *Argument,
			K *Expr[Set[A]],
			a *Expr[A],
			X *Arrow2[A, Nat, Bool],
			F *Arrow[Fun[A, Nat], Int],
			finiteK, fresh, finiteValues Fact,
		) {
			zero := arg.TermAs[Fun[A, Nat]]("λi:A. 0")
			addition := arg.TermAs[Op[Int]]("int_add")
			naught := arg.TermAs[Int]("0")
			onK := arg.TermAs[Set[Fun[A, Nat]]]("«assignments on K»")
			moduleForm := arg.Have(
				"in the commutative monoid of integers the sum splits off the coordinate at a",
				"module_sum(int_add, 0, «assignments on insert(a, K)», F) = "+
					"module_sum(int_add, "+
					"    0, "+
					"    X(a), "+
					"    λv:num. "+
					"        module_sum(int_add, 0, «assignments on K», λy:(A → num). F(λi:A. COND(i = a, v, y(i)))))",
				By(
					finiteK,
					fresh,
					finiteValues,
					finite_sum.ModuleSumIndexedFunctionsInsert.At(
						arg.TermAs[Set[Int]]("𝕌"),
						addition,
						naught,
						K,
						a,
						zero,
						X,
						F),
					comm_monoid.CommMonoidOnUniverse.At(addition, naught),
					int_ring.AddMonoid,
					set_basic.InUniv))
			finiteParts := arg.Have(
				"K and insert(a, K) are finite, with finitely many values at each point",
				"(∀i:A. i ∈ K ⇒ finite(X(i))) ∧ finite(insert(a, K)) ∧ finite(X(a))",
				BySets(finiteK, finiteValues, finite_set.FiniteInsert))
			finiteAssignments := arg.Have(
				"so there are finitely many assignments on K and on insert(a, K)",
				"finite(«assignments on K») ∧ finite(«assignments on insert(a, K)»)",
				By(
					finiteParts,
					finiteK,
					finiteValues,
					indexed_functions.IndexedFunctionsFinite.At(K, zero, X),
					indexed_functions.IndexedFunctionsFinite.At(arg.TermAs[Set[A]]("insert(a, K)"), zero, X)))
			inner := arg.Have(
				"for each value at a, the inner module sum is the integer sum",
				"∀v:num. "+
					"    module_sum(int_add, 0, «assignments on K», λy:(A → num). F(λi:A. COND(i = a, v, y(i)))) = "+
					"    Σ_{y∈«assignments on K»} F(λi:A. COND(i = a, v, y(i)))",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("v")
					sub.Show(
						"a module sum over the integers is the integer sum",
						By(
							finiteAssignments,
							int_sum.IntModuleSum.At(
								sub.TermAs[Fun[Fun[A, Nat], Int]]("λy:(A → num). F(λi:A. COND(i = a, v, y(i)))"),
								onK)))
				}))
			innerSums := arg.Have(
				"so the inner module sums, as functions of the value at a, are the integer sums",
				"(λv:num. "+
					"    module_sum(int_add, 0, «assignments on K», λy:(A → num). F(λi:A. COND(i = a, v, y(i))))) = "+
					"λv:num. Σ_{y∈«assignments on K»} F(λi:A. COND(i = a, v, y(i)))",
				By(inner))
			arg.Show(
				"read the outer module sums as integer sums too",
				By(
					moduleForm,
					finiteParts,
					finiteAssignments,
					innerSums,
					int_sum.IntModuleSum.At(F, arg.TermAs[Set[Fun[A, Nat]]]("«assignments on insert(a, K)»")),
					int_sum.IntModuleSum.At(
						arg.TermAs[Fun[Nat, Int]]("λv:num. Σ_{y∈«assignments on K»} F(λi:A. COND(i = a, v, y(i)))"),
						arg.TermAs[Set[Nat]]("X(a)"))))
		}),
})}

// AssignmentSumAtPivot — over a pivot added to two disjoint finite index sets,
// a sum over assignments whose terms factor, at each value of the pivot, into a
// coefficient and a function of the restriction to each part is the sum over
// the pivot's values of the coefficient times the two sums over the parts: the
// pivot's coordinate is split off, then the rest factors over the parts.
var AssignmentSumAtPivot = assignmentSumAtPivotThm{family.Add(registry.ProofEntry{
	Name: "AssignmentSumAtPivot",
	Key:  "prop_cbca84d2330f7089",
	Build: family.Theorem(Statement{
		Binders: "∀S T:set(A). " +
			"∀a:A. " +
			"∀X:(A → set(num)). " +
			"∀F:((A → num) → int). " +
			"∀C:(num → int). " +
			"∀f g:(num → (A → num) → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
			"disjoint(S, T)",
			"a ∉ S ∪ T",
			"∀i:A. i ∈ insert(a, S ∪ T) ⇒ finite(X(i))",
			"∀v:num. " +
				"    v ∈ X(a) ⇒ " +
				"    ∀y:(A → num). " +
				"        y ∈ «assignments on S ∪ T» ⇒ " +
				"        F(λi:A. COND(i = a, v, y(i))) = " +
				"        C(v) * f(v, normalize_on(S, 0, y)) * g(v, normalize_on(T, 0, y))",
		},
		Conclusion: "sum(indexed_functions(insert(a, S ∪ T), λi:A. 0, X), F) = " +
			"Σ_{v∈X(a)} C(v) * sum(«assignments on S», f(v)) * sum(«assignments on T», g(v))",
		Abbrev: Abbrev{
			{Name: "assignments on S", Text: "indexed_functions(S, λi:A. 0, X)"},
			{Name: "assignments on T", Text: "indexed_functions(T, λi:A. 0, X)"},
			{Name: "assignments on S ∪ T", Text: "indexed_functions(S ∪ T, λi:A. 0, X)"},
		},
	},
		func(
			arg *Argument,
			S, T *Expr[Set[A]],
			a *Expr[A],
			X *Arrow2[A, Nat, Bool],
			F *Arrow[Fun[A, Nat], Int],
			C *Arrow[Nat, Int],
			f, g *Arrow2[Nat, Fun[A, Nat], Int],
			finiteS, finiteT, disjointST, fresh, finiteValues, factorization Fact,
		) {
			union := arg.TermAs[Set[A]]("S ∪ T")
			onUnion := arg.TermAs[Set[Fun[A, Nat]]]("«assignments on S ∪ T»")
			finiteUnion := arg.Have(
				"S ∪ T is finite, with finitely many values at each point",
				"finite(S ∪ T) ∧ (∀i:A. i ∈ S ∪ T ⇒ finite(X(i)))",
				BySets(finiteS, finiteT, finiteValues, finite_set.FiniteUnionImp.At(S, T)))
			finiteAssignments := arg.Have(
				"so there are finitely many assignments on S ∪ T",
				"finite(«assignments on S ∪ T»)",
				By(
					finiteUnion,
					indexed_functions.IndexedFunctionsFinite.At(union, arg.TermAs[Fun[A, Nat]]("λi:A. 0"), X)))
			pivotSplit := arg.Have(
				"split off the coordinate at the pivot",
				"sum(indexed_functions(insert(a, S ∪ T), λi:A. 0, X), F) = "+
					"Σ_{v∈X(a)} Σ_{y∈«assignments on S ∪ T»} F(λi:A. COND(i = a, v, y(i)))",
				By(
					finiteUnion,
					fresh,
					finiteValues,
					At(arg.Ctx().AtTypeVars(AssignmentSumInsert, TypeBinder.BindA[A]()), union, a, X, F)))
			perValue := arg.Have(
				"at each value of the pivot the sum over S ∪ T factors over the two parts",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ X(a)",
					},
					Conclusion: "Σ_{y∈«assignments on S ∪ T»} F(λi:A. COND(i = a, v, y(i))) = " +
						"C(v) * sum(«assignments on S», f(v)) * sum(«assignments on T», g(v))",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					value := b.Assume()
					termwise := b.Have(
						"each term factors as the hypothesis says",
						Statement{
							Binders: "∀y:(A → num).",
							Hypotheses: []string{
								"y ∈ «assignments on S ∪ T»",
							},
							Conclusion: "F(λi:A. COND(i = a, v, y(i))) = " +
								"C(v) * (f(v, normalize_on(S, 0, y)) * g(v, normalize_on(T, 0, y)))",
						},
						Derive(func(c *Argument) {
							y := c.FixAs[Fun[A, Nat]]("y")
							member := c.Assume()
							c.Show(
								"regroup the factorization of the term",
								By(factorization.At(v, y), value, member, int_ring.MulAssoc))
						}))
					coefficient := b.Have(
						"C(v) comes out of the sum",
						"Σ_{y∈«assignments on S ∪ T»} F(λi:A. COND(i = a, v, y(i))) = "+
							"C(v) * Σ_{y∈«assignments on S ∪ T»} f(v, normalize_on(S, 0, y)) * g(v, normalize_on(T, 0, y))",
						By(
							termwise,
							finiteAssignments,
							int_sum.Congruence.At(
								onUnion,
								b.TermAs[Fun[Fun[A, Nat], Int]]("λy:(A → num). F(λi:A. COND(i = a, v, y(i)))"),
								b.TermAs[Fun[Fun[A, Nat], Int]](
									"λy:(A → num). C(v) * (f(v, normalize_on(S, 0, y)) * g(v, normalize_on(T, 0, y)))")),
							int_sum.ScalarLeft.At(
								C.Apply(v),
								onUnion,
								b.TermAs[Fun[Fun[A, Nat], Int]](
									"λy:(A → num). f(v, normalize_on(S, 0, y)) * g(v, normalize_on(T, 0, y))"))))
					b.Show(
						"the remaining sum factors over the disjoint parts",
						By(
							coefficient,
							finiteS,
							finiteT,
							disjointST,
							finiteUnion,
							At(
								b.Ctx().AtTypeVars(AssignmentSumFactors, TypeBinder.BindA[A]()),
								S,
								T,
								X,
								b.TermAs[Fun[Fun[A, Nat], Int]]("f(v)"),
								b.TermAs[Fun[Fun[A, Nat], Int]]("g(v)")),
							int_ring.MulAssoc.At(
								C.Apply(v),
								b.TermAs[Int]("sum(«assignments on S», f(v))"),
								b.TermAs[Int]("sum(«assignments on T», g(v))"))))
				}))
			arg.Show(
				"sum the factored terms over the values of the pivot",
				By(
					perValue,
					pivotSplit,
					int_sum.Congruence.At(
						arg.TermAs[Set[Nat]]("X(a)"),
						arg.TermAs[Fun[Nat, Int]]("λv:num. Σ_{y∈«assignments on S ∪ T»} F(λi:A. COND(i = a, v, y(i)))"),
						arg.TermAs[Fun[Nat, Int]](
							"λv:num. C(v) * sum(«assignments on S», f(v)) * sum(«assignments on T», g(v))"))))
		}),
})}

// BoundedAssignmentsCode — the assignments giving each point j of a finite set
// a value below 2^u(j) are listed without repetition by the numbers below
// 2^Σu: there are exactly that many of them.
var BoundedAssignmentsCode = boundedAssignmentsCodeThm{family.Add(registry.ProofEntry{
	Name: "BoundedAssignmentsCode",
	Key:  "prop_6d32755804bfaaad",
	Build: family.Theorem(Statement{
		Binders: "∀D:set(A). ∀u:(A → num).",
		Hypotheses: []string{
			"finite(D)",
		},
		Conclusion: "∃d:(num → A → num). " +
			"    (∀q:num. q ∈ «codes» ⇒ d(q) ∈ «bounded assignments») ∧ " +
			"    (∀a:(A → num). a ∈ «bounded assignments» ⇒ ∃q:num. q ∈ «codes» ∧ d(q) = a) ∧ " +
			"    injective_on(«codes», d)",
		Abbrev: Abbrev{
			{Name: "codes", Text: "{q:num | q < 2 ^ sum(D, u)}"},
			{Name: "bounded assignments", Text: "indexed_functions(D, λj:A. 0, λj:A. {v:num | v < 2 ^ u(j)})"},
		},
	},
		func(a *Argument, D *Expr[Set[A]], u *Arrow[A, Nat], finite Fact) {
			assignments := a.TermAs[Set[Fun[A, Nat]]]("«bounded assignments»")
			count := a.TermAs[Nat]("2 ^ sum(D, u)")
			size := a.Have(
				"there are 2^Σu bounded assignments",
				"has_size(«bounded assignments», 2 ^ sum(D, u))",
				By(finite, BoundedAssignmentsSize.At(D, u)))
			counted := a.Have(
				"so they form a finite set of that cardinality",
				"finite(«bounded assignments») ∧ card(«bounded assignments») = 2 ^ sum(D, u)",
				By(size, cardinality.HasSizeDef.At(assignments, count)))
			a.Show(
				"a finite set is in bijection with the numbers below its cardinality",
				By(
					counted,
					cardinality.CardEqBijection.At(a.TermAs[Set[Nat]]("«codes»"), assignments),
					num_segment.FiniteBelowStrict.At(count),
					num_segment.CardBelowStrict.At(count)))
		}),
})}

// PackedTripleCode — the triples of numbers below 2^a, 2^b and 2^c are listed
// without repetition by the numbers below 2^(a + b + c): there are exactly that
// many of them.
var PackedTripleCode = packedTripleCodeThm{family.Add(registry.ProofEntry{
	Name: "PackedTripleCode",
	Key:  "prop_327d9cb5dee1abb3",
	Build: family.Theorem(Statement{
		Binders: "∀a b c:num.",
		Conclusion: "∃d:(num → prod(num, prod(num, num))). " +
			"    (∀i:num. i ∈ «codes» ⇒ d(i) ∈ «triples») ∧ " +
			"    (∀t:prod(num, prod(num, num)). t ∈ «triples» ⇒ ∃i:num. i ∈ «codes» ∧ d(i) = t) ∧ " +
			"    injective_on(«codes», d)",
		Abbrev: Abbrev{
			{Name: "codes", Text: "{i:num | i < 2 ^ (a + b + c)}"},
			{Name: "triples", Text: "set_cross({i:num | i < 2 ^ a}, " +
				"    set_cross({j:num | j < 2 ^ b}, {k:num | k < 2 ^ c}))"},
		},
	},
		func(arg *Argument, a, b, c *Expr[Nat]) {
			two := arg.TermAs[Nat]("2")
			sideA := arg.TermAs[Nat]("2 ^ a")
			sideB := arg.TermAs[Nat]("2 ^ b")
			sideC := arg.TermAs[Nat]("2 ^ c")
			count := arg.TermAs[Nat]("2 ^ (a + b + c)")
			pairsBC := arg.Have(
				"there are 2^b · 2^c pairs of numbers below 2^b and 2^c",
				"has_size(set_cross({j:num | j < 2 ^ b}, {k:num | k < 2 ^ c}), 2 ^ b * 2 ^ c)",
				By(
					num_segment.HasSizeBelowStrict.At(sideB),
					num_segment.HasSizeBelowStrict.At(sideC),
					cardinality.HasSizeProduct.At(
						arg.TermAs[Set[Nat]]("{j:num | j < 2 ^ b}"),
						arg.TermAs[Set[Nat]]("{k:num | k < 2 ^ c}"),
						sideB,
						sideC)))
			exponents := arg.Have(
				"2^(a + b + c) is the product of the three powers",
				"2 ^ (a + b + c) = 2 ^ a * (2 ^ b * 2 ^ c)",
				By(
					nat_arith.PowAdd.At(two, arg.TermAs[Nat]("a + b"), c),
					nat_arith.PowAdd.At(two, a, b),
					nat_arith.MulAssoc.At(sideA, sideB, sideC)))
			triples := arg.Have(
				"so there are 2^(a + b + c) triples",
				"has_size(«triples», 2 ^ (a + b + c))",
				By(
					pairsBC,
					exponents,
					num_segment.HasSizeBelowStrict.At(sideA),
					cardinality.HasSizeProduct.At(
						arg.TermAs[Set[Nat]]("{i:num | i < 2 ^ a}"),
						arg.TermAs[Set[Prod[Nat, Nat]]]("set_cross({j:num | j < 2 ^ b}, {k:num | k < 2 ^ c})"),
						sideA,
						arg.TermAs[Nat]("2 ^ b * 2 ^ c"))))
			counted := arg.Have(
				"they form a finite set of that cardinality",
				"finite(«triples») ∧ card(«triples») = 2 ^ (a + b + c)",
				By(
					triples,
					cardinality.HasSizeDef.At(arg.TermAs[Set[Prod[Nat, Prod[Nat, Nat]]]]("«triples»"), count)))
			arg.Show(
				"a finite set is in bijection with the numbers below its cardinality",
				By(
					counted,
					num_segment.FiniteBelowStrict.At(count),
					num_segment.CardBelowStrict.At(count),
					cardinality.CardEqBijection.At(
						arg.TermAs[Set[Nat]]("«codes»"),
						arg.TermAs[Set[Prod[Nat, Prod[Nat, Nat]]]]("«triples»"))))
		}),
})}

// PackedTripleCodec — the codes below 2^(T + M + M) decode to the triples of
// numbers below 2^T, 2^M and 2^M, and encode back: a packed triple code D
// enumerates the triples one-to-one, and its inverse on the codes encodes.
var PackedTripleCodec = packedTripleCodecThm{family.Add(registry.ProofEntry{
	Name: "PackedTripleCodec",
	Key:  "prop_fa4e9cfeb9b5424e",
	Build: family.Theorem(Statement{
		Binders: "∀T M:num.",
		Conclusion: "∃D:(num → prod(num, prod(num, num))). ∃E:(prod(num, prod(num, num)) → num). " +
			"    (∀i:num. i ∈ «codes» ⇒ D(i) ∈ «triples» ∧ E(D(i)) = i) ∧ " +
			"    (∀j:prod(num, prod(num, num)). j ∈ «triples» ⇒ E(j) ∈ «codes» ∧ D(E(j)) = j)",
		Abbrev: Abbrev{
			{Name: "codes", Text: "{i:num | i < 2 ^ (T + M + M)}"},
			{Name: "triples", Text: "set_cross({t:num | t < 2 ^ T}, " +
				"    set_cross({d:num | d < 2 ^ M}, {e:num | e < 2 ^ M}))"},
		},
	},
		func(a *Argument, T, M *Expr[Nat]) {
			D, enumerates := a.UnpackAs[Fun[Nat, Prod[Nat, Prod[Nat, Nat]]]](PackedTripleCode.At(T, M, M), "D")
			codes := a.TermAs[Set[Nat]]("«codes»")
			a.Show(
				"D decodes, and its inverse on the codes encodes",
				Witness(D),
				Witness(a.TermAs[Fun[Prod[Nat, Prod[Nat, Nat]], Nat]](
					"λj:prod(num, prod(num, num)). inverse_on(«codes», D, j)")),
				SplitConj(
					Case(
						"a code decodes to a triple, whose encoding is the code again, D being one-to-one",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							code := b.Assume()
							b.Show(
								"the inverse of D on the codes undoes D",
								By(code, enumerates, functions.InverseOnLeft.At(codes, D, i)))
						})),
					Case(
						"a triple is the decoding of a code, so its encoding is a code decoding back to it",
						Derive(func(b *Argument) {
							j := b.FixAs[Prod[Nat, Prod[Nat, Nat]]]("j")
							triple := b.Assume()
							decoded := b.Have(
								"j is the decoding of some code",
								"j ∈ image(D, «codes»)",
								BySets(triple, enumerates))
							b.Show(
								"so the inverse of D picks such a code",
								By(decoded, functions.InverseOnIn.At(codes, D, j), functions.InverseOnRight.At(codes, D, j)))
						}))))
		}),
})}

// IndexedFunctionsRow — an assignment on the pairs of a set restricts, at a
// row i of the set, to an assignment on the set: its value at (i, j) lies in
// the range of (i, j).
var IndexedFunctionsRow = indexedFunctionsRowThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsRow",
	Key:  "prop_7e183fd32d06bc64",
	Build: family.Theorem(Statement{
		Binders: "∀D:set(num). ∀X:(prod(num, num) → set(num)). ∀p:(prod(num, num) → num). ∀i:num.",
		Hypotheses: []string{
			"p ∈ indexed_functions(set_cross(D, D), λu:prod(num, num). 0, X)",
			"i ∈ D",
		},
		Conclusion: "(λj:num. p((i, j))) ∈ indexed_functions(D, λj:num. 0, λj:num. X((i, j)))",
	},
		func(
			a *Argument,
			D *Expr[Set[Nat]],
			X *Arrow2[Prod[Nat, Nat], Nat, Bool],
			p *Arrow[Prod[Nat, Nat], Nat],
			i *Expr[Nat],
			onPairs, row Fact,
		) {
			a.Show(
				"read the row coordinatewise: (i, j) is a pair of the set exactly when j is in it",
				Unfold(indexed_functions.IndexedFunctionsDef),
				BySets(
					onPairs,
					row,
					At(set_product.InCross.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), D, D)))
		}),
})}

// IndexedFunctionsFromRows — assignments on a set, one for each row i, giving
// the value at j in the range of (i, j), assemble into an assignment on the
// pairs of the set.
var IndexedFunctionsFromRows = indexedFunctionsFromRowsThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsFromRows",
	Key:  "prop_474da3566f289ea9",
	Build: family.Theorem(Statement{
		Binders: "∀D:set(num). ∀X:(prod(num, num) → set(num)). ∀r:(num → num → num).",
		Hypotheses: []string{
			"∀i:num. i ∈ D ⇒ r(i) ∈ indexed_functions(D, λj:num. 0, λj:num. X((i, j)))",
		},
		Conclusion: "(λp:prod(num, num). COND(fst(p) ∈ D ∧ snd(p) ∈ D, r(fst(p), snd(p)), 0)) ∈ " +
			"indexed_functions(set_cross(D, D), λp:prod(num, num). 0, X)",
	},
		func(
			a *Argument,
			D *Expr[Set[Nat]],
			X *Arrow2[Prod[Nat, Nat], Nat, Bool],
			r *Arrow2[Nat, Nat, Nat],
			rows Fact,
		) {
			a.Show(
				"read the assembled assignment coordinatewise: a pair "+
					"lies in the grid exactly when both its ends lie in the set",
				Unfold(indexed_functions.IndexedFunctionsDef),
				BySets(
					rows,
					At(set_product.InCrossProjections.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), D, D),
					pairs.PairEta))
		}),
})}

// IndexedFunctionsMono — widening each carrier X(i) of an index i ∈ S to Y(i)
// widens the functions with values in the carriers: a value in X(i) lies in
// Y(i), and off S both sets ask the same default.
var IndexedFunctionsMono = indexedFunctionsMonoThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsMono",
	Key:  "prop_562bcee073f0a441",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀z:(A → B). ∀X Y:(A → set(B)).",
		Hypotheses: []string{
			"∀i:A. i ∈ S ⇒ X(i) ⊆ Y(i)",
		},
		Conclusion: "indexed_functions(S, z, X) ⊆ indexed_functions(S, z, Y)",
	},
		func(a *Argument, S *Expr[Set[A]], z *Arrow[A, B], X, Y *Arrow2[A, B, Bool], wider Fact) {
			widened := a.Have(
				"a function with values in the carriers X has values in the carriers Y",
				"∀f:(A → B). f ∈ indexed_functions(S, z, X) ⇒ f ∈ indexed_functions(S, z, Y)",
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[A, B]]("f")
					narrow := b.Assume()
					onS := b.Have(
						"at an index of S its value lies in Y",
						"∀i:A. i ∈ S ⇒ f(i) ∈ Y(i)",
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							index := c.Assume()
							value := c.Have(
								"its value lies in X(i)",
								"f(i) ∈ X(i)",
								By(index, narrow, indexed_functions.IndexedFunctionsCoordinate.At(S, z, X, i, f)))
							inside := c.Have(
								"X(i) lies inside Y(i)",
								"X(i) ⊆ Y(i)",
								By(wider.At(i), index))
							c.Show(
								"so it lies in Y(i)",
								BySets(inside, value))
						}))
					offS := b.Have(
						"off S it takes the default",
						"∀i:A. i ∉ S ⇒ f(i) = z(i)",
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							outside := c.Assume()
							c.Show(
								"as a function of the carriers X does",
								By(outside, narrow, indexed_functions.IndexedFunctionsInactive.At(S, z, X, i, f)))
						}))
					b.Show(
						"so f lies in the functions of the carriers Y",
						Unfold(indexed_functions.IndexedFunctionsDef),
						BySets(onS, offS))
				}))
			a.Show(
				"which is the inclusion",
				BySets(widened))
		}),
})}

// EqNormalizeOnIff — a function g that takes the value c off S agrees with f on
// S exactly when it is f normalized to c off S: both read f on S and c off it.
var EqNormalizeOnIff = eqNormalizeOnIffThm{family.Add(registry.ProofEntry{
	Name: "EqNormalizeOnIff",
	Key:  "prop_ad0fbab5b9b6ad15",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀c:B. ∀f g:(A → B).",
		Hypotheses: []string{
			"∀x:A. x ∉ S ⇒ g(x) = c",
		},
		Conclusion: "(∀x:A. x ∈ S ⇒ f(x) = g(x)) ⇔ g = normalize_on(S, c, f)",
	},
		func(arg *Argument, S *Expr[Set[A]], c *Expr[B], f, g *Arrow[A, B], offS Fact) {
			arg.Iff()
			arg.Forward(
				"a function agreeing with f on S is its normalization",
				func(a *Argument, agrees Fact) {
					a.Show(
						"the two functions agree at every point",
						Funext(),
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							b.Cases(b.TermAs[Bool]("x ∈ S"))
							b.When(
								"on S both read f(x)",
								func(d *Argument, inS Fact) {
									d.Show(
										"g agrees with f there",
										By(Normalized, agrees.At(x), inS, functions.NormalizeOnIn.At(S, c, f, x)))
								})
							b.Otherwise(
								"off S both read c",
								func(d *Argument, outside Fact) {
									d.Show(
										"g takes the value c there",
										By(Normalized, offS.At(x), outside, functions.NormalizeOnOut.At(S, c, f, x)))
								})
						}))
				})
			arg.Backward(
				"the normalization of f agrees with f on S",
				func(a *Argument, normalized Fact) {
					x := a.FixAs[A]("x")
					inS := a.Assume()
					a.Show(
						"normalizing leaves the values on S",
						By(Normalized, normalized, inS, functions.NormalizeOnIn.At(S, c, f, x)))
				})
		}),
})}

// OpenIntervalPivot — a point c strictly between a and b splits the open
// interval (a, b) into c and the two finite open intervals (a, c) and (c, b),
// which are disjoint and do not contain c.
var OpenIntervalPivot = openIntervalPivotThm{family.Add(registry.ProofEntry{
	Name: "OpenIntervalPivot",
	Key:  "prop_8dcebcdc1aef86",
	Build: family.Theorem(Statement{
		Binders: "∀a c b:num.",
		Hypotheses: []string{
			"a < c",
			"c < b",
		},
		Conclusion: "{i:num | a < i ∧ i < b} = " +
			"insert(c, {i:num | a < i ∧ i < c} ∪ {i:num | c < i ∧ i < b}) ∧ " +
			"disjoint({i:num | a < i ∧ i < c}, {i:num | c < i ∧ i < b}) ∧ " +
			"c ∉ {i:num | a < i ∧ i < c} ∪ {i:num | c < i ∧ i < b} ∧ " +
			"finite({i:num | a < i ∧ i < c}) ∧ " +
			"finite({i:num | c < i ∧ i < b})",
	},
		func(arg *Argument, a, c, b *Expr[Nat], below, above Fact) {
			trichotomy := arg.Have(
				"an index strictly between a and b is c or lies strictly on one side of it",
				"∀i:num. a < i ∧ i < b ⇔ i = c ∨ (a < i ∧ i < c) ∨ (c < i ∧ i < b)",
				arg.ForEach(func(i *Expr[Nat]) Action { return ByArith(below, above) }))
			oneSide := arg.Have(
				"no index lies on both sides of c",
				"∀i:num. ¬(i < c ∧ c < i)",
				arg.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
			irreflexive := arg.Have(
				"c lies on neither side of itself",
				"¬(c < c)",
				ByArith())
			arg.Show(
				"read each part membershipwise",
				SplitConjAll(
					Case(
						"the interval (a, b) is c together with the two smaller intervals",
						BySets(trichotomy)),
					Case(
						"the two smaller intervals are disjoint",
						BySets(oneSide)),
					Case(
						"c is in neither smaller interval",
						BySets(irreflexive)),
					Case(
						"the interval (a, c) lies below c, so is finite",
						BySets(
							finite_set.FiniteSubset.At(
								arg.TermAs[Set[Nat]]("{i:num | a < i ∧ i < c}"),
								arg.TermAs[Set[Nat]]("{i:num | i < c}")),
							num_segment.FiniteBelowStrict.At(c))),
					Case(
						"the interval (c, b) lies below b, so is finite",
						BySets(
							finite_set.FiniteSubset.At(
								arg.TermAs[Set[Nat]]("{i:num | c < i ∧ i < b}"),
								arg.TermAs[Set[Nat]]("{i:num | i < b}")),
							num_segment.FiniteBelowStrict.At(b)))))
		}),
})}

// IntervalLengthInduction — a property of the pairs (l, r) of numbers holds at
// every pair once it holds at a pair whenever it holds at every shorter one, by
// strong induction on the length r - l.
var IntervalLengthInduction = intervalLengthInductionThm{family.Add(registry.ProofEntry{
	Name: "IntervalLengthInduction",
	Key:  "prop_7d7d8064ea85fc6a",
	Build: family.Theorem(Statement{
		Binders: "∀P:(num → num → bool). ∀l r:num.",
		Hypotheses: []string{
			"∀a b:num. (∀u v:num. v - u < b - a ⇒ P(u, v)) ⇒ P(a, b)",
		},
		Conclusion: "P(l, r)",
	},
		func(arg *Argument, P *Arrow2[Nat, Nat, Bool], step Fact, l, r *Expr[Nat]) {
			byLength := arg.Have(
				"P holds at the pairs of a given length once it holds at all shorter ones",
				"∀n:num. (∀m:num. m < n ⇒ ∀u v:num. v - u = m ⇒ P(u, v)) ⇒ ∀u v:num. v - u = n ⇒ P(u, v)",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("n")
					shorterLengths := sub.Assume()
					u := sub.FixAs[Nat]("u")
					v := sub.FixAs[Nat]("v")
					length := sub.Assume()
					shorterPairs := sub.Have(
						"P holds at every pair shorter than (u, v)",
						"∀i j:num. j - i < v - u ⇒ P(i, j)",
						Derive(func(inner *Argument) {
							i := inner.FixAs[Nat]("i")
							j := inner.FixAs[Nat]("j")
							shorter := inner.Assume()
							below := inner.Have(
								"the length of (i, j) is below n",
								"j - i < n",
								By(Normalized, shorter, length))
							atLength := inner.Have(
								"so P holds at every pair of the length of (i, j)",
								"∀u v:num. v - u = j - i ⇒ P(u, v)",
								By(shorterLengths.At(inner.TermAs[Nat]("j - i")), below))
							inner.Show(
								"in particular at (i, j)",
								By(atLength.At(i, j)))
						}))
					sub.Show(
						"so the step gives P(u, v)",
						By(step.At(u, v), shorterPairs))
				}))
			allLengths := arg.Have(
				"by strong induction on the length, P holds at the pairs of every length",
				"∀u v:num. v - u = r - l ⇒ P(u, v)",
				By(
					byLength,
					nat_order.StrongInduction.At(
						arg.TermAs[Set[Nat]]("λn:num. ∀u v:num. v - u = n ⇒ P(u, v)"),
						arg.TermAs[Nat]("r - l"))))
			arg.Show(
				"in particular at (l, r)",
				By(allLengths.At(l, r)))
		}),
})}
