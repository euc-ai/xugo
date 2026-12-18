package real_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedProductsSum — summing the product of coordinate weights q(k, y(k))
// over every assignment y of a value in X(k) to each index k of a finite K
// gives the product over K of the coordinate sums: by induction on K, an
// added index i splitting each assignment into its value at i and the rest,
// whose weight factors as q(i, ·) times the earlier product.
var IndexedProductsSum = indexedProductsSumThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductsSum",
	Key:  "prop_e7e8e77e62be1843",
	Build: family.Theorem(Statement{
		Binders:    "∀K:set(A). ∀X:(A → set(B)). ∀z:(A → B). ∀q:(A → B → real).",
		Hypotheses: []string{"finite(K)", "∀i:A. i ∈ K ⇒ finite(X(i))"},
		Conclusion: "Σ_{y∈indexed_functions(K, z, X)} Π_{k∈K} q(k, y(k)) = Π_{k∈K} Σ_{x∈X(k)} q(k, x)",
	}, func(
		arg *Argument, K *Expr[Set[A]], X *Arrow[A, Set[B]], z *Arrow[A, B], q *Arrow2[A, B, Real],
		finiteK, finiteFactors Fact,
	) {
		arg.Show(
			"sum the choices by adjoining one coordinate at a time",
			ByInduction(finite_set.FiniteInductFresh, finiteK, Generalizing(finiteFactors),
				Case(
					"the empty product has one assignment of weight one",
					Derive(func(b *Argument) {
						b.Assume()
						empty := b.Have(
							"the default function is the only assignment",
							"indexed_functions(∅⟨A:A⟩, z, X) = {z}",
							BySets(indexed_functions.IndexedFunctionsDef, set_basic.NotInEmpty, set_basic.InSing))
						b.Show(
							"the sum of the empty products is one",
							Simp(Fwd(ProductClauses)),
							By(empty, real_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty, real_ring.AddRightId))
					})),
				Case(
					"adjoin a coordinate and sum its factor separately",
					Derive(func(b *Argument) {
						i := b.FixAs[A]("i")
						S := b.FixAs[Set[A]]("S")
						induction := b.Conjuncts(
							b.Assume(),
							"the formula for the earlier coordinates",
							"the new index is fresh",
							"the earlier set is finite")
						earlier, fresh, finiteS := induction[0], induction[1], induction[2]
						finiteNewFactors := b.Assume()
						finiteOldFactors := b.Have(
							"the earlier factors remain finite",
							"∀k:A. k ∈ S ⇒ finite(X(k))",
							By(finiteNewFactors, set_basic.InInsert))
						finiteSpaces := b.Have(
							"both assignment sets and the new factor are finite",
							"finite(indexed_functions(S, z, X)) ∧ finite(indexed_functions(insert(i, S), z, X)) ∧ finite(X(i))",
							By(
								finiteS,
								finiteOldFactors,
								finiteNewFactors,
								indexed_functions.IndexedFunctionsFinite,
								finite_set.FiniteInsert,
								set_basic.InInsert))
						// The finiteness of the three sets, each on its own, lets the module sums below be read as real sums.
						b.Conjuncts(
							finiteSpaces,
							"the old assignment set is finite",
							"the new assignment set is finite",
							"the added factor is finite")
						additive := b.Have(
							"real addition is a commutative monoid on the reals",
							"comm_monoid_on(𝕌, real_add, &0)",
							By(real_ring.AddMonoid, comm_monoid.CommMonoidOnUniverse))
						realSummand := b.Have(
							"each assignment weight belongs to the real additive carrier",
							"∀y:(A → B). y ∈ indexed_functions(insert(i, S), z, X) ⇒ (Π_{k∈insert(i, S)} q(k, y(k))) ∈ 𝕌",
							By(set_basic.InUniv))
						folded := b.Have(
							"sum over the new value and over earlier assignments",
							"module_sum(real_add, "+
								"    &0, "+
								"    indexed_functions(insert(i, S), z, X), "+
								"    λy:(A → B). Π_{k∈insert(i, S)} q(k, y(k))) = "+
								"module_sum(real_add, "+
								"    &0, "+
								"    X(i), "+
								"    λv:B. "+
								"        module_sum(real_add, "+
								"            &0, "+
								"            indexed_functions(S, z, X), "+
								"            λy:(A → B). Π_{k∈insert(i, S)} q(k, COND(k = i, v, y(k)))))",
							By(
								finiteS,
								fresh,
								finiteNewFactors,
								realSummand,
								At(finite_sum.ModuleSumIndexedFunctionsInsert.Read(additive), S, i, z, X,
									b.TermAs[Fun[Fun[A, B], Real]]("λy:(A → B). Π_{k∈insert(i, S)} q(k, y(k))"))))
						summed := b.Simplified(folded, Fwd(real_sum.RealModuleSum))
						lays := b.Have(
							"laying the new value multiplies the earlier weight by its factor",
							"∀v:B. ∀y:(A → B). "+
								"    (Π_{k∈insert(i, S)} q(k, COND(k = i, v, y(k)))) = q(i, v) * (Π_{k∈S} q(k, y(k)))",
							Derive(func(c *Argument) {
								c.FixAs[B]("v")
								c.FixAs[Fun[A, B]]("y")
								unchanged := c.Have(
									"laying the new value preserves each earlier factor",
									"∀k:A. k ∈ S ⇒ q(k, COND(k = i, v, y(k))) = q(k, y(k))",
									Derive(func(d *Argument) {
										d.FixAs[A]("k")
										oldIndex := d.Assume()
										d.Show(
											"the earlier index differs from the new one",
											By(fresh, oldIndex))
									}))
								c.Show(
									"extract the added factor and keep the earlier product",
									Simp(Fwd(ProductClauses)),
									By(unchanged, Congruence))
							}))
						overOld := b.Have(
							"for each new value, pull its factor outside the sum over earlier assignments",
							"∀v:B. "+
								"    module_sum(real_add, "+
								"        &0, "+
								"        indexed_functions(S, z, X), "+
								"        λy:(A → B). Π_{k∈insert(i, S)} q(k, COND(k = i, v, y(k)))) = "+
								"    q(i, v) * (Σ_{y∈indexed_functions(S, z, X)} Π_{k∈S} q(k, y(k)))",
							Derive(func(c *Argument) {
								v := c.FixAs[B]("v")
								c.Show(
									"the new factor is constant as the earlier assignment varies",
									Simp(Fwd(real_sum.RealModuleSum)),
									By(
										lays.At(v),
										real_sum.CongruenceEverywhere,
										real_sum.ScalarLeft.At(q.Apply(i, v),
											c.TermAs[Fun[Fun[A, B], Real]]("λy:(A → B). Π_{k∈S} q(k, y(k))"),
											c.TermAs[Set[Fun[A, B]]]("indexed_functions(S, z, X)"))))
							}))
						separated := b.Have(
							"the enlarged sum is the new coordinate sum times the earlier assignment sum",
							"(Σ_{y∈indexed_functions(insert(i, S), z, X)} Π_{k∈insert(i, S)} q(k, y(k))) = "+
								"(Σ_{v∈X(i)} q(i, v)) * (Σ_{y∈indexed_functions(S, z, X)} Π_{k∈S} q(k, y(k)))",
							By(
								summed,
								overOld,
								real_sum.CongruenceEverywhere,
								real_sum.ScalarRight.At(b.TermAs[Real]("Σ_{y∈indexed_functions(S, z, X)} Π_{k∈S} q(k, y(k))"),
									b.TermAs[Fun[B, Real]]("q(i)"), X.Apply(i))))
						b.Show(
							"insert the new coordinate into the product of coordinate sums",
							Simp(Fwd(ProductClauses)),
							By(separated, finiteOldFactors, earlier))
					}))))
	}),
})}
