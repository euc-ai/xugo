// indexed_basis.go — an indexed basis read as coordinates: every vector a
// combination of the basis, and only the zero coefficients giving zero.

package module_dimension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedBasisCombination — an indexed basis e₀, …, eₙ₋₁ of a module writes
// every vector as a combination Σ_{i<n} cᵢ·eᵢ with scalar coefficients, and
// a combination that vanishes has all its coefficients zero. The coordinates
// of a vector are such coefficients; the coordinates of a combination are
// its coefficients, and those of 0 are 0.
var IndexedBasisCombination = indexedBasisCombinationThm{family.Add(registry.ProofEntry{
	Name: "IndexedBasisCombination",
	Key:  "prop_18ba1305fac7a17",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B).",
		Hypotheses: []string{"module_on(R, M)", "indexed_module_basis(R, M, n, e)"},
		Conclusion: "(∀v:B. " +
			"    v ∈ M.carrier ⇒ " +
			"    ∃c:(num → A). " +
			"        (∀i:num. i < n ⇒ c(i) ∈ R.carrier) ∧ " +
			"        v = module_sum(M.add, M.zero, {i:num | i < n}, λi:num. c(i) • e(i))) ∧ " +
			"(∀c:(num → A). " +
			"    (∀i:num. i < n ⇒ c(i) ∈ R.carrier) ∧ " +
			"    module_sum(M.add, M.zero, {i:num | i < n}, λi:num. c(i) • e(i)) = M.zero ⇒ " +
			"    ∀i:num. i < n ⇒ c(i) = R.zero)",
		Abbrev: Abbrev{{Name: "basis", Text: "image(e, {i:num | i < n})"}},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[module_record.ModuleOps[A, B]],
		n *Expr[Nat],
		e *Arrow[Nat, B],
		moduleLaws, indexed Fact,
	) {
		basis := a.TermAs[Set[B]]("«basis»")
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		image := a.Have(
			"the image of the enumeration is its set of values",
			"«basis» = {e(i):B | i:num | i < n}",
			BySets())
		data := a.Have(
			"the basis set is finite and a basis, and holds each eᵢ",
			"finite(«basis») ∧ module_basis(R, M, «basis») ∧ (∀i:num. i < n ⇒ e(i) ∈ «basis»)",
			image.Rw(),
			BySets(indexed, linear_independence.IndexedBasisImage.At(R, M, n, e)))
		spans := a.Have(
			"every vector is the combination of its coordinates",
			Statement{
				Binders:    "∀v:B.",
				Hypotheses: []string{"v ∈ M.carrier"},
				Conclusion: "∃c:(num → A). " +
					"    (∀i:num. i < n ⇒ c(i) ∈ R.carrier) ∧ " +
					"    v = module_sum(M.add, M.zero, {i:num | i < n}, λi:num. c(i) • e(i))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[B]("v")
				vIn := b.Assume()
				b.Take(b.TermAs[Fun[Nat, A]]("λi:num. module_basis_coordinates(R, M, «basis», v, e(i))"))
				b.Show(
					"the coordinates are scalars, and they expand v",
					By(
						moduleLaws,
						indexed,
						vIn,
						data,
						BasisCoordinatesSpec.At(R, M, basis, v),
						IndexedBasisExpansion.At(R, M, n, e, v)))
			}))
		zeroCoefficients := a.TermAs[Fun[Nat, A]]("λi:num. R.zero")
		zeroCombination := a.Have(
			"the combination with zero coefficients is 0",
			"module_sum(M.add, M.zero, {i:num | i < n}, λi:num. R.zero • e(i)) = M.zero",
			By(
				moduleLaws,
				indexed,
				num_segment.FiniteBelowStrict.At(n),
				linear_independence.IndexedBasisInCarrier,
				module.ZeroSmul,
				At(
					finite_sum.ModuleSumIdentity.Read(module.AddMonoidOn.Read(moduleLaws)),
					indices,
					a.TermAs[Fun[Nat, B]]("λi:num. R.zero • e(i)"))))
		zeroScalar := a.Have(
			"0 is a scalar",
			"R.zero ∈ R.carrier",
			By(moduleLaws, module.ModuleOn, comm_ring.ZeroIn))
		a.Show(
			"the coordinates of a combination are its coefficients, and those of 0 are 0",
			SplitConjAll(
				Case(
					"every vector is a combination",
					By(spans)),
				Case(
					"a vanishing combination has zero coefficients",
					Derive(func(b *Argument) {
						c := b.FixAs[Fun[Nat, A]]("c")
						parts := b.Conjuncts(
							b.Assume(),
							"the coefficients are scalars",
							"the combination vanishes")
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						own := b.Conjuncts(
							GroupPremises(
								moduleLaws,
								indexed,
								parts[0],
								IndexedBasisSumCoordinates.At(R, M, n, e, c)),
							"the combination is a vector",
							"its coordinates are c")
						zero := b.Conjuncts(
							GroupPremises(
								moduleLaws,
								indexed,
								b.Have(
									"zero coefficients are scalars",
									"∀i:num. i < n ⇒ R.zero ∈ R.carrier",
									By(zeroScalar)),
								IndexedBasisSumCoordinates.At(R, M, n, e, zeroCoefficients)),
							"the zero combination is a vector",
							"its coordinates are 0")
						b.Show(
							"c(i) is the i-th coordinate of 0, which is 0",
							By(below, parts[1], zeroCombination, own[1].At(i), zero[1].At(i)))
					}))))
	}),
})}
