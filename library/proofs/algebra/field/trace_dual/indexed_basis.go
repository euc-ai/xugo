package trace_dual

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TraceDualIndexedBasis — a K-basis b_0, …, b_{n−1} of L whose trace pairing
// is nondegenerate has a trace-dual basis d_0, …, d_{n−1}, indexed alike:
// Tr(b_i·d_j) is 1 when i = j and 0 otherwise, and for a subring S of K the
// d_j are an S-basis of the trace dual of the S-span of the b_i. The basis
// set has a trace-dual basis (TraceDualFreeLattice); index it back through b,
// the pairing making the indexing one-to-one.
var TraceDualIndexedBasis = traceDualIndexedBasisThm{family.Add(registry.ProofEntry{
	Name: "TraceDualIndexedBasis",
	Key:  "prop_45e280b7da0f7fad",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S:set(A). ∀n:num. ∀b:(num → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"S ⊆ K",
			"subring(field_ring(L), S)",
			"indexed_module_basis(«ScalarK», «Regular», n, b)",
			"∀x:A. x ∈ L.carrier ∧ x ≠ L.zero ⇒ ∃y:A. y ∈ L.carrier ∧ field_trace(L, K, x * y) ≠ L.zero",
		},
		Conclusion: "∃d:(num → A). " +
			"    (∀j:num. j < n ⇒ d(j) ∈ «dual») ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ field_trace(L, K, b(i) * d(j)) = COND(i = j, L.one, L.zero)) ∧ " +
			"    indexed_module_basis(«ScalarS», restrict_module(«Regular», «dual»), n, d)",
		Abbrev: Abbrev{
			{Name: "E", Text: "{b(i) | i:num | i < n}"},
			{Name: "dual", Text: "trace_dual(L, K, module_span(«ScalarS», «Regular», «E»), S)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, S *Expr[Set[A]],
		n *Expr[Nat],
		b *Arrow[Nat, A],
		subK, sInK, subringS, basis, nondegenerate Fact,
	) {
		E := a.TermAs[Set[A]]("«E»")
		image := a.Conjuncts(
			GroupPremises(basis, linear_independence.IndexedBasisImage.At(
				a.TermAs[module_record.RingOps[A]]("«ScalarK»"),
				a.TermAs[module_record.ModuleOps[A, A]]("«Regular»"),
				n,
				b)),
			"the basis set is finite",
			"it has n elements",
			"it is a K-basis of L",
			"b lists it without repetition")
		d, dualBasis := a.UnpackAs[Fun[A, A]](
			GroupPremises(
				subK, sInK, subringS, image[0], image[2], nondegenerate,
				TraceDualFreeLattice.Read(L).At(K, S, E)),
			"d")
		dual := a.Conjuncts(
			dualBasis,
			"each d(e) lies in L",
			"Tr(d(e)·f) is 1 when e = f and 0 otherwise",
			"d(E) is a K-basis of L",
			"the trace dual of the S-span of E is the S-span of d(E)",
			"d(E) is an S-basis of that trace dual",
			"which dualizes back to the S-span of E")
		pairing := a.Have(
			"Tr(b_i·d(b_j)) is 1 when i = j and 0 otherwise",
			"∀i j:num. i < n ∧ j < n ⇒ field_trace(L, K, b(i) * d(b(j))) = COND(i = j, L.one, L.zero)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				bounds := c.Assume()
				members := c.Have(
					"b_i and b_j lie in E, and b_i and d(b_j) in L",
					"b(i) ∈ «E» ∧ b(j) ∈ «E» ∧ b(i) ∈ L.carrier ∧ d(b(j)) ∈ L.carrier",
					BySets(bounds, dual[0], linear_independence.BasisInCarrier.Read(image[2])))
				commute := c.Have(
					"L is commutative",
					"b(i) * d(b(j)) = d(b(j)) * b(i)",
					ByArith(L, members))
				c.Show(
					"Tr(d(b_j)·b_i) is the delta, and b_j = b_i only when j = i",
					By(
						members,
						commute,
						dual[1].At(b.Apply(j), b.Apply(i)),
						bounds,
						image[3],
						functions.InjectiveOnDef))
			}))
		dualSpan := a.TermAs[Set[A]]("image(d, «E»)")
		inDual := a.Have(
			"each d(b_j) lies in d(E), inside its S-span, the trace dual",
			"∀j:num. j < n ⇒ d(b(j)) ∈ «dual»",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				below := c.Assume()
				c.Show(
					"d(b_j) lies in d(E)",
					dual[3].Rw(),
					By(
						below,
						submodule.SubsetSpan.At(
							c.TermAs[module_record.RingOps[A]]("«ScalarS»"),
							c.TermAs[module_record.ModuleOps[A, A]]("«Regular»"),
							dualSpan),
						set_basic.InImage.At(d, E, c.TermAs[A]("d(b(j))")),
						set_basic.SubsetDef))
			}))
		oneToOne := a.Have(
			"the pairing tells the d(b_j) apart",
			"injective_on({j:num | j < n}, λj:num. d(b(j)))",
			Unfold(functions.InjectiveOnDef),
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				same := c.Assume()
				c.Show(
					"Tr(b_i·d(b_i)) = 1 while Tr(b_i·d(b_j)) is 0 unless i = j",
					By(same, pairing.At(i, i), pairing.At(i, j), field.OneNotZeroOn.Read(L)))
			}))
		a.Take(a.TermAs[Fun[Nat, A]]("λj:num. d(b(j))"))
		a.Show(
			"j ↦ d(b_j) lists the S-basis d(E) of the trace dual without repetition",
			By(
				inDual,
				pairing,
				oneToOne,
				dual[4],
				a.Have(
					"the d(b_j) are the elements of d(E)",
					"{d(b(j)) | j:num | j < n} = image(d, «E»)",
					BySets()),
				linear_independence.IndexedModuleBasisDef))
	}),
})}
