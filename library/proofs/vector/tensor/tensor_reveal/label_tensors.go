// label_tensors.go — the label tensor of finitely many rows is a tensor on every finite set of
// sites off which the rows are padded, and it is nonzero.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// LabelTensorOn — finitely many rows of labels, at least one, all padded
// with the zero label off a finite set J of sites, make a label tensor on J:
// each site's labels are the finite image of the rows, and a word that
// realizes a row is padded off J, so a word outside the format realizes no
// row and has coefficient zero.
var LabelTensorOn = labelTensorOnThm{family.Add(registry.ProofEntry{
	Name:       "LabelTensorOn",
	Key:        "prop_4d30342afc839a9d",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(num → real). " +
			"∀E:set(num). " +
			"∀L:((num → real) → num → num → num).",
		Hypotheses: []string{
			"finite(J)", "finite(E)", "E ≠ ∅", "∀x:(num → real). ∀e:num. x ∉ J ∧ e ∈ E ⇒ L(x, e) = λk:num. 0",
		},
		Conclusion: "site_tensor_on(R, J, label_tensor(R, E, L))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[Fun[Nat, Real]]],
		E *Expr[Set[Nat]],
		L *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		finiteSites, finiteRows, rowsExist, padding Fact,
	) {
		a.Show(
			"each row is a word of the declared format",
			Simp(Fwd(LabelTensorDef), Fwd(site_tensor.SiteTensorOnDef)),
			SplitConj(
				Case(
					"the formats are finite and each coefficient is a ring element",
					SplitConjAll(
						Case(
							"the set of sites is finite",
							By(finiteSites)),
						Case(
							"each local collection of labels is a finite image of the rows",
							Derive(func(b *Argument) {
								b.FixAs[Fun[Nat, Real]]("s")
								b.Show(
									"read the image under the local labels",
									By(finiteRows, finite_set.FiniteImage.At(b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("L(s)"), E)))
							})),
						Case(
							"off J the local format is the singleton padding label",
							Derive(func(b *Argument) {
								b.FixAs[Fun[Nat, Real]]("s")
								outside := b.Assume()
								b.Show(
									"all rows have padding there and at least one row exists",
									BySets(outside, rowsExist, padding))
							})),
						Case(
							"the only coefficient values are zero and one",
							Derive(func(b *Argument) {
								b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
								b.Assume()
								b.Show(
									"both possible values belong to the ring",
									By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
							})),
					)),
				Case(
					"a word outside the format cannot be a row",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
						offFormat := b.Assume()
						b.Cases(b.TermAs[Bool]("∃e:num. e ∈ E ∧ (∀u:(num → real). y(u) = L(u, e))"))
						b.When(
							"a row chooses a permitted label everywhere and is padded outside J",
							func(c *Argument, rowExists Fact) {
								_, row := c.UnpackAs[Nat](rowExists, "e")
								inFormat := c.Have(
									"the selected row word respects the format",
									"y ∈ indexed_functions(J, λs:(num → real). λk:num. 0, λu:(num → real). image(L(u), E))",
									Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
									BySets(row, padding))
								c.Show(
									"this contradicts the word being outside the format",
									By(offFormat, inFormat))
							})
						b.Otherwise(
							"with no matching row the coefficient is zero",
							func(c *Argument, noRow Fact) {
								c.Show(
									"read the zero branch of the coefficient",
									By(noRow))
							})
					})),
			))
	}),
})}

// LabelTensorNonzero — over a ring whose one is not zero, the label tensor of
// a nonempty set of rows is nonzero: the word of any row realizes that row,
// so its coefficient is one.
var LabelTensorNonzero = labelTensorNonzeroThm{family.Add(registry.ProofEntry{
	Name: "LabelTensorNonzero",
	Key:  "prop_6c6e7966e1eb08f6",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀E:set(num). ∀L:((num → real) → num → num → num).",
		Hypotheses: []string{"R.one ≠ R.zero", "E ≠ ∅"},
		Conclusion: "site_nonzero(R, label_tensor(R, E, L))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		E *Expr[Set[Nat]],
		L *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		nontrivialRing, rowsExist Fact,
	) {
		e, row := a.ObtainAs[Nat](
			"choose any row",
			"∃e:num. e ∈ E",
			BySets(rowsExist))
		rowWitness := a.Have(
			"the label word of that row has a matching row",
			"∃f:num. f ∈ E ∧ (∀x:(num → real). L(x, e) = L(x, f))",
			Witness(e),
			By(row))
		a.Show(
			"its coefficient is one, which differs from zero",
			Simp(Fwd(site_tensor.SiteNonzeroDef), Fwd(LabelTensorDef), Fwd(site_tensor.SiteCoeffDef)),
			Witness(a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λx:(num → real). L(x, e)")),
			By(rowWitness, nontrivialRing))
	}),
})}
