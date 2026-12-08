// reserved_tuple_values.go — a tuple that extends values given on an
// injectively indexed set and takes prescribed values at two reserved
// coordinates.

package functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TwoReservedTupleValues extends values on an indexed set to a tuple with
// prescribed values at two distinguished coordinates outside its indices.
var TwoReservedTupleValues = twoReservedTupleValuesThm{family.Add(registry.ProofEntry{
	Name: "TwoReservedTupleValues",
	Key:  "prop_77dd7bf8943216bc",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "rowValue", Text: "λn:C. g(inverse_on(E,j,n))"},
			{Name: "tuple", Text: "λn:C. COND(n=p,c,COND(n=q,d,COND(«rowValue»(n)∈k,«rowValue»(n),c)))"},
		},
		Binders: "∀E:set(A). ∀k:set(B). ∀j:(A→C). ∀g:(A→B). ∀c d:B. ∀p q:C.",
		Hypotheses: []string{
			"injective_on(E,j)",
			"p≠q",
			"c∈k",
			"d∈k",
			"∀e:A. e∈E ⇒ j(e)≠p ∧ j(e)≠q ∧ g(e)∈k",
		},
		Conclusion: "∃v:(C→B). (∀a:C. v(a)∈k) ∧ v(p)=c ∧ v(q)=d ∧ (∀e:A. e∈E ⇒ v(j(e))=g(e))",
	}, func(
		a *Argument,
		E *Expr[Set[A]],
		k *Expr[Set[B]],
		j *Arrow[A, C],
		g *Arrow[A, B],
		c, d *Expr[B],
		p, q *Expr[C],
		data Fact,
	) {
		a.Take(a.TermAs[Fun[C, B]]("«tuple»"))
		inside := a.Have(
			"each tuple value belongs to the given set",
			"∀n:C. «tuple»(n)∈k",
			By(data))
		reserved := a.Have(
			"the distinguished coordinates keep their prescribed values",
			"«tuple»(p)=c ∧ «tuple»(q)=d",
			By(data))
		decoded := a.Have(
			"injectivity recovers the index of each assigned entry",
			"∀e:A. e∈E ⇒ inverse_on(E,j,j(e))=e",
			By(data, InverseOnLeft.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()).At(E, j)))
		entries := a.Have(
			"each assigned entry has the original value",
			"∀e:A. e∈E ⇒ «tuple»(j(e))=g(e)",
			By(Normalized, data, decoded))
		a.Show(
			"the tuple realizes all the values",
			By(inside, reserved, entries))
	}),
})}
