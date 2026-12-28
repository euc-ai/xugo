// copies_type.go — a value of copies of a context that the values of a value f of the context on
// the parts the copies read determine: it has the type f has in the context, and one that tells
// apart exactly what those values tell apart exists.

package cone_copies

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeCopiesType — a value G of N copies of C that the N values of f on the parts the copies read
// determine has the type I where f has it in C: two assignments of the copies that agree on the
// variables with sector within I have parts that agree on C's variables with sector within I, the
// variable i·C.arity + l of the copies having the sector of C's variable l, so f has one value on
// the two parts of each copy.
var ConeCopiesType = coneCopiesTypeThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesType",
	Key:  "prop_c400065466bd83fd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f G:((num → num) → num). " +
			"∀N:num.",
		Hypotheses: []string{
			"cone_type(C, I, f)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(cone_copies(K, C, N)) ∧ " +
				"    y ∈ cone_assignments(cone_copies(K, C, N)) ∧ " +
				"    (∀i:num. i < N ⇒ f(«part»(i, x)) = f(«part»(i, y))) ⇒ " +
				"    G(x) = G(y)",
		},
		Conclusion: "cone_type(cone_copies(K, C, N), I, G)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		f, G *Arrow[Fun[Nat, Nat], Nat],
		N *Expr[Nat],
		typed, determined Fact,
	) {
		fields := copiesClauses(a, At(ConeCopiesFields, K, C, N))
		depends := a.Unfolded(typed, cone_context.ConeTypeDef)
		a.Show(
			"G has one value on two assignments of the copies that agree on the variables with sector within I",
			Simp(Fwd(cone_context.ConeTypeDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				given := b.Conjuncts(
					b.Assume(),
					"x is an assignment of the copies",
					"and so is y",
					"and they agree on the variables with sector within I")
				agree := b.Have(
					"f has one value on the parts of x and of y that a copy reads",
					"∀i:num. i < N ⇒ f(«part»(i, x)) = f(«part»(i, y))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						partsAgree := c.Have(
							"the two parts agree on C's variables with sector within I",
							"∀l:num. l < C.arity ∧ sector_within(C.sector(l), I) ⇒ «part»(i, x, l) = «part»(i, y, l)",
							Derive(func(d *Argument) {
								l := d.FixAs[Nat]("l")
								within := d.Assume()
								d.Show(
									"the variable i·C.arity + l of the copies has the sector of C's variable l",
									By(given[2].At(d.TermAs[Nat]("i * C.arity + l")), fields.variables.At(i, l), below, within))
							}))
						c.Show(
							"the parts are assignments of C, where f has the type I",
							By(
								depends.At(
									c.TermAs[Fun[Nat, Nat]]("«part»(i, x)"),
									c.TermAs[Fun[Nat, Nat]]("«part»(i, y)")),
								partsAgree,
								below,
								given[0],
								given[1],
								At(ConeCopiesAssignmentParts, K, C, N, x, i),
								At(ConeCopiesAssignmentParts, K, C, N, y, i)))
					}))
				b.Show(
					"so the values of f determine one value of G",
					By(determined.At(x, y), given[0], given[1], agree))
			}))
	}),
})}

// ConeCopiesCodeExists — on the assignments of N copies of a context with finitely many
// assignments, there is a value F that tells two of them apart exactly when f differs on the part
// that some copy reads. The copies have finitely many assignments too (ConeCopiesAssignmentsCard),
// so the N values of f on the parts, read as one sequence, have a numeric code on them
// (finite_set.FiniteValueCode); two sequences are equal exactly when they agree below N.
var ConeCopiesCodeExists = coneCopiesCodeExistsThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesCodeExists",
	Key:  "prop_92e8bf29abb7201a",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀N:num.",
		Hypotheses: []string{"finite(cone_assignments(C))"},
		Conclusion: "∃F:((num → num) → num). ∀x y:(num → num). " +
			"    x ∈ cone_assignments(cone_copies(K, C, N)) ∧ y ∈ cone_assignments(cone_copies(K, C, N)) ⇒ " +
			"    (F(x) = F(y) ⇔ ∀i:num. i < N ⇒ f(«part»(i, x)) = f(«part»(i, y)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		finiteC Fact,
		f *Arrow[Fun[Nat, Nat], Nat],
		N *Expr[Nat],
	) {
		finiteAll := a.Have(
			"the copies have finitely many assignments, as C has",
			"finite(cone_assignments(cone_copies(K, C, N)))",
			By(finiteC, At(ConeCopiesAssignmentsCard, K, C, N)))
		F, coded := a.UnpackAs[Fun[Fun[Nat, Nat], Nat]](
			GroupPremises(
				finiteAll,
				finite_set.FiniteValueCode.At(
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(cone_copies(K, C, N))"),
					a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
						"λx:(num → num). λi:num. COND(i < N, f(«part»(i, x)), 0)"))),
			"F")
		codes := a.Conjuncts(
			coded,
			"assignments with the same N values have one code",
			"and assignments of the copies with one code have the same N values")
		sameCode, sameValues := codes[0], codes[1]
		a.Take(F)
		x := a.FixAs[Fun[Nat, Nat]]("x")
		y := a.FixAs[Fun[Nat, Nat]]("y")
		members := a.Assume()
		a.Iff()
		a.Forward(
			"one code gives the same N values, so f agrees on the part of every copy",
			func(c *Argument, same Fact) {
				values := c.Have(
					"the N values at x and at y are the same",
					"(λi:num. COND(i < N, f(«part»(i, x)), 0)) = (λi:num. COND(i < N, f(«part»(i, y)), 0))",
					By(members, same, sameValues.At(x, y)))
				c.FixAs[Nat]("i")
				below := c.Assume()
				c.Show(
					"read at the copy i, below N",
					By(below, values))
			})
		a.Backward(
			"where f agrees on the part of every copy the N values are the same, and so are the codes",
			func(c *Argument, agree Fact) {
				values := c.Have(
					"the N values at x and at y are the same",
					"(λi:num. COND(i < N, f(«part»(i, x)), 0)) = (λi:num. COND(i < N, f(«part»(i, y)), 0))",
					Funext(),
					By(agree))
				c.Show(
					"so they have one code",
					By(values, sameCode.At(x, y)))
			})
	}),
})}
