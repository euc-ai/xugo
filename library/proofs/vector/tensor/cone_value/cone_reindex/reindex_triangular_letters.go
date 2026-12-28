// reindex_triangular_letters.go — under a triangular change of variables, the letters at a point
// of the variables of either context whose sectors lie within a sector with that point among its
// rear points determine each other.

package cone_reindex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TriangularExtendedLetters — for a triangular change of variables σ from D to C and a point e,
// call e an extended rear point of a sector I when e is a rear point at the radius one of some
// sector of C or of D that contains I. Two assignments x, y of D agree on the variables of D with
// e an extended rear point of their sectors exactly when σ(x) and σ(y) agree on the variables of
// C with e an extended rear point of theirs. Such a variable of C has its sector within a sector
// J of C or D with e among J's rear points; every variable of D with its sector within J has e an
// extended rear point of its sector, by the same J, so x and y agree on them, and triangularity at
// J carries the agreement to σ(x) and σ(y) on the variables of C within J. The other way is the
// same.
var TriangularExtendedLetters = triangularExtendedLettersThm{family.Add(registry.ProofEntry{
	Name: "TriangularExtendedLetters",
	Key:  "prop_6da1c6f69936b1c5",
	Build: family.Theorem(Statement{
		Binders: "∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀e:(num → real). " +
			"∀x y:(num → num).",
		Hypotheses: []string{
			"cone_triangular(C, D, σ)",
			"x ∈ cone_assignments(D)",
			"y ∈ cone_assignments(D)",
		},
		Conclusion: "(∀i:num. i < D.arity ∧ e ∈ «extendedRear»(D.sector(i)) ⇒ x(i) = y(i)) ⇔ " +
			"∀i:num. i < C.arity ∧ e ∈ «extendedRear»(C.sector(i)) ⇒ σ(x, i) = σ(y, i)",
		Abbrev: Abbrev{
			{Name: "extendedRear", Text: "λI:prod(real, real). " +
				"    {v:num → real | " +
				"        ∃J:prod(real, real). " +
				"            ((∃k:num. k < C.arity ∧ J = C.sector(k)) ∨ " +
				"                (∃k:num. k < D.arity ∧ J = D.sector(k))) ∧ " +
				"            sector_within(I, J) ∧ " +
				"            v ∈ sector_rear_points(J, &1)}"},
		},
	}, func(
		a *Argument,
		C, D *Expr[ConeContext[A]],
		σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		e *Arrow[Nat, Real],
		x, y *Arrow[Nat, Nat],
		triangular, xIn, yIn Fact,
	) {
		within := ConeTriangularAgreement.Read(triangular)
		a.Iff()
		a.Forward(
			"agreement of x and y at e passes to σ(x) and σ(y)",
			func(b *Argument, agreeD Fact) {
				b.FixAs[Nat]("i")
				atE := b.Assume()
				J, sector := b.ObtainAs[Prod[Real, Real]](
					"a sector J of C or D containing the sector of i, with e among its rear points",
					"∃J:prod(real, real). "+
						"    ((∃k:num. k < C.arity ∧ J = C.sector(k)) ∨ (∃k:num. k < D.arity ∧ J = D.sector(k))) ∧ "+
						"    sector_within(C.sector(i), J) ∧ "+
						"    e ∈ sector_rear_points(J, &1)",
					BySets(atE))
				agreeWithinJ := b.Have(
					"x and y agree on the variables of D within J, e an extended rear point of their sectors by J",
					"∀j:num. j < D.arity ∧ sector_within(D.sector(j), J) ⇒ x(j) = y(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						inJ := c.Assume()
						extended := c.Have(
							"e is an extended rear point of the sector of j",
							"e ∈ «extendedRear»(D.sector(j))",
							BySets(inJ, sector))
						c.Show(
							"so x and y agree there",
							By(agreeD.At(j), extended, inJ))
					}))
				b.Show(
					"so σ(x) and σ(y) agree on the variables of C within J, i among them",
					By(agreeWithinJ, within.At(J, x, y), xIn, yIn, atE, sector))
			})
		a.Backward(
			"agreement of σ(x) and σ(y) at e passes back to x and y",
			func(b *Argument, agreeC Fact) {
				b.FixAs[Nat]("i")
				atE := b.Assume()
				J, sector := b.ObtainAs[Prod[Real, Real]](
					"a sector J of C or D containing the sector of i, with e among its rear points",
					"∃J:prod(real, real). "+
						"    ((∃k:num. k < C.arity ∧ J = C.sector(k)) ∨ (∃k:num. k < D.arity ∧ J = D.sector(k))) ∧ "+
						"    sector_within(D.sector(i), J) ∧ "+
						"    e ∈ sector_rear_points(J, &1)",
					BySets(atE))
				agreeWithinJ := b.Have(
					"σ(x) and σ(y) agree on the variables of C within "+
						"J, e an extended rear point of their sectors by J",
					"∀j:num. j < C.arity ∧ sector_within(C.sector(j), J) ⇒ σ(x, j) = σ(y, j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						inJ := c.Assume()
						extended := c.Have(
							"e is an extended rear point of the sector of j",
							"e ∈ «extendedRear»(C.sector(j))",
							BySets(inJ, sector))
						c.Show(
							"so σ(x) and σ(y) agree there",
							By(agreeC.At(j), extended, inJ))
					}))
				b.Show(
					"so x and y agree on the variables of D within J, i among them",
					By(agreeWithinJ, within.At(J, x, y), xIn, yIn, atE, sector))
			})
	}),
})}
