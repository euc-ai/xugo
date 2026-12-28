// renumber_triangular.go — renumbering the variables of a context, alphabets and sectors carried
// along, is a triangular change of variables.

package cone_reindex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeRenumberTriangular — a bijection π of the variables of C onto those of D, with inverse ρ,
// carrying each alphabet and sector along, makes reading an assignment of D along π a triangular
// change of variables from C to D: the reading lands in C's assignments, every assignment of C is
// the reading of the assignment of D read along ρ, and two assignments agree on D's variables of
// the sectors within J exactly where their readings agree on C's, π matching those variables one
// to one.
var ConeRenumberTriangular = coneRenumberTriangularThm{family.Add(registry.ProofEntry{
	Name: "ConeRenumberTriangular",
	Key:  "prop_b7c26947b83aa793",
	Build: family.Theorem(Statement{
		Binders: "∀C D:cone_context(A). ∀π ρ:(num → num).",
		Hypotheses: []string{
			"D.arity = C.arity",
			"∀i:num. " +
				"    i < C.arity ⇒ " +
				"    π(i) < C.arity ∧ " +
				"    ρ(π(i)) = i ∧ " +
				"    D.alphabet(π(i)) = C.alphabet(i) ∧ " +
				"    D.sector(π(i)) = C.sector(i)",
			"∀k:num. k < C.arity ⇒ ρ(k) < C.arity ∧ π(ρ(k)) = k",
		},
		Conclusion: "cone_triangular(C, D, «renumber»)",
		Abbrev: Abbrev{
			// An assignment x of D read along π: C's variable i takes the letter x gives π(i).
			{Name: "renumber", Text: "λx:(num → num). λi:num. COND(i < C.arity, x(π(i)), 0)"},
		},
	}, func(
		a *Argument,
		C, D *Expr[ConeContext[A]],
		π, ρ *Arrow[Nat, Nat],
		arity, renumbering, inverse Fact,
	) {
		into := a.Have(
			"reading an assignment of D along π gives one of C",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ «renumber»(x) ∈ cone_assignments(C)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				entries := b.Simplified(b.Assume(), Fwd(cone_context.ConeAssignmentsDef))
				onVariables := b.Have(
					"at a variable i of C the reading is x at π(i), a letter of C's alphabet at i",
					"∀i:num. i < C.arity ⇒ COND(i < C.arity, x(π(i)), 0) ∈ C.alphabet(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"D's alphabet at π(i) is C's at i",
							By(
								below,
								renumbering.At(i),
								arity,
								entries,
								At(
									indexed_functions.IndexedFunctionsCoordinate.Inst(
										TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
									c.TermAs[Set[Nat]]("{i:num | i < D.arity}"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
									c.TermAs[Fun2[Nat, Nat, Bool]]("D.alphabet"),
									c.TermAs[Nat]("π(i)"),
									x)))
					}))
				b.Show(
					"and past C's variables it reads 0",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(Normalized, onVariables))
			}))
		onto := a.Have(
			"every assignment of C is the reading of an assignment of D, the one read along ρ",
			Statement{
				Binders:    "∀y:(num → num).",
				Hypotheses: []string{"y ∈ cone_assignments(C)"},
				Conclusion: "∃x:(num → num). x ∈ cone_assignments(D) ∧ «renumber»(x) = y",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("y")
				letters := b.Conjuncts(
					b.Simplified(
						b.Assume(),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(indexed_functions.IndexedFunctionsDef)),
					"on a variable of C, y reads a letter of its alphabet",
					"and off the variables it reads 0")
				b.Take(b.TermAs[Fun[Nat, Nat]]("λk:num. COND(k < C.arity, y(ρ(k)), 0)"))
				onVariables := b.Have(
					"at a variable k of D the witness is y at ρ(k), a letter of D's alphabet at k",
					"∀k:num. k < D.arity ⇒ COND(k < C.arity, y(ρ(k)), 0) ∈ D.alphabet(k)",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						inD := c.Assume()
						inC := c.Have(
							"k is a variable of C",
							"k < C.arity",
							ByArith(inD, arity))
						back := c.TermAs[Nat]("ρ(k)")
						c.Show(
							"D's alphabet at k = π(ρ(k)) is C's at ρ(k)",
							By(Normalized, inC, inverse.At(k), renumbering.At(back), letters[0].At(back)))
					}))
				member := b.Have(
					"so the witness is an assignment of D",
					"(λk:num. COND(k < C.arity, y(ρ(k)), 0)) ∈ cone_assignments(D)",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(Normalized, onVariables, arity))
				readBack := b.Have(
					"and read along π it is y, ρ undoing π",
					"«renumber»(λk:num. COND(k < C.arity, y(ρ(k)), 0)) = y",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < C.arity"))
						c.When(
							"on a variable i of C the witness at π(i) is y at ρ(π(i)) = i",
							func(d *Argument, below Fact) {
								d.Show(
									"ρ undoes π",
									ByArith(below, renumbering.At(i)))
							})
						c.Otherwise(
							"past the variables both read 0",
							func(d *Argument, off Fact) {
								d.Show(
									"y reads 0 there",
									By(off, letters[1].At(i)))
							})
					}))
				b.Show(
					"so y is the reading of an assignment of D",
					By(member, readBack))
			}))
		blocks := a.Have(
			"two assignments agree on D's variables of the sectors "+
				"within J exactly where their readings agree on C's",
			"∀J:prod(real, real). ∀x y:(num → num). "+
				"    (∀i:num. i < D.arity ∧ sector_within(D.sector(i), J) ⇒ x(i) = y(i)) ⇔ "+
				"    (∀i:num. i < C.arity ∧ sector_within(C.sector(i), J) ⇒ «renumber»(x, i) = «renumber»(y, i))",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Real, Real]]("J")
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				b.Iff()
				b.Forward(
					"agreeing on D's variables, the readings agree on C's, π keeping the sectors",
					func(c *Argument, agree Fact) {
						i := c.FixAs[Nat]("i")
						within := c.Assume()
						c.Show(
							"C's variable i reads D's variable π(i), of the same sector",
							By(Normalized, within, arity, renumbering.At(i), agree.At(c.TermAs[Nat]("π(i)"))))
					})
				b.Backward(
					"readings agreeing on C's variables, x and y agree on D's",
					func(c *Argument, agree Fact) {
						i := c.FixAs[Nat]("i")
						within := c.Assume()
						inC := c.Have(
							"i is a variable of C",
							"i < C.arity",
							ByArith(within, arity))
						back := c.TermAs[Nat]("ρ(i)")
						c.Show(
							"D's variable i = π(ρ(i)) is read at C's variable ρ(i), of the same sector",
							By(Normalized, inC, within, inverse.At(i), renumbering.At(back), agree.At(back)))
					})
			}))
		a.Show(
			"so reading along π is a triangular change of variables",
			ConeTriangularDef.Intro(By(into, onto, blocks)))
	}),
})}

// ConeBlockRotation — swapping the last two blocks of variables with their alphabets
// and sectors gives a triangular change of variables. The inverse swap restores each
// index, and both swaps fix the common prefix.
var ConeBlockRotation = coneBlockRotationThm{family.Add(registry.ProofEntry{
	Name: "ConeBlockRotation",
	Key:  "prop_8a8e71b61c680a3a",
	Build: family.Theorem(Statement{
		Binders: "∀P B:cone_context(A). ∀c n m:num.",
		Hypotheses: []string{
			"P.arity = c + n + m",
			"B.arity = c + m + n",
			"∀i:num. i < c ⇒ P.alphabet(i) = B.alphabet(i) ∧ P.sector(i) = B.sector(i)",
			"∀i:num. i < n ⇒ P.alphabet(c + i) = B.alphabet(c + m + i) ∧ P.sector(c + i) = B.sector(c + m + i)",
			"∀i:num. i < m ⇒ P.alphabet(c + n + i) = B.alphabet(c + i) ∧ P.sector(c + n + i) = B.sector(c + i)",
		},
		Conclusion: "∃σ:((num → num) → num → num). " +
			"    cone_triangular(P, B, σ) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < c ⇒ σ(x, i) = x(i)) ∧ " +
			"        (∀i:num. i < n ⇒ σ(x, c + i) = x(c + m + i)) ∧ " +
			"        (∀i:num. i < m ⇒ σ(x, c + n + i) = x(c + i)))",
		Abbrev: Abbrev{
			{Name: "π", Text: "λi:num. COND(i < c, i, COND(i < c + n, i + m, i - n))"},
			{Name: "ρ", Text: "λi:num. COND(i < c, i, COND(i < c + m, i + n, i - m))"},
			{Name: "read", Text: "λx:(num → num). λi:num. COND(i < P.arity, x(«π»(i)), 0)"},
		},
	},
		func(
			a *Argument,
			P, B *Expr[ConeContext[A]],
			c, n, m *Expr[Nat],
			sizeP, sizeB, prefix, first, second Fact,
		) {
			forward := a.Have(
				"π carries each variable to one with the same alphabet and sector, and ρ takes it back",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < P.arity"},
					Conclusion: "«π»(i) < P.arity ∧ " +
						"«ρ»(«π»(i)) = i ∧ " +
						"B.alphabet(«π»(i)) = P.alphabet(i) ∧ " +
						"B.sector(«π»(i)) = P.sector(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inside := b.Assume()
					pastPrefix := b.Unless(
						b.TermAs[Bool]("i < c"),
						"both maps fix the common prefix",
						Given(func(d *Argument, early Fact) {
							d.Show(
								"the same index has the same alphabet and sector",
								ByArith(inside, early, prefix.At(i)))
						}))
					b.Cases(b.TermAs[Bool]("i < c + n"))
					b.When(
						"the first block moves m places to the right",
						func(d *Argument, beforeEnd Fact) {
							offset := d.TermAs[Nat]("i - c")
							d.Show(
								"its offset is measured from c in P and from c + m in B",
								ByArith(pastPrefix, beforeEnd, sizeP, first.At(offset)))
						})
					b.Otherwise(
						"the second block moves n places to the left",
						func(d *Argument, afterFirst Fact) {
							offset := d.TermAs[Nat]("i - (c + n)")
							d.Show(
								"its offset is measured from c + n in P and from c in B",
								ByArith(afterFirst, inside, sizeP, second.At(offset)))
						})
				}))
			inverse := a.Have(
				"interchanging the block lengths gives the inverse on the whole index range",
				"∀k:num. k < P.arity ⇒ «ρ»(k) < P.arity ∧ «π»(«ρ»(k)) = k",
				ByArith(sizeP))
			π := a.TermAs[Fun[Nat, Nat]]("«π»")
			ρ := a.TermAs[Fun[Nat, Nat]]("«ρ»")
			a.Take(a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«read»"))
			a.Show(
				"read the assignment of B along π",
				SplitConj(
					Case(
						"this renumbering is triangular",
						ByArith(sizeP, sizeB, forward, inverse, ConeRenumberTriangular.At(P, B, π, ρ))),
					Case(
						"the three intervals lie below the cutoff and read the indicated coordinates",
						ByArith(sizeP))))
		}),
})}
