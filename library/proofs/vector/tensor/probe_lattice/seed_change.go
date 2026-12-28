// seed_change.go — the fresh seeds of an attached reading changed by bijections of their alphabets:
// the changed context is the attached context read along a triangular change of variables, so it is
// a context of the same cone value; and the two changes the chapter uses, each seed multiplied by a
// value of its own type, and each seed replaced by its inverse.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeSeedChange — changing the copy of each fresh seed i of the attached reading F(f) by a
// bijection σ(i, z) of the seed's alphabet, which may read the old part z of the assignment through
// the old variables of sectors within the seed's, gives a context with the cone value of the
// attached context: the changed body is the attached body read along the map that keeps the old
// letters and applies σ(i, z) to the copy of each seed, and that map is a triangular change of
// variables. It maps assignments to assignments, σ(i, z) keeping the seed's alphabet; it is onto,
// the inverse of σ(i, z) on the alphabet undoing it; and two assignments agree on the variables
// whose sectors lie within a sector J exactly where their images do, since σ(i, z) reads only old
// variables of sectors within the seed's and is one-to-one.
var ProbeSeedChange = probeSeedChangeThm{family.Add(registry.ProofEntry{
	Name: "ProbeSeedChange",
	Key:  "prop_4abd796f3aa3470b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀σ:(num → (num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"∀i:num. ∀z:(num → num). " +
				"    0 < i ∧ i < F.context.arity ∧ z ∈ cone_assignments(C) ⇒ " +
				"    bijective_on(F.context.alphabet(i), F.context.alphabet(i), σ(i, z))",
			"∀i c:num. " +
				"    0 < i ∧ i < F.context.arity ∧ c ∈ F.context.alphabet(i) ⇒ " +
				"    cone_type(C, F.context.sector(i), λz:(num → num). σ(i, z, c))",
		},
		Conclusion: "cone_context_on(K, ν, «changed») ∧ " +
			"cone_value(K, p, «changed») = cone_value(K, p, probe_attach(K, C, F, f))",
		Abbrev: Abbrev{
			// The probe read at f on the port and at the copies of the seeds, each changed by its map.
			{Name: "seeds", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), COND(i < F.context.arity, σ(i, «old»(x), x(C.arity + i - 1)), 0))"},
			{Name: "changed", Text: "cone_context_of(C.arity + (F.context.arity - 1), " +
				"    λi:num. COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1)), " +
				"    λi:num. COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), " +
				"    C.legs + F.context.legs, " +
				"    λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), " +
				"    λx:(num → num). " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), F.context.body(«seeds»(x))))"},
			// The change of variables: the old letters kept, the copy of the seed i - C.arity + 1
			// changed by the seed's map at the old part.
			{Name: "change", Text: "λx:(num → num). λi:num. " +
				"    COND(i < C.arity, " +
				"        x(i), " +
				"        COND(i < C.arity + (F.context.arity - 1), σ(i - C.arity + 1, «old»(x), x(i)), 0))"},
			// Its inverse: the copy of each seed changed back by the inverse of the seed's map on
			// the seed's alphabet.
			{Name: "unchange", Text: "λy:(num → num). λi:num. " +
				"    COND(i < C.arity, " +
				"        y(i), " +
				"        COND(i < C.arity + (F.context.arity - 1), " +
				"            inverse_on(F.context.alphabet(i - C.arity + 1), " +
				"                σ(i - C.arity + 1, «old»(y)), " +
				"                y(i)), " +
				"            0))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		σ *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
		functional, context, probe, argument, bijections, types Fact,
	) {
		attach := a.TermAs[ConeContext[A]]("probe_attach(K, C, F, f)")
		attached := a.Have(
			"the attached context is a context, an extension of C",
			"cone_context_on(K, ν, probe_attach(K, C, F, f))",
			By(
				tensor_functional.TensorFunctionalValuation.Read(functional),
				context,
				argument,
				probe,
				cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, f),
				cone_context.ConeExtensionContext.At(K, ν, C, attach, a.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
		sameAssignments := a.Have(
			"the changed context has the variables and alphabets of the attached one, so its assignments",
			"cone_assignments(probe_attach(K, C, F, f)) = cone_assignments(«changed»)",
			Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeAssignmentsDef)),
			Refl())
		letters := a.Have(
			"an assignment reads a letter of each variable's alphabet, and 0 past the variables",
			"∀x:(num → num). "+
				"    x ∈ cone_assignments(«changed») ⇔ "+
				"    (∀i:num. "+
				"        i < C.arity + (F.context.arity - 1) ⇒ "+
				"        x(i) ∈ COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1))) ∧ "+
				"    (∀i:num. ¬(i < C.arity + (F.context.arity - 1)) ⇒ x(i) = 0)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
		oldIn := a.Have(
			"the old part of an assignment is an assignment of C",
			"∀x:(num → num). x ∈ cone_assignments(«changed») ⇒ «old»(x) ∈ cone_assignments(C)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				oldLetters := b.Have(
					"on a variable of C, x reads a letter of C's alphabet",
					"∀i:num. i < C.arity ⇒ x(i) ∈ C.alphabet(i)",
					ByArith(letters.At(x), xIn))
				b.Show(
					"so the old part takes those letters and 0 elsewhere",
					Simp(
						Fwd(cone_context.ConeAssignmentPullDef),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(Normalized, oldLetters))
			}))
		seedRange := a.Have(
			"a variable past C's is the copy of the seed i - C.arity + 1",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"¬(i < C.arity)", "i < C.arity + (F.context.arity - 1)"},
				Conclusion: "0 < i - C.arity + 1 ∧ i - C.arity + 1 < F.context.arity",
			},
			ByArith())
		seedAt := a.Have(
			"at the copy of a seed, the letter lies in the seed's alphabet, "+
				"which the seed's map at the old part carries one to one onto itself",
			Statement{
				Binders: "∀x:(num → num). ∀i:num.",
				Hypotheses: []string{
					"x ∈ cone_assignments(«changed»)",
					"¬(i < C.arity)",
					"i < C.arity + (F.context.arity - 1)",
				},
				Conclusion: "x(i) ∈ F.context.alphabet(i - C.arity + 1) ∧ " +
					"injective_on(F.context.alphabet(i - C.arity + 1), σ(i - C.arity + 1, «old»(x))) ∧ " +
					"image(σ(i - C.arity + 1, «old»(x)), F.context.alphabet(i - C.arity + 1)) = " +
					"F.context.alphabet(i - C.arity + 1)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				i := b.FixAs[Nat]("i")
				copied := b.Assume()
				b.Show(
					"the copy's alphabet is the seed's, and the old part of x is an assignment of C",
					By(
						copied,
						letters.At(x),
						oldIn.At(x),
						seedRange.At(i),
						bijections.At(b.TermAs[Nat]("i - C.arity + 1"), b.TermAs[Fun[Nat, Nat]]("«old»(x)")),
						functions.BijectiveOnDef.At(
							b.TermAs[Set[Nat]]("F.context.alphabet(i - C.arity + 1)"),
							b.TermAs[Set[Nat]]("F.context.alphabet(i - C.arity + 1)"),
							b.TermAs[Fun[Nat, Nat]]("σ(i - C.arity + 1, «old»(x))"))))
			}))
		into := a.Have(
			"the change maps assignments to assignments",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«changed»)"},
				Conclusion: "«change»(x) ∈ cone_assignments(probe_attach(K, C, F, f))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				offVariables := b.Have(
					"past the variables the change reads 0",
					"∀i:num. ¬(i < C.arity + (F.context.arity - 1)) ⇒ «change»(x, i) = 0",
					ByArith())
				onVariables := b.Have(
					"on a variable the change reads a letter of its alphabet",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < C.arity + (F.context.arity - 1)"},
						Conclusion: "«change»(x, i) ∈ " +
							"COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						variable := c.Assume()
						c.Cases(c.TermAs[Bool]("i < C.arity"))
						c.When(
							"an old variable keeps its letter",
							func(d *Argument, old Fact) {
								d.Show(
									"a letter of C's alphabet",
									By(old, variable, xIn, letters.At(x)))
							})
						c.Otherwise(
							"the copy of a seed is the image of its letter under the seed's map",
							func(d *Argument, copied Fact) {
								s := d.Conjuncts(
									GroupPremises(xIn, copied, variable, seedAt.At(x, i)),
									"x(i) is a letter of the seed's alphabet",
									"which the seed's map carries one to one",
									"and onto itself")
								d.Show(
									"which lies in the image of the alphabet, the alphabet itself",
									BySets(copied, variable, s[0], s[2]))
							})
					}))
				b.Show(
					"so the changed letters make an assignment",
					By(sameAssignments, letters.At(b.TermAs[Fun[Nat, Nat]]("«change»(x)")), offVariables, onVariables))
			}))
		onto := a.Have(
			"every assignment is the change of the assignment with each seed's letter changed back",
			Statement{
				Binders:    "∀y:(num → num).",
				Hypotheses: []string{"y ∈ cone_assignments(probe_attach(K, C, F, f))"},
				Conclusion: "∃x:(num → num). x ∈ cone_assignments(«changed») ∧ «change»(x) = y",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]("y")
				yAttached := b.Assume()
				yIn := b.Have(
					"y is an assignment of the changed context",
					"y ∈ cone_assignments(«changed»)",
					By(sameAssignments, yAttached))
				unchanged := b.TermAs[Fun[Nat, Nat]]("«unchange»(y)")
				keepsOld := b.Have(
					"changing the seeds' letters back keeps the old part",
					"«old»(«unchange»(y)) = «old»(y)",
					Simp(Fwd(cone_context.ConeAssignmentPullDef)),
					Funext(),
					ByArith())
				preimages := b.Have(
					"at the copy of a seed, the inverse of the seed's map on the "+
						"alphabet gives a letter of the alphabet that the map carries to y(i)",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"¬(i < C.arity)", "i < C.arity + (F.context.arity - 1)"},
						Conclusion: "inverse_on(F.context.alphabet(i - C.arity + 1), " +
							"    σ(i - C.arity + 1, «old»(y)), " +
							"    y(i)) ∈ " +
							"F.context.alphabet(i - C.arity + 1) ∧ " +
							"σ(i - C.arity + 1, " +
							"    «old»(y), " +
							"    inverse_on(F.context.alphabet(i - C.arity + 1), σ(i - C.arity + 1, «old»(y)), y(i))) = " +
							"y(i)",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						copied := c.Assume()
						s := c.Conjuncts(
							GroupPremises(yIn, copied, seedAt.At(y, i)),
							"y(i) is a letter of the seed's alphabet",
							"which the seed's map carries one to one",
							"and onto itself")
						alphabet := c.TermAs[Set[Nat]]("F.context.alphabet(i - C.arity + 1)")
						seedMap := c.TermAs[Fun[Nat, Nat]]("σ(i - C.arity + 1, «old»(y))")
						letter := c.TermAs[Nat]("y(i)")
						c.Show(
							"y(i) lies in the image of the alphabet, where the inverse is a preimage in the alphabet",
							By(
								s[0],
								s[2],
								functions.InverseOnIn.At(alphabet, seedMap, letter),
								functions.InverseOnRight.At(alphabet, seedMap, letter)))
					}))
				member := b.Have(
					"the letters changed back lie in the alphabets",
					"«unchange»(y) ∈ cone_assignments(«changed»)",
					Derive(func(c *Argument) {
						onVariables := c.Have(
							"on a variable the letter changed back lies in its alphabet",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < C.arity + (F.context.arity - 1)"},
								Conclusion: "«unchange»(y, i) ∈ " +
									"COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1))",
							},
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								variable := d.Assume()
								d.Cases(d.TermAs[Bool]("i < C.arity"))
								d.When(
									"an old variable keeps its letter",
									func(e *Argument, old Fact) {
										e.Show(
											"a letter of C's alphabet",
											By(old, variable, yIn, letters.At(y)))
									})
								d.Otherwise(
									"at the copy of a seed the preimage lies in the seed's alphabet",
									func(e *Argument, copied Fact) {
										e.Show(
											"the copy's alphabet",
											By(copied, variable, preimages.At(i)))
									})
							}))
						c.Show(
							"so the letters changed back make an assignment",
							ByArith(letters.At(unchanged), onVariables))
					}))
				inverse := b.Have(
					"and the change carries them to y",
					"«change»(«unchange»(y)) = y",
					keepsOld.Rw(),
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < C.arity + (F.context.arity - 1)"))
						c.When(
							"on a variable",
							func(d *Argument, variable Fact) {
								d.Cases(d.TermAs[Bool]("i < C.arity"))
								d.When(
									"an old variable is left alone",
									func(e *Argument, old Fact) {
										e.Show(
											"both read y(i)",
											By(old))
									})
								d.Otherwise(
									"at the copy of a seed the map carries the preimage to y(i)",
									func(e *Argument, copied Fact) {
										e.Show(
											"the seed's map at the preimage of y(i)",
											By(copied, variable, preimages.At(i)))
									})
							})
						c.Otherwise(
							"past the variables both read 0",
							func(d *Argument, off Fact) {
								d.Show(
									"y is 0 there",
									ByArith(off, yIn, letters.At(y)))
							})
					}))
				b.Take(unchanged)
				b.Show(
					"so the assignment changed back is the one",
					By(member, inverse))
			}))
		valuesAgree := a.Have(
			"at two assignments agreeing on C's variables of sectors within J, "+
				"the map of a seed of sector within J takes a letter to one value",
			Statement{
				Binders: "∀J:prod(real, real). ∀x y:(num → num). ∀i c:num.",
				Hypotheses: []string{
					"x ∈ cone_assignments(«changed»)",
					"y ∈ cone_assignments(«changed»)",
					"¬(i < C.arity)",
					"i < C.arity + (F.context.arity - 1)",
					"sector_within(F.context.sector(i - C.arity + 1), J)",
					"∀k:num. k < C.arity ∧ sector_within(C.sector(k), J) ⇒ x(k) = y(k)",
					"c ∈ F.context.alphabet(i - C.arity + 1)",
				},
				Conclusion: "σ(i - C.arity + 1, «old»(x), c) = σ(i - C.arity + 1, «old»(y), c)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Real, Real]]("J")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				i := b.FixAs[Nat]("i")
				c := b.FixAs[Nat]("c")
				given := b.Conjuncts(
					b.Assume(),
					"x is an assignment",
					"y is an assignment",
					"i is past C's variables",
					"i is a variable",
					"the seed's sector lies within J",
					"x and y agree on C's variables of sectors within J",
					"c is a letter of the seed's alphabet")
				seed := b.TermAs[Nat]("i - C.arity + 1")
				oldAgree := b.Have(
					"a sector within the seed's lies within J, so the old parts agree on its variables",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k < C.arity",
							"sector_within(C.sector(k), F.context.sector(i - C.arity + 1))",
						},
						Conclusion: "«old»(x, k) = «old»(y, k)",
					},
					Simp(Fwd(cone_context.ConeAssignmentPullDef)),
					By(given[5], given[4], plane_sector.SectorWithinDef, real_construction.LessEqTrans))
				b.Show(
					"and the seed's map at the letter has the seed's type, reading only those",
					By(
						given[2],
						given[3],
						given[0],
						given[1],
						given[6],
						oldAgree,
						seedRange.At(i),
						types.At(seed, c),
						oldIn.At(x),
						oldIn.At(y),
						cone_context.ConeTypeDef.At(
							C,
							b.TermAs[Prod[Real, Real]]("F.context.sector(i - C.arity + 1)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λz:(num → num). σ(i - C.arity + 1, z, c)"))))
			}))
		blocks := a.Have(
			"two assignments agree on the variables of sectors within J exactly where their changes do",
			Statement{
				Binders:    "∀J:prod(real, real). ∀x y:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«changed»)", "y ∈ cone_assignments(«changed»)"},
				Conclusion: "(∀i:num. " +
					"    i < C.arity + (F.context.arity - 1) ∧ " +
					"    sector_within(COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), J) ⇒ " +
					"    x(i) = y(i)) ⇔ " +
					"(∀i:num. " +
					"    i < C.arity + (F.context.arity - 1) ∧ " +
					"    sector_within(COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), J) ⇒ " +
					"    «change»(x, i) = «change»(y, i))",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[Prod[Real, Real]]("J")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				assigned := b.Conjuncts(
					b.Assume(),
					"x is an assignment",
					"y is an assignment")
				b.Iff()
				b.Forward(
					"agreeing assignments have agreeing changes",
					func(c *Argument, agree Fact) {
						oldAgree := c.Have(
							"in particular they agree on C's variables of sectors within J",
							"∀k:num. k < C.arity ∧ sector_within(C.sector(k), J) ⇒ x(k) = y(k)",
							ByArith(agree))
						i := c.FixAs[Nat]("i")
						w := c.Conjuncts(
							c.Assume(),
							"i is a variable",
							"its sector lies within J")
						c.Cases(c.TermAs[Bool]("i < C.arity"))
						c.When(
							"an old variable keeps its letter",
							func(d *Argument, old Fact) {
								d.Show(
									"where x and y agree",
									By(old, w[0], w[1], agree.At(i)))
							})
						c.Otherwise(
							"at the copy of a seed the letters agree, and the seed's maps agree at the letter",
							func(d *Argument, copied Fact) {
								s := d.Conjuncts(
									GroupPremises(assigned[0], copied, w[0], seedAt.At(x, i)),
									"x(i) is a letter of the seed's alphabet",
									"which the seed's map carries one to one",
									"and onto itself")
								d.Show(
									"so the two images agree",
									By(
										copied,
										w[0],
										w[1],
										assigned[0],
										assigned[1],
										oldAgree,
										s[0],
										agree.At(i),
										valuesAgree.At(J, x, y, i, d.TermAs[Nat]("x(i)"))))
							})
					})
				b.Backward(
					"assignments with agreeing changes agree",
					func(c *Argument, agree Fact) {
						oldAgree := c.Have(
							"the changes keep C's variables, so x and y agree on those of sectors within J",
							"∀k:num. k < C.arity ∧ sector_within(C.sector(k), J) ⇒ x(k) = y(k)",
							ByArith(agree))
						i := c.FixAs[Nat]("i")
						w := c.Conjuncts(
							c.Assume(),
							"i is a variable",
							"its sector lies within J")
						c.Cases(c.TermAs[Bool]("i < C.arity"))
						c.When(
							"an old variable is its own change",
							func(d *Argument, old Fact) {
								d.Show(
									"where the changes agree",
									By(old, w[0], w[1], agree.At(i)))
							})
						c.Otherwise(
							"at the copy of a seed the seed's map at the old part of x takes both letters to one",
							func(d *Argument, copied Fact) {
								s := d.Conjuncts(
									GroupPremises(assigned[0], copied, w[0], seedAt.At(x, i)),
									"x(i) is a letter of the seed's alphabet",
									"which the seed's map at the old part of x carries one to one",
									"and onto itself")
								t := d.Conjuncts(
									GroupPremises(assigned[1], copied, w[0], seedAt.At(y, i)),
									"y(i) is a letter of the seed's alphabet",
									"which the seed's map at the old part of y carries one to one",
									"and onto itself")
								same := d.Have(
									"the seed's maps at the two old parts agree at y(i)",
									"σ(i - C.arity + 1, «old»(x), y(i)) = σ(i - C.arity + 1, «old»(y), y(i))",
									By(
										copied,
										w[0],
										w[1],
										assigned[0],
										assigned[1],
										oldAgree,
										t[0],
										valuesAgree.At(J, x, y, i, d.TermAs[Nat]("y(i)"))))
								images := d.Have(
									"so the map at the old part of x takes x(i) and y(i) to one letter",
									"σ(i - C.arity + 1, «old»(x), x(i)) = σ(i - C.arity + 1, «old»(x), y(i))",
									By(copied, w[0], w[1], agree.At(i), same))
								d.Show(
									"and that map is one-to-one on the seed's alphabet",
									By(
										images,
										s[0],
										t[0],
										s[1],
										functions.InjectiveOnDef.At(
											d.TermAs[Set[Nat]]("F.context.alphabet(i - C.arity + 1)"),
											d.TermAs[Fun[Nat, Nat]]("σ(i - C.arity + 1, «old»(x))"))))
							})
					})
			}))
		triangular := a.Have(
			"so the change is a triangular change of variables from the changed context to the attached one",
			"cone_triangular(probe_attach(K, C, F, f), «changed», «change»)",
			Unfold(cone_reindex.ConeTriangularDef),
			By(into, onto, blocks))
		body := a.Have(
			"the changed body is the attached body read along the change",
			"∀x:(num → num). «changed».body(x) = probe_attach(K, C, F, f).body(«change»(x))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				keepsOld := b.Have(
					"the change keeps the old part",
					"«old»(«change»(x)) = «old»(x)",
					Simp(Fwd(cone_context.ConeAssignmentPullDef)),
					Funext(),
					ByArith())
				seeds := b.Have(
					"the probe reads f at the old part on the port and the changed copy at each seed",
					"(λi:num. COND(i = 0, f(«old»(«change»(x))), «change»(x, C.arity + i - 1))) = «seeds»(x)",
					Funext(),
					keepsOld.Rw(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i = 0"))
						c.When(
							"at the port both read f at the old part",
							func(d *Argument, port Fact) {
								d.Show(
									"the same reading",
									By(port))
							})
						c.Otherwise(
							"at a seed the copy C.arity + i - 1 is past C's variables and reads the seed i",
							func(d *Argument, seed Fact) {
								index := d.Have(
									"the copy is a variable exactly where i is a seed, and is read back as i",
									"C.arity + i - 1 - C.arity + 1 = i ∧ "+
										"¬(C.arity + i - 1 < C.arity) ∧ "+
										"(C.arity + i - 1 < C.arity + (F.context.arity - 1) ⇔ i < F.context.arity)",
									ByArith(seed))
								d.Show(
									"so both apply the seed's map to the copy",
									By(seed, index))
							})
					}))
				b.Show(
					"so the two bodies are one juxtaposition",
					Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeBodyDef)),
					By(keepsOld, seeds))
			}))
		d := cone_probe.AttachClauses(a, cone_probe.ProbeAttachData.At(K, C, F, f))
		along := a.Have(
			"the changed context reads the attached one along the change",
			"cone_reads_along(probe_attach(K, C, F, f), «changed», «change»)",
			By(
				body,
				d.Legs,
				d.Site,
				cone_context.ConeReadsAlongDef.At(
					attach,
					a.TermAs[ConeContext[A]]("«changed»"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«change»"))))
		a.Show(
			"so reading the attached context along the change keeps its cone value",
			By(
				functional,
				attached,
				triangular,
				along,
				d.Arity,
				d.Alphabet,
				d.Sector,
				cone_context.ConeAlphabets.Read(attached),
				cone_reindex.ConeValueReindex.At(
					K,
					ν,
					p,
					attach,
					a.TermAs[ConeContext[A]]("«changed»"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«change»"))))
	}),
})}

// ProbeSeedShift — multiplying each fresh seed of the attached reading F(f) by a value h(i) of C,
// of the seed's type and in its alphabet, gives a context with the cone value of the attached
// context. It is a change of the fresh seeds (ProbeSeedChange): multiplying by h(i) at an
// assignment of C is a bijection of the seed's alphabet, the group of the seed
// (group.MulRightBijectiveOn); and a letter times h(i) has the seed's type, h(i) having it.
var ProbeSeedShift = probeSeedShiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeSeedShift",
	Key:  "prop_fe299c058c1bbc12",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀h:(num → (num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"∀i:num. " +
				"    0 < i ∧ i < F.context.arity ⇒ " +
				"    cone_type(C, F.context.sector(i), h(i)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C) ⇒ h(i, x) ∈ F.context.alphabet(i))",
		},
		Conclusion: "cone_context_on(K, ν, «shifted») ∧ " +
			"cone_value(K, p, «shifted») = cone_value(K, p, probe_attach(K, C, F, f))",
		Abbrev: Abbrev{
			// The probe read at f on the port and at the copies of the seeds, each multiplied by h.
			{Name: "seeds", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, " +
				"        f(«old»(x)), " +
				"        COND(i < F.context.arity, F.group(i).mul(x(C.arity + i - 1), h(i, «old»(x))), 0))"},
			{Name: "shifted", Text: "cone_context_of(C.arity + (F.context.arity - 1), " +
				"    λi:num. COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1)), " +
				"    λi:num. COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), " +
				"    C.legs + F.context.legs, " +
				"    λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), " +
				"    λx:(num → num). " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), F.context.body(«seeds»(x))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		h *Arrow2[Nat, Fun[Nat, Nat], Nat],
		functional, context, probe, argument, seedValues Fact,
	) {
		bijections := a.Have(
			"multiplying by a seed's value at an assignment of C is a bijection of the seed's alphabet",
			Statement{
				Binders:    "∀i:num. ∀z:(num → num).",
				Hypotheses: []string{"0 < i ∧ i < F.context.arity ∧ z ∈ cone_assignments(C)"},
				Conclusion: "bijective_on(F.context.alphabet(i), " +
					"    F.context.alphabet(i), " +
					"    λc:num. F.group(i).mul(c, h(i, z)))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Fun[Nat, Nat]]("z")
				given := b.Assume()
				seedGroup := b.Have(
					"the seed's group is a group",
					"group_on(F.group(i))",
					By(
						given,
						cone_probe.ProbeGroupsAbelian.Read(probe).At(i),
						abelian_group.GroupOn.At(b.TermAs[GroupOps[Nat]]("F.group(i)"))))
				carrier := b.Have(
					"on the seed's alphabet",
					"F.context.alphabet(i) = F.group(i).carrier",
					By(given, cone_probe.ProbeGroupsAbelian.Read(probe).At(i)))
				valueIn := b.Have(
					"which holds the seed's value at z",
					"h(i, z) ∈ F.group(i).carrier",
					By(given, carrier, seedValues.At(i)))
				b.Do(carrier.Rw())
				b.Show(
					"and multiplying on the right by an element maps a group one-to-one onto itself",
					By(valueIn, group.MulRightBijectiveOn.Read(seedGroup).AsFact().At(b.TermAs[Nat]("h(i, z)"))))
			}))
		types := a.Have(
			"a letter times a seed's value has the seed's type, the value having it",
			Statement{
				Binders:    "∀i c:num.",
				Hypotheses: []string{"0 < i ∧ i < F.context.arity ∧ c ∈ F.context.alphabet(i)"},
				Conclusion: "cone_type(C, F.context.sector(i), λz:(num → num). F.group(i).mul(c, h(i, z)))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("c")
				given := b.Assume()
				sector := b.TermAs[Prod[Real, Real]]("F.context.sector(i)")
				b.Show(
					"assignments agreeing on the variables of sectors within the seed's give the value one letter",
					By(
						given,
						seedValues.At(i),
						cone_context.ConeTypeDef.At(C, sector, b.TermAs[Fun[Fun[Nat, Nat], Nat]]("h(i)")),
						cone_context.ConeTypeDef.At(
							C, sector, b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λz:(num → num). F.group(i).mul(c, h(i, z))"))))
			}))
		a.Show(
			"so the shifted context is the attached one with each seed changed by a bijection of its alphabet",
			By(
				functional,
				context,
				probe,
				argument,
				bijections,
				types,
				ProbeSeedChange.At(
					K,
					ν,
					p,
					X,
					I,
					C,
					F,
					f,
					a.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]](
						"λi:num. λz:(num → num). λc:num. F.group(i).mul(c, h(i, z))"))))
	}),
})}

// ProbeSeedInverse — replacing the copy of each fresh seed of the attached reading F(f) by its inverse
// in the seed's group gives a context with the cone value of the attached context. It is a change of
// the fresh seeds (ProbeSeedChange): inverting is a bijection of the seed's alphabet, the group of the
// seed (group.InvBijectiveOn); and the inverse of a letter reads no variable, so it has every type.
var ProbeSeedInverse = probeSeedInverseThm{family.Add(registry.ProofEntry{
	Name: "ProbeSeedInverse",
	Key:  "prop_f505251231e5a12e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "cone_context_on(K, ν, «inverted») ∧ " +
			"cone_value(K, p, «inverted») = cone_value(K, p, probe_attach(K, C, F, f))",
		Abbrev: Abbrev{
			// The probe read at f on the port and at the inverse of the copy of each seed.
			{Name: "seeds", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), COND(i < F.context.arity, F.group(i).inv(x(C.arity + i - 1)), 0))"},
			{Name: "inverted", Text: "cone_context_of(C.arity + (F.context.arity - 1), " +
				"    λi:num. COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1)), " +
				"    λi:num. COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), " +
				"    C.legs + F.context.legs, " +
				"    λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), " +
				"    λx:(num → num). " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), F.context.body(«seeds»(x))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		functional, context, probe, argument Fact,
	) {
		bijections := a.Have(
			"inverting in a seed's group is a bijection of the seed's alphabet",
			Statement{
				Binders:    "∀i:num. ∀z:(num → num).",
				Hypotheses: []string{"0 < i ∧ i < F.context.arity ∧ z ∈ cone_assignments(C)"},
				Conclusion: "bijective_on(F.context.alphabet(i), F.context.alphabet(i), F.group(i).inv)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Fun[Nat, Nat]]("z")
				given := b.Assume()
				seedGroup := b.Have(
					"the seed's group is a group",
					"group_on(F.group(i))",
					By(
						given,
						cone_probe.ProbeGroupsAbelian.Read(probe).At(i),
						abelian_group.GroupOn.At(b.TermAs[GroupOps[Nat]]("F.group(i)"))))
				carrier := b.Have(
					"on the seed's alphabet",
					"F.context.alphabet(i) = F.group(i).carrier",
					By(given, cone_probe.ProbeGroupsAbelian.Read(probe).At(i)))
				b.Do(carrier.Rw())
				b.Show(
					"and inverting maps a group one-to-one onto itself",
					By(group.InvBijectiveOn.Read(seedGroup)))
			}))
		types := a.Have(
			"the inverse of a letter reads no variable of C, so it has the seed's type",
			Statement{
				Binders:    "∀i c:num.",
				Hypotheses: []string{"0 < i ∧ i < F.context.arity ∧ c ∈ F.context.alphabet(i)"},
				Conclusion: "cone_type(C, F.context.sector(i), λz:(num → num). F.group(i).inv(c))",
			},
			By(cone_context.ConeTypeDef))
		a.Show(
			"so the inverted context is the attached one with each seed changed by a bijection of its alphabet",
			By(
				functional,
				context,
				probe,
				argument,
				bijections,
				types,
				ProbeSeedChange.At(
					K,
					ν,
					p,
					X,
					I,
					C,
					F,
					f,
					a.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λi:num. λz:(num → num). F.group(i).inv"))))
	}),
})}
