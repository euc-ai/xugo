// finite_product.go — a finite product of finite abelian groups realized on
// a natural-number carrier: the tuples are numbered, the operations are
// transported through the numbering, and the coordinate projections are
// homomorphisms that separate points and are jointly onto.

package group_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// tupleAlphabet numbers the finite set of tuples with zeroes off J.
// A choice on J is encoded after replacing its inactive tail.
func tupleAlphabet(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀J:set(I). ∀C:(I → set(num)).",
		Hypotheses: []string{"finite(J)", "∀i:I. i ∈ J ⇒ finite(C(i))"},
		Conclusion: "∃K:set(num). ∃d:(num → I → num). ∃c:((I → num) → num). " +
			"    finite(K) ∧ " +
			"    (∀x:num. ∀i:I. x ∈ K ∧ i ∈ J ⇒ d(x, i) ∈ C(i)) ∧ " +
			"    (∀x y:num. x ∈ K ∧ y ∈ K ∧ (∀i:I. i ∈ J ⇒ d(x, i) = d(y, i)) ⇒ x = y) ∧ " +
			"    (∀v:(I → num). (∀i:I. i ∈ J ⇒ v(i) ∈ C(i)) ⇒ c(v) ∈ K ∧ (∀i:I. i ∈ J ⇒ d(c(v), i) = v(i)))",
	}, func(
		a *Argument,
		J *Expr[Set[indexed_functions.I]],
		C *Arrow[indexed_functions.I, Set[Nat]],
		factors Fact,
	) {
		words := a.TermAs[Set[Fun[indexed_functions.I, Nat]]]("«words»")
		finiteWords := a.Have(
			"Finitely many coordinates each have finitely many choices",
			"finite(«words»)",
			By(factors, indexed_functions.IndexedFunctionsFinite))
		f, _ := a.ObtainAs[Fun[Fun[indexed_functions.I, Nat], Nat]](
			"Number the tuples without repetitions",
			"∃f:((I → num) → num). injective_on(«words», f)",
			By(finiteWords, num_segment.FiniteNumberingFrom.At(words, a.TermAs[Nat]("0"))))
		a.Take(a.TermAs[Set[Nat]]("image(f, «words»)"))
		a.Take(a.TermAs[Fun2[Nat, indexed_functions.I, Nat]]("«decode»"))
		a.Take(
			a.TermAs[Fun[Fun[indexed_functions.I, Nat], Nat]]("λv:(I → num). f(override_on(J, v, λi:I. 0))"))
		a.Show(
			"Use the inverse numbering on the image",
			SplitConjAll(
				Case(
					"The set of codes is finite",
					By(finiteWords, finite_set.FiniteImage)),
				Case(
					"Every code decodes to an admissible tuple",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]()
						b.FixAs[indexed_functions.I]()
						active := b.Assume()
						b.Show(
							"Read the coordinate of the inverse image",
							By(active, functions.InverseOnIn.At(words, f, x), indexed_functions.IndexedFunctionsCoordinate))
					})),
				Case(
					"The active coordinates determine the code",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						y := b.FixAs[Nat]("y")
						agree := b.Assume()
						same := b.Have(
							"The decoded tuples also agree off the index set",
							"«decode»(x) = «decode»(y)",
							By(
								agree,
								functions.InverseOnIn.At(words, f, x),
								functions.InverseOnIn.At(words, f, y),
								indexed_functions.IndexedFunctionsExtensional.At(
									J,
									b.TermAs[Fun[indexed_functions.I, Nat]]("λi:I. 0"),
									C,
									b.TermAs[Fun[indexed_functions.I, Nat]]("«decode»(x)"),
									b.TermAs[Fun[indexed_functions.I, Nat]]("«decode»(y)"))))
						b.Show(
							"Numbering the common tuple recovers both codes",
							By(same, agree, functions.InverseOnRight.At(words, f, x), functions.InverseOnRight.At(words, f, y)))
					})),
				Case(
					"Every choice on the active coordinates has a code",
					Derive(func(b *Argument) {
						b.FixAs[Fun[indexed_functions.I, Nat]]("v")
						valid := b.Assume()
						padded := b.Have(
							"The zero extension belongs to the finite tuple set",
							"override_on(J, v, λi:I. 0) ∈ «words»",
							By(valid, indexed_functions.OverrideIndexedFunctions))
						b.Show(
							"Encode this extension",
							SplitConj(Case(
								"Its number belongs to the image",
								By(padded, set_image.FunInImage)),
								Case(
									"The inverse numbering recovers each prescribed value",
									Derive(func(c *Argument) {
										c.FixAs[indexed_functions.I]()
										c.Assume()
										c.Show(
											"On the active set the extension agrees with the input",
											Simp(Fwd(functions.InverseOnLeft)),
											Simp(Fwd(functions.OverrideOnDef)),
											Basic())
									}))))
					}))))
	})
}

// tupleGroup transports the operations through the code. Equality can
// be tested in the factors, so each group identity descends separately.
func tupleGroup(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀J:set(I). " +
			"∀B:(I → group_ops(num)). " +
			"∀K:set(num). " +
			"∀d:(num → I → num). " +
			"∀c:((I → num) → num).",
		Hypotheses: []string{
			"∀i:I. i ∈ J ⇒ abelian_group_on(B(i))",
			"∀x:num. ∀i:I. x ∈ K ∧ i ∈ J ⇒ d(x, i) ∈ B(i).carrier",
			"∀x y:num. x ∈ K ∧ y ∈ K ∧ (∀i:I. i ∈ J ⇒ d(x, i) = d(y, i)) ⇒ x = y",
			"∀v:(I → num). (∀i:I. i ∈ J ⇒ v(i) ∈ B(i).carrier) ⇒ c(v) ∈ K ∧ (∀i:I. i ∈ J ⇒ d(c(v), i) = v(i))",
		},
		Conclusion: "∃X:group_ops(num). " +
			"    X.carrier = K ∧ " +
			"    abelian_group_on(X) ∧ " +
			"    (∀i:I. i ∈ J ⇒ group_homomorphism(X, B(i), λx:num. d(x, i)))",
	}, func(
		a *Argument,
		J *Expr[Set[indexed_functions.I]],
		B *Arrow[indexed_functions.I, GroupOps[Nat]],
		K *Expr[Set[Nat]],
		d *Arrow2[Nat, indexed_functions.I, Nat],
		c *Arrow[Fun[indexed_functions.I, Nat], Nat],
		abelian, coordinate, separate, encode Fact,
	) {
		e, unitDef := a.LetAs[Nat]("e", "c(λi:I. B(i).one)")
		_, invDef := a.LetAs[Fun[Nat, Nat]]("t", "λx:num. c(λi:I. B(i).inv(d(x, i)))")
		_, mulDef := a.LetAs[Fun2[Nat, Nat, Nat]]("m", "λx y:num. c(λi:I. B(i).mul(d(x, i), d(y, i)))")
		unit := a.Have(
			"The tuple of units gives the identity code",
			"e ∈ K ∧ (∀i:I. i ∈ J ⇒ d(e, i) = B(i).one)",
			By(
				unitDef,
				encode.At(a.TermAs[Fun[indexed_functions.I, Nat]]("λi:I. B(i).one")),
				abelian,
				abelian_group.GroupOn,
				group.OneIn))
		inverse := a.Have(
			"The inverse code represents the coordinatewise inverses",
			"∀x:num. x ∈ K ⇒ t(x) ∈ K ∧ (∀i:I. i ∈ J ⇒ d(t(x), i) = B(i).inv(d(x, i)))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				inK := b.Assume()
				valid := b.Have(
					"Inversion stays inside the respective carriers",
					"∀i:I. i ∈ J ⇒ B(i).inv(d(x, i)) ∈ B(i).carrier",
					By(inK, abelian, coordinate.At(x), abelian_group.GroupOn, group.InvIn))
				b.Show(
					"Encode this tuple",
					By(invDef, valid, encode.At(b.TermAs[Fun[indexed_functions.I, Nat]]("λi:I. B(i).inv(d(x, i))"))))
			}))
		product := a.Have(
			"Multiplication represents the coordinatewise product",
			Statement{
				Binders:    "∀x y:num.",
				Hypotheses: []string{"x ∈ K", "y ∈ K"},
				Conclusion: "m(x, y) ∈ K ∧ (∀i:I. i ∈ J ⇒ d(m(x, y), i) = B(i).mul(d(x, i), d(y, i)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				y := b.FixAs[Nat]("y")
				inK := b.Assume()
				valid := b.Have(
					"Each product belongs to its factor",
					"∀i:I. i ∈ J ⇒ B(i).mul(d(x, i), d(y, i)) ∈ B(i).carrier",
					By(inK, abelian, coordinate.At(x), coordinate.At(y), abelian_group.GroupOn, group.MulIn))
				b.Show(
					"Encode these products",
					By(
						mulDef,
						valid,
						encode.At(b.TermAs[Fun[indexed_functions.I, Nat]]("λi:I. B(i).mul(d(x, i), d(y, i))"))))
			}))
		X := a.TermAs[GroupOps[Nat]]("«productGroup»")
		a.Take(X)
		identity := a.Conjuncts(
			unit,
			"The unit code belongs to K",
			"Its coordinates are units")
		laws := a.Have(
			"These operations make the codes a group",
			"group_on(«productGroup»)",
			Unfold(group.GroupOn),
			SplitConjAll(
				Case(
					"The unit is a code",
					By(identity[0])),
				Case(
					"Products stay in the alphabet",
					By(product)),
				Case(
					"Inverses stay in the alphabet",
					By(inverse)),
				Case(
					"Multiplication is associative",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						y := b.FixAs[Nat]("y")
						z := b.FixAs[Nat]("z")
						inK := b.Assume()
						xy := b.TermAs[Nat]("m(x, y)")
						yz := b.TermAs[Nat]("m(y, z)")
						agree := b.Have(
							"The two bracketings agree in every factor",
							"∀i:I. i ∈ J ⇒ d(«rightProduct», i) = d(«leftProduct», i)",
							Derive(func(g *Argument) {
								i := g.FixAs[indexed_functions.I]("i")
								active := g.Assume()
								factor := B.Apply(i)
								g.Show(
									"Decode both multiplications and apply associativity in the factor",
									By(
										active,
										inK,
										abelian.At(i),
										coordinate.At(x, i),
										coordinate.At(y, i),
										coordinate.At(z, i),
										product.At(x, y),
										product.At(y, z),
										product.At(x, yz),
										product.At(xy, z),
										abelian_group.GroupOn.At(factor),
										group.AssocOn.At(factor, d.Apply(x, i), d.Apply(y, i), d.Apply(z, i))))
							}))
						b.Show(
							"The coordinates separate the two products",
							By(
								inK,
								agree,
								product.At(x, y),
								product.At(y, z),
								product.At(x, yz),
								product.At(xy, z),
								separate.At(b.TermAs[Nat]("«rightProduct»"), b.TermAs[Nat]("«leftProduct»"))))
					})),
				Case(
					"The unit acts on the left",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						inK := b.Assume()
						b.Show(
							"Each factor cancels its unit",
							By(
								identity[0],
								inK,
								separate.At(b.TermAs[Nat]("m(e, x)"), x),
								product.At(e, x),
								identity[1],
								coordinate.At(x),
								abelian,
								abelian_group.GroupOn,
								group.LeftIdentityOn))
					})),
				Case(
					"The inverse acts on the left",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						inK := b.Assume()
						b.Show(
							"The product has precisely the coordinates of the unit",
							By(
								identity[0],
								inK,
								separate.At(b.TermAs[Nat]("m(t(x), x)"), e),
								product.At(b.TermAs[Nat]("t(x)"), x),
								inverse.At(x),
								identity[1],
								coordinate.At(x),
								abelian,
								abelian_group.GroupOn,
								group.LeftInverseOn))
					}))))
		a.Show(
			"The coded group is abelian and has the required projections",
			SplitConjAll(
				Case(
					"Its alphabet is K",
					By(group.GroupCarrierDef)),
				Case(
					"Commutativity also holds coordinatewise",
					Derive(func(b *Argument) {
						commute := b.Have(
							"Switching the two inputs does not change the product",
							"∀x y:num. x ∈ K ∧ y ∈ K ⇒ m(x, y) = m(y, x)",
							Derive(func(g *Argument) {
								x := g.FixAs[Nat]("x")
								y := g.FixAs[Nat]("y")
								inK := g.Assume()
								g.Show(
									"The factors commute and separate codes",
									By(
										inK,
										separate.At(g.TermAs[Nat]("m(x, y)"), g.TermAs[Nat]("m(y, x)")),
										product.At(x, y),
										product.At(y, x),
										coordinate.At(x),
										coordinate.At(y),
										abelian,
										abelian_group.CommOn))
							}))
						b.Show(
							"This is the extra abelian law",
							By(laws, commute, abelian_group.AbelianGroupOn.At(X)))
					})),
				Case(
					"Every active projection is a homomorphism",
					Derive(func(b *Argument) {
						i := b.FixAs[indexed_functions.I]()
						active := b.Assume()
						b.Show(
							"The projection lands in the factor and preserves multiplication",
							Unfold(GroupHomomorphism),
							By(laws, active, abelian.At(i), coordinate, product, abelian_group.GroupOn))
					}))))
	})
}

// FiniteProductGroup realizes a finite product of finite abelian groups
// on a natural-number carrier. Its projections separate points, and
// every admissible tuple is attained, even for the empty product.
var FiniteProductGroup = finiteProductGroupThm{family.Add(registry.ProofEntry{
	Name: "FiniteProductGroup",
	Key:  "prop_ec11780eaf231f93",
	Build: family.Sections(Statement{
		Binders:    "∀J:set(I). ∀B:(I → group_ops(num)).",
		Hypotheses: []string{"finite(J)", "∀i:I. i ∈ J ⇒ abelian_group_on(B(i)) ∧ finite(B(i).carrier)"},
		Conclusion: "∃X:group_ops(num). ∃d:(num → I → num). " +
			"    abelian_group_on(X) ∧ " +
			"    finite(X.carrier) ∧ " +
			"    (∀i:I. i ∈ J ⇒ group_homomorphism(X, B(i), λx:num. d(x, i))) ∧ " +
			"    (∀x y:num. x ∈ X.carrier ∧ y ∈ X.carrier ∧ (∀i:I. i ∈ J ⇒ d(x, i) = d(y, i)) ⇒ x = y) ∧ " +
			"    (∀v:(I → num). " +
			"        (∀i:I. i ∈ J ⇒ v(i) ∈ B(i).carrier) ⇒ " +
			"        ∃x:num. x ∈ X.carrier ∧ (∀i:I. i ∈ J ⇒ d(x, i) = v(i)))",
		Abbrev: Abbrev{
			{Name: "words", Text: "indexed_functions(J, λi:I. 0, C)"},
			{Name: "decode", Text: "inverse_on(«words», f)"},
			{Name: "productGroup", Text: "mk_group(m, e, t, K)"},
			{Name: "rightProduct", Text: "m(x, m(y, z))"},
			{Name: "leftProduct", Text: "m(m(x, y), z)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		alphabet := tupleAlphabet(ctx)
		transport := tupleGroup(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			J *Expr[Set[indexed_functions.I]],
			B *Arrow[indexed_functions.I, GroupOps[Nat]],
			factors Fact,
		) {
			K, d, c, codes := a.Obtain3As[Set[Nat], Fun2[Nat, indexed_functions.I, Nat], Fun[Fun[indexed_functions.I, Nat], Nat]](
				"Number the tuples in the product of the carriers",
				"∃K:set(num). ∃d:(num → I → num). ∃c:((I → num) → num). "+
					"    finite(K) ∧ "+
					"    (∀x:num. ∀i:I. x ∈ K ∧ i ∈ J ⇒ d(x, i) ∈ B(i).carrier) ∧ "+
					"    (∀x y:num. x ∈ K ∧ y ∈ K ∧ (∀i:I. i ∈ J ⇒ d(x, i) = d(y, i)) ⇒ x = y) ∧ "+
					"    (∀v:(I → num). "+
					"        (∀i:I. i ∈ J ⇒ v(i) ∈ B(i).carrier) ⇒ c(v) ∈ K ∧ (∀i:I. i ∈ J ⇒ d(c(v), i) = v(i)))",
				By(factors, At(alphabet, J, a.TermAs[Fun[indexed_functions.I, Set[Nat]]]("λi:I. B(i).carrier"))))
			X, structure := a.ObtainAs[GroupOps[Nat]](
				"Transfer the abelian group laws to the numbered tuples",
				"∃X:group_ops(num). "+
					"    X.carrier = K ∧ "+
					"    abelian_group_on(X) ∧ "+
					"    (∀i:I. i ∈ J ⇒ group_homomorphism(X, B(i), λx:num. d(x, i)))",
				By(factors, codes, At(transport, J, B, K, d, c)))
			a.Take(X)
			a.Take(d)
			a.Show(
				"The component maps both separate the codes and realize every tuple",
				SplitConj(
					Case(
						"Finiteness and separation are unchanged by the transport",
						By(Normalized, structure, codes)),
					Case(
						"The code of an admissible tuple lies in the group",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[indexed_functions.I, Nat]]("v")
							valid := b.Assume()
							b.Take(b.TermAs[Nat]("c(v)"))
							properties := b.Conjuncts(
								codes,
								"The alphabet is finite",
								"All coordinates are admissible",
								"The projections separate codes",
								"Every tuple has a code")
							b.Show(
								"Read back the chosen code",
								By(valid, structure, properties[3].At(v)))
						}))))
		})
	}),
})}
