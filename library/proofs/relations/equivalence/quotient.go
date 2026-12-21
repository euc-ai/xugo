// quotient.go — the quotient of a set by a relation: the readings of
// quotient_on — a member is the class, inside the set, of a point of it;
// a statement about every member is one about every point — and, under
// an equivalence on the set, its classes covering the set and pairwise
// equal or disjoint, and the quotient of a set closed under the relation
// as the image of the set under the class map.

package equivalence

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ---------------------------------------------------------------------------
// Reading the quotient set
// ---------------------------------------------------------------------------
//
// The quotient is the image of c under the class map of the restricted
// relation, so each reading is the image chapter's law at that map. They
// hold for any relation.

// InQuotientOn — a member of the quotient is the class, inside c, of a
// point of c.
var InQuotientOn = inQuotientOnThm{family.Add(registry.ProofEntry{
	Name: "InQuotientOn",
	Key:  "prop_e2d75b521d4af476",
	Build: family.Theorem("∀c:set(A). ∀R:(A → A → bool). ∀s:set(A). "+
		"    s ∈ quotient_on(c, R) ⇔ ∃x:A. s = equivalence_class(relation_on(c, R), x) ∧ x ∈ c",
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], s *Expr[Set[A]]) {
			a.Show(
				"the quotient is the image of c under the class map, and "+
					"a member of an image is the value at a point of its source",
				Unfold(QuotientOnDef),
				By(set_basic.InImage))
		}),
})}

// ClassInQuotientOn — the class of a point of c is a member of the
// quotient.
var ClassInQuotientOn = classInQuotientOnThm{family.Add(registry.ProofEntry{
	Name: "ClassInQuotientOn",
	Key:  "prop_e4a4eb13230994b3",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(A). ∀R:(A → A → bool). ∀x:A.",
		Hypotheses: []string{
			"x ∈ c",
		},
		Conclusion: "equivalence_class(relation_on(c, R), x) ∈ quotient_on(c, R)",
	},
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], x *Expr[A], inC Fact) {
			a.Show(
				"the quotient is the image of c under the class "+
					"map, and the value at a point of c lies in the image",
				Unfold(QuotientOnDef),
				By(inC, set_image.FunInImage))
		}),
})}

// ForallInQuotientOn — a statement about every member of the quotient
// is one about the class of every point of c.
var ForallInQuotientOn = forallInQuotientOnThm{family.Add(registry.ProofEntry{
	Name: "ForallInQuotientOn",
	Key:  "prop_f6b0dc6eb62692e",
	Build: family.Theorem("∀c:set(A). ∀R:(A → A → bool). ∀P:(set(A) → bool). "+
		"    (∀s:set(A). s ∈ quotient_on(c, R) ⇒ P(s)) ⇔ "+
		"    ∀x:A. x ∈ c ⇒ P(equivalence_class(relation_on(c, R), x))",
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], P *Arrow[Set[A], Bool]) {
			a.Show(
				"the quotient is the image of c under the class map, "+
					"and a quantifier over an image is one over its source",
				Unfold(QuotientOnDef),
				By(set_image.ForallInImage))
		}),
})}

// ForallInQuotientOnPair — and about every two members, one about the
// classes of every two points.
var ForallInQuotientOnPair = forallInQuotientOnPairThm{family.Add(registry.ProofEntry{
	Name: "ForallInQuotientOnPair",
	Key:  "prop_70159dbaf2a50794",
	Build: family.Theorem("∀c:set(A). ∀R:(A → A → bool). ∀P:(set(A) → set(A) → bool). "+
		"    (∀s t:set(A). s ∈ quotient_on(c, R) ∧ t ∈ quotient_on(c, R) ⇒ P(s, t)) ⇔ "+
		"    ∀x y:A. "+
		"        x ∈ c ∧ y ∈ c ⇒ "+
		"        P(equivalence_class(relation_on(c, R), x), equivalence_class(relation_on(c, R), y))",
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], P *Arrow2[Set[A], Set[A], Bool]) {
			a.Show(
				"the quotient is the image of c under the class map, and a quantifier "+
					"over two points of an image is one over two points of its source",
				Unfold(QuotientOnDef),
				By(set_image.ForallInImagePair))
		}),
})}

// ExistsInQuotientOn — some member of the quotient has a property
// exactly when the class of some point of c has it.
var ExistsInQuotientOn = existsInQuotientOnThm{family.Add(registry.ProofEntry{
	Name: "ExistsInQuotientOn",
	Key:  "prop_32d596f78c755162",
	Build: family.Theorem("∀c:set(A). ∀R:(A → A → bool). ∀P:(set(A) → bool). "+
		"    (∃s:set(A). s ∈ quotient_on(c, R) ∧ P(s)) ⇔ "+
		"    ∃x:A. x ∈ c ∧ P(equivalence_class(relation_on(c, R), x))",
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], P *Arrow[Set[A], Bool]) {
			a.Show(
				"the quotient is the image of c under the class map, "+
					"and an existential over an image is one over its source",
				Unfold(QuotientOnDef),
				By(set_image.ExistsInImage))
		}),
})}

// QuotientOnFinite — a finite set has finitely many classes: its quotient
// is an image of it.
var QuotientOnFinite = quotientOnFiniteThm{family.Add(registry.ProofEntry{
	Name: "QuotientOnFinite",
	Key:  "prop_bf5ab20f048f4b99",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(A). ∀R:(A → A → bool).",
		Hypotheses: []string{
			"finite(c)",
		},
		Conclusion: "finite(quotient_on(c, R))",
	},
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], finite Fact) {
			a.Show(
				"the quotient is the image of the finite c under the class map",
				Unfold(QuotientOnDef),
				By(finite, finite_set.FiniteImage))
		}),
})}

// ---------------------------------------------------------------------------
// The quotient under an equivalence
// ---------------------------------------------------------------------------

// QuotientOnClosed — when c is closed under the relation, its quotient
// is the image of c under the class map itself.
var QuotientOnClosed = quotientOnClosedThm{family.Add(registry.ProofEntry{
	Name: "QuotientOnClosed",
	Key:  "prop_392aab17b5e1f33e",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(A). ∀R:(A → A → bool).",
		Hypotheses: []string{
			"∀x y:A. x ∈ c ∧ R(x, y) ⇒ y ∈ c",
		},
		Conclusion: "quotient_on(c, R) = image(equivalence_class(R), c)",
	},
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], closed Fact) {
			sameClass := a.Have(
				"at a point of c the class inside c is the class",
				"∀x:A. x ∈ c ⇒ equivalence_class(relation_on(c, R), x) = equivalence_class(R, x)",
				By(closed, ClassOnClosed))
			a.Show(
				"two maps that agree on c have one image of c",
				Unfold(QuotientOnDef),
				By(sameClass, set_image.ImageCongruence))
		}),
})}

// InQuotientOnClosed — when c is closed under the relation, a member of
// its quotient is the class of a point of c: QuotientOnClosed, then the
// image read off.
var InQuotientOnClosed = inQuotientOnClosedThm{family.Add(registry.ProofEntry{
	Name: "InQuotientOnClosed",
	Key:  "prop_5fa0573161374bda",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(A). ∀R:(A → A → bool). ∀s:set(A).",
		Hypotheses: []string{
			"∀x y:A. x ∈ c ∧ R(x, y) ⇒ y ∈ c",
		},
		Conclusion: "s ∈ quotient_on(c, R) ⇔ ∃x:A. s = equivalence_class(R, x) ∧ x ∈ c",
	},
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], s *Expr[Set[A]], closed Fact) {
			image := a.Have(
				"c being closed, the quotient is the image of c under the class map",
				"quotient_on(c, R) = image(equivalence_class(R), c)",
				By(closed, QuotientOnClosed))
			// InImage is read at the class map, A → set(A): a Simp rule is not
			// instantiated at a type on its own.
			a.Show(
				"a member of the image of c under the class map is the class of a point of c",
				image.Rw(),
				Simp(Fwd(set_basic.InImage.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Set[A]]()))),
				Basic())
		}),
})}

// ClassInQuotientOnClosed — when c is closed under the relation, the class
// of a point of c is a member of its quotient.
var ClassInQuotientOnClosed = classInQuotientOnClosedThm{family.Add(registry.ProofEntry{
	Name: "ClassInQuotientOnClosed",
	Key:  "prop_d63c2c2417610582",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(A). ∀R:(A → A → bool). ∀x:A.",
		Hypotheses: []string{
			"x ∈ c",
			"∀u v:A. u ∈ c ∧ R(u, v) ⇒ v ∈ c",
		},
		Conclusion: "equivalence_class(R, x) ∈ quotient_on(c, R)",
	},
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], x *Expr[A], inC Fact, closed Fact) {
			image := a.Have(
				"c being closed, the quotient is the image of c under the class map",
				"quotient_on(c, R) = image(equivalence_class(R), c)",
				By(closed, QuotientOnClosed))
			a.Show(
				"the value of the class map at a point of c lies in the image",
				image.Rw(),
				By(inC, set_image.FunInImage))
		}),
})}

// QuotientOnCovers — the classes cover c: each lies in c, and each point
// of c lies in its own.
var QuotientOnCovers = quotientOnCoversThm{family.Add(registry.ProofEntry{
	Name: "QuotientOnCovers",
	Key:  "prop_ccdedc024079200d",
	Build: EquivalenceOn.Law("⋃quotient_on(c, R) = c",
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], equiv EquivalenceFact[on.C]) {
			a.Do(Simp(Fwd(set_order.SubsetAntisymEq)), SplitConj(
				Case(
					"every class lies in c",
					Simp(Fwd(set_order.UnionsSubset), Fwd(ForallInQuotientOn)),
					By(ClassOnSubset)),
				Case(
					"every point of c lies in a class: its own",
					Simp(Fwd(set_basic.SubsetDef)),
					a.ForEach(func(x *Expr[A]) Action {
						return Derive(func(b *Argument) {
							inC := b.Assume()
							b.Do(Simp(Fwd(set_basic.InUnions)))
							b.Take(b.TermAs[Set[A]]("equivalence_class(relation_on(c, R), x)"))
							b.Show(
								"the class of x is a member of the quotient, and x lies in it",
								By(inC, ClassInQuotientOn, ClassOwnOn, equiv))
						})
					})),
			))
		}),
})}

// QuotientOnDisjointOrEqual — two members of the quotient are equal or
// disjoint, as the classes of any two points of c are.
var QuotientOnDisjointOrEqual = quotientOnDisjointOrEqualThm{family.Add(registry.ProofEntry{
	Name: "QuotientOnDisjointOrEqual",
	Key:  "prop_c85c59409f218cfe",
	Build: EquivalenceOn.Law(Statement{
		Binders: "∀s t:set(A).",
		Hypotheses: []string{
			"s ∈ quotient_on(c, R)",
			"t ∈ quotient_on(c, R)",
		},
		Conclusion: "s = t ∨ disjoint(s, t)",
	},
		func(a *Argument, c *Expr[Set[A]], R *Arrow2[A, A, Bool], equiv EquivalenceFact[on.C]) {
			a.Show(
				"a statement about two members of the quotient is one about the classes of two points of c",
				Simp(Fwd(ForallInQuotientOnPair)),
				By(ClassOnDisjointOrEqual, equiv))
		}),
})}

// QuotientCountTransfer — a map f from c into d that reads R on c as S on
// d, and meets every class of S, carries the classes of R one to one onto
// the classes of S, so a finite quotient of c by R counts the quotient of d
// by S. R is an equivalence as S is; the class of x goes to the class of
// f(x), well defined as f carries R into S, onto as every point of d is
// related to an image, and one to one as f reflects S into R.
var QuotientCountTransfer = quotientCountTransferThm{family.Add(registry.ProofEntry{
	Name: "QuotientCountTransfer",
	Key:  "prop_6d70db3ab2633c0b",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(A). ∀R:(A → A → bool). ∀d:set(B). ∀S:(B → B → bool). ∀f:(A → B).",
		Hypotheses: []string{
			"equivalence_on(d, S)",
			"∀x:A. x ∈ c ⇒ f(x) ∈ d",
			"∀x y:A. x ∈ c ∧ y ∈ c ⇒ (R(x, y) ⇔ S(f(x), f(y)))",
			"∀y:B. y ∈ d ⇒ ∃x:A. x ∈ c ∧ S(f(x), y)",
			"finite(quotient_on(c, R))",
		},
		Conclusion: "finite(quotient_on(d, S)) ∧ card(quotient_on(d, S)) = card(quotient_on(c, R))",
		Abbrev: Abbrev{
			{Name: "g", Text: "induced_map(λx:A. equivalence_class(relation_on(d, S), f(x)))"},
		},
	}, func(
		a *Argument,
		c *Expr[Set[A]],
		R *Arrow2[A, A, Bool],
		d *Expr[Set[B]],
		S *Arrow2[B, B, Bool],
		f *Arrow[A, B],
		equiv Fact,
		into, reads, onto, finitely Fact,
	) {
		g := a.TermAs[Fun[Set[A], Set[B]]]("«g»")
		classes := a.TermAs[Fun[A, Set[B]]]("λx:A. equivalence_class(relation_on(d, S), f(x))")
		source := a.TermAs[Set[Set[A]]]("quotient_on(c, R)")
		target := a.TermAs[Set[Set[B]]]("quotient_on(d, S)")

		// R is an equivalence on c: each axiom read through f from S.
		equivC := a.Have(
			"R is an equivalence on c, read through f from S",
			"equivalence_on(c, R)",
			Simp(Fwd(EquivalenceOn)),
			SplitConj(
				Case(
					"R is reflexive and symmetric on c",
					SplitConj(
						Case(
							"R is reflexive on c",
							Derive(func(b *Argument) {
								x := b.FixAs[A]("x")
								xIn := b.Assume()
								fx := proof.MemberOf(b.TermAs[B]("f(x)"), b.Have(
									"f(x) lies in d",
									"f(x) ∈ d",
									By(into.At(x), xIn)))
								b.Show(
									"S(f(x), f(x)) holds",
									By(reads.At(x, x), xIn, ReflexiveOn.Read(equiv).At(fx)))
							})),
						Case(
							"R is symmetric on c",
							Derive(func(b *Argument) {
								x := b.FixAs[A]("x")
								y := b.FixAs[A]("y")
								xyIn := b.Assume()
								related := b.Assume()
								in := b.Conjuncts(
									xyIn,
									"x lies in c",
									"y lies in c")
								fx := proof.MemberOf(b.TermAs[B]("f(x)"), b.Have(
									"f(x) lies in d",
									"f(x) ∈ d",
									By(into.At(x), in[0])))
								fy := proof.MemberOf(b.TermAs[B]("f(y)"), b.Have(
									"f(y) lies in d",
									"f(y) ∈ d",
									By(into.At(y), in[1])))
								b.Show(
									"S is symmetric",
									By(related, reads.At(x, y), reads.At(y, x), in[0], in[1], SymmetricOn.Read(equiv).At(fx, fy)))
							})),
					)),
				Case(
					"R is transitive on c",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						z := b.FixAs[A]("z")
						xyzIn := b.Assume()
						related := b.Assume()
						in := b.Conjuncts(
							xyzIn,
							"x lies in c",
							"y lies in c",
							"z lies in c")
						steps := b.Conjuncts(
							related,
							"R(x, y)",
							"R(y, z)")
						fx := proof.MemberOf(b.TermAs[B]("f(x)"), b.Have(
							"f(x) lies in d",
							"f(x) ∈ d",
							By(into.At(x), in[0])))
						fy := proof.MemberOf(b.TermAs[B]("f(y)"), b.Have(
							"f(y) lies in d",
							"f(y) ∈ d",
							By(into.At(y), in[1])))
						fz := proof.MemberOf(b.TermAs[B]("f(z)"), b.Have(
							"f(z) lies in d",
							"f(z) ∈ d",
							By(into.At(z), in[2])))
						b.Show(
							"S is transitive",
							By(
								steps[0],
								steps[1],
								reads.At(x, y),
								reads.At(y, z),
								reads.At(x, z),
								in[0],
								in[1],
								in[2],
								TransitiveOn.Read(equiv).At(fx, fy, fz)))
					}))))

		// The class of x goes to the class of f(x).
		respects := a.Have(
			"related points of c have images of one class",
			"respects_on(c, R, λx:A. equivalence_class(relation_on(d, S), f(x)))",
			Simp(Fwd(RespectsOnDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				given := b.Assume()
				in := b.Conjuncts(
					given,
					"x lies in c",
					"y lies in c",
					"R(x, y)")
				fx := proof.MemberOf(b.TermAs[B]("f(x)"), b.Have(
					"f(x) lies in d",
					"f(x) ∈ d",
					By(into.At(x), in[0])))
				fy := proof.MemberOf(b.TermAs[B]("f(y)"), b.Have(
					"f(y) lies in d",
					"f(y) ∈ d",
					By(into.At(y), in[1])))
				b.Show(
					"S(f(x), f(y)), so their classes agree",
					By(in[2], reads.At(x, y), in[0], in[1], ClassOnEqIff.Read(equiv).At(fx, fy)))
			}))
		onClasses := a.Have(
			"g takes the class of x to the class of f(x)",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ c",
				},
				Conclusion: "«g»(equivalence_class(relation_on(c, R), x)) = " +
					"equivalence_class(relation_on(d, S), f(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"g reads the class at a member",
					By(respects, InducedMapClass.Read(equivC).At(classes, proof.MemberOf(x, xIn))))
			}))

		// g carries the classes of R onto the classes of S.
		into2 := a.Have(
			"g takes classes of R to classes of S",
			"image(«g», quotient_on(c, R)) ⊆ quotient_on(d, S)",
			Simp(Fwd(set_image.ImageSubsetIff), Fwd(ForallInQuotientOn)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"the class of f(x) is a class of S",
					By(onClasses.At(x), into.At(x), xIn, ClassInQuotientOn.At(d, S, b.TermAs[B]("f(x)"))))
			}))
		onto2 := a.Have(
			"every class of S is the image of a class of R",
			"quotient_on(d, S) ⊆ image(«g», quotient_on(c, R))",
			Simp(Fwd(set_basic.SubsetDef), Fwd(ForallInQuotientOn)),
			Derive(func(b *Argument) {
				y := b.FixAs[B]("y")
				yIn := b.Assume()
				x, preimage := b.ObtainAs[A](
					"y is related to an image f(x)",
					"∃x:A. x ∈ c ∧ S(f(x), y)",
					By(onto.At(y), yIn))
				parts := b.Conjuncts(
					preimage,
					"x lies in c",
					"S(f(x), y)")
				fx := proof.MemberOf(b.TermAs[B]("f(x)"), b.Have(
					"f(x) lies in d",
					"f(x) ∈ d",
					By(into.At(x), parts[0])))
				same := b.Have(
					"so f(x) and y have one class",
					"equivalence_class(relation_on(d, S), f(x)) = equivalence_class(relation_on(d, S), y)",
					By(parts[1], ClassOnEqIff.Read(equiv).At(fx, proof.MemberOf(y, yIn))))
				b.Show(
					"which g takes the class of x to",
					BySets(same, onClasses.At(x), parts[0], ClassInQuotientOn.At(c, R, x)))
			}))
		injective := a.Have(
			"g is one to one on the classes of R, f reflecting S into R",
			"injective_on(quotient_on(c, R), «g»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				E := b.FixAs[Set[A]]("E")
				F := b.FixAs[Set[A]]("F")
				given := b.Assume()
				parts := b.Conjuncts(
					given,
					"E is a class of R",
					"F is a class of R",
					"g(E) = g(F)")
				u, uClass := b.ObtainAs[A](
					"E is the class of some u in c",
					"∃u:A. E = equivalence_class(relation_on(c, R), u) ∧ u ∈ c",
					By(parts[0], InQuotientOn.At(c, R, E)))
				v, vClass := b.ObtainAs[A](
					"F is the class of some v in c",
					"∃v:A. F = equivalence_class(relation_on(c, R), v) ∧ v ∈ c",
					By(parts[1], InQuotientOn.At(c, R, F)))
				uParts := b.Conjuncts(
					uClass,
					"E is the class of u",
					"u lies in c")
				vParts := b.Conjuncts(
					vClass,
					"F is the class of v",
					"v lies in c")
				fu := proof.MemberOf(b.TermAs[B]("f(u)"), b.Have(
					"f(u) lies in d",
					"f(u) ∈ d",
					By(into.At(u), uParts[1])))
				fv := proof.MemberOf(b.TermAs[B]("f(v)"), b.Have(
					"f(v) lies in d",
					"f(v) ∈ d",
					By(into.At(v), vParts[1])))
				images := b.Have(
					"so f(u) and f(v) have one class",
					"equivalence_class(relation_on(d, S), f(u)) = equivalence_class(relation_on(d, S), f(v))",
					By(
						Normalized,
						parts[2],
						uParts[0],
						vParts[0],
						onClasses.At(u),
						onClasses.At(v),
						uParts[1],
						vParts[1]))
				b.Show(
					"S(f(u), f(v)), so R(u, v), and E = F",
					By(
						images,
						uParts[0],
						vParts[0],
						reads.At(u, v),
						ClassOnEqIff.Read(equiv).At(fu, fv),
						ClassOnEqIff.Read(equivC).At(
							proof.MemberOf(u, uParts[1]), proof.MemberOf(v, vParts[1]))))
			}))
		a.Show(
			"so the classes of S are the one-to-one image of the finitely many classes of R",
			By(
				set_order.SubsetAntisym.At(a.TermAs[Set[Set[B]]]("image(«g», quotient_on(c, R))"), target),
				into2,
				onto2,
				injective,
				finitely,
				cardinality.CardImageInj.At(g, source),
				finite_set.FiniteImage))
	}),
})}

// ForallInQuotientOnTriple — a property holds of every three classes of the quotient exactly when it
// holds of the classes of every three points: the quotient is the image of the class map.
var ForallInQuotientOnTriple = forallInQuotientOnTripleThm{family.Add(registry.ProofEntry{
	Name: "ForallInQuotientOnTriple",
	Key:  "prop_4348af47abe77cc4",
	Build: family.Theorem("∀c:set(A). ∀R:(A → A → bool). ∀P:(set(A) → set(A) → set(A) → bool). "+
		"    (∀s t u:set(A). "+
		"        s ∈ quotient_on(c, R) ∧ t ∈ quotient_on(c, R) ∧ u ∈ quotient_on(c, R) ⇒ P(s, t, u)) ⇔ "+
		"    ∀x y z:A. "+
		"        x ∈ c ∧ y ∈ c ∧ z ∈ c ⇒ "+
		"        P(equivalence_class(relation_on(c, R), x), "+
		"            equivalence_class(relation_on(c, R), y), "+
		"            equivalence_class(relation_on(c, R), z))",
		func(
			a *Argument,
			c *Expr[Set[A]],
			R *Arrow2[A, A, Bool],
			P *Expr[Fun3[Set[A], Set[A], Set[A], Bool]],
		) {
			a.Show(
				"the quotient is the image of c under the class map, and a quantifier "+
					"over three points of an image is one over three points of its source",
				Unfold(QuotientOnDef),
				By(set_image.ForallInImageTriple))
		}),
})}
