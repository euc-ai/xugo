// equivariant_mass.go — the mass of the fibres of a map into a group that
// moves with a transitive action as conjugation does.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// EquivariantFibreMass — let a group G act transitively on a finite set X,
// let w be a weight on X kept by the action with total mass one, and let
// F : X → G move with the action as conjugation does, F(h·U) = h F(U) h⁻¹.
// Then the fibre of F over g has mass 1/|C| when F(P) lies in the conjugacy
// class C of g, and none otherwise. The values of F are the class of F(P),
// conjugation by h carries the fibre over F(P) onto the fibre over
// h F(P) h⁻¹ with its mass, so the |C| fibres share the total mass one.
var EquivariantFibreMass = equivariantFibreMassThm{family.Add(registry.ProofEntry{
	Name: "EquivariantFibreMass",
	Key:  "prop_a34a0bd8024b807f",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀X:set(B). ∀act:(A → B → B). ∀F:(B → A). ∀w:(B → real). ∀P:B. ∀g:A.",
		Hypotheses: []string{
			"group_action(G, X, act)",
			"P ∈ X",
			"g ∈ G.carrier",
			"group_orbit(G, act, P) = X",
			"∀U:B. U ∈ X ⇒ F(U) ∈ G.carrier",
			"∀h:A. ∀U:B. h ∈ G.carrier ∧ U ∈ X ⇒ F(act(h, U)) = h * F(U) * G.inv(h)",
			"∀h:A. ∀U:B. h ∈ G.carrier ∧ U ∈ X ⇒ w(act(h, U)) = w(U)",
			"finite(X)",
			"sum(X, w) = &1",
		},
		Conclusion: "sum({U:B | U ∈ X ∧ F(U) = g}, w) = COND(F(P) ∈ «class», &1 / &card(«class»), &0)",
		Abbrev: Abbrev{
			{Name: "class", Text: "group_orbit(G, λh u:A. h * u * G.inv(h), g)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// When the fibres over the values of F share one mass c and X has mass
		// one, the card(image(F, X)) fibres make up X, so c is one over their
		// number; a value outside the image has an empty fibre.
		commonMass := ctx.Lemma(Statement{
			Binders: "∀X:set(B). ∀F:(B → A). ∀w:(B → real). ∀c:real. ∀y:A.",
			Hypotheses: []string{
				"finite(X)",
				"sum(X, w) = &1",
				"∀z:A. z ∈ image(F, X) ⇒ sum({U:B | U ∈ X ∧ F(U) = z}, w) = c",
			},
			Conclusion: "sum({U:B | U ∈ X ∧ F(U) = y}, w) = COND(y ∈ image(F, X), &1 / &card(image(F, X)), &0)",
		},
			func(
				a *Argument,
				X *Expr[Set[B]],
				F *Arrow[B, A],
				w *Arrow[B, Real],
				c *Expr[Real],
				y *Expr[A],
				finiteX, total, common Fact,
			) {
				values := a.TermAs[Set[A]]("image(F, X)")
				a.Cases(a.TermAs[Bool]("y ∈ image(F, X)"))
				a.When(
					"a value of F has the common mass, one over the number of values",
					func(b *Argument, attained Fact) {
						regrouped := b.Have(
							"group the total mass by the fibres of F",
							"Σ_{z∈image(F, X)} sum({U:B | U ∈ X ∧ F(U) = z}, w) = &1",
							By(finiteX, total, real_sum.Fibres.At(X, F, w)))
						counted := b.Have(
							"each of the card(image(F, X)) fibres has mass c",
							"&card(image(F, X)) * c = &1",
							By(
								finiteX,
								regrouped,
								common,
								finite_set.FiniteImage.At(F, X),
								real_sum.Congruence.At(
									values,
									b.TermAs[Fun[A, Real]]("λz:A. sum({U:B | U ∈ X ∧ F(U) = z}, w)"),
									b.TermAs[Fun[A, Real]]("λz:A. c")),
								real_sum.Const.At(values, c)))
						nonempty := b.Have(
							"y is a value, so F has at least one",
							"card(image(F, X)) ≠ 0",
							By(
								attained,
								finiteX,
								finite_set.FiniteImage.At(F, X),
								cardinality.CardEqZero.At(values),
								set_basic.NotInEmpty))
						count := b.TermAs[Nat]("card(image(F, X))")
						positive := b.Have(
							"so their number is positive as a real",
							"real_of_num(0) < real_of_num(card(image(F, X)))",
							By(
								nonempty,
								real_construction.OfNumLessEq.At(b.TermAs[Nat]("0"), count),
								real_construction.OfNumEq.At(b.TermAs[Nat]("0"), count),
								nat_order.ZeroLessEq.At(count),
								real_order_ring.LessEqSplit.At(b.TermAs[Real]("&0"), b.TermAs[Real]("&card(image(F, X))"))))
						reciprocal := b.Have(
							"and c is one over it",
							"c = &1 / &card(image(F, X))",
							ByArith(positive, counted))
						b.Show(
							"the fibre over y has that mass",
							By(attained, common, reciprocal))
					})
				a.Otherwise(
					"a value outside the image of F has an empty fibre",
					func(b *Argument, missed Fact) {
						empty := b.Have(
							"no point maps to y",
							"{U:B | U ∈ X ∧ F(U) = y} = ∅",
							BySets(missed))
						b.Show(
							"so its fibre has mass zero",
							By(missed, empty, real_sum.Clauses.Inst(TypeBinder.BindA[B](), TypeBinder.BindC[B]())))
					})
			})
		// A permutation t of X that matches the fibre of F over x with the
		// fibre over y and keeps w carries the one fibre onto the other with
		// its mass.
		transportedMass := ctx.Lemma(Statement{
			Binders: "∀X:set(B). ∀F:(B → A). ∀w:(B → real). ∀t:(B → B). ∀x y:A.",
			Hypotheses: []string{
				"image(t, X) = X",
				"injective_on(X, t)",
				"∀U:B. U ∈ X ⇒ (F(U) = x ⇔ F(t(U)) = y)",
				"∀U:B. U ∈ X ⇒ w(t(U)) = w(U)",
			},
			Conclusion: "sum({U:B | U ∈ X ∧ F(U) = x}, w) = sum({U:B | U ∈ X ∧ F(U) = y}, w)",
		},
			func(
				a *Argument,
				X *Expr[Set[B]],
				F *Arrow[B, A],
				w *Arrow[B, Real],
				t *Arrow[B, B],
				x, y *Expr[A],
				onto, oneToOne, matches, keeps Fact,
			) {
				fibreX := a.TermAs[Set[B]]("{U:B | U ∈ X ∧ F(U) = x}")
				fibreY := a.TermAs[Set[B]]("{U:B | U ∈ X ∧ F(U) = y}")
				inside := a.Have(
					"both fibres lie in X",
					"{U:B | U ∈ X ∧ F(U) = x} ⊆ X ∧ {U:B | U ∈ X ∧ F(U) = y} ⊆ X",
					BySets())
				staysIn := a.Have(
					"t maps X into itself",
					"∀U:B. U ∈ X ⇒ t(U) ∈ X",
					By(
						Normalized,
						onto,
						At(set_image.FunInImage.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B]()), t, X)))
				exactly := a.Have(
					"a point of X is in the fibre over x exactly when its image is in the fibre over y",
					"∀U:B. U ∈ X ⇒ (U ∈ {U:B | U ∈ X ∧ F(U) = x} ⇔ t(U) ∈ {U:B | U ∈ X ∧ F(U) = y})",
					Derive(func(b *Argument) {
						b.FixAs[B]("U")
						inX := b.Assume()
						b.Show(
							"t keeps X and matches the two values",
							BySets(staysIn, inX, inside, matches))
					}))
				carried := a.Have(
					"so t maps the fibre over x onto the fibre over y",
					"image(t, {U:B | U ∈ X ∧ F(U) = x}) = {U:B | U ∈ X ∧ F(U) = y}",
					By(
						exactly,
						staysIn,
						inside,
						onto,
						oneToOne,
						set_image.BijectionRestricts.At(t, X, fibreX, X, fibreY)))
				oneToOneThere := a.Have(
					"and is one to one there",
					"injective_on({U:B | U ∈ X ∧ F(U) = x}, t)",
					BySets(oneToOne, functions.InjectiveOnDef))
				reindexed := a.Have(
					"reindex the sum over the fibre over y by t",
					"sum({U:B | U ∈ X ∧ F(U) = y}, w) = sum({U:B | U ∈ X ∧ F(U) = x}, w ∘ t)",
					By(carried, oneToOneThere, real_sum.Image.At(fibreX, t, w)))
				kept := a.Have(
					"t keeps the weights on the fibre over x",
					"∀U:B. U ∈ {U:B | U ∈ X ∧ F(U) = x} ⇒ (w ∘ t)(U) = w(U)",
					BySets(keeps, functions.ComposeApply.At(w, t)))
				a.Show(
					"so the two fibres have one mass",
					By(kept, reindexed, real_sum.Congruence.At(fibreX, a.TermAs[Fun[B, Real]]("w ∘ t"), w)))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			G *Expr[GroupOps[A]],
			X *Expr[Set[B]],
			act *Expr[Fun2[A, B, B]],
			F *Arrow[B, A],
			w *Arrow[B, Real],
			P *Expr[B],
			g *Expr[A],
			action, chosen, inGroup, transitive, lands, equivariant, invariant, finiteX, total Fact,
		) {
			carrier := a.TermAs[Set[A]]("G.carrier")
			conjugation := a.TermAs[Fun2[A, A, A]]("λh u:A. h * u * G.inv(h)")
			orbitMap := a.TermAs[Fun[A, B]]("λh:A. act(h, P)")
			liftP := a.TermAs[A]("F(P)")
			isGroup := a.Have(
				"G is a group",
				"group_on(G)",
				By(action, group_action.ActingGroup.At(G, X, act)))
			onItself := a.Have(
				"G acts on itself by conjugation",
				"group_action(G, G.carrier, λh u:A. h * u * G.inv(h))",
				By(isGroup, group_action.ElementConjugationAction.At(G)))
			reached := a.Have(
				"every point of X is h·P for some h in G",
				"image(λh:A. act(h, P), G.carrier) = X",
				By(Normalized, transitive, group_action.GroupOrbitDef.At(G, act, P)))
			moved := a.Have(
				"F(h·P) is the conjugate of F(P) by h",
				"image(λh:A. F(act(h, P)), G.carrier) = image(λh:A. h * F(P) * G.inv(h), G.carrier)",
				By(
					equivariant,
					chosen,
					set_image.ImageCongruence.At(
						a.TermAs[Fun[A, A]]("λh:A. F(act(h, P))"),
						a.TermAs[Fun[A, A]]("λh:A. h * F(P) * G.inv(h)"),
						carrier)))
			values := a.Have(
				"so the values of F are the conjugacy class of F(P)",
				"image(F, X) = group_orbit(G, λh u:A. h * u * G.inv(h), F(P))",
				By(
					reached,
					moved,
					group_action.GroupOrbitDef.At(G, conjugation, liftP),
					set_image.ImageCompose.At(F, orbitMap, carrier),
					functions.ComposeApply.At(F, orbitMap)))
			sameMass := a.Have(
				"every value of F has the mass of the fibre over F(P)",
				"∀y:A. y ∈ image(F, X) ⇒ sum({U:B | U ∈ X ∧ F(U) = y}, w) = sum({U:B | U ∈ X ∧ F(U) = F(P)}, w)",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					value := b.Assume()
					h, conjugates := b.ObtainAs[A](
						"y is h F(P) h⁻¹ for some h in G",
						"∃h:A. h ∈ G.carrier ∧ y = h * F(P) * G.inv(h)",
						By(
							value,
							values,
							group_action.GroupOrbitDef.At(G, conjugation, liftP),
							set_basic.InImage.At(b.TermAs[Fun[A, A]]("λh:A. h * F(P) * G.inv(h)"), carrier, y)),
						Named("h"))
					byH := b.TermAs[Fun[B, B]]("λU:B. act(h, U)")
					permutes := b.Have(
						"h permutes X",
						"injective_on(X, λU:B. act(h, U)) ∧ image(λU:B. act(h, U), X) = X",
						By(action, conjugates, group_action.ActPermutes.At(G, X, act, h)))
					oneToOne := b.Have(
						"conjugation by h is an automorphism of G, so one to one",
						"injective_on(G.carrier, λv:A. h * v * G.inv(h))",
						By(
							isGroup,
							conjugates,
							group_homomorphism.InnerAutomorphism.At(G, h),
							group_homomorphism.IsomorphismInjective.At(G, G, b.TermAs[Fun[A, A]]("λv:A. h * v * G.inv(h)"))))
					matching := b.Have(
						"F(U) = F(P) exactly when F(h·U) = y",
						"∀U:B. U ∈ X ⇒ (F(U) = F(P) ⇔ F(act(h, U)) = y)",
						Derive(func(c *Argument) {
							c.FixAs[B]("U")
							inX := c.Assume()
							inG := c.Have(
								"F(U) and F(P) lie in G",
								"F(U) ∈ G.carrier ∧ F(P) ∈ G.carrier",
								By(lands, chosen, inX))
							moves := c.Have(
								"F(h·U) is the conjugate of F(U) by h",
								"F(act(h, U)) = h * F(U) * G.inv(h)",
								By(equivariant, conjugates, inX))
							c.Show(
								"conjugation by h is one to one on G",
								By(
									inG,
									moves,
									conjugates,
									oneToOne,
									functions.InjectiveOnDef.At(carrier, b.TermAs[Fun[A, A]]("λv:A. h * v * G.inv(h)"))))
						}))
					keeps := b.Have(
						"h keeps the weights",
						"∀U:B. U ∈ X ⇒ w(act(h, U)) = w(U)",
						By(invariant, conjugates))
					b.Show(
						"so h carries the fibre over F(P) onto the fibre over y with its mass",
						By(permutes, matching, keeps, At(transportedMass, X, F, w, byH, liftP, y)))
				}))
			masses := a.Have(
				"so the fibre over g has mass one over the number of values of F, or none",
				"sum({U:B | U ∈ X ∧ F(U) = g}, w) = COND(g ∈ image(F, X), &1 / &card(image(F, X)), &0)",
				By(
					finiteX,
					total,
					sameMass,
					At(commonMass, X, F, w, a.TermAs[Real]("sum({U:B | U ∈ X ∧ F(U) = F(P)}, w)"), g)))
			valueInG := a.Have(
				"F(P) lies in G",
				"F(P) ∈ G.carrier",
				By(lands, chosen))
			ownClasses := a.Have(
				"F(P) and g lie in their own conjugacy classes",
				"F(P) ∈ group_orbit(G, λh u:A. h * u * G.inv(h), F(P)) ∧ g ∈ «class»",
				By(
					inGroup,
					onItself,
					valueInG,
					group_action.InOwnOrbit.At(G, carrier, conjugation, liftP),
					group_action.InOwnOrbit.At(G, carrier, conjugation, g)))
			whenValue := a.Have(
				"if g is a value of F, its class is the values of F",
				"g ∈ image(F, X) ⇒ «class» = image(F, X)",
				By(onItself, valueInG, values, group_action.OrbitOfMember.At(G, carrier, conjugation, liftP, g)))
			whenConjugate := a.Have(
				"if F(P) is conjugate to g, the class of g is the values of F",
				"F(P) ∈ «class» ⇒ «class» = image(F, X)",
				By(inGroup, onItself, values, group_action.OrbitOfMember.At(G, carrier, conjugation, g, liftP)))
			a.Show(
				"g is a value of F exactly when F(P) is conjugate to g, and the class is then the values of F",
				By(values, masses, whenValue, whenConjugate, ownClasses))
		})
	}),
})}
