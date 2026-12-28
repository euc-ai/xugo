package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// LiftSections — over the points f(v) of vertices told apart by f, the sets T of records of Q that
// lie one above each point (π one-to-one on T and carrying T onto f(V)) are the images of the
// choices of a record of Q above f(v) at every vertex v. So a sum over such sets T with a
// property P of the product of F over T is the sum over the choices H with P(image(H, V)) of the
// product of F(H(v)) over V. Two choices with one image agree at every vertex, as f tells the
// vertices apart; each such set is the image of the choice of its record above each point; and a
// choice, one-to-one on V, multiplies F over its image as over V.
var LiftSections = liftSectionsThm{family.Add(registry.ProofEntry{
	Name: "LiftSections",
	Key:  "prop_c30624427f0fb023",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(C). " +
			"∀π:(C → A). " +
			"∀V:set(D). " +
			"∀f:(D → A). " +
			"∀z:(D → C). " +
			"∀P:(set(C) → bool). " +
			"∀F:(C → int).",
		Hypotheses: []string{
			"injective_on(V, f)",
		},
		Conclusion: "Σ_{T∈«lifts»} (Π_{j∈T} F(j)) = Σ_{H∈«choices»} Π_{v∈V} F(H(v))",
		Abbrev: Abbrev{
			{Name: "lifts", Text: "{T:set(C) | T ⊆ Q ∧ bijective_on(T, image(f, V), π) ∧ P(T)}"},
			{Name: "choices", Text: "{H:D → C | " +
				"    H ∈ indexed_functions(V, z, λv:D. {j:C | j ∈ Q ∧ π(j) = f(v)}) ∧ P(image(H, V))}"},
		},
	},
		func(
			a *Argument,
			Q *Expr[Set[C]],
			π *Arrow[C, A],
			V *Expr[Set[D]],
			f *Arrow[D, A],
			z *Arrow[D, C],
			P *Arrow[Set[C], Bool],
			F *Arrow[C, Int],
			apart Fact,
		) {
			above := a.TermAs[Fun2[D, C, Bool]]("λv:D. {j:C | j ∈ Q ∧ π(j) = f(v)}")
			choices := a.TermAs[Set[Fun[D, C]]]("«choices»")
			lifts := a.TermAs[Set[Set[C]]]("«lifts»")
			lifting := a.TermAs[Fun[Fun[D, C], Set[C]]]("λH:D → C. image(H, V)")
			// A choice puts at each vertex a record of Q above the point of the vertex.
			overPoints := func(b *Argument, chosen Fact) Fact {
				return b.Have(
					"H puts at each vertex a record of Q above its point",
					"∀v:D. v ∈ V ⇒ H(v) ∈ Q ∧ π(H(v)) = f(v)",
					By(chosen, indexed_functions.IndexedFunctionsCoordinate))
			}
			distinct := a.Have(
				"two choices with one image are one choice",
				"∀H G:D → C. H ∈ «choices» ∧ G ∈ «choices» ∧ image(H, V) = image(G, V) ⇒ H = G",
				Derive(func(b *Argument) {
					H := b.FixAs[Fun[D, C]]("H")
					G := b.FixAs[Fun[D, C]]("G")
					given := b.Conjuncts(
						b.Assume(),
						"H is a choice",
						"so is G",
						"and they have one image")
					chosenH := b.Conjuncts(
						given[0],
						"H chooses above every vertex",
						"its image has P")
					chosenG := b.Conjuncts(
						given[1],
						"G chooses above every vertex",
						"its image has P")
					agree := b.Have(
						"H and G agree at every vertex",
						"∀v:D. v ∈ V ⇒ H(v) = G(v)",
						Derive(func(c *Argument) {
							v := c.FixAs[D]("v")
							inV := c.Assume()
							record := c.TermAs[C]("H(v)")
							u, same := c.ObtainAs[D](
								"the record H puts at v is the one G puts at some vertex u",
								"∃u:D. u ∈ V ∧ H(v) = G(u)",
								By(given[2], inV, set_basic.InImage.At(H, V, record), set_basic.InImage.At(G, V, record)))
							c.Show(
								"u and v lie under one point, so u is v",
								By(
									same,
									inV,
									chosenH[0],
									chosenG[0],
									apart,
									indexed_functions.IndexedFunctionsCoordinate.At(V, z, above, v, H),
									indexed_functions.IndexedFunctionsCoordinate.At(V, z, above, u, G),
									functions.InjectiveOnDef.At(V, f)))
						}))
					b.Show(
						"so the two choices are one",
						By(agree, chosenH[0], chosenG[0], indexed_functions.IndexedFunctionsExtensional))
				}))
			lifted := a.Have(
				"the image of a choice is a lift",
				"∀H:D → C. H ∈ «choices» ⇒ image(H, V) ∈ «lifts»",
				Derive(func(b *Argument) {
					H := b.FixAs[Fun[D, C]]("H")
					chosen := b.Conjuncts(
						b.Assume(),
						"H chooses above every vertex",
						"its image has P")
					records := overPoints(b, chosen[0])
					inQ := b.Have(
						"the image of H takes records of Q",
						"image(H, V) ⊆ Q",
						BySets(records))
					oneToOne := b.Have(
						"π is one-to-one on the image of H",
						"injective_on(image(H, V), π)",
						Derive(func(c *Argument) {
							c.Do(Simp(Fwd(functions.InjectiveOnDef)))
							c.FixAs[C]("j")
							k := c.FixAs[C]("k")
							given := c.Conjuncts(
								c.Assume(),
								"j is the record of H at some vertex",
								"so is k",
								"and they lie above one point")
							c.Show(
								"the two vertices are one, f telling them apart",
								By(
									c.Simplified(given[0], Fwd(set_basic.InImage)),
									given[1],
									given[2],
									records,
									apart,
									set_basic.InImage.At(H, V, k),
									functions.InjectiveOnDef.At(V, f)))
						}))
					onto := b.Have(
						"π carries the image of H onto f(V)",
						"image(π, image(H, V)) = image(f, V)",
						BySets(records))
					b.Show(
						"so the image of H is a lift",
						By(inQ, oneToOne, onto, chosen[1], functions.BijectiveOnDef))
				}))
			every := a.Have(
				"every lift is the image of a choice",
				"∀T:set(C). T ∈ «lifts» ⇒ ∃H:D → C. H ∈ «choices» ∧ image(H, V) = T",
				Derive(func(b *Argument) {
					T := b.FixAs[Set[C]]("T")
					given := b.Conjuncts(
						b.Assume(),
						"T takes records of Q",
						"π carries T one-to-one onto f(V)",
						"T has P")
					carried := b.Conjuncts(
						b.Unfolded(given[1], functions.BijectiveOnDef),
						"π is one-to-one on T",
						"and carries T onto f(V)")
					someAbove := b.Have(
						"above the point of each vertex T has a record of Q",
						"∀v:D. v ∈ V ⇒ ∃j:C. j ∈ {j:C | j ∈ Q ∧ π(j) = f(v)} ∧ j ∈ T",
						Derive(func(c *Argument) {
							c.FixAs[D]("v")
							inV := c.Assume()
							c.Show(
								"f(v) lies in f(V), the image of T",
								BySets(inV, carried[1], given[0]))
						}))
					H, chosen := b.ObtainAs[Fun[D, C]](
						"choose at each vertex the record of T above its point",
						"∃H:D → C. "+
							"    H ∈ indexed_functions(V, z, λv:D. {j:C | j ∈ Q ∧ π(j) = f(v)}) ∧ (∀v:D. v ∈ V ⇒ H(v) ∈ T)",
						By(
							someAbove,
							indexed_functions.IndexedChoice.At(V, z, above, b.TermAs[Fun2[D, C, Bool]]("λv:D. λu:C. u ∈ T"))))
					choice := b.Conjuncts(
						chosen,
						"H chooses above every vertex",
						"its records lie in T")
					lies := b.Have(
						"H puts each vertex above its point",
						"∀v:D. v ∈ V ⇒ π(H(v)) = f(v)",
						By(choice[0], indexed_functions.IndexedFunctionsCoordinate))
					image := b.Have(
						"T is the image of H, π being one-to-one on T",
						"image(H, V) = T",
						BySets(lies, choice[1], carried[1], carried[0], functions.InjectiveOnDef.At(T, π)))
					b.Take(H)
					b.Show(
						"H is a choice with image T",
						By(given[2], image, choice[0]))
				}))
			product := a.Have(
				"a choice multiplies F over its image as over V",
				"∀H:D → C. H ∈ «choices» ⇒ Π_{j∈image(H, V)} F(j) = Π_{v∈V} F(H(v))",
				Derive(func(b *Argument) {
					H := b.FixAs[Fun[D, C]]("H")
					chosen := b.Conjuncts(
						b.Assume(),
						"H chooses above every vertex",
						"its image has P")
					lies := b.Have(
						"H puts each vertex above its point",
						"∀v:D. v ∈ V ⇒ π(H(v)) = f(v)",
						By(chosen[0], indexed_functions.IndexedFunctionsCoordinate))
					oneToOne := b.Have(
						"H is one-to-one on V, as f is",
						"injective_on(V, H)",
						By(lies, apart, functions.InjectiveOnDef.At(V, H), functions.InjectiveOnDef.At(V, f)))
					b.Show(
						"the product over the image of H runs over V",
						Unfold(int_product.IntProductDef),
						By(
							Normalized,
							oneToOne,
							int_ring.MonoidalMul,
							monoidal.Image.At(b.TermAs[Op[Int]]("int_mul"), H, F, V),
							functions.ComposeApply.At(F, H)))
				}))
			images := a.Have(
				"the images of the choices are the lifts",
				"image(λH:D → C. image(H, V), «choices») = «lifts»",
				Derive(func(b *Argument) {
					members := b.Have(
						"a set is the image of a choice exactly when it is a lift",
						"∀T:set(C). T ∈ image(λH:D → C. image(H, V), «choices») ⇔ T ∈ «lifts»",
						Derive(func(c *Argument) {
							T := c.FixAs[Set[C]]("T")
							c.Iff()
							c.Forward(
								"the image of a choice is a lift",
								func(d *Argument, imaged Fact) {
									H, chosen := d.UnpackAs[Fun[D, C]](d.Simplified(imaged, Fwd(set_basic.InImage)), "H")
									d.Show(
										"by the lift of the choice H",
										By(chosen, lifted.At(H)))
								})
							c.Backward(
								"a lift is the image of a choice",
								func(d *Argument, lift Fact) {
									d.Show(
										"of the choice of its records",
										By(lift, every.At(T), set_basic.InImage.At(lifting, choices, T)))
								})
						}))
					b.Show(
						"so the two sets are one",
						By(
							members,
							set_basic.Extension.At(b.TermAs[Set[Set[C]]]("image(λH:D → C. image(H, V), «choices»)"), lifts)))
				}))
			a.Show(
				"sum over the lifts through the choices",
				CalcEq(
					Leg(
						a.TermAs[Int]("Σ_{H∈«choices»} Π_{j∈image(H, V)} F(j)"),
						"distinct choices have distinct images, and the images are the lifts",
						By(
							distinct,
							functions.InjectiveOnDef.At(choices, lifting),
							images,
							int_bounds.IntSumReindex.At(
								choices, lifts, lifting, a.TermAs[Fun[Set[C], Int]]("λT:set(C). Π_{j∈T} F(j)")))),
					FinalLeg(
						"a choice multiplies F over its image as over V",
						By(
							product,
							int_sum.Congruence.At(
								choices,
								a.TermAs[Fun[Fun[D, C], Int]]("λH:D → C. Π_{j∈image(H, V)} F(j)"),
								a.TermAs[Fun[Fun[D, C], Int]]("λH:D → C. Π_{v∈V} F(H(v))"))))))
		}),
})}
