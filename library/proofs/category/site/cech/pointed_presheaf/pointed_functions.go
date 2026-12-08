// pointed_functions.go — the functions on the points of each object form a sheaf:
// separated, compatible on overlaps, and glued.

package pointed_presheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// PointedFunctionsSeparated — Two functions on points that agree off the points over an object are equal once their pullbacks to every member of a family of morphisms are equal and every point over the object is the image of a point over the source of a member.
var PointedFunctionsSeparated = pointedFunctionsSeparatedThm{family.Add(registry.ProofEntry{
	Name: "PointedFunctionsSeparated",
	Key:  "prop_8f9495e5eb059a07",
	Reading: "P gives each object its set of points and a is the image of a point along a morphism. " +
		"The pullback of a function along f has at a point y over the source of f the value of the " +
		"function at the image of y; so two functions with the same pullbacks agree at every image.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀s t:(Z → D).",
		Hypotheses: []string{
			"∀x:Z. x ∈ P(U) ⇒ ∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x",
			"∀x:Z. x ∉ P(U) ⇒ s(x) = t(x)",
			"∀f:M. f ∈ S ⇒ «pointedPullback»(f, s) = «pointedPullback»(f, t)",
		},
		Conclusion: "s = t",
		Abbrev: Abbrev{
			// The pullback of a function on points along a morphism.
			{Name: "pointedPullback", Text: "copresheaf_pullback(C, P, a, N)"},
		},
	},
		func(
			arg *Argument,
			C, P, a, N, U, S, s, t Term,
			given Fact,
		) {
			facts := arg.Conjuncts(
				given,
				"every point over the object is an image",
				"equal off the points",
				"equal pullbacks")
			cover, outside, agree := facts[0], facts[1], facts[2]
			arg.Show(
				"the two functions agree at every point",
				Funext(),
				Derive(func(b *Argument) {
					x := b.Fix("x")
					b.Cases(b.Term("x ∈ P(U)"))
					b.When(
						"a point over the object is an image, where the pullbacks agree",
						func(c *Argument, over Fact) {
							f, y, image := c.Unpack2(GroupPremises(over, cover.At(x)), "f", "y")
							c.Show(
								"both functions have there the value of their pullback",
								By(
									agree.At(f),
									image,
									At(CopresheafPullbackDef, C, P, a, N, f, s, y),
									At(CopresheafPullbackDef, C, P, a, N, f, t, y)))
						})
					b.Otherwise(
						"off the points over the object they agree by hypothesis",
						func(c *Argument, off Fact) {
							c.Show(
								"the hypothesis at the point",
								By(off, outside.At(x)))
						})
				}))
		}),
})}

// pointedFunctionsCompatible — A compatible family of functions on the points over the members of a family of morphisms has the same value at two points with the same image, once the pairs of points with one image are the points over the components of a decomposition of the overlaps.
var pointedFunctionsCompatible = pointedFunctionsCompatibleThm{family.Add(registry.ProofEntry{
	Name: "pointedFunctionsCompatible",
	Key:  "prop_406f3d9dc0af4beb",
	Reading: "σ(f) is a function on the points over the source of the member f, and the family is " +
		"compatible when two of them have the same pullback to every object that maps to both sources " +
		"over the target. The decomposition in degree one puts two points with one image under a " +
		"single point of a component, an object with arrows u and v to the two sources; the two " +
		"pullbacks agree there, and their values at that point are the values of the two functions.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀S:set(M). " +
			"∀σ:(M → Z → D). " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀f₀ f₁:M. " +
			"∀y₀ y₁:Z.",
		Hypotheses: []string{
			"overlap_fibre_decomposition(C, P, a, S, 1, K)",
			"∀f f' g g':M. " +
				"    f ∈ S ∧ " +
				"    f' ∈ S ∧ " +
				"    g ∈ C.morphisms ∧ " +
				"    g' ∈ C.morphisms ∧ " +
				"    C.target(g) = C.source(f) ∧ " +
				"    C.target(g') = C.source(f') ∧ " +
				"    C.source(g) = C.source(g') ∧ " +
				"    C.compose(f, g) = C.compose(f', g') ⇒ " +
				"    «pointedPullback»(g, σ(f)) = «pointedPullback»(g', σ(f'))",
			"f₀ ∈ S",
			"f₁ ∈ S",
			"y₀ ∈ P(C.source(f₀))",
			"y₁ ∈ P(C.source(f₁))",
			"a(f₀, y₀) = a(f₁, y₁)",
		},
		Conclusion: "σ(f₀, y₀) = σ(f₁, y₁)",
		Abbrev: Abbrev{
			// The pullback of a family on points along a morphism.
			{Name: "pointedPullback", Text: "copresheaf_pullback(C, P, a, N)"},
		},
	},
		func(
			arg *Argument,
			C, P, a, N, S, σ, K, f0, f1, y0, y1 Term,
			given Fact,
		) {
			facts := arg.Conjuncts(
				given,
				"the fibre decomposition",
				"compatibility",
				"the first member",
				"the second member",
				"a point over the first source",
				"a point over the second source",
				"the same image")
			compatible := facts[1]
			fibre := arg.Conjuncts(
				arg.Unfolded(facts[0], OverlapFibreDecompositionDef),
				"a decomposition of the overlaps",
				"points with one image lie over one component")
			zero := arg.Term("0")
			one := arg.Term("1")
			pairDef := arg.Let("w", arg.Term("λj:num. COND(j = 0, (f₀, y₀), (f₁, y₁))"))
			w := arg.Term("w")
			values := arg.Have(
				"the two points as a pair indexed by zero and one",
				"w(0) = (f₀, y₀) ∧ (∀j:num. j ≠ 0 ⇒ w(j) = (f₁, y₁))",
				By(pairDef))
			paired := arg.Have(
				"both are points over members, with one image",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ≤ 1"},
					Conclusion: "fst(w(j)) ∈ S ∧ " +
						"snd(w(j)) ∈ P(C.source(fst(w(j)))) ∧ " +
						"a(fst(w(j)), snd(w(j))) = a(fst(w(0)), snd(w(0)))",
				},
				Derive(func(b *Argument) {
					b.Fix("j")
					b.Assume()
					b.Show(
						"the first point at zero, the second otherwise",
						By(values, facts[2], facts[3], facts[4], facts[5], facts[6], pairs.Fst, pairs.Snd))
				}))
			c, z, over := arg.Obtain2(
				"a component and a point over it whose images are the two points",
				"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
					"    c ∈ K ∧ "+
					"    z ∈ P(overlap_source(C, c)) ∧ "+
					"    (∀j:num. j ≤ 1 ⇒ fst(snd(c, j)) = fst(w(j)) ∧ a(snd(snd(c, j)), z) = snd(w(j)))",
				By(fibre[1].At(w), paired))
			component := arg.Conjuncts(
				over,
				"a component",
				"a point over it",
				"its members and the images of the point")
			both := arg.Have(
				"the pair at zero and at one",
				"w(0) = (f₀, y₀) ∧ w(1) = (f₁, y₁)",
				By(values))
			first := arg.Have(
				"the component at zero",
				"fst(snd(c, 0)) = fst(w(0)) ∧ a(snd(snd(c, 0)), z) = snd(w(0))",
				By(component[2].At(zero)))
			second := arg.Have(
				"the component at one",
				"fst(snd(c, 1)) = fst(w(1)) ∧ a(snd(snd(c, 1)), z) = snd(w(1))",
				By(component[2].At(one)))
			images := arg.Have(
				"the component joins the two members, and its point has the two points as images",
				"fst(snd(c, 0)) = f₀ ∧ a(snd(snd(c, 0)), z) = y₀ ∧ fst(snd(c, 1)) = f₁ ∧ a(snd(snd(c, 1)), z) = y₁",
				By(
					Normalized,
					first,
					second,
					both,
					At(pairs.Fst, f0, y0),
					At(pairs.Snd, f0, y0),
					At(pairs.Fst, f1, y1),
					At(pairs.Snd, f1, y1)))
			decomposition := arg.Conjuncts(
				arg.Unfolded(fibre[0], cech_complex.OverlapDecompositionDef),
				"the components are overlaps of two members",
				"every overlap factors through one component")
			tuple := arg.Have(
				"the component is an overlap of two members",
				"c ∈ overlap_tuples(C, S, 1)",
				BySets(component[0], decomposition[0]))
			arrows := arg.Have(
				"its two arrows to the sources of its members, from one object and with one composite",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ≤ 1"},
					Conclusion: "fst(snd(c, j)) ∈ S ∧ " +
						"snd(snd(c, j)) ∈ C.morphisms ∧ " +
						"C.target(snd(snd(c, j))) = C.source(fst(snd(c, j))) ∧ " +
						"C.source(snd(snd(c, j))) = C.source(snd(snd(c, 0))) ∧ " +
						"C.compose(fst(snd(c, j)), snd(snd(c, j))) = C.compose(fst(snd(c, 0)), snd(snd(c, 0)))",
				},
				By(tuple, At(cech_complex.InOverlapTuples, C, S, one, c)))
			uDef := arg.Let("u", arg.Term("snd(snd(c, 0))"))
			vDef := arg.Let("v", arg.Term("snd(snd(c, 1))"))
			u := arg.Term("u")
			v := arg.Term("v")
			firstArrow := arg.Have(
				"the first arrow goes to the source of the first member",
				"u ∈ C.morphisms ∧ C.target(u) = C.source(f₀)",
				ByArith(arrows.At(zero), uDef, images))
			secondArrow := arg.Have(
				"the second goes to the source of the second, from the same object and with the same composite",
				"v ∈ C.morphisms ∧ "+
					"C.target(v) = C.source(f₁) ∧ "+
					"C.source(v) = C.source(u) ∧ "+
					"C.compose(f₁, v) = C.compose(f₀, u)",
				ByArith(arrows.At(one), uDef, vDef, images))
			pulled := arg.Have(
				"the two functions have the same pullback to the component",
				"«pointedPullback»(u, σ(f₀)) = «pointedPullback»(v, σ(f₁))",
				By(compatible.At(f0, f1, u, v), facts[2], facts[3], firstArrow, secondArrow))
			point := arg.Have(
				"the point lies over the source of both arrows",
				"z ∈ P(C.source(u)) ∧ z ∈ P(C.source(v))",
				By(component[1], uDef, secondArrow, At(cech_complex.OverlapSourceDef, C, c)))
			arg.Show(
				"the pullbacks have at the point the values of the two functions at its images",
				By(
					pulled,
					point,
					images,
					At(CopresheafPullbackDef, C, P, a, N, u, arg.Term("σ(f₀)"), z),
					At(CopresheafPullbackDef, C, P, a, N, v, arg.Term("σ(f₁)"), z)))
		}),
})}

// PointedFunctionsGlue — A compatible family of functions on the points over the members of a family of morphisms into an object glues: one function on the points over the object has them as its pullbacks, and each of its values is a value of a member's function at a point above.
var PointedFunctionsGlue = pointedFunctionsGlueThm{family.Add(registry.ProofEntry{
	Name: "PointedFunctionsGlue",
	Key:  "prop_446a5e828f1072f4",
	Reading: "Every point over U is the image of a point over the source of a member, and the " +
		"glued function takes at it the value of that member's function at the chosen point, zero " +
		"off the points. Two choices give one value by pointedFunctionsCompatible, which is also why " +
		"the pullback to a member is that member's function. The last clause bounds the support: it " +
		"is what keeps a glued family of finite support of finite support over a finite family.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀σ:(M → Z → D). " +
			"∀K:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"∀x:Z. x ∈ P(U) ⇒ ∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x",
			"overlap_fibre_decomposition(C, P, a, S, 1, K)",
			"∀f:M. ∀y:Z. f ∈ S ∧ y ∉ P(C.source(f)) ⇒ σ(f, y) = N(y).zero",
			"∀f f' g g':M. " +
				"    f ∈ S ∧ " +
				"    f' ∈ S ∧ " +
				"    g ∈ C.morphisms ∧ " +
				"    g' ∈ C.morphisms ∧ " +
				"    C.target(g) = C.source(f) ∧ " +
				"    C.target(g') = C.source(f') ∧ " +
				"    C.source(g) = C.source(g') ∧ " +
				"    C.compose(f, g) = C.compose(f', g') ⇒ " +
				"    «pointedPullback»(g, σ(f)) = «pointedPullback»(g', σ(f'))",
		},
		Conclusion: "∃s:(Z → D). " +
			"    (∀x:Z. x ∉ P(U) ⇒ s(x) = N(x).zero) ∧ " +
			"    (∀f:M. f ∈ S ⇒ «pointedPullback»(f, s) = σ(f)) ∧ " +
			"    (∀x:Z. x ∈ P(U) ⇒ ∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x ∧ s(x) = σ(f, y))",
		Abbrev: Abbrev{
			// The pullback of a function on points along a morphism.
			{Name: "pointedPullback", Text: "copresheaf_pullback(C, P, a, N)"},
		},
	},
		func(
			arg *Argument,
			C, P, a, N, U, S, σ, K Term,
			given Fact,
		) {
			facts := arg.Conjuncts(
				given,
				"the copresheaf of points",
				"the members go into the object",
				"every point over the object is an image",
				"the fibre decomposition",
				"each member's function is zero off the points over its source",
				"compatibility")
			copresheaf, into, cover := facts[0], facts[1], facts[2]
			fibre, zeroOff, compatible := facts[3], facts[4], facts[5]
			images := arg.Conjuncts(
				arg.Unfolded(copresheaf, site_points.SiteCopresheafDef),
				"the category",
				"the image of a point is a point",
				"identities fix the points",
				"images compose")[1]
			_, _, chosen := arg.Obtain2(
				"for every point over the object, a member and a point over its source with that image",
				"∃φ:(Z → M). ∃ψ:(Z → Z). ∀x:Z. x ∈ P(U) ⇒ φ(x) ∈ S ∧ ψ(x) ∈ P(C.source(φ(x))) ∧ a(φ(x), ψ(x)) = x",
				By(cover))
			sDef := arg.Let("s", arg.Term("λx:Z. COND(x ∈ P(U), σ(φ(x), ψ(x)), N(x).zero)"))
			s := arg.Term("s")
			values := arg.Conjuncts(
				arg.Have(
					"the glued function: the chosen value at a point over the object, zero elsewhere",
					"(∀x:Z. x ∈ P(U) ⇒ s(x) = σ(φ(x), ψ(x))) ∧ (∀x:Z. x ∉ P(U) ⇒ s(x) = N(x).zero)",
					By(sDef)),
				"the chosen value on the points",
				"zero off the points")
			arg.Show(
				"the glued function",
				Witness(s),
				SplitConjAll(
					Case(
						"it is zero off the points over the object",
						By(values[1])),
					Case(
						"its pullback to a member is the member's function",
						Derive(func(b *Argument) {
							f := b.Fix("f")
							member := b.Assume()
							b.Show(
								"the two agree at every point",
								Funext(),
								Derive(func(c *Argument) {
									y := c.Fix("y")
									c.Cases(c.Term("y ∈ P(C.source(f))"))
									c.When(
										"at a point over the member's source the two choices over its image agree",
										func(d *Argument, over Fact) {
											x := d.Term("a(f, y)")
											image := d.Have(
												"the image of the point lies over the object",
												"a(f, y) ∈ P(U)",
												By(Normalized, images.At(f, y), over, member, into.At(f)))
											same := d.Have(
												"the chosen value at the image is the member's value at the point",
												"σ(φ(a(f, y)), ψ(a(f, y))) = σ(f, y)",
												By(
													fibre,
													compatible,
													chosen.At(x),
													image,
													member,
													over,
													At(
														pointedFunctionsCompatible,
														C, P, a, N, S, σ, K,
														d.Term("φ(a(f, y))"),
														f,
														d.Term("ψ(a(f, y))"),
														y)))
											d.Show(
												"the pullback has there the glued function's value at the image",
												By(over, values[0].At(x), image, same, At(CopresheafPullbackDef, C, P, a, N, f, s, y)))
										})
									c.Otherwise(
										"off the points over the member's source both are zero",
										func(d *Argument, off Fact) {
											d.Show(
												"the zero of the module at the point",
												By(off, member, zeroOff.At(f, y), At(CopresheafPullbackDef, C, P, a, N, f, s, y)))
										})
								}))
						})),
					Case(
						"its value at a point over the object is the chosen member's value at the chosen point",
						Derive(func(b *Argument) {
							x := b.Fix("x")
							over := b.Assume()
							b.Show(
								"the chosen member and the chosen point",
								Witness(b.Term("φ(x)")),
								Witness(b.Term("ψ(x)")),
								By(over, chosen.At(x), values[0].At(x)))
						}))))
		}),
})}
