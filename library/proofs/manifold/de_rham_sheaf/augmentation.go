// augmentation.go — a function read as a 0-form, and the de Rham sheaf as a
// resolution: on an open set the 0-form of a function is linear in it, is
// determined by its values there and restricts with it; it is closed exactly
// when the function is locally constant, so reading a locally constant
// function as a 0-form is an isomorphism onto the closed 0-forms, and the de
// Rham complexes of the open sets resolve the locally constant real functions.

package de_rham_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSubmanifoldChartInverse — a compatible chart of the open submanifold on
// an open set U takes each point of its image back into U: the inverse lands in
// the space of the open submanifold (CompatibleChartImage), which is U.
var OpenSubmanifoldChartInverse = openSubmanifoldChartInverseThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldChartInverse",
	Key:  "prop_cb86a0b57b9f15aa",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀U:set(A). ∀c:prod(set(A), A → num → real). ∀y:(num → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"compatible_chart(open_submanifold(M, U), c)",
			"y ∈ image(snd(c), fst(c))",
		},
		Conclusion: "inverse_on(fst(c), snd(c), y) ∈ U",
	}, func(
		arg *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		U *Expr[Set[A]],
		c *Expr[chart],
		_ *Expr[point],
		open, compatible, inImage Fact,
	) {
		inSpace := arg.Have(
			"U lies in the space",
			"U ⊆ ⋃M.topology",
			BySets(open))
		whole := arg.Have(
			"the space of the open submanifold on U is U",
			"⋃open_submanifold(M, U).topology = U",
			By(inSpace, At(smooth_manifold.OpenSubmanifoldSpace, M, U)))
		arg.Show(
			"the inverse of a compatible chart lands in the space",
			By(
				Normalized,
				compatible,
				inImage,
				whole,
				At(
					smooth_manifold.CompatibleChartImage,
					arg.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)"),
					c)))
	}),
})}

// FunctionFormAgree — on an open set U two functions have the same 0-form
// exactly when they agree at the points of U: the 0-form reads a function
// only through compatible charts of U, at the points their inverses give
// (OpenSubmanifoldChartInverse), and a chart about a point x reads the value
// at x (FunctionFormInChart).
var FunctionFormAgree = functionFormAgreeThm{family.Add(registry.ProofEntry{
	Name: "FunctionFormAgree",
	Key:  "prop_9df46760f8f16f69",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀f g:(A → real).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "«functionForm»(U, f) = «functionForm»(U, g) ⇔ (∀x:A. x ∈ U ⇒ f(x) = g(x))",
	}, func(arg *Argument, manifold Fact, U *Expr[Set[A]], f, g *Arrow[A, Real], open Fact) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		sub := arg.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
		subManifold := arg.Have(
			"the open set U is a smooth manifold",
			"smooth_manifold_on(open_submanifold(M, U))",
			By(manifold, open, At(smooth_manifold.OpenSubmanifold, M, U)))
		inSpace := arg.Have(
			"U lies in the space",
			"U ⊆ ⋃M.topology",
			BySets(open))
		whole := arg.Have(
			"the space of the open submanifold on U is U",
			"⋃open_submanifold(M, U).topology = U",
			By(inSpace, At(smooth_manifold.OpenSubmanifoldSpace, M, U)))
		arg.Iff()
		arg.Forward(
			"one 0-form reads one value at each point of U",
			func(b *Argument, equal Fact) {
				x := b.FixAs[A]("x")
				inU := b.Assume()
				c, around := b.ObtainAs[chart](
					"a compatible chart c of U has x in its domain",
					"∃c:prod(set(A), A → num → real). compatible_chart(open_submanifold(M, U), c) ∧ x ∈ fst(c)",
					By(
						inU,
						whole,
						smooth_manifold.SmoothManifoldAtlas.Read(subManifold),
						At(smooth_manifold.CompatibleChartAround, sub, x)))
				frame := b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. &0")
				b.Show(
					"in the chart c each 0-form reads its function's value at x",
					By(
						equal,
						around,
						At(differential_form.FunctionFormInChart, sub, f, c, x, frame),
						At(differential_form.FunctionFormInChart, sub, g, c, x, frame)))
			})
		arg.Backward(
			"functions that agree on U have one 0-form",
			func(b *Argument, agree Fact) {
				b.Do(Funext())
				c := b.FixAs[chart]("c")
				y := b.FixAs[point]("y")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Do(Simp(Fwd(differential_form.FunctionFormDef)))
				b.Cases(b.Term("compatible_chart(open_submanifold(M, U), c) ∧ y ∈ image(snd(c), fst(c))"))
				b.When(
					"at a point of the image of a compatible chart both read a point of U",
					func(d *Argument, at Fact) {
						d.Show(
							"where f and g agree",
							By(at, agree, At(OpenSubmanifoldChartInverse, M, U, c, y), open))
					})
				b.Otherwise(
					"elsewhere both vanish",
					func(d *Argument, off Fact) {
						d.Show(
							"both are 0",
							By(off))
					})
			})
	}),
})}

// FunctionFormAdd — on an open set U the 0-form of a sum of functions, read on
// U, is the sum of their 0-forms: at a point of the image of a compatible
// chart of U each side reads the functions at a point of U
// (OpenSubmanifoldChartInverse), and elsewhere both vanish.
var FunctionFormAdd = functionFormAddThm{family.Add(registry.ProofEntry{
	Name: "FunctionFormAdd",
	Key:  "prop_d3d81ba337ebbd1a",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀f g:(A → real).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "«functionForm»(U, λx:A. COND(x ∈ U, f(x) + g(x), &0)) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    «functionForm»(U, f, c, y, P) + «functionForm»(U, g, c, y, P))",
	}, func(arg *Argument, manifold Fact, U *Expr[Set[A]], _, _ *Arrow[A, Real], open Fact) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		arg.Do(Funext())
		c := arg.FixAs[chart]("c")
		y := arg.FixAs[point]("y")
		arg.FixAs[Fun2[Nat, Nat, Real]]("P")
		arg.Do(Simp(Fwd(differential_form.FunctionFormDef)))
		arg.Cases(arg.Term("compatible_chart(open_submanifold(M, U), c) ∧ y ∈ image(snd(c), fst(c))"))
		arg.When(
			"at a point of the image of a compatible chart each side reads a point of U",
			func(d *Argument, at Fact) {
				d.Show(
					"where the function read on U is the sum",
					ByArith(at, At(OpenSubmanifoldChartInverse, M, U, c, y), open))
			})
		arg.Otherwise(
			"elsewhere both sides vanish",
			func(d *Argument, off Fact) {
				d.Show(
					"both are 0",
					ByArith(off))
			})
	}),
})}

// FunctionFormScale — on an open set U the 0-form of a multiple of a function,
// read on U, is the multiple of its 0-form: at a point of the image of a
// compatible chart of U each side reads the function at a point of U
// (OpenSubmanifoldChartInverse), and elsewhere both vanish.
var FunctionFormScale = functionFormScaleThm{family.Add(registry.ProofEntry{
	Name: "FunctionFormScale",
	Key:  "prop_ad8ff2579d2067b9",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀f:(A → real). ∀a:real.",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "«functionForm»(U, λx:A. COND(x ∈ U, a * f(x), &0)) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    a * «functionForm»(U, f, c, y, P))",
	}, func(
		arg *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		_ *Arrow[A, Real],
		_ *Expr[Real],
		open Fact,
	) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		arg.Do(Funext())
		c := arg.FixAs[chart]("c")
		y := arg.FixAs[point]("y")
		arg.FixAs[Fun2[Nat, Nat, Real]]("P")
		arg.Do(Simp(Fwd(differential_form.FunctionFormDef)))
		arg.Cases(arg.Term("compatible_chart(open_submanifold(M, U), c) ∧ y ∈ image(snd(c), fst(c))"))
		arg.When(
			"at a point of the image of a compatible chart each side reads a point of U",
			func(d *Argument, at Fact) {
				d.Show(
					"where the function read on U is the multiple",
					ByArith(at, At(OpenSubmanifoldChartInverse, M, U, c, y), open))
			})
		arg.Otherwise(
			"elsewhere both sides vanish",
			func(d *Argument, off Fact) {
				d.Show(
					"both are 0",
					ByArith(off))
			})
	}),
})}

// FunctionFormRestrict — restricting the 0-form of f on an open set U to an
// open V ⊆ U gives the 0-form of f on V: at a compatible chart inside V both
// read f through the chart (differential_form.RestrictionAtInnerChart, OpenCompatibleChart), and
// at any other chart both are zero.
var FunctionFormRestrict = functionFormRestrictThm{family.Add(registry.ProofEntry{
	Name: "FunctionFormRestrict",
	Key:  "prop_7f1faa5618a39590",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U V:set(A). ∀f:(A → real).",
		Hypotheses: []string{"U ∈ M.topology", "V ∈ M.topology", "V ⊆ U"},
		Conclusion: "manifold_form_restrict(M, V, «functionForm»(U, f)) = «functionForm»(V, f)",
	}, func(
		arg *Argument,
		manifold Fact,
		U, V *Expr[Set[A]],
		_ *Arrow[A, Real],
		openU, openV, inside Fact,
	) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
		form := arg.TermAs[manifoldForm]("«functionForm»(U, f)")
		arg.Do(Funext())
		c := arg.FixAs[chart]("c")
		arg.FixAs[point]("y")
		arg.FixAs[Fun2[Nat, Nat, Real]]("P")
		arg.Cases(arg.Term("compatible_chart(M, c) ∧ fst(c) ⊆ V"))
		arg.When(
			"a compatible chart inside V is one of U and of V, and the restriction keeps the form there",
			func(b *Argument, within Fact) {
				parts := b.Conjuncts(
					within,
					"c is a compatible chart of M",
					"inside V")
				inU := b.Have(
					"so c lies inside U",
					"fst(c) ⊆ U",
					BySets(parts[1], inside))
				onU := b.Have(
					"c is a compatible chart of the open submanifold on U",
					"compatible_chart(open_submanifold(M, U), c)",
					By(parts[0], inU, openU, atlas, At(smooth_manifold.OpenCompatibleChart, M, U, c)))
				onV := b.Have(
					"and of the one on V",
					"compatible_chart(open_submanifold(M, V), c)",
					By(parts[0], parts[1], openV, atlas, At(smooth_manifold.OpenCompatibleChart, M, V, c)))
				b.Show(
					"both read f through c",
					By(
						onU,
						onV,
						At(differential_form.RestrictionAtInnerChart, M, V, form, c),
						parts[0],
						parts[1],
						differential_form.FunctionFormDef))
			})
		arg.Otherwise(
			"at any other chart both are zero",
			func(b *Argument, other Fact) {
				offV := b.Have(
					"c is no compatible chart of the open submanifold on V",
					"¬compatible_chart(open_submanifold(M, V), c)",
					By(other, openV, atlas, At(smooth_manifold.OpenCompatibleChart, M, V, c)))
				b.Show(
					"the restriction is zero off the atlas of V, and the 0-form off its compatible charts",
					Simp(Fwd(differential_form.RestrictDef), Fwd(functions.NormalizeOnDef)),
					By(other, offV, smooth_manifold.OpenSubmanifoldDef, differential_form.FunctionFormDef))
			})
	}),
})}

// ClosedFunctionForm — on an open set U the 0-form of f is closed exactly
// when f is locally constant on U. A closed 0-form restricts to a closed one
// on each coordinate ball B about a point (CoordinateBall, RestrictedCocycle),
// there the 0-form of f on B (FunctionFormRestrict), which the Poincaré lemma
// in the ball's chart makes the 0-form of a constant, so f is that constant on
// B (FunctionFormAgree). Conversely a locally constant f, read on U, is smooth,
// being constant near each point (FunctionLocal, FunctionConstant), so its
// 0-form is a form; on each coordinate ball where f is constant its derivative
// restricts to the derivative of a constant's 0-form, which is zero, and the
// balls cover U, so the derivative is zero (Locality of FormSheaf).
var ClosedFunctionForm = closedFunctionFormThm{family.Add(registry.ProofEntry{
	Name: "ClosedFunctionForm",
	Key:  "prop_e00e3e757fa05bb",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀f:(A → real).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "«functionForm»(U, f) ∈ cocycles(de_rham_sheaf(M, U), 0) ⇔ " +
			"locally_constant_on(M.topology, U, f)",
		Abbrev: Abbrev{
			{Name: "derivative", Text: "manifold_exterior_derivative(open_submanifold(M, U), " +
				"    0, " +
				"    «functionForm»(U, f))"},
			{Name: "balls", Text: "{B:set(A) | " +
				"    B ∈ M.topology ∧ " +
				"    B ⊆ U ∧ " +
				"    (∃c:prod(set(A), A → num → real). " +
				"        compatible_chart(M, c) ∧ " +
				"        B ⊆ fst(c) ∧ " +
				"        vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B))) ∧ " +
				"    (∃a:real. ∀y:A. y ∈ B ⇒ f(y) = a)}"},
		},
	}, func(arg *Argument, manifold Fact, U *Expr[Set[A]], f *Arrow[A, Real], open Fact) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		zeroDegree := arg.TermAs[Nat]("0")
		one := arg.TermAs[Nat]("1")
		form := arg.TermAs[manifoldForm]("«functionForm»(U, f)")
		arg.Iff()
		arg.Forward(
			"a closed 0-form is constant on each coordinate ball",
			func(b *Argument, closed Fact) {
				b.Do(Simp(Fwd(connected.LocallyConstantOnDef)))
				x := b.FixAs[A]("x")
				inU := b.Assume()
				c, B, ball := b.Obtain2As[chart, Set[A]](
					"a ball B about x, contractible in a compatible chart c",
					"∃c:prod(set(A), A → num → real). ∃B:set(A). "+
						"    compatible_chart(M, c) ∧ "+
						"    B ∈ M.topology ∧ "+
						"    x ∈ B ∧ "+
						"    B ⊆ U ∧ "+
						"    B ⊆ fst(c) ∧ "+
						"    vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B))",
					By(manifold, open, inU, At(CoordinateBall, M, U, x)))
				pieces := b.Conjuncts(
					ball,
					"c is a compatible chart of M",
					"B is open",
					"x lies in B",
					"B lies in U",
					"B lies in the domain of c",
					"the image of B in c is smoothly contractible")
				restricted := b.Have(
					"the 0-form of f on B is closed, the restriction of a closed form",
					"«functionForm»(B, f) ∈ cocycles(de_rham_sheaf(M, B), 0)",
					By(
						manifold,
						open,
						pieces[1],
						pieces[3],
						closed,
						At(FunctionFormRestrict, M, U, B, f),
						At(RestrictedCocycle, M, zeroDegree, U, B, form)))
				constants := b.Have(
					"on B the closed 0-forms are the 0-forms of constants, by the Poincaré lemma in c",
					"cocycles(de_rham_sheaf(M, B), 0) = {«functionForm»(B, λx:A. a) | a:real | ⊤}",
					By(manifold, pieces[0], pieces[1], pieces[4], pieces[5], ChartPoincareLemma.At(M, c, B)))
				_, constant := b.ObtainAs[Real](
					"so the 0-form of f on B is the 0-form of a constant a",
					"∃a:real. «functionForm»(B, f) = «functionForm»(B, λz:A. a)",
					BySets(restricted, constants))
				values := b.Have(
					"so f is a on B",
					"∀y:A. y ∈ B ⇒ f(y) = a",
					By(
						constant,
						pieces[1],
						manifold,
						At(FunctionFormAgree, M, B, f, b.TermAs[Fun[A, Real]]("λz:A. a"))))
				b.Take(B)
				b.Show(
					"B is an open neighbourhood of x in U where f is constant",
					By(Normalized, pieces[1], pieces[2], pieces[3], values))
			})
		arg.Backward(
			"a locally constant function has a closed 0-form",
			func(b *Argument, constantNear Fact) {
				smooth := b.Have(
					"f, read on U, is a smooth function on U",
					"smooth_manifold_function(open_submanifold(M, U), normalize_on(U, &0, f))",
					By(manifold, open, constantNear, At(smooth_manifold.LocallyConstantFunctionSmooth, M, U, f)))
				near := b.Simplified(constantNear, Fwd(connected.LocallyConstantOnDef))
				sub := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
				subManifold := b.Have(
					"the open set U is a smooth manifold",
					"smooth_manifold_on(open_submanifold(M, U))",
					By(manifold, open, At(smooth_manifold.OpenSubmanifold, M, U)))
				same := b.Have(
					"which has the 0-form of f",
					"«functionForm»(U, normalize_on(U, &0, f)) = «functionForm»(U, f)",
					By(
						manifold,
						open,
						functions.NormalizeOnDef,
						At(FunctionFormAgree, M, U, b.TermAs[Fun[A, Real]]("normalize_on(U, &0, f)"), f)))
				isForm := b.Have(
					"so the 0-form of f is a 0-form on U",
					"manifold_form_on(open_submanifold(M, U), 0, «functionForm»(U, f))",
					By(
						smooth,
						same,
						At(differential_form.FunctionForm, sub, b.TermAs[Fun[A, Real]]("normalize_on(U, &0, f)"))))
				derivativeForm := b.Have(
					"its derivative is a 1-form on U",
					"manifold_form_on(open_submanifold(M, U), 1, «derivative»)",
					By(isForm, At(differential_form.ExteriorDerivativeForm, sub, zeroDegree, form)))
				zeroForm := b.Have(
					"the zero family is a 1-form on U",
					"manifold_form_on(open_submanifold(M, U), 1, «zero family»)",
					By(subManifold, At(differential_form.ZeroFamilyForm, sub, one)))
				_, ballsDef := b.LetAs[Set[Set[A]]]("𝔅", "«balls»")
				every := b.Have(
					"each point of U lies in a coordinate ball inside U where f is constant",
					"∀x:A. x ∈ U ⇒ ∃B:set(A). B ∈ 𝔅 ∧ x ∈ B",
					Derive(func(d *Argument) {
						x := d.FixAs[A]("x")
						inU := d.Assume()
						V, around := d.ObtainAs[Set[A]](
							"f is constant on an open V about x inside U",
							"∃V:set(A). V ∈ M.topology ∧ x ∈ V ∧ V ⊆ U ∧ (∀y:A. y ∈ V ⇒ f(y) = f(x))",
							By(inU, near))
						at := d.Conjuncts(
							around,
							"V is open",
							"x lies in V",
							"V lies in U",
							"f is f(x) on V")
						_, B, ball := d.Obtain2As[chart, Set[A]](
							"a ball B about x inside V, contractible in a compatible chart c",
							"∃c:prod(set(A), A → num → real). ∃B:set(A). "+
								"    compatible_chart(M, c) ∧ "+
								"    B ∈ M.topology ∧ "+
								"    x ∈ B ∧ "+
								"    B ⊆ V ∧ "+
								"    B ⊆ fst(c) ∧ "+
								"    vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B))",
							By(manifold, at[0], at[1], At(CoordinateBall, M, V, x)))
						placed := d.Have(
							"B lies in U, and f is f(x) on B",
							"B ⊆ U ∧ (∀y:A. y ∈ B ⇒ f(y) = f(x))",
							BySets(ball, at[2], at[3]))
						d.Take(B)
						d.Show(
							"B is such a ball",
							ballsDef.Rw(),
							By(ball, placed))
					}))
				inside := b.Have(
					"the balls are open sets inside U",
					"𝔅 ⊆ M.topology ∧ ⋃𝔅 ⊆ U",
					ballsDef.Rw(),
					BySets())
				cover := b.Have(
					"they cover U",
					"𝔅 ⊆ M.topology ∧ ⋃𝔅 = U",
					BySets(inside, every))
				vanishes := b.Have(
					"on each ball the derivative restricts to zero",
					Statement{
						Binders:    "∀B:set(A).",
						Hypotheses: []string{"B ∈ 𝔅"},
						Conclusion: "manifold_form_restrict(M, B, «derivative») = " +
							"manifold_form_restrict(M, B, «zero family»)",
					},
					Derive(func(d *Argument) {
						B := d.FixAs[Set[A]]("B")
						inBalls := d.Simplified(d.Assume(), Fwd(ballsDef))
						placed := d.Have(
							"B is open and lies in U",
							"B ∈ M.topology ∧ B ⊆ U",
							By(inBalls))
						c, inChart := d.ObtainAs[chart](
							"B lies in a compatible chart c where its image is smoothly contractible",
							"∃c:prod(set(A), A → num → real). "+
								"    compatible_chart(M, c) ∧ B ⊆ fst(c) ∧ vec_smoothly_contractible⟨M.dim⟩(image(snd(c), B))",
							By(inBalls))
						_, flat := d.ObtainAs[Real](
							"f is a constant a on B",
							"∃a:real. ∀y:A. y ∈ B ⇒ f(y) = a",
							By(inBalls))
						constants := d.Have(
							"on B the closed 0-forms are the 0-forms of constants, by the Poincaré lemma in c",
							"cocycles(de_rham_sheaf(M, B), 0) = {«functionForm»(B, λx:A. a) | a:real | ⊤}",
							By(manifold, inChart, placed, ChartPoincareLemma.At(M, c, B)))
						agree := d.Have(
							"the 0-form of f on B is that of the constant a",
							"«functionForm»(B, f) = «functionForm»(B, λz:A. a)",
							By(flat, placed, manifold, At(FunctionFormAgree, M, B, f, d.TermAs[Fun[A, Real]]("λz:A. a"))))
						closedB := d.Have(
							"so it is closed",
							"manifold_exterior_derivative(open_submanifold(M, B), 0, «functionForm»(B, f)) = «zero family»",
							By(
								de_rham.CocycleClosedForm,
								DeRhamSheafDef,
								d.Have(
									"the 0-form of f on B is a closed 0-form",
									"«functionForm»(B, f) ∈ cocycles(de_rham_sheaf(M, B), 0)",
									BySets(agree, constants))))
						d.Show(
							"d commutes with restriction to B, which reads the 0-form of f on B",
							By(
								closedB,
								manifold,
								open,
								placed,
								isForm,
								At(RestrictionDerivative, M, zeroDegree, U, B, form),
								At(FunctionFormRestrict, M, U, B, f),
								At(differential_form.RestrictionZero, M, B)))
					}))
				closedD := b.Have(
					"so the derivative is zero, forms that agree on the members of an open cover being equal",
					"«derivative» = «zero family»",
					By(
						manifold,
						open,
						cover,
						derivativeForm,
						zeroForm,
						vanishes,
						At(FormSheaf, M, one),
						presheaf.Locality))
				b.Show(
					"a 0-form on U whose derivative is zero",
					Simp(Fwd(DeRhamSheafDef)),
					By(isForm, closedD, de_rham.CocycleClosedForm))
			})
	}),
})}

// AugmentationIsomorphism — reading a locally constant function as a 0-form is
// an isomorphism of sheaves from the locally constant real functions onto the
// closed 0-forms. Over an open U a function vanishing off U has a closed 0-form
// exactly when it is locally constant on U (ClosedFunctionForm), and every
// closed 0-form is the 0-form of a smooth function vanishing off U
// (FormZeroDegree), so the map lands in the closed 0-forms and onto them; it is
// linear (FunctionFormAdd, FunctionFormScale) and one-to-one, two functions
// with one 0-form agreeing on U (FunctionFormAgree) and vanishing off it; and
// it commutes with the restrictions, both reading the function at the points
// of the smaller set (FunctionFormRestrict).
var AugmentationIsomorphism = augmentationIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "AugmentationIsomorphism",
	Key:  "prop_3717def2d731ae97",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "site_sheaf_isomorphism(real_ring, " +
			"    open_site(M.topology), " +
			"    «realConstants», " +
			"    «constantRestrict», " +
			"    «cycles», " +
			"    «formRestrict»(0), " +
			"    «functionForm»)",
	}, func(arg *Argument, manifold Fact) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := arg.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		openSite := open_site.OpenSiteParts.At(T)
		constants := arg.Have(
			"the locally constant functions are a sheaf of real modules",
			"module_site_sheaf(real_ring, "+
				"    open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    «realConstants», "+
				"    «constantRestrict»)",
			By(open_site.LocallyConstantRealSheaf.Read(topology)))
		members := arg.Have(
			"a locally constant function on U vanishes off U and is locally constant on U",
			"∀U:set(A). ∀s:(A → real). "+
				"    s ∈ «realConstants»(U).carrier ⇔ "+
				"    (∀x:A. x ∉ U ⇒ s(x) = &0) ∧ locally_constant_on(M.topology, U, s)",
			Simp(
				Fwd(open_site.LocallyConstantSheafDef),
				Fwd(module_record.RestrictModuleFields),
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(indexed_functions.IndexedFunctionsDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(real_ring.RealRingDef)),
			BySets())
		operations := arg.Have(
			"their sums and multiples are taken pointwise on U",
			"∀U:set(A). "+
				"    «realConstants»(U).add = (λs t:(A → real). λx:A. COND(x ∈ U, s(x) + t(x), &0)) ∧ "+
				"    «realConstants»(U).smul = (λa:real. λs:(A → real). λx:A. COND(x ∈ U, a * s(x), &0))",
			Simp(
				Fwd(open_site.LocallyConstantSheafDef),
				Fwd(module_record.RestrictModuleFields),
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(real_ring.RealRingDef)),
			Basic())
		closedOperations := arg.Have(
			"the closed 0-forms add and scale pointwise",
			"∀U:set(A). "+
				"    «cycles»(U).carrier = cocycles(de_rham_sheaf(M, U), 0) ∧ "+
				"    «cycles»(U).add = "+
				"    (λα β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
				"    λc:prod(set(A), A → num → real). "+
				"    λy:(num → real). "+
				"    λP:(num → num → real). "+
				"        α(c, y, P) + β(c, y, P)) ∧ "+
				"    «cycles»(U).smul = "+
				"    (λa:real. "+
				"    λα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
				"    λc:prod(set(A), A → num → real). "+
				"    λy:(num → real). "+
				"    λP:(num → num → real). "+
				"        a * α(c, y, P))",
			Simp(
				Fwd(module_record.RestrictModuleFields),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(DeRhamSheafDef),
				Fwd(de_rham.ComplexDef)),
			Basic())
		iso := arg.Have(
			"over each open set U the augmentation is an isomorphism onto the closed 0-forms",
			Statement{
				Binders:    "∀U:set(A).",
				Hypotheses: []string{"U ∈ M.topology"},
				Conclusion: "module_isomorphism(real_ring, «realConstants»(U), «cycles»(U), «functionForm»(U))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				open := b.Assume()
				sub := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
				source := b.Have(
					"the locally constant functions on U are a real module",
					"module_on(real_ring, «realConstants»(U))",
					By(constants, open, openSite, site.ModuleSheafPresheaf, site.ModulePresheafModule))
				complex := b.Have(
					"the forms on U are a cochain complex",
					"cochain_complex(real_ring, de_rham_sheaf(M, U))",
					By(manifold, open, At(DeRhamSheafCochainComplex, M, U)))
				target := b.Have(
					"the closed 0-forms on U are a real module",
					"module_on(real_ring, «cycles»(U))",
					By(
						complex,
						cochain_complex.CochainModules,
						cochain_complex.CocyclesSubmodule,
						submodule.SubmoduleModuleOn))
				into := b.Have(
					"the 0-form of a locally constant function is closed",
					Statement{
						Binders:    "∀s:(A → real).",
						Hypotheses: []string{"s ∈ «realConstants»(U).carrier"},
						Conclusion: "«functionForm»(U, s) ∈ cocycles(de_rham_sheaf(M, U), 0)",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[Fun[A, Real]]("s")
						member := d.Assume()
						d.Show(
							"a locally constant function has a closed 0-form",
							By(member, members, manifold, open, At(ClosedFunctionForm, M, U, s)))
					}))
				additive := b.Have(
					"the augmentation is additive",
					Statement{
						Binders:    "∀s t:(A → real).",
						Hypotheses: []string{"s ∈ «realConstants»(U).carrier", "t ∈ «realConstants»(U).carrier"},
						Conclusion: "«functionForm»(U, «realConstants»(U).add(s, t)) = " +
							"«cycles»(U).add(«functionForm»(U, s), «functionForm»(U, t))",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[Fun[A, Real]]("s")
						t := d.FixAs[Fun[A, Real]]("t")
						d.Assume()
						d.Show(
							"sums of functions on U and of their 0-forms are pointwise",
							By(operations, closedOperations, manifold, open, At(FunctionFormAdd, M, U, s, t)))
					}))
				homogeneous := b.Have(
					"and homogeneous",
					Statement{
						Binders:    "∀a:real. ∀s:(A → real).",
						Hypotheses: []string{"a ∈ real_ring.carrier", "s ∈ «realConstants»(U).carrier"},
						Conclusion: "«functionForm»(U, «realConstants»(U).smul(a, s)) = " +
							"«cycles»(U).smul(a, «functionForm»(U, s))",
					},
					Derive(func(d *Argument) {
						a := d.FixAs[Real]("a")
						s := d.FixAs[Fun[A, Real]]("s")
						d.Assume()
						d.Show(
							"multiples of functions on U and of their 0-forms are pointwise",
							By(operations, closedOperations, manifold, open, At(FunctionFormScale, M, U, s, a)))
					}))
				injective := b.Have(
					"two locally constant functions with one 0-form are equal",
					"injective_on(«realConstants»(U).carrier, «functionForm»(U))",
					Simp(Fwd(functions.InjectiveOnDef)),
					Derive(func(d *Argument) {
						s := d.FixAs[Fun[A, Real]]("s")
						t := d.FixAs[Fun[A, Real]]("t")
						given := d.Conjuncts(
							d.Assume(),
							"s is locally constant on U",
							"so is t",
							"they have one 0-form")
						agree := d.Have(
							"they agree on U",
							"∀x:A. x ∈ U ⇒ s(x) = t(x)",
							By(given[2], manifold, open, At(FunctionFormAgree, M, U, s, t)))
						d.Show(
							"and both vanish off U",
							Funext(),
							By(agree, given[0], given[1], members))
					}))
				onto := b.Have(
					"every closed 0-form on U is the 0-form of a locally constant function",
					Statement{
						Binders:    "∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
						Hypotheses: []string{"ω ∈ cocycles(de_rham_sheaf(M, U), 0)"},
						Conclusion: "∃s:(A → real). s ∈ «realConstants»(U).carrier ∧ ω = «functionForm»(U, s)",
					},
					Derive(func(d *Argument) {
						ω := d.FixAs[manifoldForm]("ω")
						closed := d.Assume()
						form := d.Have(
							"ω is a 0-form on U",
							"manifold_form_on(open_submanifold(M, U), 0, ω)",
							By(Normalized, closed, DeRhamSheafDef, de_rham.CocycleClosedForm))
						g, function := d.ObtainAs[Fun[A, Real]](
							"ω is the 0-form of a smooth function g on U",
							"∃g:(A → real). smooth_manifold_function(open_submanifold(M, U), g) ∧ ω = «functionForm»(U, g)",
							By(form, At(differential_form.FormZeroDegree, sub, ω)))
						at := d.Conjuncts(
							function,
							"g is smooth on U",
							"ω is its 0-form")
						inSpace := d.Have(
							"U lies in the space",
							"U ⊆ ⋃M.topology",
							BySets(open))
						whole := d.Have(
							"the space of the open submanifold on U is U",
							"⋃open_submanifold(M, U).topology = U",
							By(inSpace, At(smooth_manifold.OpenSubmanifoldSpace, M, U)))
						vanishes := d.Have(
							"g vanishes off U",
							"∀x:A. x ∉ U ⇒ g(x) = &0",
							By(Normalized, at[0], whole, smooth_manifold.SmoothFunctionVanishesOff))
						constant := d.Have(
							"g is locally constant on U, its 0-form being closed",
							"locally_constant_on(M.topology, U, g)",
							By(Normalized, at[1], closed, manifold, open, At(ClosedFunctionForm, M, U, g)))
						d.Take(g)
						d.Show(
							"g is a locally constant function on U with 0-form ω",
							By(at[1], vanishes, constant, members))
					}))
				image := b.Have(
					"its image is the closed 0-forms",
					"image(«functionForm»(U), «realConstants»(U).carrier) = «cycles»(U).carrier",
					BySets(into, onto))
				b.Show(
					"a linear map onto the closed 0-forms, one to one",
					Simp(Fwd(module_homomorphism.ModuleIsomorphismDef), Fwd(module_homomorphism.ModuleHomomorphismDef)),
					By(source, target, into, closedOperations, additive, homogeneous, injective, image))
			}))
		natural := arg.Have(
			"the augmentation commutes with the restrictions",
			Statement{
				Binders: "∀f:morphism_triple(set(A), bool). ∀s:(A → real).",
				Hypotheses: []string{
					"f ∈ open_site(M.topology).morphisms",
					"s ∈ «realConstants»(f.target).carrier",
				},
				Conclusion: "«functionForm»(f.source, «constantRestrict»(f, s)) = " +
					"«formRestrict»(0, f, «functionForm»(f.target, s))",
			},
			Derive(func(b *Argument) {
				b.FixAs[openArrow]("f")
				s := b.FixAs[Fun[A, Real]]("s")
				given := b.Conjuncts(
					b.Assume(),
					"f is an inclusion of open sets",
					"s is locally constant on its target")
				ends := b.Have(
					"the source of f is an open set inside its open target",
					"f.source ∈ M.topology ∧ f.target ∈ M.topology ∧ f.source ⊆ f.target",
					By(given[0], openSite))
				V := b.TermAs[Set[A]]("f.source")
				U := b.TermAs[Set[A]]("f.target")
				restricted := b.Have(
					"the restriction of s to the source agrees with s there",
					"«functionForm»(f.source, «constantRestrict»(f, s)) = «functionForm»(f.source, s)",
					By(
						ends,
						manifold,
						module_record.RegularModuleDef,
						real_ring.RealRingDef,
						At(FunctionFormAgree, M, V, b.TermAs[Fun[A, Real]]("«constantRestrict»(f, s)"), s)))
				b.Show(
					"both are the 0-form of s on the source",
					By(restricted, ends, manifold, At(FunctionFormRestrict, M, U, V, s)))
			}))
		arg.Show(
			"a map of sheaves whose component over each open set is an isomorphism",
			Simp(Fwd(site.SiteSheafIsomorphismDef), Fwd(site.SiteSheafMapDef)),
			By(openSite, iso, natural, module_homomorphism.ModuleIsomorphismDef))
	}),
})}

// PoincareSheafResolution — the de Rham complexes of the open submanifolds are
// a resolution of the locally constant real functions: the forms of each
// degree are a sheaf with the exterior derivative a map of sheaves, reading a
// locally constant function as a 0-form is an isomorphism of sheaves onto the
// closed 0-forms, and a closed form of positive degree on an open set is exact
// on the members of a cover of it. The three clauses of a resolution are
// DifferentialFormSheafComplex, AugmentationIsomorphism and LocalPrimitives,
// the third read as site_locally_exact (SiteResolutionLocallyExact).
var PoincareSheafResolution = poincareSheafResolutionThm{family.Add(registry.ProofEntry{
	Name: "PoincareSheafResolution",
	Key:  "prop_594bb0bdd2cb8759",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "site_resolution(real_ring, " +
			"    open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    «realConstants», " +
			"    «constantRestrict», " +
			"    de_rham_sheaf(M), " +
			"    «formRestrict», " +
			"    «functionForm»)",
	}, func(arg *Argument, manifold Fact) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		arg.Show(
			"the three clauses of a resolution, on the open site whose objects are the open sets",
			Simp(Fwd(site.SiteResolutionLocallyExact)),
			By(
				manifold,
				At(DifferentialFormSheafComplex, M),
				At(AugmentationIsomorphism, M),
				At(LocalPrimitives, M)))
	}),
})}
