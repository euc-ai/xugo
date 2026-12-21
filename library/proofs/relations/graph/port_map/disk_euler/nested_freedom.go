package disk_euler

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PortFreedomNested — of two families P ⊆ Q of functions on the darts, P
// closed under sums and scalar multiples, with p and q free coordinates, the
// counts agree exactly when every member of Q agrees on the darts with a
// member of P. With coordinates B for P and C for Q, a function of P is
// determined on the darts by its values on B, so reading it on C is a linear
// map from the free module on B to that on C, and an injective one, since Q
// is determined on C too; it is onto exactly when B and C have the same size,
// and onto exactly when Q is covered.
var PortFreedomNested = portFreedomNestedThm{family.Add(registry.ProofEntry{
	Name: "PortFreedomNested",
	Key:  "prop_a83c40b43419d96c",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). ∀P Q:((prod(num, num) → real) → bool). ∀p q:num.",
		Hypotheses: []string{
			"finite(V)",
			"∀x y:(prod(num, num) → real). P(x) ∧ P(y) ⇒ P(λd:prod(num, num). x(d) + y(d))",
			"∀c:real. ∀x:(prod(num, num) → real). P(x) ⇒ P(λd:prod(num, num). c * x(d))",
			"P ⊆ Q",
			"port_degrees_of_freedom(V, P, p)",
			"port_degrees_of_freedom(V, Q, q)",
		},
		Conclusion: "p = q ⇔ " +
			"∀y:(prod(num, num) → real). " +
			"    Q(y) ⇒ " +
			"    ∃x:(prod(num, num) → real). P(x) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) = y(d))",
		Abbrev: Abbrev{
			{Name: "agree on", Text: "λ(S:set(A)) (u:(A → real)) (v:(A → real)). ∀i:A. i ∈ S ⇒ u(i) = v(i)"},
			{Name: "exact coordinates", Text: "λ(W:set(prod(num, num))) (B:set(prod(num, num))) (P:((prod(num, num) → real) → bool)). " +
				"∀a:(prod(num, num) → real). " +
				"∃x:(prod(num, num) → real). " +
				"    P(x) ∧ " +
				"    «agree on»(B, x, a) ∧ " +
				"    (∀y:(prod(num, num) → real). P(y) ∧ «agree on»(B, y, a) ⇒ «agree on»(W, x, y))"},
			{Name: "coordinate selector", Text: "λ(B:set(prod(num, num))) (P:((prod(num, num) → real) → bool)) (a:(prod(num, num) → real)). " +
				"εx:(prod(num, num) → real). " +
				"    P(x) ∧ «agree on»(B, x, a)"},
			{Name: "zero padding", Text: "λ(S:set(A)) (f:(A → real)) (d:A). COND(d ∈ S, f(d), &0)"},
			{Name: "coordinate change", Text: "λ(B:set(prod(num, num))) (C:set(prod(num, num))) (P:((prod(num, num) → real) → bool)) (a:(prod(num, num) → real)). " +
				"    «zero padding»(C, «coordinate selector»(B, P, a))"},
		},
	}, portFreedomNestedSections),
})}

func portFreedomNestedSections(ctx *Script, headline string) *GoalStackNode {
	onto := ctx.Lemma(Statement{
		Binders: "∀B C:set(prod(num, num)). ∀f:((prod(num, num) → real) → prod(num, num) → real).",
		Hypotheses: []string{
			"finite(B)",
			"finite(C)",
			"module_homomorphism(real_ring, " +
				"    free_module_record(real_ring, B), " +
				"    free_module_record(real_ring, C), " +
				"    f)",
			"injective_on(free_module_record(real_ring, B).carrier, f)",
		},
		Conclusion: "card(B) = card(C) ⇔ " +
			"image(f, free_module_record(real_ring, B).carrier) = free_module_record(real_ring, C).carrier",
	}, func(
		a *Argument,
		B, C *Expr[Set[dart]],
		f *Arrow2[Fun[dart, Real], dart, Real],
		finiteB, finiteC, linear, injective Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")
		source := a.TermAs[module_record.ModuleOps[Real, Fun[dart, Real]]](
			"free_module_record(real_ring, B)")
		target := a.TermAs[module_record.ModuleOps[Real, Fun[dart, Real]]](
			"free_module_record(real_ring, C)")
		subfield := a.Have(
			"the reals are a field",
			"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
			By(real_field.RealFieldRing, field.FieldRingSubfield.Read(real_field.FieldOn)))
		sourceDim := a.Have(
			"the free module on B has dimension card(B)",
			"finite_dimensional(real_ring, free_module_record(real_ring, B)) ∧ "+
				"module_dim(real_ring, free_module_record(real_ring, B)) = card(B)",
			By(finiteB, subfield, module_dimension.FreeModuleFiniteDim.At(ring, inv, B)))
		targetDim := a.Have(
			"the free module on C has dimension card(C)",
			"finite_dimensional(real_ring, free_module_record(real_ring, C)) ∧ "+
				"module_dim(real_ring, free_module_record(real_ring, C)) = card(C)",
			By(finiteC, subfield, module_dimension.FreeModuleFiniteDim.At(ring, inv, C)))
		imageDim := a.Have(
			"the injective image has the dimension of the source",
			"module_dim(real_ring, "+
				"    restrict_module(free_module_record(real_ring, C), "+
				"        image(f, free_module_record(real_ring, B).carrier))) = "+
				"card(B)",
			By(
				linear,
				injective,
				subfield,
				sourceDim,
				module_dimension.InjectiveImageDim.At(ring, inv, source, target, f)))
		image := a.Have(
			"the image is a submodule of the target",
			"submodule(real_ring, "+
				"    free_module_record(real_ring, C), "+
				"    image(f, free_module_record(real_ring, B).carrier))",
			By(module_homomorphism.ImageSubmodule.Read(linear)))
		a.Iff()
		a.Forward(
			"a submodule of full dimension is the whole module",
			func(b *Argument, equal Fact) {
				b.Show(
					"the image has the dimension of the target",
					By(
						equal,
						subfield,
						targetDim,
						imageDim,
						image,
						module_dimension.SubmoduleDimEq.At(
							ring,
							target,
							inv,
							b.TermAs[Set[Fun[dart, Real]]]("image(f, free_module_record(real_ring, B).carrier)")),
						free_module.FreeModuleOn.Read(real_ring.CommRingOn).At(C)))
			})
		a.Backward(
			"an onto map has an image of the target's dimension",
			func(b *Argument, covered Fact) {
				b.Show(
					"so the dimensions of the source and the target agree",
					By(Normalized, covered, imageDim, targetDim, module_record.RestrictModuleCarrier.At(target)))
			})
	})
	selector := ctx.Lemma(Statement{
		Binders: "∀W B:set(prod(num, num)). " +
			"∀P:((prod(num, num) → real) → bool). " +
			"∀a:(prod(num, num) → real).",
		Hypotheses: []string{"«exact coordinates»(W, B, P)"},
		Conclusion: "P(«coordinate selector»(B, P, a)) ∧ " +
			"«agree on»(B, «coordinate selector»(B, P, a), a) ∧ " +
			"(∀y:(prod(num, num) → real). " +
			"    P(y) ∧ «agree on»(B, y, a) ⇒ «agree on»(W, «coordinate selector»(B, P, a), y))",
	}, func(
		arg *Argument,
		W, B *Expr[Set[dart]],
		P *Expr[Set[Fun[dart, Real]]],
		a *Arrow[dart, Real],
		exact Fact,
	) {
		unique := arg.Have(
			"exact coordinates give a function of P with the values of a on B, unique on W",
			"∃x:(prod(num, num) → real). "+
				"    P(x) ∧ "+
				"    «agree on»(B, x, a) ∧ "+
				"    (∀y:(prod(num, num) → real). P(y) ∧ «agree on»(B, y, a) ⇒ «agree on»(W, x, y))",
			By(exact))
		chosen := arg.Have(
			"so the selector chooses one",
			"P(«coordinate selector»(B, P, a)) ∧ «agree on»(B, «coordinate selector»(B, P, a), a)",
			By(
				HilbertDenotedAs("chosen", arg.TermAs[Fun[dart, Real]]("«coordinate selector»(B, P, a)")),
				Broadcast,
				unique))
		arg.Show(
			"and the one chosen is the unique one",
			By(unique, chosen))
	})
	selectorAgrees := ctx.Lemma(Statement{
		Binders: "∀W B:set(prod(num, num)). " +
			"∀P:((prod(num, num) → real) → bool). " +
			"∀a t:(prod(num, num) → real).",
		Hypotheses: []string{
			"«exact coordinates»(W, B, P)",
			"P(t)",
			"«agree on»(B, t, a)",
		},
		Conclusion: "«agree on»(W, «coordinate selector»(B, P, a), t)",
	}, func(
		arg *Argument,
		W, B *Expr[Set[dart]],
		P *Expr[Set[Fun[dart, Real]]],
		a, t *Arrow[dart, Real],
		exact, tIn, agree Fact,
	) {
		arg.Show(
			"a member of P with the values of a on B agrees on W with the one selected",
			By(exact, tIn, agree, At(selector, W, B, P, a)))
	})
	uniqueness := ctx.Lemma(Statement{
		Binders: "∀W B:set(prod(num, num)). " +
			"∀P:((prod(num, num) → real) → bool). " +
			"∀x y:(prod(num, num) → real).",
		Hypotheses: []string{
			"«exact coordinates»(W, B, P)",
			"P(x)",
			"P(y)",
			"«agree on»(B, x, y)",
		},
		Conclusion: "«agree on»(W, x, y)",
	}, func(
		a *Argument,
		W, B *Expr[Set[dart]],
		P *Expr[Set[Fun[dart, Real]]],
		x, y *Arrow[dart, Real],
		exact, xIn, yIn, agree Fact,
	) {
		_, representative := a.ObtainAs[Fun[dart, Real]](
			"the function of P with the values of y on B, unique on W",
			"∃z:(prod(num, num) → real). "+
				"    P(z) ∧ "+
				"    «agree on»(B, z, y) ∧ "+
				"    (∀t:(prod(num, num) → real). P(t) ∧ «agree on»(B, t, y) ⇒ «agree on»(W, z, t))",
			By(exact))
		both := a.Have(
			"x and y both have those values on B, so it agrees with both on W",
			"«agree on»(W, z, x) ∧ «agree on»(W, z, y)",
			By(xIn, yIn, agree, representative))
		a.Show(
			"so x and y agree on W",
			Derive(func(b *Argument) {
				b.FixAs[dart]("i")
				inW := b.Assume()
				b.Show(
					"both equal z at i",
					By(Normalized, both, inW))
			}))
	})
	changeLinear := ctx.Lemma(Statement{
		Binders: "∀W B C:set(prod(num, num)). ∀P:((prod(num, num) → real) → bool).",
		Hypotheses: []string{
			"finite(C)",
			"C ⊆ W",
			"∀x y:(prod(num, num) → real). P(x) ∧ P(y) ⇒ P(λd:prod(num, num). x(d) + y(d))",
			"∀c:real. ∀x:(prod(num, num) → real). P(x) ⇒ P(λd:prod(num, num). c * x(d))",
			"«exact coordinates»(W, B, P)",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    free_module_record(real_ring, B), " +
			"    free_module_record(real_ring, C), " +
			"    λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d))",
	}, func(
		a *Argument,
		W, B, C *Expr[Set[dart]],
		P *Expr[Set[Fun[dart, Real]]],
		finite, inside, sums, multiples, exact Fact,
	) {
		supported := a.Have(
			"the change of coordinates vanishes off C",
			Statement{
				Binders: "∀u:(prod(num, num) → real). ∀i:prod(num, num).",
				Hypotheses: []string{
					"u ∈ free_module_record(real_ring, B).carrier",
					"i ∉ C",
				},
				Conclusion: "«coordinate change»(B, C, P, u, i) = &0",
			},
			ByArith())
		additive := a.Have(
			"it is additive at each coordinate",
			"∀u v:(prod(num, num) → real). ∀i:prod(num, num). "+
				"    «coordinate change»(B, C, P, λa:prod(num, num). u(a) + v(a), i) = "+
				"    «coordinate change»(B, C, P, u, i) + «coordinate change»(B, C, P, v, i)",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[dart, Real]]("u")
				v := b.FixAs[Fun[dart, Real]]("v")
				b.FixAs[dart]("i")
				inP := b.Have(
					"the sum of the functions selected for u and v lies in P",
					"P(λd:prod(num, num). «coordinate selector»(B, P, u, d) + «coordinate selector»(B, P, v, d))",
					By(sums, exact, At(selector, W, B, P, u), At(selector, W, B, P, v)))
				onB := b.Have(
					"and it has the values of u + v on B",
					"«agree on»(B, "+
						"    λd:prod(num, num). «coordinate selector»(B, P, u, d) + «coordinate selector»(B, P, v, d), "+
						"    λd:prod(num, num). u(d) + v(d))",
					Derive(func(c *Argument) {
						c.FixAs[dart]("j")
						onBj := c.Assume()
						c.Show(
							"each selected function has the values of its argument on B",
							ByArith(exact, onBj, At(selector, W, B, P, u), At(selector, W, B, P, v)))
					}))
				agreeW := b.Have(
					"so it agrees on W with the function selected for u + v",
					"«agree on»(W, "+
						"    «coordinate selector»(B, P, λd:prod(num, num). u(d) + v(d)), "+
						"    λd:prod(num, num). «coordinate selector»(B, P, u, d) + «coordinate selector»(B, P, v, d))",
					By(
						exact,
						inP,
						onB,
						At(
							selectorAgrees,
							W,
							B,
							P,
							b.TermAs[Fun[dart, Real]]("λd:prod(num, num). u(d) + v(d)"),
							b.TermAs[Fun[dart, Real]](
								"λd:prod(num, num). «coordinate selector»(B, P, u, d) + «coordinate selector»(B, P, v, d)"))))
				b.Cases(b.TermAs[Bool]("i ∈ C"))
				b.When(
					"a coordinate of C lies in W, where the two selected functions agree",
					func(c *Argument, inC Fact) {
						inW := c.Have(
							"the coordinate lies in W",
							"i ∈ W",
							BySets(inC, inside))
						c.Show(
							"the change reads the selected functions there",
							ByArith(inC, inW, agreeW))
					})
				b.Otherwise(
					"off C the changes vanish",
					func(c *Argument, off Fact) {
						c.Show(
							"both sides are zero",
							ByArith(off))
					})
			}))
		homogeneous := a.Have(
			"and homogeneous at each coordinate",
			"∀c:real. ∀u:(prod(num, num) → real). ∀i:prod(num, num). "+
				"    «coordinate change»(B, C, P, λa:prod(num, num). c * u(a), i) = "+
				"    c * «coordinate change»(B, C, P, u, i)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("c")
				u := b.FixAs[Fun[dart, Real]]("u")
				b.FixAs[dart]("i")
				inP := b.Have(
					"the multiple of the function selected for u lies in P",
					"P(λd:prod(num, num). c * «coordinate selector»(B, P, u, d))",
					By(multiples, exact, At(selector, W, B, P, u)))
				onB := b.Have(
					"and it has the values of c u on B",
					"«agree on»(B, "+
						"    λd:prod(num, num). c * «coordinate selector»(B, P, u, d), "+
						"    λd:prod(num, num). c * u(d))",
					Derive(func(e *Argument) {
						e.FixAs[dart]("j")
						onBj := e.Assume()
						e.Show(
							"the selected function has the values of u on B",
							By(exact, onBj, At(selector, W, B, P, u)))
					}))
				agreeW := b.Have(
					"so it agrees on W with the function selected for c u",
					"«agree on»(W, "+
						"    «coordinate selector»(B, P, λd:prod(num, num). c * u(d)), "+
						"    λd:prod(num, num). c * «coordinate selector»(B, P, u, d))",
					By(
						exact,
						inP,
						onB,
						At(
							selectorAgrees,
							W,
							B,
							P,
							b.TermAs[Fun[dart, Real]]("λd:prod(num, num). c * u(d)"),
							b.TermAs[Fun[dart, Real]]("λd:prod(num, num). c * «coordinate selector»(B, P, u, d)"))))
				b.Cases(b.TermAs[Bool]("i ∈ C"))
				b.When(
					"a coordinate of C lies in W, where the two functions agree",
					func(e *Argument, inC Fact) {
						inW := e.Have(
							"the coordinate lies in W",
							"i ∈ W",
							BySets(inC, inside))
						e.Show(
							"the change reads the selected functions there",
							ByArith(inC, inW, agreeW))
					})
				b.Otherwise(
					"off C the changes vanish",
					func(e *Argument, off Fact) {
						e.Show(
							"both sides are zero",
							ByArith(off))
					})
			}))
		a.Show(
			"a pointwise linear map that keeps supports is linear",
			By(
				finite,
				supported,
				additive,
				homogeneous,
				FreeModulePointwiseHom.At(
					B,
					C,
					a.TermAs[Fun2[Fun[dart, Real], dart, Real]](
						"λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d)"))))
	})
	changeInjective := ctx.Lemma(Statement{
		Binders: "∀W B C:set(prod(num, num)). ∀P Q:set(prod(num, num) → real).",
		Hypotheses: []string{
			"finite(B)",
			"B ⊆ W",
			"P ⊆ Q",
			"«exact coordinates»(W, B, P)",
			"«exact coordinates»(W, C, Q)",
		},
		Conclusion: "injective_on(free_module_record(real_ring, B).carrier, " +
			"    λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d))",
	}, func(
		a *Argument,
		W, B, C *Expr[Set[dart]],
		P, Q *Expr[Set[Fun[dart, Real]]],
		finite, inside, nested, pExact, qExact Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		a.Do(Simp(Fwd(functions.InjectiveOnDef)))
		x := a.FixAs[Fun[dart, Real]]("x")
		y := a.FixAs[Fun[dart, Real]]("y")
		same := a.Conjuncts(
			a.Assume(),
			"x is a vector of the free module on B",
			"so is y",
			"x and y change to the same coordinates on C")
		inQ := a.Have(
			"the functions selected for x and y lie in P, hence in Q",
			"Q(«coordinate selector»(B, P, x)) ∧ Q(«coordinate selector»(B, P, y))",
			BySets(nested, pExact, At(selector, W, B, P, x), At(selector, W, B, P, y)))
		onC := a.Have(
			"they agree on C, where the changes read them",
			"«agree on»(C, «coordinate selector»(B, P, x), «coordinate selector»(B, P, y))",
			Derive(func(b *Argument) {
				b.FixAs[dart]("i")
				inC := b.Assume()
				atI := b.Have(
					"the two changes agree at i",
					"(λd:prod(num, num). «coordinate change»(B, C, P, x, d))(i) = "+
						"(λd:prod(num, num). «coordinate change»(B, C, P, y, d))(i)",
					same[2].CongrArg(b.Term("λu:(prod(num,num) → real). u(i)")),
					Basic())
				b.Show(
					"at a coordinate of C the changes are the selected values",
					By(inC, atI))
			}))
		agreeW := a.Have(
			"Q is determined on W by its values on C, so they agree on W",
			"«agree on»(W, «coordinate selector»(B, P, x), «coordinate selector»(B, P, y))",
			By(
				qExact,
				inQ,
				onC,
				At(
					uniqueness,
					W,
					C,
					Q,
					a.TermAs[Fun[dart, Real]]("«coordinate selector»(B, P, x)"),
					a.TermAs[Fun[dart, Real]]("«coordinate selector»(B, P, y)"))))
		vanish := a.Have(
			"x and y vanish off B",
			"(∀d:prod(num, num). d ∉ B ⇒ x(d) = &0) ∧ (∀d:prod(num, num). d ∉ B ⇒ y(d) = &0)",
			By(
				finite,
				same[0],
				same[1],
				free_module.FiniteFreeModuleMember.At(ring, B, x),
				free_module.FiniteFreeModuleMember.At(ring, B, y),
				free_module.FreeModuleRecordDef.At(ring, B),
				real_ring.RealRingDef))
		a.Do(Funext())
		a.FixAs[dart]("d")
		a.Cases(a.TermAs[Bool]("d ∈ B"))
		a.When(
			"on B, x and y are the values of their selected functions, which agree there",
			func(b *Argument, inB Fact) {
				inW := b.Have(
					"the coordinate lies in W",
					"d ∈ W",
					BySets(inside, inB))
				b.Show(
					"each selected function has the values of its argument on B",
					By(inW, inB, pExact, agreeW, At(selector, W, B, P, x), At(selector, W, B, P, y)))
			})
		a.Otherwise(
			"off B both vanish",
			func(b *Argument, off Fact) {
				b.Show(
					"both are zero",
					By(Normalized, off, vanish))
			})
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		P, Q *Expr[Set[Fun[dart, Real]]],
		p, q *Expr[Nat],
		finite, sums, multiples, nested, pFreedom, qFreedom Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		B, pCoordinates := a.ObtainAs[Set[dart]](
			"P has p free coordinates B among the darts",
			"∃B:set(prod(num, num)). "+
				"    B ⊆ port_darts(V) ∧ card(B) = p ∧ «exact coordinates»(port_darts(V), B, P)",
			By(pFreedom, port_map.PortDegreesOfFreedomDef.At(V, P, p)))
		C, qCoordinates := a.ObtainAs[Set[dart]](
			"Q has q free coordinates C among the darts",
			"∃C:set(prod(num, num)). "+
				"    C ⊆ port_darts(V) ∧ card(C) = q ∧ «exact coordinates»(port_darts(V), C, Q)",
			By(qFreedom, port_map.PortDegreesOfFreedomDef.At(V, Q, q)))
		pParts := a.Conjuncts(
			pCoordinates,
			"B is a set of darts",
			"of p of them",
			"on which P is determined")
		qParts := a.Conjuncts(
			qCoordinates,
			"C is a set of darts",
			"of q of them",
			"on which Q is determined")
		finiteSets := a.Have(
			"the darts are finite, and so are B and C",
			"finite(port_darts(V)) ∧ finite(B) ∧ finite(C)",
			By(
				finite,
				pParts[0],
				qParts[0],
				port_map.PortDartsFinite.At(V),
				finite_set.FiniteSubset.At(B, darts),
				finite_set.FiniteSubset.At(C, darts)))
		change := a.TermAs[Fun2[Fun[dart, Real], dart, Real]](
			"λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d)")
		changeModules := a.Have(
			"reading the function of P with given values on B at C is linear",
			"module_homomorphism(real_ring, "+
				"    free_module_record(real_ring, B), "+
				"    free_module_record(real_ring, C), "+
				"    λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d))",
			By(finiteSets, qParts[0], sums, multiples, pParts[2], At(changeLinear, darts, B, C, P)))
		changeOneToOne := a.Have(
			"and one-to-one",
			"injective_on(free_module_record(real_ring, B).carrier, "+
				"    λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d))",
			By(finiteSets, pParts[0], nested, pParts[2], qParts[2], At(changeInjective, darts, B, C, P, Q)))
		countsOnto := a.Have(
			"so it is onto exactly when B and C have the same size",
			"card(B) = card(C) ⇔ "+
				"image(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d), "+
				"    free_module_record(real_ring, B).carrier) = "+
				"free_module_record(real_ring, C).carrier",
			By(finiteSets, changeModules, changeOneToOne, At(onto, B, C, change)))
		a.Iff()
		a.Forward(
			"equal counts make the change onto, and the function "+
				"of P over a preimage agrees with a given member of Q",
			func(b *Argument, equal Fact) {
				y := b.FixAs[Fun[dart, Real]]("y")
				inQ := b.Assume()
				isOnto := b.Have(
					"the change of coordinates is onto",
					"image(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d), "+
						"    free_module_record(real_ring, B).carrier) = "+
						"free_module_record(real_ring, C).carrier",
					By(equal, pParts[1], qParts[1], countsOnto))
				padded := b.TermAs[Fun[dart, Real]]("λd:prod(num, num). «zero padding»(C, y, d)")
				paddedIn := b.Have(
					"y cut down to C is a vector of the free module on C",
					"(λd:prod(num, num). «zero padding»(C, y, d)) ∈ free_module_record(real_ring, C).carrier",
					BySets(finiteSets, free_module.FiniteFreeModuleMember.At(ring, C, padded)))
				source := b.TermAs[Set[Fun[dart, Real]]]("free_module_record(real_ring, B).carrier")
				u, preimage := b.ObtainAs[Fun[dart, Real]](
					"so it is the change of some u in the free module on B",
					"∃u:(prod(num, num) → real). "+
						"    u ∈ free_module_record(real_ring, B).carrier ∧ "+
						"    (λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d))(u) = "+
						"    λd:prod(num, num). «zero padding»(C, y, d)",
					By(paddedIn, isOnto, set_basic.InImage.At(change, source, padded)))
				preimageParts := b.Conjuncts(
					preimage,
					"u is a vector of the free module on B",
					"whose change is y cut down to C")
				selected := b.TermAs[Fun[dart, Real]]("«coordinate selector»(B, P, u)")
				bothFamilies := b.Have(
					"the function selected for u lies in P, hence in Q",
					"P(«coordinate selector»(B, P, u)) ∧ Q(«coordinate selector»(B, P, u))",
					BySets(nested, pParts[2], At(selector, darts, B, P, u)))
				onC := b.Have(
					"it has the values of y on C",
					"«agree on»(C, «coordinate selector»(B, P, u), y)",
					Derive(func(c *Argument) {
						c.FixAs[dart]("i")
						inC := c.Assume()
						atI := c.Have(
							"the change of u at i is y cut down to C at i",
							"(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d))(u, i) = "+
								"(λd:prod(num, num). «zero padding»(C, y, d))(i)",
							preimageParts[1].CongrArg(c.Term("λv:(prod(num,num) → real). v(i)")),
							Basic())
						c.Show(
							"at a coordinate of C both are the plain values",
							By(atI, inC))
					}))
				b.Take(selected)
				b.Show(
					"Q is determined on the darts by its values on C",
					By(inQ, bothFamilies, qParts[2], onC, At(uniqueness, darts, C, Q, selected, y)))
			})
		a.Backward(
			"a covered Q makes every vector of the free module "+
				"on C the change of one on B, so B and C have one size",
			func(b *Argument, covered Fact) {
				target := b.TermAs[Set[Fun[dart, Real]]]("free_module_record(real_ring, C).carrier")
				source := b.TermAs[Set[Fun[dart, Real]]]("free_module_record(real_ring, B).carrier")
				image := b.TermAs[Set[Fun[dart, Real]]](
					"image(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d), " +
						"    free_module_record(real_ring, B).carrier)")
				into := b.Have(
					"the changes lie in the free module on C",
					"image(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d), "+
						"    free_module_record(real_ring, B).carrier) ⊆ "+
						"free_module_record(real_ring, C).carrier",
					By(
						module_homomorphism.HomIn.Read(changeModules),
						set_image.ImageSubsetIff.At(change, source, target)))
				reached := b.Have(
					"every vector of the free module on C is the change of one on B",
					"free_module_record(real_ring, C).carrier ⊆ "+
						"image(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d), "+
						"    free_module_record(real_ring, B).carrier)",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						v := c.FixAs[Fun[dart, Real]]("v")
						vIn := c.Assume()
						_, realized := c.ObtainAs[Fun[dart, Real]](
							"Q has a member y with the values of v on C",
							"∃y:(prod(num, num) → real). Q(y) ∧ «agree on»(C, y, v)",
							By(qParts[2]))
						x, near := c.ObtainAs[Fun[dart, Real]](
							"which agrees on the darts with a member x of P",
							"∃x:(prod(num, num) → real). P(x) ∧ «agree on»(port_darts(V), x, y)",
							By(covered, realized))
						padded := c.TermAs[Fun[dart, Real]]("λd:prod(num, num). «zero padding»(B, x, d)")
						paddedIn := c.Have(
							"x cut down to B is a vector of the free module on B",
							"(λd:prod(num, num). «zero padding»(B, x, d)) ∈ free_module_record(real_ring, B).carrier",
							BySets(finiteSets, free_module.FiniteFreeModuleMember.At(ring, B, padded)))
						onB := c.Have(
							"and it has the values of x on B",
							"«agree on»(B, x, λi:prod(num, num). «zero padding»(B, x, i))",
							BySets())
						selected := c.Have(
							"so the function of P selected for it is x on the darts",
							"«agree on»(port_darts(V), "+
								"    «coordinate selector»(B, P, λi:prod(num, num). «zero padding»(B, x, i)), "+
								"    x)",
							By(pParts[2], near, onB, At(selectorAgrees, darts, B, P, padded, x)))
						offC := c.Have(
							"v vanishes off C",
							"∀d:prod(num, num). d ∉ C ⇒ v(d) = &0",
							By(finiteSets, vIn, free_module.FiniteFreeModuleMember.At(ring, C, v)))
						changed := c.Have(
							"its change is v",
							"(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d))( "+
								"    λd:prod(num, num). «zero padding»(B, x, d)) = "+
								"v",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[dart]("d")
								e.Cases(e.TermAs[Bool]("d ∈ C"))
								e.When(
									"at a coordinate of C the selected function, x, y and v agree",
									func(g *Argument, inC Fact) {
										inDarts := g.Have(
											"the coordinate is a dart",
											"d ∈ port_darts(V)",
											BySets(qParts[0], inC))
										g.Show(
											"follow the agreements",
											By(inC, inDarts, selected, near, realized))
									})
								e.Otherwise(
									"off C the change and v vanish",
									func(g *Argument, off Fact) {
										g.Show(
											"both are zero",
											By(off, offC))
									})
							}))
						c.Show(
							"so v is the change of x cut down to B",
							By(changed, paddedIn, set_basic.InImage.At(change, source, v)))
					}))
				isOnto := b.Have(
					"so the change of coordinates is onto",
					"image(λa:(prod(num, num) → real). λd:prod(num, num). «coordinate change»(B, C, P, a, d), "+
						"    free_module_record(real_ring, B).carrier) = "+
						"free_module_record(real_ring, C).carrier",
					By(into, reached, set_order.SubsetAntisym.At(image, target)))
				b.Show(
					"which makes B and C, hence p and q, of one size",
					By(isOnto, countsOnto, pParts[1], qParts[1]))
			})
	})
}
