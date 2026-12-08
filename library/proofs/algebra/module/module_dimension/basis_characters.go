// basis_characters.go — the characters of an algebra free on a finite basis
// over its scalar ring: a character is the coordinate sum of its values on
// the basis, and values on the basis extend to a character exactly when that
// sum sends one to one and respects the multiplication table of the basis.

package module_dimension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BasisCharacterCriterion — values on a finite basis of an algebra extend to
// a character over the scalar ring exactly when their linear extension, the
// coordinate sum, sends one to one and respects the multiplication table of
// the basis: such a character is linear, so it is that coordinate sum, and
// conversely the linear extension of the values is multiplicative once it is
// so on the generators (the section below).
var BasisCharacterCriterion = basisCharacterCriterionThm{family.Add(registry.ProofEntry{
	Name: "BasisCharacterCriterion",
	Key:  "prop_20277a4a656aba7c",
	Build: family.Sections(Statement{
		Abbrev: Abbrev{
			{Name: "V", Text: "scalar_restriction(i, regular_module(S))"},
			{Name: "W", Text: "scalar_restriction(j, regular_module(T))"},
			{Name: "coordinates", Text: "module_basis_coordinates(R, «V», E)"},
			{Name: "val", Text: "λx:B. " +
				"    module_sum(T.add, T.zero, E, λe:B. T.mul(j(«coordinates»(x, e)), w(e)))"},
		},
		Binders: "∀R:ring_ops(A). " +
			"∀S:ring_ops(B). " +
			"∀T:ring_ops(C). " +
			"∀i:(A → B). " +
			"∀j:(A → C). " +
			"∀E:set(B). " +
			"∀w:(B → C).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"ring_homomorphism(R, T, j)",
			"finite(E)",
			"module_basis(R, «V», E)",
			"∀e:B. e ∈ E ⇒ w(e) ∈ T.carrier",
		},
		Conclusion: "(∃h:(B → C). " +
			"    ring_homomorphism(S, T, h) ∧ " +
			"    (∀c:A. c ∈ R.carrier ⇒ h(i(c)) = j(c)) ∧ " +
			"    (∀e:B. e ∈ E ⇒ h(e) = w(e))) ⇔ " +
			"«val»(S.one) = T.one ∧ (∀e f:B. e ∈ E ∧ f ∈ E ⇒ «val»(S.mul(e, f)) = T.mul(w(e), w(f)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		generators := ringMapOnModuleGenerators(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[module_record.RingOps[A]],
			S *Expr[module_record.RingOps[B]],
			T *Expr[module_record.RingOps[C]],
			i *Arrow[A, B],
			j *Arrow[A, C],
			E *Expr[Set[B]],
			w *Arrow[B, C],
			from, to, finite, basis, valid Fact,
		) {
			V := a.TermAs[module_record.ModuleOps[A, B]]("«V»")
			W := a.TermAs[module_record.ModuleOps[A, C]]("«W»")
			regS := a.TermAs[module_record.ModuleOps[B, B]]("regular_module(S)")
			regT := a.TermAs[module_record.ModuleOps[C, C]]("regular_module(T)")
			rings := a.Have(
				"the source and target algebras are rings",
				"comm_ring_on(S) ∧ comm_ring_on(T)",
				By(from, to, ring_homomorphism.Target.At(R, S, i), ring_homomorphism.Target.At(R, T, j)))
			modules := a.Have(
				"restrict both algebras to the coefficient ring",
				"module_on(R, «V») ∧ module_on(R, «W»)",
				By(
					rings,
					from,
					to,
					module.RegularModuleOn.At(S),
					module.RegularModuleOn.At(T),
					hom_module.RestrictScalarsModuleOn.At(R, S, i, regS),
					hom_module.RestrictScalarsModuleOn.At(R, T, j, regT)))
			records := a.Have(
				"the two modules retain their carriers",
				"«V».carrier = S.carrier ∧ «W».carrier = T.carrier",
				Simp(Fwd(module_record.ScalarRestrictionDef), Fwd(module_record.RegularModuleDef)),
				Basic())
			generates := a.Have(
				"the basis lies in and spans the algebra",
				"E ⊆ S.carrier ∧ module_span(R, «V», E) = S.carrier",
				By(
					basis,
					records,
					linear_independence.ModuleBasisDef.At(R, V, E),
					linear_independence.ModuleIndependentDef.At(R, V, E)))
			units := a.Have(
				"one lies in the algebra and products of basis elements do too",
				"S.one ∈ S.carrier ∧ (∀e f:B. e ∈ E ∧ f ∈ E ⇒ S.mul(e, f) ∈ S.carrier)",
				BySets(rings, generates, comm_ring.OneIn.At(S), At(comm_ring.MulIn, S)))
			expansion := a.Have(
				"a linear map with the prescribed basis values is the coordinate sum",
				"∀h:(B → C). "+
					"    module_homomorphism(R, «V», «W», h) ∧ (∀e:B. e ∈ E ⇒ h(e) = w(e)) ⇒ "+
					"    ∀x:B. x ∈ S.carrier ⇒ h(x) = «val»(x)",
				Derive(func(b *Argument) {
					h := b.FixAs[Fun[B, C]]("h")
					ext := b.Assume()
					x := b.FixAs[B]("x")
					inS := b.Assume()
					expand := b.Have(
						"evaluate h by expanding x on the basis",
						"h(x) = module_sum(«W».add, «W».zero, E, λe:B. «W».smul(«coordinates»(x, e), h(e)))",
						By(ext, finite, basis, inS, records, HomBasisExpansion.At(R, V, W, E, h, x)))
					equal := b.Have(
						"all terms of the sum agree with the prescribed ones",
						"∀e:B. e ∈ E ⇒ T.mul(j(«coordinates»(x, e)), h(e)) = T.mul(j(«coordinates»(x, e)), w(e))",
						By(ext))
					same := b.Have(
						"substitute those values in the finite sum",
						"module_sum(T.add, T.zero, E, λe:B. T.mul(j(«coordinates»(x, e)), h(e))) = «val»(x)",
						By(
							equal,
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[C]]("T.add"),
								b.TermAs[C]("T.zero"),
								E,
								b.TermAs[Fun[B, C]]("λe:B. T.mul(j(«coordinates»(x, e)), h(e))"),
								b.TermAs[Fun[B, C]]("λe:B. T.mul(j(«coordinates»(x, e)), w(e))"))))
					b.Show(
						"restriction multiplies by the image of the coefficient",
						By(
							expand,
							same,
							module_record.ScalarRestrictionDef.At(j, regT),
							module_record.RegularModuleDef.At(T)))
				}))
			a.Iff()
			a.Forward(
				"a character respects one and the multiplication table",
				func(b *Argument, character Fact) {
					h, point := b.UnpackAs[Fun[B, C]](character, "h")
					ext := b.Have(
						"the character is linear and agrees on the basis",
						"module_homomorphism(R, «V», «W», h) ∧ (∀e:B. e ∈ E ⇒ h(e) = w(e))",
						By(from, to, point, At(hom_module.RingMapOverScalars, R, S, T, i, j, h)))
					values := b.Have(
						"so it is the coordinate sum",
						"∀x:B. x ∈ S.carrier ⇒ h(x) = «val»(x)",
						By(ext, expansion.At(h)))
					one := b.Have(
						"the value of one is one",
						"«val»(S.one) = T.one",
						By(point, units, values, ring_homomorphism.MapOne.At(S, T, h)))
					products := b.Have(
						"the values of the products are the prescribed products",
						"∀e f:B. e ∈ E ∧ f ∈ E ⇒ «val»(S.mul(e, f)) = T.mul(w(e), w(f))",
						Derive(func(c *Argument) {
							e := c.FixAs[B]("e")
							f := c.FixAs[B]("f")
							ef := c.Assume()
							have := c.Have(
								"both elements and their product lie in the algebra",
								"e ∈ S.carrier ∧ f ∈ S.carrier ∧ S.mul(e, f) ∈ S.carrier",
								BySets(ef, generates, units))
							c.Show(
								"apply the ring homomorphism to their product",
								By(ef, point, have, values, ring_homomorphism.MapMul.At(S, T, h, e, f)))
						}))
					b.Show(
						"both table conditions hold",
						By(one, products))
				})
			a.Backward(
				"the table conditions extend the prescribed values to a character",
				func(b *Argument, table Fact) {
					h, ext := b.ObtainAs[Fun[B, C]](
						"extend the prescribed basis values linearly",
						"∃h:(B → C). module_homomorphism(R, «V», «W», h) ∧ (∀e:B. e ∈ E ⇒ h(e) = w(e))",
						By(modules, records, basis, valid, free_module.BasisLinearExtension.At(R, V, W, E, w)),
						Named("h"))
					values := b.Have(
						"the linear extension is the coordinate sum",
						"∀x:B. x ∈ S.carrier ⇒ h(x) = «val»(x)",
						By(ext, expansion.At(h)))
					one := b.Have(
						"the extension preserves one",
						"h(S.one) = T.one",
						By(table, units, values.At(b.TermAs[B]("S.one"))))
					check := b.Have(
						"the extension preserves the products of the generators",
						"∀e f:B. e ∈ E ∧ f ∈ E ⇒ h(S.mul(e, f)) = T.mul(h(e), h(f))",
						Derive(func(c *Argument) {
							c.FixAs[B]("e")
							c.FixAs[B]("f")
							both := c.Assume()
							c.Show(
								"the table and coordinate sum agree on this basis product",
								By(both, units, table, values.At(c.TermAs[B]("S.mul(e, f)")), ext))
						}))
					hom := b.Have(
						"multiplicativity on the generators extends to the algebra",
						"ring_homomorphism(S, T, h)",
						By(from, to, ext, one, generates, check, At(generators, R, S, T, i, j, h, E)))
					scalars := b.Have(
						"a linear character commutes with the scalar maps",
						"∀c:A. c ∈ R.carrier ⇒ h(i(c)) = j(c)",
						By(from, to, hom, ext, At(hom_module.RingMapOverScalars, R, S, T, i, j, h)))
					b.Take(h)
					b.Show(
						"this character has the prescribed values",
						By(hom, scalars, ext))
				})
		})
	}),
})}

// ringMapOnModuleGenerators states that a scalar-linear map of algebras
// preserving one is multiplicative when it respects the product of each pair
// of generators: h(x · y) and h(x) · h(y) are bilinear in x and y, linear in
// each argument and symmetric as both algebras are commutative, so agreeing
// on pairs of generators they agree everywhere.
//
// The section reads «V» and «W», the two algebras restricted to the scalars
// along i and j, from the table of BasisCharacterCriterion, which states it.
func ringMapOnModuleGenerators(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Abbrev: Abbrev{
			{Name: "l", Text: "λx:B. λy:B. h(S.mul(x, y))"},
			{Name: "r", Text: "λx:B. λy:B. T.mul(h(x), h(y))"},
		},
		Binders: "∀R:ring_ops(A). " +
			"∀S:ring_ops(B). " +
			"∀T:ring_ops(C). " +
			"∀i:(A → B). " +
			"∀j:(A → C). " +
			"∀h:(B → C). " +
			"∀E:set(B).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"ring_homomorphism(R, T, j)",
			"module_homomorphism(R, «V», «W», h)",
			"h(S.one) = T.one",
			"E ⊆ S.carrier",
			"module_span(R, «V», E) = S.carrier",
			"∀x y:B. x ∈ E ∧ y ∈ E ⇒ «l»(x, y) = «r»(x, y)",
		},
		Conclusion: "ring_homomorphism(S, T, h)",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		S *Expr[module_record.RingOps[B]],
		T *Expr[module_record.RingOps[C]],
		i *Arrow[A, B],
		j *Arrow[A, C],
		h *Arrow[B, C],
		E *Expr[Set[B]],
		from, to, linear, unit, gens, span, table Fact,
	) {
		V := a.TermAs[module_record.ModuleOps[A, B]]("«V»")
		W := a.TermAs[module_record.ModuleOps[A, C]]("«W»")
		lhs := a.TermAs[Fun[B, Fun[B, C]]]("«l»")
		rhs := a.TermAs[Fun[B, Fun[B, C]]]("«r»")
		regS := a.TermAs[module_record.ModuleOps[B, B]]("regular_module(S)")
		regT := a.TermAs[module_record.ModuleOps[C, C]]("regular_module(T)")
		records := a.Have(
			"restriction preserves the underlying additive groups and carriers",
			"«V».carrier = S.carrier ∧ «W».carrier = T.carrier ∧ «V».add = S.add ∧ «W».add = T.add",
			Simp(Fwd(module_record.ScalarRestrictionDef), Fwd(module_record.RegularModuleDef)),
			Basic())
		rings := a.Have(
			"both algebras have commutative multiplication",
			"comm_ring_on(S) ∧ comm_ring_on(T)",
			By(from, to, ring_homomorphism.Target.At(R, S, i), ring_homomorphism.Target.At(R, T, j)))
		carrier := a.Have(
			"the linear map takes source values to target values",
			"∀x:B. x ∈ S.carrier ⇒ h(x) ∈ T.carrier",
			By(records, linear, At(module_homomorphism.HomIn, R, V, W, h)))
		rows := a.Have(
			"each fixed first argument gives two linear maps",
			Statement{
				Binders: "∀x:B.",
				Hypotheses: []string{
					"x ∈ S.carrier",
				},
				Conclusion: "module_homomorphism(R, «V», «W», «l»(x)) ∧ module_homomorphism(R, «V», «W», «r»(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				valid := b.Assume()
				hx := b.TermAs[C]("h(x)")
				mS := b.TermAs[Fun[B, B]]("λz:B. S.mul(x, z)")
				mT := b.TermAs[Fun[C, C]]("λz:C. T.mul(h(x), z)")
				source := b.Have(
					"multiplication on the source remains linear",
					"module_homomorphism(R, «V», «V», λz:B. S.mul(x, z))",
					By(valid, from, At(hom_module.ScalarRestrictedProductLinear, R, S, i, x)))
				target := b.Have(
					"multiplication by the image remains linear",
					"module_homomorphism(R, «W», «W», λz:C. T.mul(h(x), z))",
					By(valid, carrier.At(x), to, At(hom_module.ScalarRestrictedProductLinear, R, T, j, hx)))
				first := b.Have(
					"composition with multiplication on the source is linear",
					"module_homomorphism(R, «V», «W», h ∘ (λz:B. S.mul(x, z)))",
					By(source, linear, module_homomorphism.HomCompose.At(R, V, V, W, mS, h)))
				second := b.Have(
					"composition with multiplication on the target is linear",
					"module_homomorphism(R, «V», «W», (λz:C. T.mul(h(x), z)) ∘ h)",
					By(target, linear, module_homomorphism.HomCompose.At(R, V, W, W, h, mT)))
				values := b.Have(
					"the compositions are the two rows",
					"(h ∘ (λz:B. S.mul(x, z))) = «l»(x) ∧ ((λz:C. T.mul(h(x), z)) ∘ h) = «r»(x)",
					Simp(Fwd(functions.ComposeApply)),
					Basic())
				b.Show(
					"both multiplication rows are linear",
					By(first, second, values))
			}))
		symmetric := a.Have(
			"the two multiplication pairings are symmetric on the source carrier",
			"∀x y:B. x ∈ S.carrier ∧ y ∈ S.carrier ⇒ «l»(x, y) = «l»(y, x) ∧ «r»(x, y) = «r»(y, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				y := b.FixAs[B]("y")
				given := b.Assume()
				sx := b.TermAs[C]("h(x)")
				sy := b.TermAs[C]("h(y)")
				sc := b.Have(
					"the source product commutes",
					"S.mul(x, y) = S.mul(y, x)",
					By(
						given,
						rings,
						comm_ring.MulMonoidOn.At(S),
						comm_monoid.CommOn.At(
							b.TermAs[Set[B]]("S.carrier"), b.TermAs[Op[B]]("S.mul"), b.TermAs[B]("S.one"), x, y)))
				tc := b.Have(
					"the target product commutes",
					"T.mul(h(x), h(y)) = T.mul(h(y), h(x))",
					By(
						given,
						rings,
						carrier.At(x),
						carrier.At(y),
						comm_ring.MulMonoidOn.At(T),
						comm_monoid.CommOn.At(
							b.TermAs[Set[C]]("T.carrier"), b.TermAs[Op[C]]("T.mul"), b.TermAs[C]("T.one"), sx, sy)))
				b.Show(
					"commutativity on source and target gives symmetry",
					By(Normalized, sc, tc))
			}))
		pairs := a.Have(
			"the two pairings are bilinear",
			"bilinear_map(R, «V», «V», «W», «l») ∧ bilinear_map(R, «V», «V», «W», «r»)",
			By(
				records,
				rows,
				symmetric,
				At(module_homomorphism.SymmetricLinearRows, R, V, W, lhs),
				At(module_homomorphism.SymmetricLinearRows, R, V, W, rhs)))
		products := a.Have(
			"the table determines the products on the whole ring",
			"∀x y:B. x ∈ S.carrier ∧ y ∈ S.carrier ⇒ «l»(x, y) = «r»(x, y)",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				y := b.FixAs[B]("y")
				xy := b.Assume()
				b.Show(
					"extend the equality on generators by bilinearity",
					By(
						records,
						gens,
						span,
						table,
						xy,
						pairs,
						At(linear_independence.BilinearMapsAgreeOnGenerators, R, V, V, W, E, E, lhs, rhs, x, y)))
			}))
		a.Show(
			"linearity gives additivity and the table gives multiplicativity",
			By(
				rings,
				carrier,
				products,
				linear,
				unit,
				records,
				At(module_homomorphism.HomAdd, R, V, W, h),
				module_record.ScalarRestrictionDef.At(i, regS),
				module_record.ScalarRestrictionDef.At(j, regT),
				ring_homomorphism.RingHomomorphism.At(S, T, h)))
	})
}
