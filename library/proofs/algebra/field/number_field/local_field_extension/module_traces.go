// module_traces.go — coordinates and traces of linear maps between modules with finite bases.
// The coordinates of h(v) are the coordinates of v against the matrix of h; the trace of g ∘ f
// is that of f ∘ g; the trace of a finite sum of endomorphisms is the sum of their traces, and
// so the trace of a coordinatewise map on a finite product is the sum of the traces of its
// coordinates. Restricting scalars along a ring map f reads coordinates and traces through f.

package local_field_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// LinearImageCoordinates — for a linear map h between modules with finite bases F and E, the
// e-coordinate of h(v) is the sum over d in F of the d-coordinate of v times the e-coordinate
// of h(d): the e-coordinate of h is linear, so it is determined by its values on F.
var LinearImageCoordinates = linearImageCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "LinearImageCoordinates",
	Key:  "prop_321ab25c3aa77c1c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, B). " +
			"∀M:module_ops(A, C). " +
			"∀F:set(B). " +
			"∀E:set(C). " +
			"∀h:(B → C). " +
			"∀v:B. " +
			"∀e:C.",
		Hypotheses: []string{
			"finite(F)",
			"module_basis(R, N, F)",
			"finite(E)",
			"module_basis(R, M, E)",
			"module_homomorphism(R, N, M, h)",
			"v ∈ N.carrier",
			"e ∈ E",
		},
		Conclusion: "module_basis_coordinates(R, M, E, h(v), e) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    F, " +
			"    λd:B. module_basis_coordinates(R, N, F, v, d) * module_basis_coordinates(R, M, E, h(d), e))",
	},
		func(
			a *Argument,
			R, N, M Term,
			F *Expr[Set[B]],
			E *Expr[Set[C]],
			h *Arrow[B, C],
			v *Expr[B],
			e *Expr[C],
			finiteF, basisF, finiteE, basisE, linear, vIn, eIn Fact,
		) {
			regular := a.Term("regular_module(R)")
			coordinate := a.TermAs[Fun[C, A]]("λw:C. module_basis_coordinates(R, M, E, w, e)")
			coordinateLinear := a.Have(
				"the e-coordinate in the basis E is linear",
				"module_homomorphism(R, M, regular_module(R), λw:C. module_basis_coordinates(R, M, E, w, e))",
				By(
					linear,
					finiteE,
					basisE,
					eIn,
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
						R,
						N,
						M,
						h),
					At(
						module_dimension.BasisCoordinateLinear.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
						R,
						M,
						E,
						e)),
			)
			composite := a.Have(
				"so is that coordinate of h",
				"module_homomorphism(R, N, regular_module(R), (λw:C. module_basis_coordinates(R, M, E, w, e)) ∘ h)",
				By(
					linear,
					coordinateLinear,
					At(
						module_homomorphism.HomCompose.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C](), TypeBinder.BindD[A]()),
						R,
						N,
						M,
						regular,
						h,
						coordinate)),
			)
			expansion := a.Have(
				"a linear map is the combination of its values on the basis F",
				"((λw:C. module_basis_coordinates(R, M, E, w, e)) ∘ h)(v) = "+
					"module_sum(regular_module(R).add, "+
					"    regular_module(R).zero, "+
					"    F, "+
					"    λd:B. "+
					"        regular_module(R).smul(module_basis_coordinates(R, N, F, v, d), "+
					"            ((λw:C. module_basis_coordinates(R, M, E, w, e)) ∘ h)(d)))",
				By(
					finiteF,
					basisF,
					vIn,
					composite,
					At(
						module_dimension.HomBasisExpansion.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[A]()),
						R,
						N,
						regular,
						F,
						a.TermAs[Fun[B, A]]("(λw:C. module_basis_coordinates(R, M, E, w, e)) ∘ h"),
						v)),
			)
			a.Show(
				"in the regular module of R that combination is the sum of products",
				expansion.Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(functions.ComposeApply),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModSmulDef)),
				Basic(),
			)
		}),
})}

// TraceCyclic — for linear maps f: M → N and g: N → M between modules with finite bases over a
// commutative ring, g ∘ f and f ∘ g have the same trace: both traces are the double sum of the
// products of the matrix entries of f and of g, summed in the two orders.
var TraceCyclic = traceCyclicThm{family.Add(registry.ProofEntry{
	Name: "TraceCyclic",
	Key:  "prop_4ff9526f16d7e9d5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀E:set(B). " +
			"∀F:set(C). " +
			"∀f:(B → C). " +
			"∀g:(C → B).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(E)",
			"module_basis(R, M, E)",
			"finite(F)",
			"module_basis(R, N, F)",
			"module_homomorphism(R, M, N, f)",
			"module_homomorphism(R, N, M, g)",
		},
		Conclusion: "module_trace(R, M, o(g, f)) = module_trace(R, N, o(f, g))",
		Abbrev: Abbrev{
			{Name: "fMatrix", Text: "λd:C. λb:B. module_basis_coordinates(R, N, F, f(b), d)"},
			{Name: "gMatrix", Text: "λb:B. λd:C. module_basis_coordinates(R, M, E, g(d), b)"},
		},
	},
		func(
			a *Argument,
			R, M, N Term,
			E *Expr[Set[B]],
			F *Expr[Set[C]],
			f *Arrow[B, C],
			g *Arrow[C, B],
			ring, finiteE, basisE, finiteF, basisF, linearF, linearG Fact,
		) {
			plus := a.TermAs[Op[A]]("R.add")
			zero := a.TermAs[A]("R.zero")
			inCarriers := a.Have(
				"the basis vectors lie in the modules",
				"E ⊆ M.carrier ∧ F ⊆ N.carrier",
				By(
					basisE,
					basisF,
					At(linear_independence.BasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, M, E),
					At(linear_independence.BasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, N, F)),
			)
			composites := a.Have(
				"M and N are modules and both composites are endomorphisms",
				"module_on(R, M) ∧ "+
					"module_on(R, N) ∧ "+
					"module_homomorphism(R, M, M, o(g, f)) ∧ "+
					"module_homomorphism(R, N, N, o(f, g))",
				By(
					linearF,
					linearG,
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
						R,
						M,
						N,
						f),
					At(
						module_homomorphism.HomCompose.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C](), TypeBinder.BindD[B]()),
						R,
						M,
						N,
						M,
						f,
						g),
					At(
						module_homomorphism.HomCompose.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindC[B](), TypeBinder.BindD[C]()),
						R,
						N,
						M,
						N,
						g,
						f)),
			)
			fOnBasis := a.Have(
				"f sends the basis E into N",
				"∀b:B. b ∈ E ⇒ f(b) ∈ N.carrier",
				By(
					inCarriers,
					linearF,
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
						R,
						M,
						N,
						f),
					At(set_basic.SubsetDef.Inst[B](), E, a.TermAs[Set[B]]("M.carrier"))),
			)
			gOnBasis := a.Have(
				"g sends the basis F into M",
				"∀d:C. d ∈ F ⇒ g(d) ∈ M.carrier",
				By(
					inCarriers,
					linearG,
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindC[B]()),
						R,
						N,
						M,
						g),
					At(set_basic.SubsetDef.Inst[C](), F, a.TermAs[Set[C]]("N.carrier"))),
			)
			entries := a.Have(
				"the matrix entries of f and g are scalars",
				"∀b:B. ∀d:C. b ∈ E ∧ d ∈ F ⇒ «fMatrix»(d, b) ∈ R.carrier ∧ «gMatrix»(b, d) ∈ R.carrier",
				Derive(func(c *Argument) {
					b := c.FixAs[B]("b")
					d := c.FixAs[C]("d")
					onBases := c.Assume()
					c.Show(
						"coordinates in a basis lie in R",
						By(
							fOnBasis,
							gOnBasis,
							onBases,
							composites,
							finiteE,
							basisE,
							finiteF,
							basisF,
							At(
								module_dimension.BasisCoordinatesSpec.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
								R,
								N,
								F,
								f.Apply(b)),
							At(
								module_dimension.BasisCoordinatesSpec.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								M,
								E,
								g.Apply(d))),
					)
				}),
			)
			diagonalGF := a.Have(
				"the b-coordinate of g(f(b)) is the sum over F of the entries of f times those of g",
				Statement{
					Binders: "∀b:B.",
					Hypotheses: []string{
						"b ∈ E",
					},
					Conclusion: "module_basis_coordinates(R, M, E, (g ∘ f)(b), b) = " +
						"module_sum(R.add, R.zero, F, λd:C. «fMatrix»(d, b) * «gMatrix»(b, d))",
				},
				Derive(func(c *Argument) {
					b := c.FixAs[B]("b")
					bIn := c.Assume()
					c.Show(
						"the coordinates of the image of f(b) under g",
						By(
							fOnBasis,
							bIn,
							finiteF,
							basisF,
							finiteE,
							basisE,
							linearG,
							At(
								c.Ctx().AtTypeVars(
									c.Ctx().Dep(LinearImageCoordinates),
									TypeBinder.BindA[A](),
									TypeBinder.BindB[C](),
									TypeBinder.BindC[B]()),
								R,
								N,
								M,
								F,
								E,
								g,
								f.Apply(b),
								b),
							At(
								functions.ComposeApply.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[C](), TypeBinder.BindC[B]()),
								g,
								f)),
					)
				}),
			)
			diagonalFG := a.Have(
				"the d-coordinate of f(g(d)) is the sum over E of the entries of g times those of f",
				Statement{
					Binders: "∀d:C.",
					Hypotheses: []string{
						"d ∈ F",
					},
					Conclusion: "module_basis_coordinates(R, N, F, (f ∘ g)(d), d) = " +
						"module_sum(R.add, R.zero, E, λb:B. «gMatrix»(b, d) * «fMatrix»(d, b))",
				},
				Derive(func(c *Argument) {
					d := c.FixAs[C]("d")
					dIn := c.Assume()
					c.Show(
						"the coordinates of the image of g(d) under f",
						By(
							gOnBasis,
							dIn,
							finiteE,
							basisE,
							finiteF,
							basisF,
							linearF,
							At(
								c.Ctx().AtTypeVars(
									c.Ctx().Dep(LinearImageCoordinates),
									TypeBinder.BindA[A](),
									TypeBinder.BindB[B](),
									TypeBinder.BindC[C]()),
								R,
								M,
								N,
								E,
								F,
								f,
								g.Apply(d),
								d),
							At(
								functions.ComposeApply.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
								f,
								g)),
					)
				}),
			)
			traceGF := a.Have(
				"the trace of g ∘ f sums those diagonal coordinates over E",
				"module_trace(R, M, g ∘ f) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    E, "+
					"    λb:B. module_sum(R.add, R.zero, F, λd:C. «fMatrix»(d, b) * «gMatrix»(b, d)))",
				By(
					diagonalGF,
					composites,
					finiteE,
					basisE,
					At(
						module_dimension.TraceFromBasis.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						E,
						a.TermAs[Fun[B, B]]("g ∘ f")),
					At(
						module_dimension.ModuleBasisTraceDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						E,
						a.TermAs[Fun[B, B]]("g ∘ f")),
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[B]()),
						plus,
						zero,
						E,
						a.TermAs[Fun[B, A]]("λb:B. module_basis_coordinates(R, M, E, (g ∘ f)(b), b)"),
						a.TermAs[Fun[B, A]](
							"λb:B. module_sum(R.add, R.zero, F, λd:C. «fMatrix»(d, b) * «gMatrix»(b, d))"))),
			)
			traceFG := a.Have(
				"the trace of f ∘ g sums those diagonal coordinates over F",
				"module_trace(R, N, f ∘ g) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    F, "+
					"    λd:C. module_sum(R.add, R.zero, E, λb:B. «gMatrix»(b, d) * «fMatrix»(d, b)))",
				By(
					diagonalFG,
					composites,
					finiteF,
					basisF,
					At(
						module_dimension.TraceFromBasis.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
						R,
						N,
						F,
						a.TermAs[Fun[C, C]]("f ∘ g")),
					At(
						module_dimension.ModuleBasisTraceDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
						R,
						N,
						F,
						a.TermAs[Fun[C, C]]("f ∘ g")),
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[C]()),
						plus,
						zero,
						F,
						a.TermAs[Fun[C, A]]("λd:C. module_basis_coordinates(R, N, F, (f ∘ g)(d), d)"),
						a.TermAs[Fun[C, A]](
							"λd:C. module_sum(R.add, R.zero, E, λb:B. «gMatrix»(b, d) * «fMatrix»(d, b))"))),
			)
			additive := a.Have(
				"R is a commutative monoid under addition",
				"comm_monoid_on(R.carrier, R.add, R.zero)",
				By(ring, comm_ring.AddMonoidOn),
			)
			products := a.Have(
				"the products of entries are scalars, and commute",
				Statement{
					Binders: "∀b:B. ∀d:C.",
					Hypotheses: []string{
						"b ∈ E",
						"d ∈ F",
					},
					Conclusion: "«fMatrix»(d, b) * «gMatrix»(b, d) ∈ R.carrier ∧ " +
						"«fMatrix»(d, b) * «gMatrix»(b, d) = «gMatrix»(b, d) * «fMatrix»(d, b)",
				},
				Derive(func(c *Argument) {
					c.FixAs[B]("b")
					c.FixAs[C]("d")
					onBases := c.Assume()
					fEntry := c.TermAs[A]("«fMatrix»(d, b)")
					gEntry := c.TermAs[A]("«gMatrix»(b, d)")
					c.Show(
						"R is closed under products and commutative",
						By(
							entries,
							onBases,
							ring,
							At(comm_ring.MulIn.Inst[A](), R, fEntry, gEntry),
							At(comm_ring.MulCommOn.Inst[A](), R, fEntry, gEntry)),
					)
				}),
			)
			swapped := a.Have(
				"the double sum may be taken over F first",
				"module_sum(R.add, "+
					"    R.zero, "+
					"    E, "+
					"    λb:B. module_sum(R.add, R.zero, F, λd:C. «fMatrix»(d, b) * «gMatrix»(b, d))) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    F, "+
					"    λd:C. module_sum(R.add, R.zero, E, λb:B. «fMatrix»(d, b) * «gMatrix»(b, d)))",
				By(
					products,
					finiteE,
					finiteF,
					additive,
					At(
						finite_sum.ModuleSumSwap.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[B](), TypeBinder.BindE[C]()),
						a.TermAs[Set[A]]("R.carrier"),
						plus,
						zero,
						E,
						F,
						a.TermAs[Fun2[B, C, A]]("λb:B. λd:C. «fMatrix»(d, b) * «gMatrix»(b, d)"))),
			)
			commuted := a.Have(
				"at each d of F the products may be commuted",
				Statement{
					Binders: "∀d:C.",
					Hypotheses: []string{
						"d ∈ F",
					},
					Conclusion: "module_sum(R.add, R.zero, E, λb:B. «fMatrix»(d, b) * «gMatrix»(b, d)) = " +
						"module_sum(R.add, R.zero, E, λb:B. «gMatrix»(b, d) * «fMatrix»(d, b))",
				},
				Derive(func(c *Argument) {
					c.FixAs[C]("d")
					dIn := c.Assume()
					c.Show(
						"each product commutes",
						By(
							products,
							entries,
							dIn,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[B]()),
								plus,
								zero,
								E,
								c.TermAs[Fun[B, A]]("λb:B. «fMatrix»(d, b) * «gMatrix»(b, d)"),
								c.TermAs[Fun[B, A]]("λb:B. «gMatrix»(b, d) * «fMatrix»(d, b)"))),
					)
				}),
			)
			reordered := a.Have(
				"so the double sums over F agree",
				"module_sum(R.add, "+
					"    R.zero, "+
					"    F, "+
					"    λd:C. module_sum(R.add, R.zero, E, λb:B. «fMatrix»(d, b) * «gMatrix»(b, d))) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    F, "+
					"    λd:C. module_sum(R.add, R.zero, E, λb:B. «gMatrix»(b, d) * «fMatrix»(d, b)))",
				By(
					commuted,
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[C]()),
						plus,
						zero,
						F,
						a.TermAs[Fun[C, A]]("λd:C. module_sum(R.add, R.zero, E, λb:B. «fMatrix»(d, b) * «gMatrix»(b, d))"),
						a.TermAs[Fun[C, A]](
							"λd:C. module_sum(R.add, R.zero, E, λb:B. «gMatrix»(b, d) * «fMatrix»(d, b))"))),
			)
			a.Show(
				"both traces are the one double sum",
				By(traceGF, traceFG, swapped, reordered),
			)
		}),
})}

// TraceSum — an endomorphism f of a module with a finite basis that is the sum of finitely many
// endomorphisms g(i) has the sum of their traces as its trace: each diagonal coordinate of f is
// the sum of those of the g(i), and the double sum may be taken over the indices first.
var TraceSum = traceSumThm{family.Add(registry.ProofEntry{
	Name: "TraceSum",
	Key:  "prop_d2bfe833d3a162de",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀E:set(B). " +
			"∀J:set(I). " +
			"∀f:(B → B). " +
			"∀g:(I → B → B).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"module_on(R, M)",
			"finite(E)",
			"module_basis(R, M, E)",
			"finite(J)",
			"module_homomorphism(R, M, M, f)",
			"∀i:I. i ∈ J ⇒ module_homomorphism(R, M, M, g(i))",
			"∀x:B. x ∈ M.carrier ⇒ f(x) = module_sum(M.add, M.zero, J, λi:I. g(i, x))",
		},
		Conclusion: "module_trace(R, M, f) = module_sum(R.add, R.zero, J, λi:I. module_trace(R, M, g(i)))",
	},
		func(
			a *Argument,
			R, M Term,
			E *Expr[Set[B]],
			J *Expr[Set[I]],
			f *Arrow[B, B],
			g *Arrow2[I, B, B],
			ring, moduleOn, finiteE, basis, finiteJ, linearF, linearG, sum Fact,
		) {
			plus := a.TermAs[Op[A]]("R.add")
			zero := a.TermAs[A]("R.zero")
			carrierM := a.TermAs[Set[B]]("M.carrier")
			inCarrier := a.Have(
				"the basis lies in M",
				"E ⊆ M.carrier",
				By(
					basis,
					At(linear_independence.BasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, M, E)),
			)
			diagonal := a.Have(
				"each diagonal coordinate of f is the sum of those of the g(i)",
				Statement{
					Binders: "∀e:B.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "module_basis_coordinates(R, M, E, f(e), e) = " +
						"module_sum(R.add, R.zero, J, λi:I. module_basis_coordinates(R, M, E, g(i, e), e))",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[B]("e")
					eIn := b.Assume()
					sumAtE := b.Have(
						"f(e) is the sum of the g(i, e)",
						"f(e) = module_sum(M.add, M.zero, J, λi:I. g(i, e))",
						By(eIn, inCarrier, sum, At(set_basic.SubsetDef.Inst[B](), E, carrierM)),
					)
					termsIn := b.Have(
						"each g(i, e) lies in M",
						"∀i:I. i ∈ J ⇒ g(i, e) ∈ M.carrier",
						Derive(func(c *Argument) {
							c.FixAs[I]("i")
							iIn := c.Assume()
							c.Show(
								"g(i) maps M into M",
								By(
									eIn,
									iIn,
									inCarrier,
									linearG,
									At(set_basic.SubsetDef.Inst[B](), E, carrierM),
									At(
										module_homomorphism.ModuleHomomorphismDef.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
										R,
										M,
										M,
										c.TermAs[Fun[B, B]]("g(i)"))),
							)
						}),
					)
					coordinateLinear := b.Have(
						"the e-coordinate is linear",
						"module_homomorphism(R, M, regular_module(R), λx:B. module_basis_coordinates(R, M, E, x, e))",
						By(
							eIn,
							moduleOn,
							finiteE,
							basis,
							At(
								module_dimension.BasisCoordinateLinear.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								M,
								E,
								e)),
					)
					termwise := b.Have(
						"so the e-coordinate of the sum is the sum of the e-coordinates",
						"module_basis_coordinates(R, M, E, module_sum(M.add, M.zero, J, λi:I. g(i, e)), e) = "+
							"module_sum(regular_module(R).add, "+
							"    regular_module(R).zero, "+
							"    J, "+
							"    λi:I. module_basis_coordinates(R, M, E, g(i, e), e))",
						By(
							termsIn,
							finiteJ,
							coordinateLinear,
							At(
								module_homomorphism.HomSum.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[A](), TypeBinder.BindD[I]()),
								R,
								M,
								b.Term("regular_module(R)"),
								b.TermAs[Fun[B, A]]("λx:B. module_basis_coordinates(R, M, E, x, e)"),
								J,
								b.TermAs[Fun[I, B]]("λi:I. g(i, e)"))),
					)
					b.Show(
						"the sum in the regular module of R is the sum in R",
						termwise.Simp(
							Fwd(module_record.RegularModuleDef),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModZeroDef)),
						By(termwise, sumAtE),
					)
				}),
			)
			entries := a.Have(
				"the diagonal coordinates of the g(i) are scalars",
				"∀e:B. ∀i:I. e ∈ E ∧ i ∈ J ⇒ module_basis_coordinates(R, M, E, g(i, e), e) ∈ R.carrier",
				Derive(func(b *Argument) {
					e := b.FixAs[B]("e")
					i := b.FixAs[I]("i")
					indices := b.Assume()
					b.Show(
						"g(i, e) lies in M, and coordinates in a basis lie in R",
						By(
							inCarrier,
							indices,
							moduleOn,
							finiteE,
							basis,
							linearG,
							At(
								module_dimension.BasisCoordinatesSpec.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								M,
								E,
								g.Apply(i, e)),
							At(
								module_homomorphism.ModuleHomomorphismDef.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
								R,
								M,
								M,
								b.TermAs[Fun[B, B]]("g(i)")),
							At(set_basic.SubsetDef.Inst[B](), E, carrierM)),
					)
				}),
			)
			traceF := a.Have(
				"the trace of f is the double sum of the diagonal coordinates of the g(i)",
				"module_trace(R, M, f) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    E, "+
					"    λe:B. module_sum(R.add, R.zero, J, λi:I. module_basis_coordinates(R, M, E, g(i, e), e)))",
				By(
					diagonal,
					moduleOn,
					finiteE,
					basis,
					linearF,
					At(module_dimension.TraceFromBasis.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, M, E, f),
					At(
						module_dimension.ModuleBasisTraceDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						E,
						f),
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[B]()),
						plus,
						zero,
						E,
						a.TermAs[Fun[B, A]]("λe:B. module_basis_coordinates(R, M, E, f(e), e)"),
						a.TermAs[Fun[B, A]](
							"λe:B. module_sum(R.add, R.zero, J, λi:I. module_basis_coordinates(R, M, E, g(i, e), e))"))),
			)
			additive := a.Have(
				"R is a commutative monoid under addition",
				"comm_monoid_on(R.carrier, R.add, R.zero)",
				By(ring, comm_ring.AddMonoidOn),
			)
			swapped := a.Have(
				"the double sum may be taken over J first",
				"module_sum(R.add, "+
					"    R.zero, "+
					"    E, "+
					"    λe:B. module_sum(R.add, R.zero, J, λi:I. module_basis_coordinates(R, M, E, g(i, e), e))) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    J, "+
					"    λi:I. module_sum(R.add, R.zero, E, λe:B. module_basis_coordinates(R, M, E, g(i, e), e)))",
				By(
					entries,
					finiteE,
					finiteJ,
					additive,
					At(
						finite_sum.ModuleSumSwap.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[B](), TypeBinder.BindE[I]()),
						a.TermAs[Set[A]]("R.carrier"),
						plus,
						zero,
						E,
						J,
						a.TermAs[Fun2[B, I, A]]("λe:B. λi:I. module_basis_coordinates(R, M, E, g(i, e), e)"))),
			)
			traceG := a.Have(
				"the trace of each g(i) sums its diagonal coordinates",
				Statement{
					Binders: "∀i:I.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "module_trace(R, M, g(i)) = " +
						"module_sum(R.add, R.zero, E, λe:B. module_basis_coordinates(R, M, E, g(i, e), e))",
				},
				Derive(func(b *Argument) {
					b.FixAs[I]("i")
					iIn := b.Assume()
					gi := b.TermAs[Fun[B, B]]("g(i)")
					b.Show(
						"a trace is the sum of the diagonal coordinates in a basis",
						By(
							iIn,
							linearG,
							moduleOn,
							finiteE,
							basis,
							At(module_dimension.TraceFromBasis.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, M, E, gi),
							At(
								module_dimension.ModuleBasisTraceDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								M,
								E,
								gi)),
					)
				}),
			)
			a.Show(
				"so the trace of f is the sum of the traces of the g(i)",
				By(
					traceG,
					traceF,
					swapped,
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[I]()),
						plus,
						zero,
						J,
						a.TermAs[Fun[I, A]]("λi:I. module_trace(R, M, g(i))"),
						a.TermAs[Fun[I, A]](
							"λi:I. module_sum(R.add, R.zero, E, λe:B. module_basis_coordinates(R, M, E, g(i, e), e))"))),
			)
		}),
})}

// TraceIndexedMap — on the product of finitely many modules, the map applying g(j) at each
// coordinate j has the sum of the traces of the g(j) as its trace: it is the sum over j of the
// maps applying g(j) at the j-th coordinate alone, and each of those has the trace of g(j) on
// M(j), by the cyclic property of the trace.
var TraceIndexedMap = traceIndexedMapThm{family.Add(registry.ProofEntry{
	Name: "TraceIndexedMap",
	Key:  "prop_528a2b66bb3d0222",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(I). ∀M:(I → module_ops(A, B)). ∀g:(I → B → B).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(J)",
			"finite_dimensional(R, indexed_product_module(J, M))",
			"∀j:I. j ∈ J ⇒ finite_dimensional(R, M(j)) ∧ module_homomorphism(R, M(j), M(j), g(j))",
		},
		Conclusion: "module_trace(R, indexed_product_module(J, M), indexed_module_map(J, M, g)) = " +
			"module_sum(R.add, R.zero, J, λj:I. module_trace(R, M(j), g(j)))",
		Abbrev: Abbrev{
			{Name: "piece", Text: "λj:I. o(λx:B. λi:I. COND(i = j, x, M(i).zero), o(g(j), λv:(I → B). v(j)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A map applying f at one coordinate j has the trace of f.
			oneCoordinate := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀J:set(I). ∀M:(I → module_ops(A, B)). ∀j:I. ∀f:(B → B).",
				Hypotheses: []string{
					"comm_ring_on(R)",
					"j ∈ J",
					"∀i:I. i ∈ J ⇒ module_on(R, M(i))",
					"finite_dimensional(R, indexed_product_module(J, M))",
					"finite_dimensional(R, M(j))",
					"module_homomorphism(R, M(j), M(j), f)",
				},
				Conclusion: "module_homomorphism(R, " +
					"    indexed_product_module(J, M), " +
					"    indexed_product_module(J, M), " +
					"    o(«insertAtJ», o(f, λv:(I → B). v(j)))) ∧ " +
					"module_trace(R, indexed_product_module(J, M), o(«insertAtJ», o(f, λv:(I → B). v(j)))) = " +
					"module_trace(R, M(j), f)",
				Abbrev: Abbrev{
					{Name: "insertAtJ", Text: "λx:B. λi:I. COND(i = j, x, M(i).zero)"},
				},
			},
				func(
					a *Argument,
					R, J, M, j Term,
					f *Arrow[B, B],
					ring, jIn, modules, productFinite, factorFinite, linear Fact,
				) {
					product := a.Term("indexed_product_module(J, M)")
					factor := a.Term("M(j)")
					projection := a.Have(
						"reading off the j-th coordinate is linear",
						"module_homomorphism(R, indexed_product_module(J, M), M(j), λv:(I → B). v(j))",
						By(
							ring,
							jIn,
							modules,
							At(
								function_module.IndexedProductEvaluation.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
								R,
								J,
								M,
								j)),
					)
					insertion := a.Have(
						"putting x in at j, and zero elsewhere, is linear",
						"module_homomorphism(R, M(j), indexed_product_module(J, M), «insertAtJ»)",
						Derive(func(b *Argument) {
							single := b.Have(
								"j alone lies in J",
								"{j} ⊆ J",
								BySets(jIn))
							identity := b.Have(
								"the identity of M(j) is linear",
								"∀i:I. i ∈ {j} ⇒ module_homomorphism(R, M(j), M(i), identity_map)",
								BySets(
									modules,
									jIn,
									At(module_homomorphism.HomIdentity.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, factor)),
							)
							family := b.Have(
								"the identity at j alone gives a linear map into the product",
								"module_homomorphism(R, "+
									"    M(j), "+
									"    indexed_product_module(J, M), "+
									"    λx:B. λi:I. COND(i ∈ {j}, identity_map(x), M(i).zero))",
								By(
									identity,
									single,
									modules,
									jIn,
									At(
										function_module.IndexedFamilyHom.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindE[I](), TypeBinder.BindC[B]()),
										R,
										factor,
										J,
										b.Term("{j}"),
										M,
										b.Term("λi:I. identity_map⟨A:B⟩"))),
							)
							b.Show(
								"which is putting x in at j",
								family.Simp(Fwd(set_basic.InSing), Fwd(functions.IdentityApply)),
								Basic(),
							)
						}),
					)
					composite := a.Have(
						"f after the projection is linear from the product to M(j)",
						"module_homomorphism(R, indexed_product_module(J, M), M(j), f ∘ λv:(I → B). v(j))",
						By(
							projection,
							linear,
							At(
								module_homomorphism.HomCompose.Inst(
									TypeBinder.BindA[A](),
									TypeBinder.BindB[Fun[I, B]](),
									TypeBinder.BindC[B](),
									TypeBinder.BindD[B]()),
								R,
								product,
								factor,
								factor,
								a.Term("λv:(I → B). v(j)"),
								f)),
					)
					endomorphism := a.Have(
						"so f at the j-th coordinate alone is an endomorphism of the product",
						"module_homomorphism(R, "+
							"    indexed_product_module(J, M), "+
							"    indexed_product_module(J, M), "+
							"    o(«insertAtJ», o(f, λv:(I → B). v(j))))",
						By(
							insertion,
							composite,
							At(
								module_homomorphism.HomCompose.Inst(
									TypeBinder.BindA[A](),
									TypeBinder.BindB[Fun[I, B]](),
									TypeBinder.BindC[B](),
									TypeBinder.BindD[Fun[I, B]]()),
								R,
								product,
								factor,
								product,
								a.Term("f ∘ λv:(I → B). v(j)"),
								a.Term("«insertAtJ»"))),
					)
					E, productBasis := a.ObtainAs[Set[Fun[I, B]]](
						"the product has a finite basis E",
						"∃E:set(I → B). finite(E) ∧ module_basis(R, indexed_product_module(J, M), E)",
						By(
							productFinite,
							At(
								module_dimension.FiniteDimensionalDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
								R,
								product)),
					)
					F, factorBasis := a.ObtainAs[Set[B]](
						"and M(j) a finite basis F",
						"∃F:set(B). finite(F) ∧ module_basis(R, M(j), F)",
						By(
							factorFinite,
							At(
								module_dimension.FiniteDimensionalDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								factor)),
					)
					cyclic := a.Have(
						"by the cyclic property the trace on the product is that of the composite on M(j)",
						"module_trace(R, indexed_product_module(J, M), o(«insertAtJ», o(f, λv:(I → B). v(j)))) = "+
							"module_trace(R, M(j), o(o(f, λv:(I → B). v(j)), «insertAtJ»))",
						By(
							factorBasis,
							productBasis,
							ring,
							insertion,
							composite,
							endomorphism,
							At(
								a.Ctx().AtTypeVars(
									a.Ctx().Dep(TraceCyclic),
									TypeBinder.BindA[A](),
									TypeBinder.BindB[Fun[I, B]](),
									TypeBinder.BindC[B]()),
								R,
								product,
								factor,
								E,
								F,
								a.Term("f ∘ λv:(I → B). v(j)"),
								a.Term("«insertAtJ»"))),
					)
					readBack := a.Have(
						"reading off j after putting in at j gives back x, so that composite is f",
						"o(o(f, λv:(I → B). v(j)), «insertAtJ») = f",
						Simp(Fwd(functions.ComposeApply)),
						Basic(),
					)
					a.Show(
						"the trace of f at one coordinate is the trace of f",
						By(cyclic, readBack, endomorphism),
					)
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				R Term,
				J *Expr[Set[I]],
				M Term,
				g *Arrow2[I, B, B],
				ring, finiteJ, productFinite, factors Fact,
			) {
				product := a.Term("indexed_product_module(J, M)")
				plus := a.TermAs[Op[A]]("R.add")
				zero := a.TermAs[A]("R.zero")
				modules := a.Have(
					"each factor is a module",
					"∀j:I. j ∈ J ⇒ module_on(R, M(j))",
					Derive(func(b *Argument) {
						b.FixAs[I]("j")
						jIn := b.Assume()
						factor := b.Term("M(j)")
						b.Show(
							"M(j) carries the endomorphism g(j)",
							By(
								jIn,
								factors,
								At(
									module_homomorphism.ModuleHomomorphismDef.Inst(
										TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
									R,
									factor,
									factor,
									b.TermAs[Fun[B, B]]("g(j)"))),
						)
					}),
				)
				productModule := a.Have(
					"so the product is a module",
					"module_on(R, indexed_product_module(J, M))",
					By(
						modules,
						ring,
						At(
							function_module.IndexedProductModule.Inst(
								TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
							R,
							J,
							M)),
				)
				mapLinear := a.Have(
					"the coordinatewise map is an endomorphism of the product",
					"module_homomorphism(R, "+
						"    indexed_product_module(J, M), "+
						"    indexed_product_module(J, M), "+
						"    indexed_module_map(J, M, g))",
					By(
						ring,
						factors,
						At(
							function_module.IndexedMapHom.Inst(
								TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
							R,
							J,
							M,
							M,
							g)),
				)
				pieces := a.Have(
					"g(j) at the j-th coordinate alone is an endomorphism of the product with the trace of g(j)",
					Statement{
						Binders: "∀j:I.",
						Hypotheses: []string{
							"j ∈ J",
						},
						Conclusion: "module_homomorphism(R, " +
							"    indexed_product_module(J, M), " +
							"    indexed_product_module(J, M), " +
							"    «piece»(j)) ∧ " +
							"module_trace(R, indexed_product_module(J, M), «piece»(j)) = module_trace(R, M(j), g(j))",
					},
					Derive(func(b *Argument) {
						j := b.FixAs[I]("j")
						jIn := b.Assume()
						b.Show(
							"a map at one coordinate has the trace it has there",
							By(
								modules,
								jIn,
								ring,
								productFinite,
								factors,
								At(oneCoordinate, R, J, M, j, b.TermAs[Fun[B, B]]("g(j)"))),
						)
					}),
				)
				sumOfPieces := a.Have(
					"the coordinatewise map is the sum of the pieces",
					Statement{
						Binders: "∀x:(I → B).",
						Hypotheses: []string{
							"x ∈ indexed_product_module(J, M).carrier",
						},
						Conclusion: "indexed_module_map(J, M, g, x) = " +
							"module_sum(indexed_product_module(J, M).add, " +
							"    indexed_product_module(J, M).zero, " +
							"    J, " +
							"    λi:I. «piece»(i, x))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[I, B]]("x")
						xIn := b.Assume()
						summands := b.TermAs[Fun2[I, I, B]]("λi:I. «piece»(i, x)")
						piecesIn := b.Have(
							"each piece takes x into the product",
							"∀i:I. i ∈ J ⇒ «piece»(i, x) ∈ indexed_product_module(J, M).carrier",
							Derive(func(c *Argument) {
								c.FixAs[I]("i")
								iIn := c.Assume()
								c.Show(
									"an endomorphism maps the product into itself",
									By(
										pieces,
										iIn,
										xIn,
										At(
											module_homomorphism.ModuleHomomorphismDef.Inst(
												TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]](), TypeBinder.BindC[Fun[I, B]]()),
											R,
											product,
											product,
											c.Term("«piece»(i)"))),
								)
							}),
						)
						sumIn := b.Have(
							"so their sum lies in the product",
							"module_sum(indexed_product_module(J, M).add, "+
								"    indexed_product_module(J, M).zero, "+
								"    J, "+
								"    λi:I. «piece»(i, x)) ∈ "+
								"indexed_product_module(J, M).carrier",
							By(
								piecesIn,
								productModule,
								finiteJ,
								At(
									module.ModuleSumIn.Inst(
										TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]](), TypeBinder.BindD[I]()),
									R,
									product,
									J,
									summands)),
						)
						mapIn := b.Have(
							"and so does the image of x",
							"indexed_module_map(J, M, g, x) ∈ indexed_product_module(J, M).carrier",
							By(
								xIn,
								mapLinear,
								At(
									module_homomorphism.ModuleHomomorphismDef.Inst(
										TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]](), TypeBinder.BindC[Fun[I, B]]()),
									R,
									product,
									product,
									b.Term("indexed_module_map(J, M, g)"))),
						)
						agree := b.Have(
							"the two agree at each coordinate j of J",
							Statement{
								Binders: "∀j:I.",
								Hypotheses: []string{
									"j ∈ J",
								},
								Conclusion: "indexed_module_map(J, M, g, x, j) = " +
									"module_sum(indexed_product_module(J, M).add, " +
									"    indexed_product_module(J, M).zero, " +
									"    J, " +
									"    λi:I. «piece»(i, x), " +
									"    j)",
							},
							Derive(func(c *Argument) {
								j := c.FixAs[I]("j")
								jIn := c.Assume()
								factor := c.Term("M(j)")
								coordinateIn := c.Have(
									"x(j) lies in M(j)",
									"x(j) ∈ M(j).carrier",
									By(
										modules,
										jIn,
										xIn,
										ring,
										At(
											function_module.IndexedProductEvaluation.Inst(
												TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
											R,
											J,
											M,
											j),
										At(
											module_homomorphism.ModuleHomomorphismDef.Inst(
												TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]](), TypeBinder.BindC[B]()),
											R,
											product,
											factor,
											c.Term("λv:(I → B). v(j)"))),
								)
								valueIn := c.Have(
									"so does g(j, x(j))",
									"g(j, x(j)) ∈ M(j).carrier",
									By(
										coordinateIn,
										jIn,
										factors,
										At(
											module_homomorphism.ModuleHomomorphismDef.Inst(
												TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
											R,
											factor,
											factor,
											c.TermAs[Fun[B, B]]("g(j)"))),
								)
								monoid := c.Have(
									"M(j) is a commutative monoid under addition",
									"comm_monoid_on(M(j).carrier, M(j).add, M(j).zero)",
									By(
										modules,
										jIn,
										At(module.AddMonoidOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, factor)),
								)
								coordinateOfSum := c.Have(
									"the j-th coordinate of the sum is the sum of the j-th coordinates",
									"module_sum(indexed_product_module(J, M).add, "+
										"    indexed_product_module(J, M).zero, "+
										"    J, "+
										"    λi:I. «piece»(i, x), "+
										"    j) = "+
										"module_sum(M(j).add, M(j).zero, J, λi:I. «piece»(i, x, j))",
									By(
										modules,
										piecesIn,
										jIn,
										ring,
										finiteJ,
										At(
											function_module.IndexedProductSumApply.Inst(
												TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B](), TypeBinder.BindD[I]()),
											R,
											J,
											M,
											J,
											summands,
											j)),
								)
								onlyAtJ := c.Have(
									"only the piece at j has a nonzero j-th coordinate, g(j, x(j))",
									"module_sum(M(j).add, M(j).zero, J, λi:I. COND(i = j, g(j, x(j)), M(j).zero)) = g(j, x(j))",
									By(
										valueIn,
										jIn,
										finiteJ,
										comm_monoid.IdentityIn.Read(monoid),
										finite_sum.ModuleSumAtOneIndex.Read(monoid).At(
											J,
											j,
											c.TermAs[Fun[I, B]]("λi:I. COND(i = j, g(j, x(j)), M(j).zero)"))),
								)
								pieceCoordinates := c.Have(
									"the j-th coordinate of the piece at i is g(j, x(j)) at i = j and zero elsewhere",
									"(λi:I. «piece»(i, x, j)) = λi:I. COND(i = j, g(j, x(j)), M(j).zero)",
									Simp(Fwd(functions.ComposeApply)),
									Funext(),
									Derive(func(d *Argument) {
										d.FixAs[I]("i")
										d.Cases(d.Term("i = j"))
										d.When(
											"at i = j the piece applies g(j) there",
											func(e *Argument, same Fact) {
												e.Show(
													"both sides are g(j, x(j))",
													By(Normalized, same))
											})
										d.Otherwise(
											"at i ≠ j the piece puts zero there",
											func(e *Argument, other Fact) {
												e.Show(
													"both sides are the zero of M(j)",
													By(other))
											})
									}),
								)
								c.Show(
									"g applies g(j) at the coordinate j",
									By(
										onlyAtJ,
										coordinateOfSum,
										pieceCoordinates,
										jIn,
										At(
											function_module.IndexedModuleMapDef.Inst(
												TypeBinder.BindI[I](), TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
											J,
											M,
											g,
											x)),
								)
							}),
						)
						productCarrier := b.Have(
							"the product is the set of functions into the M(i) on J that vanish off J",
							"indexed_product_module(J, M).carrier = indexed_functions(J, λi:I. M(i).zero, λi:I. M(i).carrier)",
							Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModCarrierDef)),
							Basic(),
						)
						b.Show(
							"members of the product that agree on J are equal",
							By(
								agree,
								productCarrier,
								mapIn,
								sumIn,
								At(
									indexed_functions.IndexedFunctionsExtensional.Inst(TypeBinder.BindI[I](), TypeBinder.BindA[B]()),
									J,
									b.Term("λi:I. M(i).zero"),
									b.Term("λi:I. M(i).carrier"),
									b.Term("indexed_module_map(J, M, g, x)"),
									b.Term(
										"module_sum(indexed_product_module(J, M).add, "+
											"    indexed_product_module(J, M).zero, "+
											"    J, "+
											"    λi:I. «piece»(i, x))"))),
						)
					}),
				)
				E, basis := a.ObtainAs[Set[Fun[I, B]]](
					"the product has a finite basis E",
					"∃E:set(I → B). finite(E) ∧ module_basis(R, indexed_product_module(J, M), E)",
					By(
						productFinite,
						At(
							module_dimension.FiniteDimensionalDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
							R,
							product)),
				)
				sumOfTraces := a.Have(
					"the trace of a finite sum of endomorphisms is the sum of their traces",
					"module_trace(R, indexed_product_module(J, M), indexed_module_map(J, M, g)) = "+
						"module_sum(R.add, R.zero, J, λi:I. module_trace(R, indexed_product_module(J, M), «piece»(i)))",
					By(
						modules,
						pieces,
						sumOfPieces,
						productModule,
						basis,
						ring,
						finiteJ,
						mapLinear,
						At(
							a.Ctx().AtTypeVars(
								a.Ctx().Dep(TraceSum),
								TypeBinder.BindA[A](),
								TypeBinder.BindB[Fun[I, B]](),
								TypeBinder.BindI[I]()),
							R,
							product,
							E,
							J,
							a.Term("indexed_module_map(J, M, g)"),
							a.Term("«piece»"))),
				)
				pieceTraces := a.Have(
					"each piece has the trace of its g(j)",
					"module_sum(R.add, R.zero, J, λi:I. module_trace(R, indexed_product_module(J, M), «piece»(i))) = "+
						"module_sum(R.add, R.zero, J, λi:I. module_trace(R, M(i), g(i)))",
					By(
						pieces,
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[I]()),
							plus,
							zero,
							J,
							a.TermAs[Fun[I, A]]("λi:I. module_trace(R, indexed_product_module(J, M), «piece»(i))"),
							a.TermAs[Fun[I, A]]("λi:I. module_trace(R, M(i), g(i))"))),
				)
				a.Show(
					"so the trace is the sum of the traces of the g(j)",
					By(sumOfTraces, pieceTraces),
				)
			})
		}),
})}

// ScalarRestrictionCoordinates — restricting scalars along a ring map f: R → T, a basis E over
// R of the restricted module that is also a basis over the image of f gives coordinates over
// the image that are f of those over R: f of the R-coordinates lie in the image, vanish off E
// and reproduce v, so they are the coordinates.
var ScalarRestrictionCoordinates = scalarRestrictionCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ScalarRestrictionCoordinates",
	Key:  "prop_262053dff973689",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀N:module_ops(C, B). ∀E:set(B). ∀v:B.",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"module_on(R, scalar_restriction(f, N))",
			"module_on(restrict_ring(T, image(f, R.carrier)), N)",
			"finite(E)",
			"module_basis(R, scalar_restriction(f, N), E)",
			"module_basis(restrict_ring(T, image(f, R.carrier)), N, E)",
			"v ∈ N.carrier",
		},
		Conclusion: "module_basis_coordinates(restrict_ring(T, image(f, R.carrier)), N, E, v) = " +
			"λe:B. f(module_basis_coordinates(R, scalar_restriction(f, N), E, v, e))",
	},
		func(
			a *Argument,
			R, T Term,
			f *Arrow[A, C],
			N Term,
			E *Expr[Set[B]],
			v *Expr[B],
			homomorphism, restrictedModule, imageModule, finite, restrictedBasis, imageBasis, vIn Fact,
		) {
			restricted := a.Term("scalar_restriction(f, N)")
			imageRing := a.Term("restrict_ring(T, image(f, R.carrier))")
			imageRingParts := a.Have(
				"the image ring has the image of f as carrier and the zero of T",
				"restrict_ring(T, image(f, R.carrier)).carrier = image(f, R.carrier) ∧ "+
					"restrict_ring(T, image(f, R.carrier)).zero = T.zero",
				Simp(
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingZeroDef)),
				Basic(),
			)
			restrictedParts := a.Have(
				"the restricted module is N with r acting as f(r)",
				"scalar_restriction(f, N).carrier = N.carrier ∧ "+
					"scalar_restriction(f, N).add = N.add ∧ "+
					"scalar_restriction(f, N).zero = N.zero ∧ "+
					"scalar_restriction(f, N).smul = λa:A. λx:B. f(a) • x",
				Simp(
					Fwd(module_record.ScalarRestrictionDef),
					Fwd(module_record.ModCarrierDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModSmulDef)),
				Basic(),
			)
			coordinates := a.Have(
				"over R, v has coordinates in R, zero off E, that reproduce it",
				"(∀e:B. e ∈ E ⇒ module_basis_coordinates(R, scalar_restriction(f, N), E, v, e) ∈ R.carrier) ∧ "+
					"(∀e:B. e ∉ E ⇒ module_basis_coordinates(R, scalar_restriction(f, N), E, v, e) = R.zero) ∧ "+
					"module_sum(scalar_restriction(f, N).add, "+
					"    scalar_restriction(f, N).zero, "+
					"    E, "+
					"    λe:B. "+
					"        scalar_restriction(f, N).smul( "+
					"            module_basis_coordinates(R, scalar_restriction(f, N), E, v, e), e)) = "+
					"v",
				By(
					restrictedParts,
					restrictedModule,
					finite,
					restrictedBasis,
					vIn,
					At(
						module_dimension.BasisCoordinatesSpec.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						restricted,
						E,
						v)),
			)
			inImage := a.Have(
				"f of a coordinate lies in the image ring",
				Statement{
					Binders: "∀e:B.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "f(module_basis_coordinates(R, scalar_restriction(f, N), E, v, e)) ∈ " +
						"restrict_ring(T, image(f, R.carrier)).carrier",
				},
				Derive(func(b *Argument) {
					b.FixAs[B]("e")
					eIn := b.Assume()
					b.Show(
						"f maps R into its image",
						By(
							eIn,
							imageRingParts,
							coordinates,
							At(
								set_image.FunInImage.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
								f,
								b.TermAs[Set[A]]("R.carrier"),
								b.TermAs[A]("module_basis_coordinates(R, scalar_restriction(f, N), E, v, e)"))),
					)
				}),
			)
			zeroOff := a.Have(
				"off E it is f of zero, the zero of the image ring",
				Statement{
					Binders: "∀e:B.",
					Hypotheses: []string{
						"e ∉ E",
					},
					Conclusion: "f(module_basis_coordinates(R, scalar_restriction(f, N), E, v, e)) = " +
						"restrict_ring(T, image(f, R.carrier)).zero",
				},
				Derive(func(b *Argument) {
					b.FixAs[B]("e")
					eOut := b.Assume()
					b.Show(
						"a ring homomorphism keeps zero",
						By(
							eOut,
							imageRingParts,
							coordinates,
							homomorphism,
							At(ring_homomorphism.MapZero.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, T, f)),
					)
				}),
			)
			reproduces := a.Have(
				"and these images reproduce v in N",
				"module_sum(N.add, "+
					"    N.zero, "+
					"    E, "+
					"    λe:B. f(module_basis_coordinates(R, scalar_restriction(f, N), E, v, e)) • e) = "+
					"v",
				By(coordinates, restrictedParts),
			)
			a.Show(
				"coordinates in a basis are the only ones that reproduce v",
				By(
					zeroOff,
					inImage,
					reproduces,
					imageModule,
					finite,
					imageBasis,
					vIn,
					At(
						module_dimension.BasisCoordinatesUnique.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()),
						imageRing,
						N,
						E,
						v,
						a.TermAs[Fun[B, C]]("λe:B. f(module_basis_coordinates(R, scalar_restriction(f, N), E, v, e))"))),
			)
		}),
})}

// ScalarRestrictionTrace — restricting scalars along a ring map f: R → T, an endomorphism h with
// a basis E over R that is also a basis over the image of f has a trace over R whose image under
// f is its trace over the image: its diagonal coordinates over the image are f of those over R,
// and f carries sums to sums.
var ScalarRestrictionTrace = scalarRestrictionTraceThm{family.Add(registry.ProofEntry{
	Name: "ScalarRestrictionTrace",
	Key:  "prop_9ce006180359472b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀T:ring_ops(C). " +
			"∀f:(A → C). " +
			"∀N:module_ops(C, B). " +
			"∀E:set(B). " +
			"∀h:(B → B).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"module_on(R, scalar_restriction(f, N))",
			"module_on(restrict_ring(T, image(f, R.carrier)), N)",
			"finite(E)",
			"module_basis(R, scalar_restriction(f, N), E)",
			"module_basis(restrict_ring(T, image(f, R.carrier)), N, E)",
			"module_homomorphism(R, scalar_restriction(f, N), scalar_restriction(f, N), h)",
			"module_homomorphism(restrict_ring(T, image(f, R.carrier)), N, N, h)",
		},
		Conclusion: "module_trace(R, scalar_restriction(f, N), h) ∈ R.carrier ∧ " +
			"f(module_trace(R, scalar_restriction(f, N), h)) = " +
			"module_trace(restrict_ring(T, image(f, R.carrier)), N, h)",
	},
		func(
			a *Argument,
			R, T Term,
			f *Arrow[A, C],
			N Term,
			E *Expr[Set[B]],
			h *Arrow[B, B],
			homomorphism, restrictedModule, imageModule, finite, restrictedBasis, imageBasis, restrictedLinear,
			imageLinear Fact,
		) {
			restricted := a.Term("scalar_restriction(f, N)")
			imageRing := a.Term("restrict_ring(T, image(f, R.carrier))")
			inCarrier := a.Have(
				"the basis lies in N",
				"E ⊆ scalar_restriction(f, N).carrier ∧ scalar_restriction(f, N).carrier = N.carrier",
				By(
					restrictedBasis,
					At(
						linear_independence.BasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						restricted,
						E),
					At(
						module_record.ScalarRestrictionDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
						f,
						N),
					module_record.ModCarrierDef),
			)
			imagesIn := a.Have(
				"h maps the basis into N",
				"∀e:B. e ∈ E ⇒ h(e) ∈ scalar_restriction(f, N).carrier ∧ h(e) ∈ N.carrier",
				Derive(func(b *Argument) {
					b.FixAs[B]("e")
					eIn := b.Assume()
					b.Show(
						"h is an endomorphism of N over R",
						By(
							eIn,
							inCarrier,
							restrictedLinear,
							At(
								module_homomorphism.ModuleHomomorphismDef.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
								R,
								restricted,
								restricted,
								h),
							At(set_basic.SubsetDef.Inst[B](), E, b.TermAs[Set[B]]("scalar_restriction(f, N).carrier"))),
					)
				}),
			)
			traceOverR := a.Have(
				"over R the trace of h sums its diagonal coordinates",
				"module_trace(R, scalar_restriction(f, N), h) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    E, "+
					"    λe:B. module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e))",
				By(
					restrictedModule,
					finite,
					restrictedBasis,
					restrictedLinear,
					At(
						module_dimension.TraceFromBasis.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						restricted,
						E,
						h),
					At(
						module_dimension.ModuleBasisTraceDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						restricted,
						E,
						h)),
			)
			traceOverImage := a.Have(
				"and so it does over the image ring",
				"module_trace(restrict_ring(T, image(f, R.carrier)), N, h) = "+
					"module_sum(restrict_ring(T, image(f, R.carrier)).add, "+
					"    restrict_ring(T, image(f, R.carrier)).zero, "+
					"    E, "+
					"    λe:B. module_basis_coordinates(restrict_ring(T, image(f, R.carrier)), N, E, h(e), e))",
				By(
					imageModule,
					finite,
					imageBasis,
					imageLinear,
					At(
						module_dimension.TraceFromBasis.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()),
						imageRing,
						N,
						E,
						h),
					At(
						module_dimension.ModuleBasisTraceDef.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()),
						imageRing,
						N,
						E,
						h)),
			)
			diagonalIn := a.Have(
				"the diagonal coordinates over R lie in R",
				"∀e:B. e ∈ E ⇒ module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e) ∈ R.carrier",
				Derive(func(b *Argument) {
					e := b.FixAs[B]("e")
					eIn := b.Assume()
					b.Show(
						"coordinates in a basis lie in R",
						By(
							imagesIn,
							eIn,
							restrictedModule,
							finite,
							restrictedBasis,
							At(
								module_dimension.BasisCoordinatesSpec.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								restricted,
								E,
								h.Apply(e))),
					)
				}),
			)
			traceIn := a.Have(
				"so the trace over R lies in R",
				"module_trace(R, scalar_restriction(f, N), h) ∈ R.carrier",
				By(
					Normalized,
					restrictedModule,
					finite,
					restrictedBasis,
					restrictedLinear,
					At(
						module_dimension.TraceFromBasis.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						restricted,
						E,
						h),
					At(
						module_dimension.BasisTraceInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						restricted,
						E,
						h),
				),
			)
			diagonalImages := a.Have(
				"the diagonal coordinates over the image ring are f of those over R",
				Statement{
					Binders: "∀e:B.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "module_basis_coordinates(restrict_ring(T, image(f, R.carrier)), N, E, h(e), e) = " +
						"f(module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e))",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[B]("e")
					eIn := b.Assume()
					b.Show(
						"restricting scalars reads coordinates through f",
						By(
							imagesIn,
							eIn,
							homomorphism,
							restrictedModule,
							imageModule,
							finite,
							restrictedBasis,
							imageBasis,
							At(
								b.Ctx().AtTypeVars(
									b.Ctx().Dep(ScalarRestrictionCoordinates),
									TypeBinder.BindA[A](),
									TypeBinder.BindB[B](),
									TypeBinder.BindC[C]()),
								R,
								T,
								f,
								N,
								E,
								h.Apply(e))),
					)
				}),
			)
			mappedSum := a.Have(
				"f carries the sum over R to the sum in T of the images",
				"f(module_sum(R.add, "+
					"        R.zero, "+
					"        E, "+
					"        λe:B. module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e))) = "+
					"module_sum(T.add, "+
					"    T.zero, "+
					"    E, "+
					"    λe:B. f(module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e)))",
				By(
					diagonalIn,
					finite,
					homomorphism,
					At(
						ring_homomorphism.MapSum.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindD[B]()),
						R,
						T,
						f,
						E,
						a.TermAs[Fun[B, A]]("λe:B. module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e)"))),
			)
			sameTerms := a.Have(
				"which are the diagonal coordinates over the image ring",
				"module_sum(restrict_ring(T, image(f, R.carrier)).add, "+
					"    restrict_ring(T, image(f, R.carrier)).zero, "+
					"    E, "+
					"    λe:B. f(module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e))) = "+
					"module_sum(restrict_ring(T, image(f, R.carrier)).add, "+
					"    restrict_ring(T, image(f, R.carrier)).zero, "+
					"    E, "+
					"    λe:B. module_basis_coordinates(restrict_ring(T, image(f, R.carrier)), N, E, h(e), e))",
				By(
					diagonalImages,
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[C](), TypeBinder.BindD[B]()),
						a.TermAs[Op[C]]("restrict_ring(T, image(f, R.carrier)).add"),
						a.TermAs[C]("restrict_ring(T, image(f, R.carrier)).zero"),
						E,
						a.TermAs[Fun[B, C]]("λe:B. f(module_basis_coordinates(R, scalar_restriction(f, N), E, h(e), e))"),
						a.TermAs[Fun[B, C]](
							"λe:B. module_basis_coordinates(restrict_ring(T, image(f, R.carrier)), N, E, h(e), e)"))),
			)
			imageRingSums := a.Have(
				"the image ring adds as T does",
				"restrict_ring(T, image(f, R.carrier)).add = T.add ∧ "+
					"restrict_ring(T, image(f, R.carrier)).zero = T.zero",
				By(
					At(module_record.RestrictRingDef.Inst[C](), T, a.TermAs[Set[C]]("image(f, R.carrier)")),
					module_record.RingAddDef,
					module_record.RingZeroDef),
			)
			a.Show(
				"so f of the trace over R is the trace over the image ring",
				By(traceOverR, mappedSum, traceOverImage, sameTerms, traceIn, imageRingSums),
			)
		}),
})}
