// maps.go — the linear maps a function module carries by its pointwise
// operations: evaluation at a point out of it, and a family of linear maps,
// one at each point of S, into it.

package function_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// FunctionModuleEvaluation — evaluation at a point is a linear map from the
// functions on S into M, the operations being pointwise.
var FunctionModuleEvaluation = functionModuleEvaluationThm{family.Add(registry.ProofEntry{
	Name: "FunctionModuleEvaluation",
	Key:  "prop_690ee7dffa042f00",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀S:set(C). ∀x:C.",
		Hypotheses: []string{"module_on(R, M)"},
		Conclusion: "module_homomorphism(R, function_module(M, S), M, λf:(C → B). f(x))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		S *Expr[Set[C]],
		x *Expr[C],
		coefficients module.ModuleFact[on.R, on.M],
	) {
		a.Show(
			"the operations of functions are pointwise",
			module_homomorphism.ModuleHomomorphismDef.Intro(
				Case(
					"the functions on S form a module",
					By(FunModuleOn.Read(coefficients).At(S))),
				Case(
					"and their values lie in M",
					By(coefficients)),
				Case(
					"a function on S takes its value at x in M",
					Derive(func(b *Argument) {
						b.FixAs[Fun[C, B]]("f")
						member := b.Assume()
						b.Show(
							"the function is valued in M",
							BySets(member, FunModuleDef.At(b.TermAs[B]("M.zero"), b.TermAs[Set[B]]("M.carrier"), S)))
					})),
				Case(
					"the value of a sum is the sum of the values",
					Simp(Fwd(FunctionModuleDef), Fwd(FunAddDef)),
					Basic()),
				Case(
					"the value of a multiple is the multiple of the value",
					Simp(Fwd(FunctionModuleDef), Fwd(FunSmulDef)),
					Basic()),
			))
	}),
})}

// PaddedFamilyHom — linear maps f(t): P → M, one at each point t of S,
// make one linear map from P into the functions on S, x ↦ (t ↦ f(t, x) on S,
// zero off S): its laws are those of each f(t), point by point.
var PaddedFamilyHom = paddedFamilyHomThm{family.Add(registry.ProofEntry{
	Name: "PaddedFamilyHom",
	Key:  "prop_25706c3edca55390",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀P:module_ops(A, B). ∀M:module_ops(A, C). ∀S:set(D). ∀f:(D → B → C).",
		Hypotheses: []string{
			"module_on(R, P)",
			"module_on(R, M)",
			"∀t:D. t ∈ S ⇒ module_homomorphism(R, P, M, f(t))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    P, " +
			"    function_module(M, S), " +
			"    λx:B. λt:D. COND(t ∈ S, f(t, x), M.zero))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		P *Expr[ModuleOps[A, B]],
		M *Expr[ModuleOps[A, C]],
		S *Expr[Set[D]],
		f *Arrow2[D, B, C],
		source module.ModuleFact[on.R, on.P],
		target module.ModuleFact[on.R, on.M],
		homs Fact,
	) {
		additive := module.AddGroupOn.Read(target)
		zeroIn := group.OneIn.Read(additive)
		a.Do(
			Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
			SplitConjAll(
				Case(
					"P is a module",
					By(source)),
				Case(
					"and so are the functions into M on S",
					By(FunModuleOn.Read(target).At(S))),
				Case(
					"the image of a vector of P is valued in M and zero off S",
					Derive(func(b *Argument) {
						b.FixAs[B]("x")
						member := b.Assume()
						images := b.Have(
							"on S the value f(t, x) lies in M",
							"∀t:D. t ∈ S ⇒ f(t, x) ∈ M.carrier",
							By(member, homs, module_homomorphism.HomIn))
						b.Show(
							"and off S the value is zero",
							Simp(Fwd(FunModuleDef)),
							BySets(images, zeroIn))
					})),
				Case(
					"the map is additive, point by point",
					Derive(func(b *Argument) {
						b.FixAs[B]("x")
						b.FixAs[B]("y")
						members := b.Assume()
						b.Do(Funext())
						b.FixAs[D]("t")
						b.Do(Simp(Fwd(FunAddDef)))
						b.Cases(b.TermAs[Bool]("t ∈ S"))
						b.When(
							"on S, f(t) is additive",
							func(c *Argument, inS Fact) {
								c.Show(
									"f(t) at a sum",
									By(members, homs, inS, module_homomorphism.HomAdd))
							})
						b.Otherwise(
							"off S both sides are zero",
							func(c *Argument, offS Fact) {
								c.Show(
									"zero plus zero",
									By(offS, group.RightIdentityOn.Read(additive), zeroIn))
							})
					})),
				Case(
					"the map commutes with scaling, point by point",
					Derive(func(b *Argument) {
						b.FixAs[A]("r")
						b.FixAs[B]("x")
						members := b.Assume()
						b.Do(Funext())
						b.FixAs[D]("t")
						b.Do(Simp(Fwd(FunSmulDef)))
						b.Cases(b.TermAs[Bool]("t ∈ S"))
						b.When(
							"on S, f(t) commutes with scaling",
							func(c *Argument, inS Fact) {
								c.Show(
									"f(t) at a multiple",
									By(members, homs, inS, module_homomorphism.HomSmul))
							})
						b.Otherwise(
							"off S both sides are zero",
							func(c *Argument, offS Fact) {
								c.Show(
									"a multiple of zero",
									By(offS, members, module.SmulZero.Read(target)))
							})
					})),
			))
	}),
})}
