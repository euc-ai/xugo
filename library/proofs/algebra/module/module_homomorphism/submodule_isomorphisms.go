// submodule_isomorphisms.go — an isomorphism of modules carries the kernel
// of one map onto the kernel of another when a one-to-one linear map of the
// targets makes the square commute.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleKernelTransportIsomorphism — an isomorphism f of modules M ≅ M' carries the kernel
// of d : M → N onto the kernel of d' : M' → N' when g ∘ d = d' ∘ f for a
// one-to-one linear g : N → N': f(x) is in the kernel of d' exactly when
// g(d(x)) is zero, that is when d(x) is.
var ModuleKernelTransportIsomorphism = moduleKernelTransportIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "ModuleKernelTransportIsomorphism",
	Key:  "prop_fc945bc6a5d497c7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀M':module_ops(A, D). " +
			"∀N':module_ops(A, E). " +
			"∀d:(B → C). " +
			"∀d':(D → E). " +
			"∀f:(B → D). " +
			"∀g:(C → E).",
		Hypotheses: []string{
			"module_homomorphism(R, M, N, d)",
			"module_homomorphism(R, M', N', d')",
			"module_isomorphism(R, M, M', f)",
			"module_homomorphism(R, N, N', g)",
			"injective_on(N.carrier, g)",
			"∀x:B. x ∈ M.carrier ⇒ g(d(x)) = d'(f(x))",
		},
		Conclusion: "module_isomorphism(R, " +
			"    restrict_module(M, group_kernel(N.zero, M.carrier, d)), " +
			"    restrict_module(M', group_kernel(N'.zero, M'.carrier, d')), " +
			"    f)",
		Abbrev: Abbrev{},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		Mp *Expr[ModuleOps[A, D]],
		Np *Expr[ModuleOps[A, E]],
		d *Arrow[B, C],
		dp *Arrow[D, E],
		f *Arrow[B, D],
		g *Arrow[C, E],
		linear, linearp, fIso, gLinear, gOneToOne, square Fact,
	) {
		fLaw := a.Conjuncts(
			a.Unfolded(fIso, ModuleIsomorphismDef),
			"f is linear",
			"f is injective",
			"f is onto")
		source := a.TermAs[Set[B]]("M.carrier")
		target := a.TermAs[Set[D]]("M'.carrier")
		sourceZero := a.TermAs[C]("N.zero")
		targetZero := a.TermAs[E]("N'.zero")
		sourceKernel := a.TermAs[Set[B]]("group_kernel(N.zero, M.carrier, d)")
		targetKernel := a.TermAs[Set[D]]("group_kernel(N'.zero, M'.carrier, d')")
		zero := a.Have(
			"g takes zero to zero",
			"g(N.zero)=N'.zero",
			By(gLinear, HomZero.At(R, N, Np, g)))
		zeroIn := a.Have(
			"zero lies in the carrier of N",
			"N.zero∈N.carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(HomSource.Read(gLinear)))))
		dInto := HomIn.Read(linear).AsFact()
		fInto := HomIn.Read(fLaw[0]).AsFact()
		gInjective := a.Unfolded(gOneToOne, functions.InjectiveOnDef)
		membership := a.Have(
			"a carrier element lies in the kernel exactly when its image does",
			Statement{
				Binders: "∀x:B.",
				Hypotheses: []string{
					"x ∈ M.carrier",
				},
				Conclusion: "x ∈ group_kernel(N.zero, M.carrier, d) ⇔ f(x) ∈ group_kernel(N'.zero, M'.carrier, d')",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[B]("x")
				in := c.Assume()
				degreeZero := c.Have(
					"the two differential values vanish together",
					"d(x)=N.zero ⇔ d'(f(x))=N'.zero",
					By(in, zero, zeroIn, square.At(x), dInto.At(x), gInjective.At(d.Apply(x), sourceZero)))
				c.Show(
					"both carrier conditions hold, so membership is equivalent to vanishing",
					By(
						in,
						degreeZero,
						fInto.At(x),
						group_homomorphism.InKernel.At(sourceZero, source, d, x),
						group_homomorphism.InKernel.At(targetZero, target, dp, f.Apply(x))))
			}))
		members := a.Have(
			"the kernel image and the target kernel have the same members",
			"∀y:D. y∈image(f,group_kernel(N.zero, M.carrier, d)) ⇔ y∈group_kernel(N'.zero, M'.carrier, d')",
			Derive(func(c *Argument) {
				y := c.FixAs[D]("y")
				c.Iff()
				c.Forward(
					"images of kernel elements belong to the target kernel",
					func(e *Argument, in Fact) {
						x, witness := e.ObtainAs[B](
							"choose a preimage in the source kernel",
							"∃x:B. y=f(x) ∧ x∈group_kernel(N.zero, M.carrier, d)",
							By(in, set_basic.InImage.At(f, sourceKernel, y)))
						carrier := e.Have(
							"the kernel element belongs to the source carrier",
							"x∈M.carrier",
							By(witness, group_homomorphism.InKernel.At(sourceZero, source, d, x)))
						e.Show(
							"use the membership equivalence on the preimage",
							By(carrier, witness, membership.At(x)))
					})
				c.Backward(
					"every target kernel element has a preimage in the source kernel",
					func(e *Argument, in Fact) {
						preimage := e.Have(
							"the target kernel element lies in the image of the source carrier",
							"y∈image(f,M.carrier)",
							By(in, fLaw[2], group_homomorphism.InKernel.At(targetZero, target, dp, y)))
						x, witness := e.ObtainAs[B](
							"choose a preimage in the source carrier",
							"∃x:B. y=f(x) ∧ x∈M.carrier",
							By(preimage, set_basic.InImage.At(f, source, y)))
						rep := e.Have(
							"the chosen preimage also belongs to the kernel",
							"∃z:B. y=f(z) ∧ z∈group_kernel(N.zero, M.carrier, d)",
							Derive(func(q *Argument) {
								q.Take(x)
								q.Show(
									"the chosen element satisfies both the kernel and image conditions",
									By(in, witness, membership.At(x)))
							}))
						e.Show(
							"the preimage witnesses membership in the kernel image",
							By(rep, set_basic.InImage.At(f, sourceKernel, y)))
					})
			}))
		onto := a.Have(
			"f maps the source kernel onto the target kernel",
			"image(f,group_kernel(N.zero, M.carrier, d))=group_kernel(N'.zero, M'.carrier, d')",
			By(
				members,
				set_basic.Extension.At(
					a.TermAs[Set[D]]("image(f,group_kernel(N.zero, M.carrier, d))"), targetKernel)))
		sourceSub := KernelSubmodule.Read(linear)
		targetSub := KernelSubmodule.Read(linearp)
		a.Show(
			"the linear isomorphism restricts to the two kernel submodules",
			By(
				fIso,
				onto,
				sourceSub,
				targetSub,
				submodule.SubmoduleSubset.At(R, M, sourceKernel),
				submodule.SubmoduleModuleOn.Read(HomSource.Read(linear)).At(sourceKernel),
				submodule.SubmoduleModuleOn.Read(HomSource.Read(linearp)).At(targetKernel),
				At(IsomorphismRestricts, R, M, Mp, f, sourceKernel, targetKernel)))
	}),
})}
