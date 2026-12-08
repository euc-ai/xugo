// inverse_arrow.go — restriction of a presheaf of modules along an arrow
// with a two-sided inverse is an isomorphism of the modules of sections.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSitePresheafInverseArrow states that restriction along an invertible arrow is an isomorphism.
var ModuleSitePresheafInverseArrow = moduleSitePresheafInverseArrowThm{family.Add(registry.ProofEntry{
	Name: "ModuleSitePresheafInverseArrow",
	Key:  "prop_fd8780439990daf0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀C:category_ops(A,M). ∀F:(A→module_ops(B,D)). ∀res:(M→D→D). ∀f g:M.",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"f∈C.morphisms",
			"g∈C.morphisms",
			"C.source(f)=C.target(g)",
			"C.target(f)=C.source(g)",
			"C.compose(f,g)=C.identity(C.target(f))",
			"C.compose(g,f)=C.identity(C.source(f))",
		},
		Conclusion: "module_isomorphism(R,F(C.target(f)),F(C.source(f)),res(f))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		f, g *Expr[M],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the module presheaf",
			"the arrow",
			"the inverse arrow",
			"the first equality of ends",
			"the second equality of ends",
			"the composite at the target is the identity",
			"the composite at the source is the identity")
		pre := b.Conjuncts(
			b.Unfolded(h[0], ModuleSitePresheafDef),
			"the coefficient ring",
			"the presheaf of carriers",
			"the section modules",
			"the restriction homomorphisms")
		carriers := b.Conjuncts(
			b.Unfolded(pre[1], SitePresheafDef),
			"the category",
			"restriction preserves membership",
			"identity restriction",
			"composition restriction")
		source, target := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
		ends := b.Conjuncts(
			GroupPremises(h[1], category.MorphismEnds.Read(carriers[0]).AsFact().At(f)),
			"the source is an object",
			"the target is an object")
		linear := b.Have(
			"restriction is linear",
			"module_homomorphism(R,F(C.target(f)),F(C.source(f)),res(f))",
			By(h[1], pre[3].At(f)))
		left := b.Have(
			"the inverse restriction undoes restriction on target sections",
			"∀s:D. s∈F(C.target(f)).carrier ⇒ res(g,res(f,s))=s",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				c.Show(
					"restrict along the identity at the target",
					By(
						Normalized,
						h[1],
						h[2],
						h[3],
						h[5],
						ends[1],
						in,
						carriers[2].At(target, s),
						carriers[3].At(g, f, s)))
			}))
		right := b.Have(
			"restriction undoes the inverse restriction on source sections",
			"∀s:D. s∈F(C.source(f)).carrier ⇒ res(f,res(g,s))=s",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				c.Show(
					"restrict along the identity at the source",
					By(h[1], h[2], h[4], h[3], h[6], ends[0], in, carriers[2].At(source, s), carriers[3].At(f, g, s)))
			}))
		inj := b.Have(
			"restriction is injective on target sections",
			"injective_on(F(C.target(f)).carrier,res(f))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				x, y := c.FixAs[D]("x"), c.FixAs[D]("y")
				in := c.Conjuncts(
					c.Assume(),
					"the first section",
					"the second section",
					"their equal restrictions")
				c.Show(
					"apply the inverse restriction to the common value",
					By(in[0], in[1], in[2], left.At(x), left.At(y)))
			}))
		fn := b.TermAs[Fun[D, D]]("res(f)")
		ambient := b.TermAs[Set[D]]("F(C.target(f)).carrier")
		on := b.Have(
			"the image consists of all source sections",
			"image(res(f),F(C.target(f)).carrier)=F(C.source(f)).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				x := c.FixAs[D]("x")
				c.Iff()
				c.Forward(
					"a restricted section is a section at the source",
					func(d *Argument, in Fact) {
						d.Show(
							"the image of a linear map lies in its target",
							By(in, module_homomorphism.HomIn.Read(linear), set_basic.InImage.At(fn, ambient, x)))
					})
				c.Backward(
					"the inverse restriction supplies a preimage",
					func(d *Argument, in Fact) {
						carrier := d.Have(
							"the inverse restriction lies in the original target module",
							"res(g,x)∈F(C.target(f)).carrier",
							By(h[2], h[3], h[4], in, carriers[1].At(g, x)))
						witness := d.Have(
							"the inverse restriction is a valid preimage",
							"∃s:D. x=res(f,s) ∧ s∈F(C.target(f)).carrier",
							Derive(func(e *Argument) {
								e.Take(e.TermAs[D]("res(g,x)"))
								e.Show(
									"use the inverse restriction equation",
									By(in, carrier, right.At(x)))
							}))
						d.Show(
							"this preimage proves image membership",
							By(witness, set_basic.InImage.At(fn, ambient, x)))
					})
			}))
		b.Show(
			"linearity and carrier bijectivity give the isomorphism",
			By(
				linear,
				inj,
				on,
				module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(target), F.Apply(source), fn)))
	}),
})}
