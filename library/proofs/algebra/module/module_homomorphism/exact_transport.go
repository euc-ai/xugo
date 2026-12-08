// Exactness carried across a commuting ladder of maps between sets: a row
// that is one-to-one at its first set and exact at its second stays so in
// the row it is carried to, the vertical maps onto at the first two sets and
// one-to-one at the last two.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ExactAcrossBijections — a row f, g that is one-to-one at S and exact at T
// stays so when carried along vertical maps onto S' and one-to-one from T
// onto T' and from U, the squares commuting and the base point kept.
var ExactAcrossBijections = exactAcrossBijectionsThm{family.Add(registry.ProofEntry{
	Name: "ExactAcrossBijections",
	Key:  "prop_6925c80572c220a3",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). " +
			"∀T:set(B). " +
			"∀U:set(C). " +
			"∀S':set(D). " +
			"∀T':set(E). " +
			"∀z:C. " +
			"∀z':H. " +
			"∀f:(A → B). " +
			"∀g:(B → C). " +
			"∀f':(D → E). " +
			"∀g':(E → H). " +
			"∀a:(A → D). " +
			"∀b:(B → E). " +
			"∀c:(C → H).",
		Hypotheses: []string{
			"injective_on(S, f)", "exact_at(z, S, T, f, g)", "z ∈ U", "∀v:B. v ∈ T ⇒ g(v) ∈ U",
			"image(a, S) = S'", "image(b, T) = T'", "injective_on(T, b)", "injective_on(U, c)", "c(z) = z'",
			"∀u:A. u ∈ S ⇒ b(f(u)) = f'(a(u))", "∀v:B. v ∈ T ⇒ c(g(v)) = g'(b(v))",
		},
		Conclusion: "injective_on(S', f') ∧ exact_at(z', S', T', f', g')",
	}, func(
		p *Argument,
		S *Expr[Set[A]],
		T *Expr[Set[B]],
		U *Expr[Set[C]],
		SPrime *Expr[Set[D]],
		TPrime *Expr[Set[E]],
		z *Expr[C],
		zPrime *Expr[H],
		f *Arrow[A, B],
		g *Arrow[B, C],
		fPrime *Arrow[D, E],
		gPrime *Arrow[E, H],
		a *Arrow[A, D],
		b *Arrow[B, E],
		c *Arrow[C, H],
		given Fact,
	) {
		h := p.Conjuncts(
			given,
			"top injectivity",
			"top exactness",
			"the top zero is in the carrier",
			"g preserves the carrier",
			"a is onto",
			"b is onto",
			"b is injective",
			"c is injective",
			"c carries zero to zero",
			"the first square",
			"the second square")
		topEq := p.Unfolded(h[1], ExactAtDef)
		atImage := p.Have(
			"a top image lies in the kernel of g",
			"∀u:A. u ∈ S ⇒ f(u) ∈ T ∧ g(f(u)) = z",
			Derive(func(d *Argument) {
				d.FixAs[A]("u")
				d.Show(
					"read exactness as equality with the kernel",
					BySets(d.Assume(), topEq, group_homomorphism.GroupKernelDef.At(z, T, g)))
			}))
		preimage := p.Have(
			"every element of the top kernel lifts",
			"∀v:B. v ∈ T ∧ g(v) = z ⇒ (∃u:A. u ∈ S ∧ f(u) = v)",
			Derive(func(d *Argument) {
				d.FixAs[B]("v")
				d.Show(
					"the top kernel equals the top image",
					BySets(d.Assume(), topEq, group_homomorphism.GroupKernelDef.At(z, T, g)))
			}))
		injectivity := p.Have(
			"the bottom inclusion is injective",
			"injective_on(S', f')",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(d *Argument) {
				d.FixAs[D]("x")
				d.FixAs[D]("y")
				in := d.Assume()
				u, liftU := d.ObtainAs[A](
					"lift x through the left vertical map",
					"∃u:A. u ∈ S ∧ a(u) = x",
					BySets(in, h[4]))
				v, liftV := d.ObtainAs[A](
					"lift y through the left vertical map",
					"∃v:A. v ∈ S ∧ a(v) = y",
					BySets(in, h[4]))
				equal := d.Have(
					"the top images have the same vertical image",
					"b(f(u)) = b(f(v))",
					By(Normalized, in, liftU, liftV, h[9].At(u), h[9].At(v)))
				same := d.Have(
					"injectivity of the middle vertical map identifies the top images",
					"f(u) = f(v)",
					By(liftU, liftV, atImage.At(u), atImage.At(v), equal, h[6], functions.InjectiveOnDef.At(T, b)))
				d.Show(
					"injectivity of the top row identifies the lifts",
					By(liftU, liftV, same, h[0], functions.InjectiveOnDef.At(S, f)))
			}))
		bottomEq := p.Have(
			"the bottom image is the bottom kernel",
			"image(f', S') = group_kernel(z', T', g')",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(d *Argument) {
				w := d.FixAs[E]("w")
				image := set_basic.InImage.At(fPrime, SPrime, w)
				kernel := group_homomorphism.GroupKernelDef.At(zPrime, TPrime, gPrime)
				d.Iff()
				d.Forward(
					"an image in the bottom row lies in its kernel",
					func(e *Argument, member Fact) {
						_, pre := e.ObtainAs[D](
							"take a bottom preimage",
							"∃x:D. x ∈ S' ∧ f'(x) = w",
							By(Normalized, member, image))
						u, lift := e.ObtainAs[A](
							"lift the preimage to the top row",
							"∃u:A. u ∈ S ∧ a(u) = x",
							BySets(pre, h[4]))
						v := f.Apply(u)
						point := e.Have(
							"the top image lies in the middle carrier and maps to zero",
							"f(u) ∈ T ∧ g(f(u)) = z",
							By(lift, atImage.At(u)))
						cross := e.Have(
							"the first square identifies the two images",
							"b(f(u)) = w",
							By(Normalized, pre, lift, h[9].At(u)))
						land := e.Have(
							"w lies in the bottom middle carrier",
							"w ∈ T'",
							BySets(cross, point, h[5]))
						e.Show(
							"the second square sends w to the bottom zero",
							BySets(land, cross, point, h[8], h[10].At(v), kernel))
					})
				d.Backward(
					"a bottom kernel element has a preimage",
					func(e *Argument, member Fact) {
						in := e.Have(
							"w is in the bottom middle carrier and maps to zero",
							"w ∈ T' ∧ g'(w) = z'",
							BySets(member, kernel))
						v, lift := e.ObtainAs[B](
							"lift w to the top middle carrier",
							"∃v:B. v ∈ T ∧ b(v) = w",
							BySets(in, h[5]))
						kill := e.Have(
							"the top middle lift belongs to the kernel of g",
							"g(v) = z",
							By(in, lift, h[2], h[3].At(v), h[7], h[8], h[10].At(v), functions.InjectiveOnDef.At(U, c)))
						u, source := e.ObtainAs[A](
							"take a top preimage",
							"∃u:A. u ∈ S ∧ f(u) = v",
							By(lift, kill, preimage.At(v)))
						inS := e.Have(
							"a carries the top preimage into the bottom source",
							"a(u) ∈ S'",
							BySets(source, h[4]))
						e.Show(
							"the image of that preimage is w",
							By(source, inS, lift, h[9].At(u), image))
					})
			}))
		p.Show(
			"the bottom row is injective and exact",
			By(injectivity, bottomEq, ExactAtDef.At(zPrime, SPrime, TPrime, fPrime, gPrime)))
	}),
})}
