// combination_linearity.go — a map of modules that preserves two-term
// linear combinations is linear.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// HomFromCombinations — a map of modules that takes the carrier into the
// carrier and every two-term linear combination u·x + v·y to the same
// combination of the images is linear: the scalars one and one give
// additivity, the scalars u and zero homogeneity.
var HomFromCombinations = homFromCombinationsThm{family.Add(registry.ProofEntry{
	Name: "HomFromCombinations",
	Key:  "prop_bc509f90eda90c9e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀S:module_ops(B, D). ∀T:module_ops(B, E). ∀f:(D → E).",
		Hypotheses: []string{
			"module_on(R, S)",
			"module_on(R, T)",
			"∀x:D. x ∈ S.carrier ⇒ f(x) ∈ T.carrier",
			"∀u v:B. ∀x y:D. " +
				"    u ∈ R.carrier ∧ v ∈ R.carrier ∧ x ∈ S.carrier ∧ y ∈ S.carrier ⇒ " +
				"    f(S.add(S.smul(u, x), S.smul(v, y))) = T.add(T.smul(u, f(x)), T.smul(v, f(y)))",
		},
		Conclusion: "module_homomorphism(R, S, T, f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		S *Expr[ModuleOps[B, D]],
		T *Expr[ModuleOps[B, E]],
		f *Arrow[D, E],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the source module",
			"the target module",
			"the map preserves the carrier",
			"the map preserves two-term combinations")
		ring := module.RingOn.Read(h[0])
		one, zero := a.TermAs[B]("R.one"), a.TermAs[B]("R.zero")
		ones := comm_ring.OneIn.Read(ring)
		zeros := comm_ring.ZeroIn.Read(ring)
		plus := a.Have(
			"the map is additive",
			"∀x y:D. x∈S.carrier ∧ y∈S.carrier ⇒ f(S.add(x,y))=T.add(f(x),f(y))",
			Derive(func(c *Argument) {
				x, y := c.FixAs[D]("x"), c.FixAs[D]("y")
				in := c.Assume()
				c.Show(
					"take both scalars to be one",
					By(
						Normalized,
						in,
						ones,
						h[2].At(x),
						h[2].At(y),
						h[3].At(one, one, x, y),
						module.SmulOne.Read(h[0]).AsFact().At(x),
						module.SmulOne.Read(h[0]).AsFact().At(y),
						module.SmulOne.Read(h[1]).AsFact().At(f.Apply(x)),
						module.SmulOne.Read(h[1]).AsFact().At(f.Apply(y))))
			}))
		smul := a.Have(
			"the map is homogeneous",
			"∀u:B. ∀x:D. u∈R.carrier ∧ x∈S.carrier ⇒ f(S.smul(u,x))=T.smul(u,f(x))",
			Derive(func(c *Argument) {
				u, x := c.FixAs[B]("u"), c.FixAs[D]("x")
				in := c.Assume()
				l, cx := c.TermAs[D]("S.smul(u,x)"), c.TermAs[E]("T.smul(u,f(x))")
				carriers := c.Have(
					"both scaled terms are in their module carriers",
					"S.smul(u,x)∈S.carrier ∧ T.smul(u,f(x))∈T.carrier",
					By(
						in,
						h[2].At(x),
						module.SmulIn.Read(h[0]).AsFact().At(u, x),
						module.SmulIn.Read(h[1]).AsFact().At(u, f.Apply(x))))
				left := c.Have(
					"adding zero leaves the scaled source term fixed",
					"S.add(S.smul(u,x),S.zero)=S.smul(u,x)",
					By(
						carriers,
						module_record.ModuleAdditiveGroupDef,
						group.RightIdentityOn.Read(module.AddGroupOn.Read(h[0])).AsFact().At(l)))
				right := c.Have(
					"adding zero leaves the scaled target term fixed",
					"T.add(T.smul(u,f(x)),T.zero)=T.smul(u,f(x))",
					By(
						carriers,
						module_record.ModuleAdditiveGroupDef,
						group.RightIdentityOn.Read(module.AddGroupOn.Read(h[1])).AsFact().At(cx)))
				c.Show(
					"take the second coefficient to be zero",
					By(
						Normalized,
						in,
						zeros,
						h[2].At(x),
						h[3].At(u, zero, x, x),
						module.ZeroSmul.Read(h[0]).AsFact().At(x),
						module.ZeroSmul.Read(h[1]).AsFact().At(f.Apply(x)),
						left,
						right))
			}))
		a.Show(
			"the module homomorphism clauses follow",
			By(h[0], h[1], h[2], plus, smul, ModuleHomomorphismDef.At(R, S, T, f)))
	}),
})}
