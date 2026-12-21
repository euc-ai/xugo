// combination_linearity.go — two criteria for a map of modules to be
// linear: it preserves two-term linear combinations, or its composites with
// a family of linear maps separating the points of the target are linear.

package module_homomorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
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

// HomFromSeparatingFamily — a map f from M into N is linear when the linear
// maps g(k) out of N, k ∈ J, separate the points of N and every composite
// x ↦ g(k, f(x)) is linear: f(x + y) and f(x) + f(y), like f(c • x) and
// c • f(x), lie in N and have one image under each g(k), so they are equal.
var HomFromSeparatingFamily = homFromSeparatingFamilyThm{family.Add(registry.ProofEntry{
	Name: "HomFromSeparatingFamily",
	Key:  "prop_a23ed8a0d4081872",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀J:set(I). " +
			"∀L:(I → module_ops(A, D)). " +
			"∀g:(I → C → D). " +
			"∀f:(B → C).",
		Hypotheses: []string{
			"module_on(R, M)",
			"module_on(R, N)",
			"∀x:B. x ∈ M.carrier ⇒ f(x) ∈ N.carrier",
			"∀k:I. k ∈ J ⇒ module_homomorphism(R, N, L(k), g(k))",
			"∀k:I. k ∈ J ⇒ module_homomorphism(R, M, L(k), λx:B. g(k, f(x)))",
			"∀y z:C. y ∈ N.carrier ∧ z ∈ N.carrier ∧ (∀k:I. k ∈ J ⇒ g(k, y) = g(k, z)) ⇒ y = z",
		},
		Conclusion: "module_homomorphism(R, M, N, f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		J *Expr[Set[I]],
		L *Arrow[I, ModuleOps[A, D]],
		g *Arrow2[I, C, D],
		f *Arrow[B, C],
		source module.ModuleFact[on.R, on.M],
		target module.ModuleFact[on.R, on.N],
		into, linear, composites, separating Fact,
	) {
		additive := a.Have(
			"f is additive",
			"∀x y:B. x ∈ M.carrier ∧ y ∈ M.carrier ⇒ f(M.add(x, y)) = N.add(f(x), f(y))",
			Derive(func(b *Argument) {
				x, y := b.FixAs[B]("x"), b.FixAs[B]("y")
				in := b.Assume()
				oneImage := b.Have(
					"each g(k) takes f(x + y) and f(x) + f(y) to one value",
					"∀k:I. k ∈ J ⇒ g(k, f(M.add(x, y))) = g(k, N.add(f(x), f(y)))",
					Derive(func(c *Argument) {
						k := c.FixAs[I]("k")
						kIn := c.Assume()
						c.Show(
							"x ↦ g(k, f(x)) is additive, and so is g(k)",
							By(
								kIn,
								in,
								into.At(x),
								into.At(y),
								composites.At(k),
								linear.At(k),
								HomAdd.At(R, M, L.Apply(k), c.TermAs[Fun[B, D]]("λx:B. g(k, f(x))"), x, y),
								HomAdd.At(R, N, L.Apply(k), c.TermAs[Fun[C, D]]("g(k)"), f.Apply(x), f.Apply(y))))
					}))
				b.Show(
					"the family separates the two points of N",
					By(
						separating.At(f.Apply(b.TermAs[B]("M.add(x, y)")), b.TermAs[C]("N.add(f(x), f(y))")),
						oneImage,
						in,
						into.At(x),
						into.At(y),
						into.At(b.TermAs[B]("M.add(x, y)")),
						comm_monoid.OpIn.Read(module.AddMonoidOn.Read(source)),
						comm_monoid.OpIn.Read(module.AddMonoidOn.Read(target))))
			}))
		homogeneous := a.Have(
			"f is homogeneous",
			"∀c:A. ∀x:B. c ∈ R.carrier ∧ x ∈ M.carrier ⇒ f(M.smul(c, x)) = N.smul(c, f(x))",
			Derive(func(b *Argument) {
				c, x := b.FixAs[A]("c"), b.FixAs[B]("x")
				in := b.Assume()
				oneImage := b.Have(
					"each g(k) takes f(c • x) and c • f(x) to one value",
					"∀k:I. k ∈ J ⇒ g(k, f(M.smul(c, x))) = g(k, N.smul(c, f(x)))",
					Derive(func(d *Argument) {
						k := d.FixAs[I]("k")
						kIn := d.Assume()
						d.Show(
							"x ↦ g(k, f(x)) is homogeneous, and so is g(k)",
							By(
								kIn,
								in,
								into.At(x),
								composites.At(k),
								linear.At(k),
								HomSmul.At(R, M, L.Apply(k), d.TermAs[Fun[B, D]]("λx:B. g(k, f(x))"), c, x),
								HomSmul.At(R, N, L.Apply(k), d.TermAs[Fun[C, D]]("g(k)"), c, f.Apply(x))))
					}))
				b.Show(
					"the family separates the two points of N",
					By(
						separating.At(f.Apply(b.TermAs[B]("M.smul(c, x)")), b.TermAs[C]("N.smul(c, f(x))")),
						oneImage,
						source,
						target,
						in,
						into.At(x),
						into.At(b.TermAs[B]("M.smul(c, x)")),
						module.SmulIn.At(R, M, c, x),
						module.SmulIn.At(R, N, c, f.Apply(x))))
			}))
		a.Show(
			"the module homomorphism clauses follow",
			By(source, target, into, additive, homogeneous, ModuleHomomorphismDef.At(R, M, N, f)))
	}),
})}
