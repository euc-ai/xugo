// Classes of representatives under a relation that records linear
// combinations of values: the class of a representative is its value fiber,
// a combination of representatives is the combination of their classes, and
// a map defined on representatives descends to the classes.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// CombinationClassValueFiber — when a relation K holds of (u, x, v, y, z)
// exactly when the value of z is u times the value of x plus v times the value
// of y, the representatives K relates to x with coefficients one and zero are
// those with the value of x.
var CombinationClassValueFiber = combinationClassValueFiberThm{family.Add(registry.ProofEntry{
	Name: "CombinationClassValueFiber",
	Key:  "prop_c4d88da3ba75d401",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀T:module_ops(B,D). ∀V:set(E). ∀g:(E→D). ∀K:(B→E→B→E→E→bool). ∀x:E.",
		Hypotheses: []string{
			"module_on(R,T)",
			"∀w:E. w∈V ⇒ g(w)∈T.carrier",
			"∀u v:B. ∀w y z:E. " +
				"    u∈R.carrier ∧ v∈R.carrier ∧ w∈V ∧ y∈V ∧ z∈V ⇒ " +
				"    (K(u,w,v,y,z) ⇔ g(z)=T.add(T.smul(u,g(w)),T.smul(v,g(y))))",
			"x∈V",
		},
		Conclusion: "{w:E | w∈V ∧ K(R.one,x,R.zero,x,w)} = {w:E | w∈V ∧ g(w)=g(x)}",
	}, func(b *Argument, R *Expr[RingOps[B]], T *Expr[ModuleOps[B, D]], V *Expr[Set[E]], g *Arrow[E, D],
		_ *Expr[Fun[B, Fun[E, Fun[B, Fun[E, Fun[E, Bool]]]]]], x *Expr[E], given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the module of values",
			"the representatives give module elements",
			"the combination law",
			"the representative")
		ring := module.RingOn.Read(h[0]).AsFact()
		value := b.Have(
			"the value of x is a module element",
			"g(x)∈T.carrier",
			By(h[3], h[1].At(x)))
		b.Show(
			"one times the value of x plus zero times it is the value of x",
			BySets(
				Normalized,
				h[3],
				value,
				comm_ring.OneIn.Read(ring).AsFact(),
				comm_ring.ZeroIn.Read(ring).AsFact(),
				module.SmulOne.Read(h[0]).AsFact().At(g.Apply(x)),
				module.ZeroSmul.Read(h[0]).AsFact().At(g.Apply(x)),
				group.RightIdentityOn.Read(module.AddGroupOn.Read(h[0])).AsFact().At(g.Apply(x)),
				module_record.ModuleAdditiveGroupFields,
				h[2].At(b.TermAs[B]("R.one"), b.TermAs[B]("R.zero"), x, x)))
	}),
})}

// CombinationThroughClasses — let f identify a module S of classes with a
// module T of values, the class c(w) of each representative read by f as its
// value g(w). When a relation K records that the value of z is u times the
// value of x plus v times the value of y, it equally records that the class of
// z is u times the class of x plus v times the class of y.
var CombinationThroughClasses = combinationThroughClassesThm{family.Add(registry.ProofEntry{
	Name: "CombinationThroughClasses",
	Key:  "prop_f9832147a75b230d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀S:module_ops(B,set(E)). " +
			"∀T:module_ops(B,D). " +
			"∀V:set(E). " +
			"∀c:(E→set(E)). " +
			"∀g:(E→D). " +
			"∀f:(set(E)→D). " +
			"∀K:(B→E→B→E→E→bool). " +
			"∀u v:B. " +
			"∀x y z:E.",
		Hypotheses: []string{
			"module_isomorphism(R,S,T,f)", "∀w:E. w∈V ⇒ c(w)∈S.carrier ∧ f(c(w))=g(w)",
			"u∈R.carrier", "v∈R.carrier", "x∈V", "y∈V", "z∈V",
			"K(u,x,v,y,z) ⇔ g(z)=T.add(T.smul(u,g(x)),T.smul(v,g(y)))",
		},
		Conclusion: "K(u,x,v,y,z) ⇔ c(z)=S.add(S.smul(u,c(x)),S.smul(v,c(y)))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		S *Expr[ModuleOps[B, Set[E]]],
		T *Expr[ModuleOps[B, D]],
		_ *Expr[Set[E]],
		c *Arrow[E, Set[E]],
		_ *Arrow[E, D],
		f *Arrow[Set[E], D],
		_ *Expr[Fun[B, Fun[E, Fun[B, Fun[E, Fun[E, Bool]]]]]],
		u, v *Expr[B],
		x, y, z *Expr[E],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the class identification is an isomorphism",
			"the identification reads the class representatives",
			"the first scalar",
			"the second scalar",
			"the first representative",
			"the second representative",
			"the result representative",
			"the rule for representative values")
		morphism := b.Have(
			"the class identification is linear",
			"module_homomorphism(R,S,T,f)",
			By(h[0], ModuleIsomorphismDef.At(R, S, T, f)))
		data := b.Conjuncts(
			b.Unfolded(morphism, ModuleHomomorphismDef),
			"the class module",
			"the target module",
			"mapping into the target carrier",
			"preservation of sums",
			"preservation of scalar multiplication")
		injective := b.Have(
			"equal values determine equal classes",
			"∀s t:set(E). s∈S.carrier ∧ t∈S.carrier ∧ f(s)=f(t) ⇒ s=t",
			By(
				h[0],
				ModuleIsomorphismDef.At(R, S, T, f),
				functions.InjectiveOnDef.At(b.TermAs[Set[Set[E]]]("S.carrier"), f)))
		groupData := b.Conjuncts(
			b.Simplified(
				module.AddGroupOn.Read(data[0]).AsFact(),
				Fwd(group.GroupOn),
				Fwd(module_record.ModuleAdditiveGroupDef)),
			"zero lies in the carrier",
			"sums are closed",
			"opposites are closed",
			"associativity",
			"left zero",
			"left inverse")
		left := b.TermAs[Set[E]]("S.smul(u,c(x))")
		right := b.TermAs[Set[E]]("S.smul(v,c(y))")
		scalar := module.SmulIn.Read(data[0]).AsFact()
		leftIn := b.Have(
			"the first scaled class is a class",
			"S.smul(u,c(x))∈S.carrier",
			By(h[2], h[4], h[1].At(x), scalar.At(u, c.Apply(x))))
		rightIn := b.Have(
			"the second scaled class is a class",
			"S.smul(v,c(y))∈S.carrier",
			By(h[3], h[5], h[1].At(y), scalar.At(v, c.Apply(y))))
		sum := b.TermAs[Set[E]]("S.add(S.smul(u,c(x)),S.smul(v,c(y)))")
		sumIn := b.Have(
			"the sum of the scaled classes is a class",
			"S.add(S.smul(u,c(x)),S.smul(v,c(y)))∈S.carrier",
			By(leftIn, rightIn, groupData[1].At(left, right)))
		readSum := b.Have(
			"the identification reads the class combination as the combination of the representative values",
			"f(S.add(S.smul(u,c(x)),S.smul(v,c(y))))=T.add(T.smul(u,g(x)),T.smul(v,g(y)))",
			By(
				Normalized,
				leftIn,
				rightIn,
				h[2],
				h[3],
				h[4],
				h[5],
				h[1].At(x),
				h[1].At(y),
				data[3].At(left, right),
				data[4].At(u, c.Apply(x)),
				data[4].At(v, c.Apply(y))))
		b.Iff()
		b.Forward(
			"a combination of representatives gives the same class as the class combination",
			func(d *Argument, combines Fact) {
				d.Show(
					"the two classes have the same value",
					By(Normalized, combines, h[6], h[7], h[1].At(z), sumIn, readSum, injective.At(c.Apply(z), sum)))
			})
		b.Backward(
			"the class combination gives the representative combination",
			func(d *Argument, equal Fact) {
				d.Show(
					"read the equality of the classes under the identification",
					By(Normalized, equal, h[6], h[7], h[1].At(z), readSum))
			})
	}),
})}

// RepresentativeMapDescends — a map m on representatives into a module T
// identified with L by an isomorphism, which on every class of S reads, at
// each representative, the value of a linear map h, descends to the classes:
// taking a class to the union of the images of its members is linear, and is
// m at each member and h after the identification.
var RepresentativeMapDescends = representativeMapDescendsThm{family.Add(registry.ProofEntry{
	Name: "RepresentativeMapDescends",
	Key:  "prop_55e435dbb56c33da",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀S:module_ops(B,set(D)). " +
			"∀T:module_ops(B,set(E)). " +
			"∀L:module_ops(B,H). " +
			"∀m:(D→set(E)). " +
			"∀read:(set(E)→H). " +
			"∀h:(set(D)→H).",
		Hypotheses: []string{
			"module_isomorphism(R,T,L,read)", "module_homomorphism(R,S,L,h)",
			"∀γ:set(D). γ∈S.carrier ⇒ ∃x:D. x∈γ",
			"∀γ:set(D). ∀x:D. γ∈S.carrier ∧ x∈γ ⇒ m(x)∈T.carrier ∧ read(m(x))=h(γ)",
		},
		Conclusion: "module_homomorphism(R,S,T,«mapped») ∧ " +
			"(∀γ:set(D). ∀x:D. γ∈S.carrier ∧ x∈γ ⇒ «mapped»(γ)=m(x) ∧ read(«mapped»(γ))=h(γ))",
		Abbrev: Abbrev{
			{Name: "mapped", Text: "λγ:set(D). ⋃{m(x):set(E) | x:D | x∈γ}"},
			{Name: "throughInverse", Text: "λγ:set(D). inverse_on(T.carrier,read,h(γ))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		S *Expr[ModuleOps[B, Set[D]]],
		T *Expr[ModuleOps[B, Set[E]]],
		L *Expr[ModuleOps[B, H]],
		m *Arrow[D, Set[E]],
		read *Arrow[Set[E], H],
		h *Arrow[Set[D], H],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the target identification",
			"the map into the identified target",
			"nonempty classes",
			"the representative formula")
		injective := b.Have(
			"the target identification is injective on its carrier",
			"injective_on(T.carrier,read)",
			By(facts[0], ModuleIsomorphismDef.At(R, T, L, read)))
		injection := b.Unfolded(injective, functions.InjectiveOnDef)
		values := b.Have(
			"one representative gives the value of the union",
			"∀γ:set(D). ∀x:D. γ∈S.carrier ∧ x∈γ ⇒ «mapped»(γ)=m(x) ∧ read(«mapped»(γ))=h(γ)",
			Derive(func(c *Argument) {
				gamma, x := c.FixAs[Set[D]]("γ"), c.FixAs[D]("x")
				input := c.Conjuncts(
					c.Assume(),
					"the carrier class",
					"the chosen representative")
				chosen := c.Have(
					"the chosen output class represents the target value",
					"m(x)∈T.carrier ∧ read(m(x))=h(γ)",
					By(input[0], input[1], facts[3].At(gamma, x)))
				unique := c.Have(
					"all representatives give the same output class",
					"∀y:D. y∈γ ⇒ m(y)=m(x)",
					Derive(func(d *Argument) {
						y := d.FixAs[D]("y")
						other := d.Have(
							"the other output class represents the same target value",
							"m(y)∈T.carrier ∧ read(m(y))=h(γ)",
							By(d.Assume(), input[0], facts[3].At(gamma, y)))
						d.Show(
							"injectivity identifies the classes",
							By(Normalized, chosen, other, injection.At(m.Apply(y), m.Apply(x))))
					}))
				single := c.Have(
					"the image of the representatives is a singleton",
					"{m(y):set(E) | y:D | y∈γ}={m(x)}",
					BySets(input[1], unique))
				union := c.Have(
					"the union of the image gives the unique class",
					"«mapped»(γ)=m(x)",
					By(single, set_algebra.UnionsSing.At(m.Apply(x))))
				c.Show(
					"the union is the chosen output and reads the specified value",
					By(chosen, union))
			}))
		inverse := b.Have(
			"the inverse of the target identification is linear",
			"module_homomorphism(R,L,T,inverse_on(T.carrier,read))",
			By(
				facts[0],
				IsomorphismInverse.At(R, T, L, read),
				ModuleIsomorphismDef.At(R, L, T, b.TermAs[Fun[H, Set[E]]]("inverse_on(T.carrier,read)"))))
		through := b.Have(
			"the target value followed by its inverse is a linear map",
			"module_homomorphism(R,S,T,«throughInverse»)",
			By(
				facts[1],
				inverse,
				HomCompose.At(R, S, L, T, h, b.TermAs[Fun[H, Set[E]]]("inverse_on(T.carrier,read)")),
				functions.ComposeApply))
		agree := b.Have(
			"the representative union agrees with the inverse formula on the carrier",
			"∀γ:set(D). γ∈S.carrier ⇒ «mapped»(γ)=«throughInverse»(γ)",
			Derive(func(c *Argument) {
				gamma := c.FixAs[Set[D]]("γ")
				in := c.Assume()
				x, exists := c.ObtainAs[D](
					"the carrier class has a representative",
					"∃x:D. x∈γ",
					By(in, facts[2].At(gamma)))
				chosen := c.Have(
					"the representative gives its output in the identified carrier",
					"m(x)∈T.carrier ∧ read(m(x))=h(γ)",
					By(in, exists, facts[3].At(gamma, x)))
				left := c.Have(
					"the inverse recovers this class from its value",
					"inverse_on(T.carrier,read,read(m(x)))=m(x)",
					By(
						injective,
						chosen,
						functions.InverseOnLeft.At(c.TermAs[Set[Set[E]]]("T.carrier"), read, m.Apply(x))))
				c.Show(
					"both maps therefore take the same value",
					By(in, exists, chosen, left, values.At(gamma, x)))
			}))
		linear := b.Have(
			"the representative union is a linear map",
			"module_homomorphism(R,S,T,«mapped»)",
			By(
				through,
				agree,
				HomCongruence.At(
					R,
					S,
					T,
					b.TermAs[Fun[Set[D], Set[E]]]("«throughInverse»"),
					b.TermAs[Fun[Set[D], Set[E]]]("«mapped»"))))
		b.Show(
			"representative classes give a well-defined linear map",
			By(linear, values))
	}),
})}
