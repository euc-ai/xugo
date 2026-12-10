// Modules carried across bijections: a short exact row of modules read
// through three commuting isomorphisms, the module laws carried back along an
// injective map onto a module, and the module of classes of a relation that
// records linear combinations of values.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ShortExactIsomorphism — a row of homomorphisms that three commuting
// isomorphisms carry onto a short exact row is short exact: exactness in the
// middle is ExactAtIsomorphism, injectivity is read through the left square
// and surjectivity through the right one.
var ShortExactIsomorphism = shortExactIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "ShortExactIsomorphism",
	Key:  "prop_d79d8f45fa4a38d4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M₁:module_ops(A, B). " +
			"∀M₂:module_ops(A, C). " +
			"∀M₃:module_ops(A, D). " +
			"∀N₁:module_ops(A, E). " +
			"∀N₂:module_ops(A, F). " +
			"∀N₃:module_ops(A, G). " +
			"∀f:(B → C). " +
			"∀g:(C → D). " +
			"∀f':(E → F). " +
			"∀g':(F → G). " +
			"∀u:(B → E). " +
			"∀v:(C → F). " +
			"∀w:(D → G).",
		Hypotheses: []string{
			"module_homomorphism(R, M₁, M₂, f)",
			"module_homomorphism(R, M₂, M₃, g)",
			"short_exact_modules(R, N₁, N₂, N₃, f', g')",
			"module_isomorphism(R, M₁, N₁, u)",
			"module_isomorphism(R, M₂, N₂, v)",
			"module_isomorphism(R, M₃, N₃, w)",
			"∀x:B. x ∈ M₁.carrier ⇒ v(f(x)) = f'(u(x))",
			"∀x:C. x ∈ M₂.carrier ⇒ w(g(x)) = g'(v(x))",
		},
		Conclusion: "short_exact_modules(R, M₁, M₂, M₃, f, g)",
	}, func(a *Argument, R *Expr[RingOps[A]],
		M1 *Expr[ModuleOps[A, B]], M2 *Expr[ModuleOps[A, C]], M3 *Expr[ModuleOps[A, D]],
		N1 *Expr[ModuleOps[A, E]], N2 *Expr[ModuleOps[A, F]], N3 *Expr[ModuleOps[A, G]],
		f *Arrow[B, C], g *Arrow[C, D], f_ *Arrow[E, F], g_ *Arrow[F, G],
		u *Arrow[B, E], v *Arrow[C, F], w *Arrow[D, G], given Fact) {
		h := a.Conjuncts(
			given,
			"f is linear",
			"g is linear",
			"the bottom row is short exact",
			"u is an isomorphism",
			"v is an isomorphism",
			"w is an isomorphism",
			"the left square",
			"the right square")
		bottom := a.Conjuncts(
			a.Unfolded(h[2], ShortExactModules),
			"f' is linear",
			"g' is linear",
			"f' is injective",
			"the bottom row is exact",
			"g' is onto")
		uParts := a.Conjuncts(
			a.Unfolded(h[3], ModuleIsomorphismDef),
			"u is linear",
			"u is injective",
			"u is onto")
		vParts := a.Conjuncts(
			a.Unfolded(h[4], ModuleIsomorphismDef),
			"v is linear",
			"v is injective",
			"v is onto")
		wParts := a.Conjuncts(
			a.Unfolded(h[5], ModuleIsomorphismDef),
			"w is linear",
			"w is injective",
			"w is onto")
		exact := a.Have(
			"the top row is exact in the middle",
			"exact_at(M₃.zero, M₁.carrier, M₂.carrier, f, g)",
			By(
				h[0],
				h[1],
				bottom[0],
				bottom[1],
				bottom[3],
				h[3],
				h[4],
				h[5],
				h[6],
				h[7],
				ExactAtIsomorphism.At(R, M1, M2, M3, N1, N2, N3, f, g, f_, g_, u, v, w)))
		injective := a.Have(
			"f is injective, read through the left square",
			"injective_on(M₁.carrier, f)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				x, y := b.FixAs[B]("x"), b.FixAs[B]("y")
				hyp := b.Assume()
				images := b.Have(
					"u carries x and y into N₁",
					"u(x) ∈ N₁.carrier ∧ u(y) ∈ N₁.carrier",
					By(hyp, HomIn.Read(uParts[0]).AsFact().At(x), HomIn.Read(uParts[0]).AsFact().At(y)))
				bottomEquality := b.Have(
					"f' takes u(x) and u(y) to one element",
					"f'(u(x)) = f'(u(y))",
					By(hyp, h[6].At(x), h[6].At(y)))
				same := b.Have(
					"f' is injective, so u(x) = u(y)",
					"u(x) = u(y)",
					By(
						images,
						bottomEquality,
						bottom[2],
						functions.InjectiveOnDef.At(b.TermAs[Set[E]]("N₁.carrier"), f_)))
				b.Show(
					"u is injective, so x = y",
					By(hyp, same, uParts[1], functions.InjectiveOnDef.At(b.TermAs[Set[B]]("M₁.carrier"), u)))
			}))
		onto := a.Have(
			"g is onto, read through the right square",
			"image(g, M₂.carrier) = M₃.carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				y := b.FixAs[D]("y")
				b.Iff()
				b.Forward(
					"an image of g lies in M₃",
					func(c *Argument, in Fact) {
						c.Show(
							"g is linear",
							BySets(in, HomIn.Read(h[1])))
					})
				b.Backward(
					"an element of M₃ lifts through g' and back through v",
					func(c *Argument, in Fact) {
						image := c.Have(
							"w(y) lies in N₃",
							"w(y) ∈ N₃.carrier",
							By(in, HomIn.Read(wParts[0]).AsFact().At(y)))
						z, pre := c.ObtainAs[F](
							"g' is onto: w(y) = g'(z) for some z in N₂",
							"∃z:F. z ∈ N₂.carrier ∧ g'(z) = w(y)",
							BySets(image, bottom[4], set_basic.InImage.At(g_, c.TermAs[Set[F]]("N₂.carrier"), w.Apply(y))))
						x, back := c.ObtainAs[C](
							"v is onto: z = v(x) for some x in M₂",
							"∃x:C. x ∈ M₂.carrier ∧ v(x) = z",
							BySets(pre, vParts[2], set_basic.InImage.At(v, c.TermAs[Set[C]]("M₂.carrier"), z)))
						mapped := c.Have(
							"g(x) lies in M₃",
							"g(x) ∈ M₃.carrier",
							By(back, HomIn.Read(h[1]).AsFact().At(x)))
						equal := c.Have(
							"the right square gives w(g(x)) = w(y)",
							"w(g(x)) = w(y)",
							By(Normalized, pre, back, h[7].At(x)))
						recovered := c.Have(
							"w is injective, so g(x) = y",
							"g(x) = y",
							By(in, mapped, equal, wParts[1], functions.InjectiveOnDef.At(c.TermAs[Set[D]]("M₃.carrier"), w)))
						c.Show(
							"so y is the image of x",
							By(Normalized, back, recovered, set_image.FunInImage.At(g, c.TermAs[Set[C]]("M₂.carrier"), x)))
					})
			}))
		a.Show(
			"linear, injective, exact in the middle and onto: the top row is short exact",
			By(h[0], h[1], exact, injective, onto, ShortExactModules.At(R, M1, M2, M3, f, g)))
	}),
})}

// CokernelAlongIsomorphisms — a homomorphism onto K whose kernel is the image
// of q presents K as the cokernel of q, and isomorphisms α and β that carry d
// to q carry the presentation back: T after α is a homomorphism onto K whose
// kernel is the image of d. The row Y → X → K is exact at X because α, β and
// the identity of K carry it onto the exact row Y' → X' → K
// (ExactAtIsomorphism), and T after α is onto as α is onto X'.
var CokernelAlongIsomorphisms = cokernelAlongIsomorphismsThm{family.Add(registry.ProofEntry{
	Name: "CokernelAlongIsomorphisms",
	Key:  "prop_c2a6162514501f43",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A, B). " +
			"∀X':module_ops(A, C). " +
			"∀Y:module_ops(A, D). " +
			"∀Y':module_ops(A, E). " +
			"∀K:module_ops(A, F). " +
			"∀α:(B → C). " +
			"∀β:(D → E). " +
			"∀d:(D → B). " +
			"∀q:(E → C). " +
			"∀T:(C → F).",
		Hypotheses: []string{
			"module_isomorphism(R, X, X', α)",
			"module_isomorphism(R, Y, Y', β)",
			"module_homomorphism(R, Y, X, d)",
			"module_homomorphism(R, Y', X', q)",
			"∀y:D. y ∈ Y.carrier ⇒ α(d(y)) = q(β(y))",
			"module_homomorphism(R, X', K, T)",
			"image(T, X'.carrier) = K.carrier",
			"group_kernel(K.zero, X'.carrier, T) = image(q, Y'.carrier)",
		},
		Conclusion: "module_homomorphism(R, X, K, T ∘ α) ∧ " +
			"image(T ∘ α, X.carrier) = K.carrier ∧ " +
			"group_kernel(K.zero, X.carrier, T ∘ α) = image(d, Y.carrier)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		X *Expr[ModuleOps[A, B]],
		X_ *Expr[ModuleOps[A, C]],
		Y *Expr[ModuleOps[A, D]],
		Y_ *Expr[ModuleOps[A, E]],
		K *Expr[ModuleOps[A, F]],
		α *Arrow[B, C],
		β *Arrow[D, E],
		d *Arrow[D, B],
		q *Arrow[E, C],
		T *Arrow[C, F],
		αIso, βIso, dLinear, qLinear, square, tLinear, tOnto, tKernel Fact,
	) {
		αParts := a.Conjuncts(
			a.Unfolded(αIso, ModuleIsomorphismDef),
			"α is linear",
			"one-to-one",
			"and onto X'")
		linear := a.Have(
			"T after α is linear, a composite of homomorphisms",
			"module_homomorphism(R, X, K, T ∘ α)",
			By(αParts[0], tLinear, HomCompose.At(R, X, X_, K, α, T)))
		right := a.Have(
			"the identity of K commutes with T after α",
			"∀x:B. x ∈ X.carrier ⇒ identity_map((T ∘ α)(x)) = T(α(x))",
			By(functions.IdentityApply, functions.ComposeApply))
		below := a.Have(
			"the row Y' → X' → K is exact at X', the kernel of T being the image of q",
			"exact_at(K.zero, Y'.carrier, X'.carrier, q, T)",
			By(tKernel, ExactAtDef))
		above := a.Have(
			"so the row Y → X → K is exact at X, carried onto that row by β, α and the identity of K",
			"exact_at(K.zero, Y.carrier, X.carrier, d, T ∘ α)",
			By(
				dLinear,
				linear,
				qLinear,
				tLinear,
				βIso,
				αIso,
				HomTarget.Read(tLinear),
				IsomorphismIdentity.At(R, K),
				square,
				right,
				below,
				ExactAtIsomorphism.At(
					R,
					Y,
					X,
					K,
					Y_,
					X_,
					K,
					d,
					a.TermAs[Fun[B, F]]("T ∘ α"),
					q,
					T,
					β,
					α,
					a.TermAs[Fun[F, F]]("identity_map"))))
		a.Show(
			"so its kernel is the image of d, and it is onto: α is onto X', T onto K",
			By(
				linear,
				above,
				ExactAtDef,
				αParts[2],
				tOnto,
				set_image.ImageCompose.At(T, α, a.TermAs[Set[B]]("X.carrier"))))
	}),
})}

// TransportedModuleIsomorphism — a map onto a module that is injective on a
// module record's carrier and carries its zero, sums, negatives and scalar
// multiples to those of the module is an isomorphism: the module laws come
// back through the injective map.
var TransportedModuleIsomorphism = transportedModuleIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "TransportedModuleIsomorphism",
	Key:  "prop_1357844571437647",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀S:module_ops(B,E). ∀T:module_ops(B,D). ∀f:(E→D).",
		Hypotheses: []string{
			"module_on(R,T)",
			"injective_on(S.carrier,f)",
			"image(f,S.carrier)=T.carrier",
			"∀x:E. x∈S.carrier ⇒ f(x)∈T.carrier",
			"S.zero∈S.carrier ∧ f(S.zero)=T.zero",
			"∀x y:E. x∈S.carrier ∧ y∈S.carrier ⇒ S.add(x,y)∈S.carrier ∧ f(S.add(x,y))=T.add(f(x),f(y))",
			"∀x:E. x∈S.carrier ⇒ S.neg(x)∈S.carrier ∧ f(S.neg(x))=T.neg(f(x))",
			"∀a:B. ∀x:E. a∈R.carrier ∧ x∈S.carrier ⇒ S.smul(a,x)∈S.carrier ∧ f(S.smul(a,x))=T.smul(a,f(x))",
		},
		Conclusion: "module_isomorphism(R,S,T,f)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		S *Expr[ModuleOps[B, E]],
		T *Expr[ModuleOps[B, D]],
		f *Arrow[E, D],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the target module",
			"injectivity on the source carrier",
			"the image is the target carrier",
			"the carrier map",
			"the source zero",
			"the image of zero",
			"the sum correspondence",
			"the negative correspondence",
			"the scalar correspondence")
		zero := b.Have(
			"the zero correspondence",
			"S.zero∈S.carrier ∧ f(S.zero)=T.zero",
			By(facts[4], facts[5]))
		h := []Fact{facts[0], facts[1], facts[2], facts[3], zero, facts[6], facts[7], facts[8]}
		ring := module.RingOn.Read(h[0]).AsFact()
		targetAdd := b.Conjuncts(
			b.Simplified(
				module.AddGroupOn.Read(h[0]).AsFact(),
				Fwd(group.GroupOn),
				Fwd(module_record.ModuleAdditiveGroupDef)),
			"target zero",
			"target sum closure",
			"target negative closure",
			"target associativity",
			"target left zero",
			"target left inverse")
		inj := b.Unfolded(h[1], functions.InjectiveOnDef)
		groupOnSource := b.Have(
			"the additive group laws transport across the carrier map",
			"group_on(module_additive_group(S))",
			Simp(Fwd(group.GroupOn), Fwd(module_record.ModuleAdditiveGroupDef)),
			SplitConjAll(
				Case(
					"the source zero belongs to the carrier",
					By(h[4])),
				Case(
					"addition preserves the source carrier",
					By(h[5])),
				Case(
					"opposition preserves the source carrier",
					By(h[6])),
				Case(
					"associativity comes from the target law",
					Derive(func(c *Argument) {
						x, y, z := c.FixAs[E]("x"), c.FixAs[E]("y"), c.FixAs[E]("z")
						carriers := c.Assume()
						xy, yz := c.TermAs[E]("S.add(x,y)"), c.TermAs[E]("S.add(y,z)")
						left, right := c.TermAs[E]("S.add(x,S.add(y,z))"), c.TermAs[E]("S.add(S.add(x,y),z)")
						c.Show(
							"the two iterated sums have equal images",
							By(
								Normalized,
								carriers,
								h[3].At(x),
								h[3].At(y),
								h[3].At(z),
								h[5].At(x, y),
								h[5].At(y, z),
								h[5].At(x, yz),
								h[5].At(xy, z),
								targetAdd[3].At(f.Apply(x), f.Apply(y), f.Apply(z)),
								inj.At(left, right)))
					})),
				Case(
					"the left zero law comes from the target law",
					Derive(func(c *Argument) {
						x := c.FixAs[E]("x")
						c.Show(
							"the two sections have the same image",
							By(
								Normalized,
								c.Assume(),
								h[3].At(x),
								h[4],
								h[5].At(c.TermAs[E]("S.zero"), x),
								targetAdd[4].At(f.Apply(x)),
								inj.At(c.TermAs[E]("S.add(S.zero,x)"), x)))
					})),
				Case(
					"the left inverse law comes from the target law",
					Derive(func(c *Argument) {
						x := c.FixAs[E]("x")
						c.Show(
							"adding the negative maps to the target zero",
							By(
								Normalized,
								c.Assume(),
								h[3].At(x),
								h[4],
								h[6].At(x),
								h[5].At(c.TermAs[E]("S.neg(x)"), x),
								targetAdd[5].At(f.Apply(x)),
								inj.At(c.TermAs[E]("S.add(S.neg(x),x)"), c.TermAs[E]("S.zero"))))
					})),
			))
		source := b.Have(
			"the corresponding operations make the source a module",
			"module_on(R,S)",
			module.ModuleOn.Intro(
				Case(
					"the scalars form the same ring",
					By(ring)),
				Case(
					"the transport gives an additive group",
					By(groupOnSource)),
				Case(
					"the sum images agree in both orders",
					Derive(func(c *Argument) {
						x, y := c.FixAs[E]("x"), c.FixAs[E]("y")
						c.Show(
							"use commutativity in the target",
							By(
								Normalized,
								c.Assume(),
								h[3].At(x),
								h[3].At(y),
								h[5].At(x, y),
								h[5].At(y, x),
								module.AddComm.Read(h[0]).AsFact().At(f.Apply(x), f.Apply(y)),
								inj.At(c.TermAs[E]("S.add(x,y)"), c.TermAs[E]("S.add(y,x)"))))
					})),
				Case(
					"scaling preserves the carrier",
					By(h[7])),
				Case(
					"scaling distributes over vector addition",
					Derive(func(c *Argument) {
						a := c.FixAs[B]("a")
						x, y := c.FixAs[E]("x"), c.FixAs[E]("y")
						sum := c.TermAs[E]("S.add(x,y)")
						ax, ay := c.TermAs[E]("S.smul(a,x)"), c.TermAs[E]("S.smul(a,y)")
						c.Show(
							"use vector distributivity in the target",
							By(
								Normalized,
								c.Assume(),
								h[3].At(x),
								h[3].At(y),
								h[5].At(x, y),
								h[7].At(a, x),
								h[7].At(a, y),
								h[7].At(a, sum),
								h[5].At(ax, ay),
								module.SmulAddLeft.Read(h[0]).AsFact().At(a, f.Apply(x), f.Apply(y)),
								inj.At(c.TermAs[E]("S.smul(a,S.add(x,y))"), c.TermAs[E]("S.add(S.smul(a,x),S.smul(a,y))"))))
					})),
				Case(
					"scaling distributes over scalar addition",
					Derive(func(c *Argument) {
						a, b := c.FixAs[B]("a"), c.FixAs[B]("b")
						x := c.FixAs[E]("x")
						ax, bx := c.TermAs[E]("S.smul(a,x)"), c.TermAs[E]("S.smul(b,x)")
						c.Show(
							"use scalar distributivity in the target",
							By(
								Normalized,
								c.Assume(),
								h[3].At(x),
								comm_ring.AddIn.Read(ring).AsFact().At(a, b),
								h[7].At(a, x),
								h[7].At(b, x),
								h[7].At(c.TermAs[B]("R.add(a,b)"), x),
								h[5].At(ax, bx),
								module.SmulAddRight.Read(h[0]).AsFact().At(a, b, f.Apply(x)),
								inj.At(c.TermAs[E]("S.smul(R.add(a,b),x)"), c.TermAs[E]("S.add(S.smul(a,x),S.smul(b,x))"))))
					})),
				Case(
					"successive scalings agree with multiplication of the scalars",
					Derive(func(c *Argument) {
						a, b := c.FixAs[B]("a"), c.FixAs[B]("b")
						x := c.FixAs[E]("x")
						bx := c.TermAs[E]("S.smul(b,x)")
						c.Show(
							"use the scaling composition in the target",
							By(
								Normalized,
								c.Assume(),
								h[3].At(x),
								comm_ring.MulIn.Read(ring).AsFact().At(a, b),
								h[7].At(b, x),
								h[7].At(a, bx),
								h[7].At(c.TermAs[B]("R.mul(a,b)"), x),
								module.SmulMul.Read(h[0]).AsFact().At(a, b, f.Apply(x)),
								inj.At(c.TermAs[E]("S.smul(R.mul(a,b),x)"), c.TermAs[E]("S.smul(a,S.smul(b,x))"))))
					})),
				Case(
					"the scalar one fixes each vector",
					Derive(func(c *Argument) {
						x := c.FixAs[E]("x")
						c.Show(
							"scaling by one fixes the target vector",
							By(
								Normalized,
								c.Assume(),
								h[3].At(x),
								comm_ring.OneIn.Read(ring),
								h[7].At(c.TermAs[B]("R.one"), x),
								module.SmulOne.Read(h[0]).AsFact().At(f.Apply(x)),
								inj.At(c.TermAs[E]("S.smul(R.one,x)"), x)))
					})),
			))
		linear := b.Have(
			"the transported carrier map is linear",
			"module_homomorphism(R,S,T,f)",
			ModuleHomomorphismDef.Intro(
				Case(
					"the source is a module",
					By(source)),
				Case(
					"the target is a module",
					By(h[0])),
				Case(
					"the map takes vectors to vectors",
					By(h[3])),
				Case(
					"the map preserves addition",
					By(h[5])),
				Case(
					"the map preserves scaling",
					By(h[7])),
			))
		b.Show(
			"the map is a bijective module homomorphism",
			By(linear, h[1], h[2], ModuleIsomorphismDef.At(R, S, T, f)))
	}),
})}

// CombinationClassModule — when a relation K on representatives with values
// in a module T holds of (u, x, v, y, z) exactly when the value of z is u times
// that of x plus v times that of y, its classes, with sums, negatives and
// scalar multiples taken through K, form a module that reading a class's value
// maps isomorphically onto T.
var CombinationClassModule = combinationClassModuleThm{family.Add(registry.ProofEntry{
	Name: "CombinationClassModule",
	Key:  "prop_a8903db554900d4d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:module_ops(B,D). " +
			"∀V:set(E). " +
			"∀g:(E→D). " +
			"∀K:(B→E→B→E→E→bool). " +
			"∀f:(set(E)→D).",
		Hypotheses: []string{
			"module_on(R,T)",
			"image(g,V)=T.carrier",
			"∀u v:B. ∀x y z:E. " +
				"    u∈R.carrier ∧ v∈R.carrier ∧ x∈V ∧ y∈V ∧ z∈V ⇒ " +
				"    (K(u,x,v,y,z) ⇔ g(z)=T.add(T.smul(u,g(x)),T.smul(v,g(y))))",
			"∀x:E. x∈V ⇒ f(«valueFiber»(g(x)))=g(x)",
		},
		Conclusion: "module_isomorphism(R,«classModule»,T,f)",
		Abbrev: Abbrev{
			{Name: "valueFiber", Text: "λa:D. {w:E | w∈V ∧ g(w)=a}"},
			{Name: "valueClass", Text: "λx:E. {w:E | w∈V ∧ K(R.one,x,R.zero,x,w)}"},
			{Name: "classSum", Text: "λσ:set(E). λτ:set(E). " +
				"    {w:E | w∈V ∧ (∃x y:E. x∈σ ∧ y∈τ ∧ K(R.one,x,R.one,y,w))}"},
			{Name: "classZero", Text: "{w:E | w∈V ∧ K(R.zero,w,R.zero,w,w)}"},
			{Name: "classNeg", Text: "λσ:set(E). {w:E | w∈V ∧ (∃x:E. x∈σ ∧ K(R.neg(R.one),x,R.zero,x,w))}"},
			{Name: "classSmul", Text: "λr:B. λσ:set(E). {w:E | w∈V ∧ (∃x:E. x∈σ ∧ K(r,x,R.zero,x,w))}"},
			{Name: "classCarrier", Text: "{«valueClass»(x):set(E) | x:E | x∈V}"},
			{Name: "classModule", Text: "mk_module( " +
				"    «classSum»,«classZero»,«classNeg»,«classSmul»,«classCarrier»)"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], T *Expr[ModuleOps[B, D]], V *Expr[Set[E]], g *Arrow[E, D],
		_ *Expr[Fun[B, Fun[E, Fun[B, Fun[E, Fun[E, Bool]]]]]], f *Arrow[Set[E], D], given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the module of values",
			"the representatives cover the carrier",
			"the combination law",
			"the map reads fibers")
		ring := module.RingOn.Read(h[0]).AsFact()
		targetGroup := b.Conjuncts(
			b.Simplified(
				module.AddGroupOn.Read(h[0]).AsFact(),
				Fwd(group.GroupOn),
				Fwd(module_record.ModuleAdditiveGroupDef)),
			"zero in the value carrier",
			"sums in the value carrier",
			"opposites in the value carrier",
			"associativity of values",
			"left zero law",
			"left inverse law")
		one := b.TermAs[B]("R.one")
		zero := b.TermAs[B]("R.zero")
		negOne := b.TermAs[B]("R.neg(R.one)")
		oneIn := comm_ring.OneIn.Read(ring).AsFact()
		zeroIn := comm_ring.ZeroIn.Read(ring).AsFact()
		minusOneIn := b.Have(
			"negative one is a scalar",
			"R.neg(R.one)∈R.carrier",
			By(oneIn, comm_ring.NegIn.Read(ring).AsFact().At(one)))
		rightZero := b.Have(
			"zero is a right additive identity for the values",
			"∀a:D. a∈T.carrier ⇒ T.add(a,T.zero)=a",
			Derive(func(c *Argument) {
				a := c.FixAs[D]("a")
				in := c.Assume()
				c.Show(
					"commute the summands and use the left zero law",
					By(
						Normalized,
						in,
						targetGroup[0],
						targetGroup[4].At(a),
						module.AddComm.Read(h[0]).AsFact().At(a, c.TermAs[D]("T.zero"))))
			}))
		imageIn := b.Have(
			"every representative has a value in the target carrier",
			"∀x:E. x∈V ⇒ g(x)∈T.carrier",
			Derive(func(c *Argument) {
				x := c.FixAs[E]("x")
				c.Show(
					"the representative maps to the image carrier",
					By(c.Assume(), h[1], set_image.FunInImage.At(g, V, x)))
			}))
		unitLaw := module.SmulOne.Read(h[0]).AsFact()
		zeroLaw := module.ZeroSmul.Read(h[0]).AsFact()
		zeroAdd := b.Have(
			"the sum of two zeros is zero",
			"T.add(T.zero,T.zero)=T.zero",
			By(targetGroup[0], targetGroup[4].At(b.TermAs[D]("T.zero"))))
		classFibers := b.Have(
			"a class is the fiber of the value of its representative",
			"∀x:E. x∈V ⇒ «valueClass»(x)=«valueFiber»(g(x))",
			Derive(func(c *Argument) {
				x := c.FixAs[E]("x")
				in := c.Assume()
				c.Show(
					"the coefficients one and zero preserve the representative value",
					BySets(
						Normalized,
						in,
						oneIn,
						zeroIn,
						imageIn.At(x),
						rightZero.At(g.Apply(x)),
						unitLaw.At(g.Apply(x)),
						zeroLaw.At(g.Apply(x)),
						h[2].At(one, zero, x, x)))
			}))
		classRepresentative := b.Have(
			"every class is the fiber of a value of a representative",
			"∀σ:set(E). σ∈«classCarrier» ⇒ ∃x:E. x∈V ∧ σ=«valueFiber»(g(x))",
			BySets(Normalized, classFibers))
		readClass := b.Have(
			"the value of a class determines its fiber and lies in the target",
			"∀σ:set(E). σ∈«classCarrier» ⇒ f(σ)∈T.carrier ∧ σ=«valueFiber»(f(σ))",
			Derive(func(c *Argument) {
				s := c.FixAs[Set[E]]("σ")
				in := c.Assume()
				x, rep := c.ObtainAs[E](
					"read a representative of the class",
					"∃x:E. x∈V ∧ σ=«valueFiber»(g(x))",
					By(in, classRepresentative.At(s)))
				c.Show(
					"the map reads the value of its fiber",
					By(Normalized, rep, imageIn.At(x), h[3].At(x)))
			}))
		reps := b.Have(
			"each class has members and all its representatives give its value",
			"∀σ:set(E). σ∈«classCarrier» ⇒ (∃x:E. x∈σ) ∧ (∀x:E. x∈σ ⇒ x∈V ∧ g(x)=f(σ))",
			Derive(func(c *Argument) {
				s := c.FixAs[Set[E]]("σ")
				in := c.Assume()
				_, rep := c.ObtainAs[E](
					"choose a representative whose class is σ",
					"∃x:E. x∈V ∧ σ=«valueFiber»(g(x))",
					By(in, classRepresentative.At(s)))
				c.Show(
					"a class is a nonempty fiber",
					BySets(Normalized, in, rep, readClass.At(s)))
			}))
		allValues := b.Have(
			"each target value has a class that maps to it",
			"∀a:D. a∈T.carrier ⇒ «valueFiber»(a)∈«classCarrier» ∧ f(«valueFiber»(a))=a",
			Derive(func(c *Argument) {
				c.FixAs[D]("a")
				in := c.Assume()
				x, rep := c.ObtainAs[E](
					"choose a representative with the given value",
					"∃x:E. x∈V ∧ g(x)=a",
					BySets(in, h[1], set_basic.ImageDef))
				c.Show(
					"the representative class is the desired fiber",
					BySets(Normalized, rep, classFibers.At(x), h[3].At(x)))
			}))
		zeroClass := b.Have(
			"the zero class is the fiber over the zero value",
			"«classZero»=«valueFiber»(T.zero)",
			BySets(Normalized, imageIn, zeroIn, zeroLaw, zeroAdd, h[2].At(zero, zero)))
		sumClass := b.Have(
			"the sum of classes is the fiber of the sum of their values",
			"∀σ τ:set(E). σ∈«classCarrier» ∧ τ∈«classCarrier» ⇒ «classSum»(σ,τ)=«valueFiber»(T.add(f(σ),f(τ)))",
			Derive(func(c *Argument) {
				s, t := c.FixAs[Set[E]]("σ"), c.FixAs[Set[E]]("τ")
				in := c.Assume()
				sr := c.Have(
					"the left class has representatives of its value",
					"(∃x:E. x∈σ) ∧ (∀x:E. x∈σ ⇒ x∈V ∧ g(x)=f(σ))",
					By(in, reps.At(s)))
				tr := c.Have(
					"the right class has representatives of its value",
					"(∃x:E. x∈τ) ∧ (∀x:E. x∈τ ⇒ x∈V ∧ g(x)=f(τ))",
					By(in, reps.At(t)))
				c.Show(
					"the two coefficient-one representative combination reads the sum",
					BySets(Normalized, sr, tr, imageIn, oneIn, unitLaw, h[2].At(one, one)))
			}))
		scaleClass := b.Have(
			"scaling a class is the fiber of the scaled value",
			"∀r:B. ∀σ:set(E). r∈R.carrier ∧ σ∈«classCarrier» ⇒ «classSmul»(r,σ)=«valueFiber»(T.smul(r,f(σ)))",
			Derive(func(c *Argument) {
				r := c.FixAs[B]("r")
				s := c.FixAs[Set[E]]("σ")
				in := c.Assume()
				witnesses := c.Have(
					"the class has representatives of its value",
					"(∃x:E. x∈σ) ∧ (∀x:E. x∈σ ⇒ x∈V ∧ g(x)=f(σ))",
					By(in, reps.At(s)))
				value := c.Have(
					"the value belongs to the target carrier",
					"f(σ)∈T.carrier",
					By(in, readClass.At(s)))
				scaled := c.Have(
					"the scaled value belongs to the carrier",
					"T.smul(r,f(σ))∈T.carrier",
					By(in, value, module.SmulIn.Read(h[0]).AsFact().At(r, f.Apply(s))))
				c.Show(
					"one representative and the zero coefficient give the scaling",
					BySets(
						Normalized,
						witnesses,
						in,
						scaled,
						imageIn,
						zeroIn,
						zeroLaw,
						rightZero.At(c.TermAs[D]("T.smul(r,f(σ))")),
						h[2].At(r, zero)))
			}))
		negClass := b.Have(
			"the opposite class is the fiber of the opposite value",
			"∀σ:set(E). σ∈«classCarrier» ⇒ «classNeg»(σ)=«valueFiber»(T.neg(f(σ)))",
			Derive(func(c *Argument) {
				s := c.FixAs[Set[E]]("σ")
				in := c.Assume()
				target := c.Have(
					"the value of the class is in the target carrier",
					"f(σ)∈T.carrier",
					By(in, readClass.At(s)))
				c.Show(
					"multiplication by negative one gives the opposite value",
					By(
						Normalized,
						in,
						target,
						minusOneIn,
						scaleClass.At(negOne, s),
						module.NegOneSmul.Read(h[0]).AsFact().At(f.Apply(s))))
			}))
		S := b.TermAs[ModuleOps[B, Set[E]]]("«classModule»")
		oneToOne := b.Have(
			"equal values give the same class",
			"injective_on(«classModule».carrier,f)",
			Simp(Fwd(functions.InjectiveOnDef), Fwd(module_record.ModCarrierDef)),
			Derive(func(c *Argument) {
				x, y := c.FixAs[Set[E]]("x"), c.FixAs[Set[E]]("y")
				in := c.Assume()
				sameValue := c.Have(
					"the values of the two classes coincide",
					"f(x)=f(y)",
					By(in))
				sameFiber := c.Have(
					"equal values have the same fiber",
					"«valueFiber»(f(x))=«valueFiber»(f(y))",
					Simp(Fwd(sameValue)),
					Basic())
				c.Show(
					"both classes are that fiber",
					By(in, readClass.At(x), readClass.At(y), sameFiber))
			}))
		onto := b.Have(
			"the values of the classes fill the target carrier",
			"image(f,«classModule».carrier)=T.carrier",
			Simp(Fwd(module_record.ModCarrierDef), Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				c.FixAs[D]("a")
				c.Iff()
				c.Forward(
					"a value in the image is the value of a class",
					func(d *Argument, in Fact) {
						pick, rep := d.ObtainAs[Set[E]](
							"choose a class mapping to a",
							"∃σ:set(E). σ∈«classCarrier» ∧ f(σ)=a",
							BySets(in, set_basic.ImageDef))
						d.Show(
							"the class value lies in the target carrier",
							By(Normalized, rep, readClass.At(pick)))
					})
				c.Backward(
					"a target value has a fiber among the classes",
					func(d *Argument, in Fact) {
						fiber := d.Have(
							"the fiber lies in the source and maps to the given value",
							"«valueFiber»(a)∈«classCarrier» ∧ f(«valueFiber»(a))=a",
							By(in, allValues.At(d.TermAs[D]("a"))))
						d.Show(
							"its value is in the image",
							BySets(Normalized, fiber, set_basic.ImageDef))
					})
			}))
		mapIn := b.Have(
			"the class map lands in the target carrier",
			"∀σ:set(E). σ∈«classModule».carrier ⇒ f(σ)∈T.carrier",
			Simp(Fwd(module_record.ModCarrierDef)),
			By(readClass))
		mapZero := b.Have(
			"the zero class maps to the module zero",
			"«classModule».zero∈«classModule».carrier ∧ f(«classModule».zero)=T.zero",
			Simp(Fwd(module_record.ModCarrierDef), Fwd(module_record.ModZeroDef)),
			By(Normalized, zeroClass, targetGroup[0], allValues.At(b.TermAs[D]("T.zero"))))
		mapAdd := b.Have(
			"addition of classes agrees with addition of their values",
			Statement{
				Binders: "∀σ τ:set(E).",
				Hypotheses: []string{
					"σ ∈ «classModule».carrier",
					"τ ∈ «classModule».carrier",
				},
				Conclusion: "«classModule».add(σ, τ) ∈ «classModule».carrier ∧ " +
					"f(«classModule».add(σ, τ)) = T.add(f(σ), f(τ))",
			},
			Simp(Fwd(module_record.ModCarrierDef), Fwd(module_record.ModAddDef)),
			Derive(func(c *Argument) {
				s, t := c.FixAs[Set[E]]("σ"), c.FixAs[Set[E]]("τ")
				in := c.Assume()
				value := c.Have(
					"the value sum belongs to the target module",
					"T.add(f(σ),f(τ))∈T.carrier",
					By(in, readClass.At(s), readClass.At(t), targetGroup[1].At(f.Apply(s), f.Apply(t))))
				c.Show(
					"the target sum supplies the resulting class and its value",
					By(Normalized, in, value, sumClass.At(s, t), allValues.At(c.TermAs[D]("T.add(f(σ),f(τ))"))))
			}))
		mapNeg := b.Have(
			"opposites of classes agree with opposites of their values",
			Statement{
				Binders: "∀σ:set(E).",
				Hypotheses: []string{
					"σ ∈ «classModule».carrier",
				},
				Conclusion: "«classModule».neg(σ) ∈ «classModule».carrier ∧ f(«classModule».neg(σ)) = T.neg(f(σ))",
			},
			Simp(Fwd(module_record.ModCarrierDef), Fwd(module_record.ModNegDef)),
			Derive(func(c *Argument) {
				s := c.FixAs[Set[E]]("σ")
				in := c.Assume()
				value := c.Have(
					"the opposite value belongs to the target module",
					"T.neg(f(σ))∈T.carrier",
					By(in, readClass.At(s), targetGroup[2].At(f.Apply(s))))
				c.Show(
					"the opposite value supplies its class and image",
					By(Normalized, in, value, negClass.At(s), allValues.At(c.TermAs[D]("T.neg(f(σ))"))))
			}))
		mapSmul := b.Have(
			"scalars act on classes as they act on their values",
			Statement{
				Binders: "∀r:B. ∀σ:set(E).",
				Hypotheses: []string{
					"r ∈ R.carrier",
					"σ ∈ «classModule».carrier",
				},
				Conclusion: "«classModule».smul(r, σ) ∈ «classModule».carrier ∧ " +
					"f(«classModule».smul(r, σ)) = T.smul(r, f(σ))",
			},
			Simp(Fwd(module_record.ModCarrierDef), Fwd(module_record.ModSmulDef)),
			Derive(func(c *Argument) {
				r := c.FixAs[B]("r")
				s := c.FixAs[Set[E]]("σ")
				in := c.Assume()
				value := c.Have(
					"the scaled value belongs to the target module",
					"T.smul(r,f(σ))∈T.carrier",
					By(in, readClass.At(s), module.SmulIn.Read(h[0]).AsFact().At(r, f.Apply(s))))
				c.Show(
					"the scaled value supplies its class and image",
					By(Normalized, in, value, scaleClass.At(r, s), allValues.At(c.TermAs[D]("T.smul(r,f(σ))"))))
			}))
		b.Show(
			"the carrier bijection transports the target module laws",
			By(
				h[0],
				oneToOne,
				onto,
				mapIn,
				mapZero,
				mapAdd,
				mapNeg,
				mapSmul,
				At(TransportedModuleIsomorphism, R, S, T, f)))
	}),
})}
