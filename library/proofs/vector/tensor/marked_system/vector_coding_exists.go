package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// VectorCodingExists encodes all vectors of a given length over a finite field
// by elements of a finite abelian group. Take one copy of the additive group
// per coordinate and extend the projection tuple by zero.
var VectorCodingExists = vectorCodingExistsThm{family.Add(registry.ProofEntry{
	Name: "VectorCodingExists",
	Key:  "prop_3b37f130dae66226",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(num). ∀N:num.",
		Hypotheses: []string{
			"finite(F.carrier)",
		},
		Conclusion: "∃X:group_ops(num). ∃ψ:(num → num → num). " +
			"    vector_coding(F, N, X, ψ) ∧ finite(X.carrier)",
		Abbrev: Abbrev{
			{Name: "coordinates", Text: "{i:num | i < N}"},
			{Name: "additive", Text: "additive_group(field_ring(F))"},
		},
	}, func(a *Argument, F field.FieldFact[on.F], N *Expr[Nat], finiteF Fact) {
		ring := field.RingOn.Read(F)
		X, _, product := a.Obtain2As[GroupOps[Nat], Fun2[Nat, Nat, Nat]](
			"Take the product of the additive groups at the first N coordinates",
			"∃X:group_ops(num). ∃d:(num → num → num). "+
				"    abelian_group_on(X) ∧ "+
				"    finite(X.carrier) ∧ "+
				"    (∀i:num. i < N ⇒ group_homomorphism(X, «additive», λx:num. d(x, i))) ∧ "+
				"    (∀x y:num. x ∈ X.carrier ∧ y ∈ X.carrier ∧ (∀i:num. i < N ⇒ d(x, i) = d(y, i)) ⇒ x = y) ∧ "+
				"    (∀v:(num → num). "+
				"        (∀i:num. i < N ⇒ v(i) ∈ F.carrier) ⇒ "+
				"        ∃x:num. x ∈ X.carrier ∧ (∀i:num. i < N ⇒ d(x, i) = v(i)))",
			BySets(
				finiteF,
				num_segment.FiniteBelowStrict.At(N),
				comm_ring.AddGroupOn.Read(ring),
				group_homomorphism.FiniteProductGroup.At(
					a.TermAs[Set[Nat]]("«coordinates»"),
					a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. «additive»"))))
		parts := a.Conjuncts(
			product,
			"The product is abelian",
			"The carrier is finite",
			"Each projection is a homomorphism",
			"The projections separate points",
			"Every tuple of coefficients has a code")
		projections, separate, realize := parts[2], parts[3], parts[4]
		a.Take(X)
		a.Take(a.TermAs[Fun2[Nat, Nat, Nat]]("λx i:num. COND(i < N, d(x, i), F.zero)"))
		a.Show(
			"Padding the coordinates by zero gives a bijection that preserves addition",
			Unfold(VectorCodingDef),
			SplitConjAll(
				Case(
					"The codes form an abelian group",
					By(parts[0])),
				Case(
					"Each code decodes to a vector of length N",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]()
						code := b.MemberOf[on.Any](x, b.Assume())
						b.Show(
							"Read the coordinates on the two sides of the cutoff",
							SplitConj(
								Case(
									"Each projection takes its values in the field",
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]()
										inside := c.Assume()
										c.Show(
											"Read the image of this code in the chosen factor",
											By(inside, group_homomorphism.MapIn.Read(projections.At(i)).At(code)))
									})),
								Case(
									"The remaining entries vanish",
									By(nat_order.NotLessThan))))
					})),
				Case(
					"Every vector with zero tail is attained",
					Derive(func(b *Argument) {
						v := b.FixAs[Fun[Nat, Nat]]("v")
						vector := b.Assume()
						x, matching := b.ObtainAs[Nat](
							"Choose the code of the first N entries",
							"∃x:num. x ∈ X.carrier ∧ (∀i:num. i < N ⇒ d(x, i) = v(i))",
							By(vector, realize.At(v)))
						b.Take(x)
						b.Show(
							"The entries already agree below N and both tails vanish",
							By(vector, matching, nat_order.NotLessThan))
					})),
				Case(
					"Agreement of padded vectors implies agreement of all projections",
					Derive(func(b *Argument) {
						x, y := b.FixAs[Nat](), b.FixAs[Nat]()
						equal := b.Assume()
						b.Show(
							"The projections determine the code",
							By(Normalized, equal, separate.At(x, y)))
					})),
				Case(
					"Addition is preserved at every coordinate",
					Derive(func(b *Argument) {
						x, y := b.FixAs[Nat](), b.FixAs[Nat]()
						codes := b.Assume()
						b.Do(Funext())
						i := b.FixAs[Nat]("i")
						b.Cases(b.TermAs[Bool]("i < N"))
						b.When(
							"Below N the coordinate is a projection",
							func(c *Argument, inside Fact) {
								c.Show(
									"Project the product to the sum in the field",
									By(inside, codes, group_homomorphism.MapMul.Read(projections.At(i)).AsFact().At(x, y)))
							})
						b.Otherwise(
							"Beyond the cutoff all three entries vanish",
							func(c *Argument, outside Fact) {
								zero := c.MemberOf[on.F](c.TermAs[Nat]("F.zero"), comm_ring.ZeroIn.Read(ring))
								c.Show(
									"Adding zero to itself leaves zero",
									By(outside, comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)).At(zero)))
							})
					})),
				Case(
					"The product has finitely many codes",
					By(parts[1]))))
	}),
})}

// VectorCodingMap assembles the given coordinate homomorphisms into a map
// to the code group. Choose the code of each padded tuple. To compare
// products it suffices to check the first L coordinates, since every
// element of the code group has zero tail.
var VectorCodingMap = vectorCodingMapThm{family.Add(registry.ProofEntry{
	Name: "VectorCodingMap",
	Key:  "prop_279b746c136aa178",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(num). ∀L:num. ∀X Y:group_ops(num). ∀ψ h:(num → num → num).",
		Hypotheses: []string{
			"vector_coding(F, L, Y, ψ)",
			"group_on(X)",
			"∀i:num. i < L ⇒ group_homomorphism(X, «additive», h(i))",
		},
		Conclusion: "∃φ:(num → num). " +
			"    group_homomorphism(X, Y, φ) ∧ (∀x i:num. x ∈ X.carrier ∧ i < L ⇒ ψ(φ(x), i) = h(i, x))",
		Abbrev: Abbrev{
			{Name: "additive", Text: "additive_group(field_ring(F))"},
		},
	}, func(
		a *Argument,
		F *Expr[FieldOps[Nat]],
		L *Expr[Nat],
		X, Y *Expr[GroupOps[Nat]],
		ψ, h *Arrow2[Nat, Nat, Nat],
		coding, source, maps Fact,
	) {
		code := readVectorCoding(a, coding)
		target := abelian_group.GroupOn.Read(code.group)
		pointwise := a.Have(
			"Each input gives a tuple with a code in Y",
			"∀x:num. x ∈ X.carrier ⇒ ∃y:num. y ∈ Y.carrier ∧ (∀i:num. i < L ⇒ ψ(y, i) = h(i, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				input := b.MemberOf[on.Any](x, b.Assume())
				v, tuple := b.LetAs[Fun[Nat, Nat]]("v", "λi:num. COND(i < L, h(i, x), F.zero)")
				padded := b.Have(
					"The padded tuple is a vector of length L",
					"(∀i:num. i < L ⇒ v(i) ∈ F.carrier) ∧ (∀i:num. L ≤ i ⇒ v(i) = F.zero)",
					SplitConj(
						Case(
							"Each homomorphism takes values in the field",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]()
								inside := c.Assume()
								c.Show(
									"Read the image of x under the ith map",
									By(inside, tuple, group_homomorphism.MapIn.Read(maps.At(i)).At(input)))
							})),
						Case(
							"The remaining coordinates vanish",
							By(tuple, nat_order.NotLessThan))))
				y, realizes := b.ObtainAs[Nat](
					"Take a code for the padded tuple",
					"∃y:num. y ∈ Y.carrier ∧ ψ(y) = v",
					By(padded, code.onto.At(v)))
				b.Take(y)
				b.Show(
					"Below L the tuple records exactly the given values",
					By(realizes, tuple))
			}))
		φ, chosen := a.ObtainAs[Fun[Nat, Nat]](
			"Choose one such code for each input",
			"∃φ:(num → num). ∀x:num. x ∈ X.carrier ⇒ φ(x) ∈ Y.carrier ∧ (∀i:num. i < L ⇒ ψ(φ(x), i) = h(i, x))",
			By(pointwise))
		a.Take(φ)
		multiplicative := a.Have(
			"The chosen map preserves products",
			"∀x y:num. x ∈ X.carrier ∧ y ∈ X.carrier ⇒ φ(X.mul(x, y)) = Y.mul(φ(x), φ(y))",
			Derive(func(b *Argument) {
				x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
				inputs := b.Assume()
				xy := b.TermAs[Nat]("X.mul(x, y)")
				product := b.Have(
					"The product is another input",
					"X.mul(x, y) ∈ X.carrier",
					By(inputs, group.MulIn.Read(source).AsFact().At(x, y)))
				fx, fy := b.TermAs[Nat]("φ(x)"), b.TermAs[Nat]("φ(y)")
				images := GroupPremises(product, inputs, chosen.At(xy), chosen.At(x), chosen.At(y))
				codes := b.Have(
					"The image of the product and the product of the images both belong to Y",
					"φ(X.mul(x, y)) ∈ Y.carrier ∧ Y.mul(φ(x), φ(y)) ∈ Y.carrier",
					By(images, group.MulIn.Read(target).AsFact().At(fx, fy)))
				agree := b.Have(
					"The first L coordinates agree",
					"∀i:num. i < L ⇒ ψ(φ(X.mul(x, y)), i) = ψ(Y.mul(φ(x), φ(y)), i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]()
						inside := c.Assume()
						c.Show(
							"Both coordinates are the sum of the images of x and y under the ith map",
							By(
								inside,
								images,
								code.addition.At(fx, fy),
								group_homomorphism.MapMul.Read(maps.At(i)).AsFact().At(x, y)))
					}))
				u, v := b.TermAs[Nat]("φ(X.mul(x, y))"), b.TermAs[Nat]("Y.mul(φ(x), φ(y))")
				equal := b.Have(
					"The two decoded vectors also agree on the zero tail",
					"ψ(φ(X.mul(x, y))) = ψ(Y.mul(φ(x), φ(y)))",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"Each index is below L or lies in the common zero tail",
							By(codes, agree.At(i), code.values.At(u), code.values.At(v), nat_order.NotLessThan.At(i, L)))
					}))
				b.Show(
					"The common vector determines its code",
					By(codes, equal, code.unique.At(u, v)))
			}))
		a.Show(
			"The chosen codes give a homomorphism with the prescribed coordinates",
			By(target, source, chosen, multiplicative, group_homomorphism.GroupHomomorphism))
	}),
})}
