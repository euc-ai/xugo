package field_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DirectedUnionAutomorphism — compatible automorphisms of subfields give an
// automorphism of their union. A pair of elements lies in one common field,
// and each element has a preimage in any field containing it.
var DirectedUnionAutomorphism = directedUnionAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "DirectedUnionAutomorphism",
	Key:  "prop_b76ae1357ea5847f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{{Name: "value", Text: "λr:num. λx:A. permutation_map(p(r),x)"}},
		Binders: "∀M:field_on(A). " +
			"∀K U:set(A). " +
			"∀I:set(num). " +
			"∀E:(num → set(A)). " +
			"∀p:(num → permutation(A)).",
		Hypotheses: []string{
			"subfield(M,U)",
			"K ⊆ U",
			"∀x:A. x ∈ U ⇔ (∃r:num. r ∈ I ∧ x ∈ E(r))",
			"∀r:num. r ∈ I ⇒ subfield(M,E(r)) ∧ p(r) ∈ field_automorphisms(M,K,E(r))",
			"∀r s:num. r ∈ I ∧ s ∈ I ⇒ ∃m:num. m ∈ I ∧ E(r) ⊆ E(m) ∧ E(s) ⊆ E(m)",
			"∀r s:num. ∀x:A. r ∈ I ∧ s ∈ I ∧ E(r) ⊆ E(s) ∧ x ∈ E(r) ⇒ «value»(r,x)=«value»(s,x)",
		},
		Conclusion: "∃q:permutation(A). " +
			"    q ∈ field_automorphisms(M,K,U) ∧ " +
			"    (∀r:num. ∀x:A. r ∈ I ∧ x ∈ E(r) ⇒ permutation_map(q,x)=«value»(r,x))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, U *Expr[Set[A]],
		I *Expr[Set[Nat]],
		E *Expr[Fun[Nat, Set[A]]],
		p *Expr[Fun[Nat, symmetric_group.Permutation[A]]],
		fieldU, baseIn, cover, levels, directed, compatible Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		_, idxDef := a.LetAs[Fun[A, Nat]]("level", "λx:A. εr:num. r ∈ I ∧ x ∈ E(r)")
		choice := a.Have(
			"a chosen level contains each element of the union",
			"∀x:A. x ∈ U ⇒ level(x) ∈ I ∧ x ∈ E(level(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				hx := b.Assume()
				b.Do(idxDef.Rw())
				b.Show(
					"choose a level in the cover",
					By(hx, cover.At(x)))
			}))
		f, fDef := a.LetAs[Fun[A, A]]("f", "λx:A. «value»(level(x),x)")
		agrees := a.Have(
			"the chosen value agrees at every level",
			"∀r:num. ∀x:A. r ∈ I ∧ x ∈ E(r) ⇒ f(x) = «value»(r, x)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				x := b.FixAs[A]("x")
				given := b.Assume()
				s := b.TermAs[Nat]("level(x)")
				chosen := b.Have(
					"the chosen index also contains x",
					"level(x) ∈ I ∧ x ∈ E(level(x))",
					By(given, cover.At(x), choice.At(x)))
				t, common := b.ObtainAs[Nat](
					"compare the two values at their common level",
					"∃t:num. t ∈ I ∧ E(r) ⊆ E(t) ∧ E(level(x)) ⊆ E(t)",
					By(given, chosen, directed.At(r, s)))
				b.Show(
					"both give the value at the common level",
					fDef.Rw(),
					By(Normalized, given, chosen, common, compatible.At(r, t, x), compatible.At(s, t, x)))
			}))
		law := a.Have(
			"an automorphism on each level keeps the two field operations and the base",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"r ∈ I"},
				Conclusion: "p(r) ∈ symmetric_group(E(r)) ∧ " +
					"(∀x y:A. x ∈ E(r) ∧ y ∈ E(r) ⇒ «value»(r,x+y)=«value»(r,x)+«value»(r,y)) ∧ " +
					"(∀x y:A. x ∈ E(r) ∧ y ∈ E(r) ⇒ «value»(r,x*y)=«value»(r,x)*«value»(r,y)) ∧ " +
					"(∀x:A. x ∈ K ⇒ «value»(r,x)=x)",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				hr := b.Assume()
				b.Show(
					"read the automorphism laws",
					BySets(hr, levels.At(r), FieldAutomorphismsDef.At(m, K, b.TermAs[Set[A]]("E(r)"))))
			}))
		stable := a.Have(
			"the map takes the union into itself",
			"∀x:A. x ∈ U ⇒ f(x) ∈ U",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				hx := b.Assume()
				s := b.TermAs[Nat]("level(x)")
				fx := b.TermAs[A]("f(x)")
				b.Show(
					"its image stays in the chosen level",
					By(
						hx,
						choice.At(x),
						levels.At(s),
						agrees.At(s, x),
						AutomorphismMapsInto.At(
							m,
							K,
							b.TermAs[Set[A]]("E(level(x))"),
							b.TermAs[symmetric_group.Permutation[A]]("p(level(x))"),
							x),
						cover.At(fx)))
			}))
		ops := a.Have(
			"the two field operations can be calculated in a common level",
			"∀x y:A. x ∈ U ∧ y ∈ U ⇒ f(x + y) = f(x) + f(y) ∧ f(x * y) = f(x) * f(y)",
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				given := b.Assume()
				i := b.TermAs[Nat]("level(x)")
				j := b.TermAs[Nat]("level(y)")
				r, common := b.ObtainAs[Nat](
					"take a level containing both arguments",
					"∃r:num. r ∈ I ∧ E(level(x)) ⊆ E(r) ∧ E(level(y)) ⊆ E(r)",
					By(given, choice.At(x), choice.At(y), directed.At(i, j)))
				both := b.Have(
					"x and y lie in this level",
					"x ∈ E(r) ∧ y ∈ E(r)",
					BySets(given, common, choice.At(x), choice.At(y)))
				er := b.TermAs[Set[A]]("E(r)")
				b.Show(
					"evaluate both sides at r",
					By(
						common,
						both,
						levels.At(r),
						law.At(r),
						agrees.At(r, x),
						agrees.At(r, y),
						agrees.At(r, b.TermAs[A]("x+y")),
						agrees.At(r, b.TermAs[A]("x*y")),
						field.SubfieldAdd.At(m, er, x, y),
						field.SubfieldMul.At(m, er, x, y)))
			}))
		one := a.TermAs[A]("M.one")
		oneLevel := a.TermAs[Nat]("level(M.one)")
		unit := a.Have(
			"the map fixes one",
			"f(M.one)=M.one",
			By(
				M,
				fieldU,
				field.SubfieldOne.At(m, U),
				choice.At(one),
				agrees.At(oneLevel, one),
				levels.At(oneLevel),
				AutomorphismFixesUnits.At(
					m,
					K,
					a.TermAs[Set[A]]("E(level(M.one))"),
					a.TermAs[symmetric_group.Permutation[A]]("p(level(M.one))"))))
		hom := a.Have(
			"the glued map is a field embedding",
			"ring_homomorphism(restrict_ring(field_ring(M),U),field_ring(M),f)",
			Simp(Fwd(ring_homomorphism.RingHomomorphism)),
			BySets(
				M,
				fieldU,
				field.SubfieldFieldOn.Read(M).At(U),
				field.RingOn.Read(M),
				field.RingOn.At(a.TermAs[FieldOps[A]]("restrict_field(M,U)")),
				field.RestrictFieldRing.At(m, U),
				field.SubfieldSubset.At(m, U),
				stable,
				ops,
				unit))
		fixed := a.Have(
			"it fixes the base",
			"∀x:A. x ∈ K ⇒ f(x)=x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				given := b.Assume()
				s := b.TermAs[Nat]("level(x)")
				b.Show(
					"every level map fixes x",
					BySets(given, baseIn, choice.At(x), law.At(s), agrees.At(s, x)))
			}))
		onto := a.Have(
			"every element has a preimage in its own level",
			"image(f,U)=U",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				y := b.FixAs[A]("y")
				b.Iff()
				b.Forward(
					"the image lies in U",
					func(c *Argument, hy Fact) {
						c.Show(
							"apply stability",
							BySets(stable, hy))
					})
				b.Backward(
					"take the preimage under a local permutation",
					func(c *Argument, hy Fact) {
						r := c.TermAs[Nat]("level(y)")
						z, data := c.ObtainAs[A](
							"the local permutation carries its level onto itself",
							"∃z:A. z ∈ E(level(y)) ∧ «value»(level(y),z)=y",
							BySets(
								hy,
								choice.At(y),
								law.At(r),
								symmetric_group.SymmetricGroupMapsOnto.At(
									c.TermAs[Set[A]]("E(level(y))"),
									c.TermAs[symmetric_group.Permutation[A]]("p(level(y))"))))
						c.Show(
							"the same preimage works on the union",
							BySets(hy, choice.At(y), data, cover.At(z), agrees.At(r, z)))
					})
			}))
		q, local := a.ObtainAs[symmetric_group.Permutation[A]](
			"extend the glued bijection by the identity off U",
			"∃q:permutation(A). q ∈ field_automorphisms(M,K,U) ∧ (∀x:A. x ∈ U ⇒ permutation_map(q,x)=f(x))",
			By(M, fieldU, hom, fixed, onto, EmbeddingPermutation.Read(M).At(K, U, f)))
		a.Take(q)
		a.Show(
			"the automorphism agrees on every level",
			By(local, agrees, cover))
	}),
})}
