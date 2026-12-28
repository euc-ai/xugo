package field_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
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

// TowerUnionAutomorphism — automorphisms c(n) over F of the fields K(n) of an
// increasing tower K(0) ⊆ K(1) ⊆ …, each agreeing with the next on its
// field, glue to an automorphism over F of the union U of the tower. Along
// the tower a point of K(n) stays in K(n + d), where c(n + d) agrees with
// c(n), by induction on d. So c(r) and c(s) agree wherever K(r) lies in
// K(s), and any two fields of the tower lie in a later one: the automorphisms
// form a directed family that glues (DirectedUnionAutomorphism), indexed by
// the set 𝕌 of all natural numbers, whence the guards r ∈ 𝕌 in its proof.
var TowerUnionAutomorphism = towerUnionAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "TowerUnionAutomorphism",
	Key:  "prop_6c859a365ccd8c20",
	Build: family.Sections(Statement{
		Binders: "∀M:field_on(A). ∀F U:set(A). ∀K:num → set(A). ∀c:num → permutation(A).",
		Hypotheses: []string{
			"subfield(M, U)",
			"F ⊆ U",
			"∀x:A. x ∈ U ⇔ (∃n:num. x ∈ K(n))",
			"∀n:num. K(n) ⊆ K(n + 1)",
			"∀n:num. subfield(M, K(n)) ∧ c(n) ∈ field_automorphisms(M, F, K(n))",
			"∀n:num. ∀x:A. x ∈ K(n) ⇒ permutation_map(c(n + 1), x) = permutation_map(c(n), x)",
		},
		Conclusion: "∃q:permutation(A). " +
			"    q ∈ field_automorphisms(M, F, U) ∧ " +
			"    (∀n:num. ∀x:A. x ∈ K(n) ⇒ permutation_map(q, x) = permutation_map(c(n), x))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Along a tower K(0) ⊆ K(1) ⊆ … with maps c(n), each agreeing with the
		// next on K(n), a point of K(n) stays in K(n + d), and c(n + d) agrees
		// with c(n) at it: by induction on d.
		agreeing := ctx.Lemma(Statement{
			Binders: "∀K:num → set(A). ∀c:num → permutation(A). ∀d n:num. ∀z:A.",
			Hypotheses: []string{
				"∀m:num. K(m) ⊆ K(m + 1)",
				"∀m:num. ∀x:A. x ∈ K(m) ⇒ permutation_map(c(m + 1), x) = permutation_map(c(m), x)",
				"z ∈ K(n)",
			},
			Conclusion: "z ∈ K(n + d) ∧ permutation_map(c(n + d), z) = permutation_map(c(n), z)",
		}, func(
			a *Argument,
			K *Expr[Fun[Nat, Set[A]]],
			c *Expr[Fun[Nat, symmetric_group.Permutation[A]]],
			increasing, consecutive Fact,
		) {
			a.Induct("d")
			a.Base(
				"c(n + 0) is c(n)",
				func(b *Argument) {
					b.FixAs[Nat]("n")
					b.FixAs[A]("z")
					inK := b.Assume()
					b.Show(
						"n + 0 is n",
						By(inK, nat_arith.AddZero))
				})
			a.Step(
				"one more step along the tower keeps z and its image",
				func(b *Argument, ih Fact) {
					d := b.TermAs[Nat]("d")
					n := b.FixAs[Nat]("n")
					z := b.FixAs[A]("z")
					inK := b.Assume()
					next := b.TermAs[Nat]("n + d")
					before := b.Have(
						"z lies in K(n + d), where c(n + d) agrees with c(n)",
						"z ∈ K(n + d) ∧ permutation_map(c(n + d), z) = permutation_map(c(n), z)",
						By(ih.At(n, z), inK))
					b.Show(
						"K(n + d) lies in the next field, where c(n + d + 1) agrees with c(n + d)",
						By(
							before,
							increasing.At(next),
							consecutive.At(next, z),
							nat_arith.AddSuc.At(n, d),
							nat_arith.Add1.At(next),
							set_basic.SubsetDef))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			M field.FieldFact[on.M],
			F, U *Expr[Set[A]],
			K *Expr[Fun[Nat, Set[A]]],
			c *Expr[Fun[Nat, symmetric_group.Permutation[A]]],
			subU, inU, union, increasing, automorphisms, consecutive Fact,
		) {
			chain := a.Have(
				"c(n + d) agrees with c(n) on K(n)",
				"∀d n:num. ∀z:A. z ∈ K(n) ⇒ permutation_map(c(n + d), z) = permutation_map(c(n), z)",
				Derive(func(b *Argument) {
					d := b.FixAs[Nat]("d")
					n := b.FixAs[Nat]("n")
					z := b.FixAs[A]("z")
					inK := b.Assume()
					b.Show(
						"step by step along the tower",
						By(increasing, consecutive, inK, At(agreeing, K, c, d, n, z)))
				}))
			compatible := a.Have(
				"c(r) and c(s) agree wherever K(r) lies in K(s)",
				Statement{
					Binders: "∀r s:num. ∀x:A.",
					Hypotheses: []string{
						"r ∈ 𝕌 ∧ s ∈ 𝕌 ∧ K(r) ⊆ K(s) ∧ x ∈ K(r)",
					},
					Conclusion: "permutation_map(c(r), x) = permutation_map(c(s), x)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					s := b.FixAs[Nat]("s")
					x := b.FixAs[A]("x")
					given := b.Assume()
					b.Cases(b.TermAs[Bool]("r ≤ s"))
					b.When(
						"for r ≤ s, c(s) agrees with c(r) on K(r)",
						func(e *Argument, below Fact) {
							d, sum := e.ObtainAs[Nat](
								"s is r + d",
								"∃d:num. s = r + d",
								By(below, nat_order.LessEqExists.At(s, r)))
							e.Show(
								"c(r + d) agrees with c(r) on K(r)",
								By(Normalized, sum, given, chain.At(d, r, x)))
						})
					b.Otherwise(
						"for s < r, x lies in K(s), where c(r) agrees with c(s)",
						func(e *Argument, above Fact) {
							d, sum := e.ObtainAs[Nat](
								"r is s + d",
								"∃d:num. r = s + d",
								ByArith(above, nat_order.LessEqExists.At(r, s)))
							e.Show(
								"c(s + d) agrees with c(s) on K(s)",
								By(sum, given, chain.At(d, s, x), set_basic.SubsetDef))
						})
				}))
			directed := a.Have(
				"any two of the K(n) lie in a third",
				"∀r s:num. r ∈ 𝕌 ∧ s ∈ 𝕌 ⇒ ∃m:num. m ∈ 𝕌 ∧ K(r) ⊆ K(m) ∧ K(s) ⊆ K(m)",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					s := b.FixAs[Nat]("s")
					b.Assume()
					sum := b.TermAs[Nat]("r + s")
					b.Take(sum)
					bounds := b.Have(
						"r and s are at most r + s",
						"r ≤ r + s ∧ s ≤ r + s",
						ByArith())
					b.Show(
						"the tower increases",
						By(
							bounds,
							increasing,
							set_basic.InUniv.Inst[Nat](),
							order.IncreasingFromSteps.At(K, r, sum),
							order.IncreasingFromSteps.At(K, s, sum)))
				}))
			cover := a.Have(
				"U is the union of the K(r), r running over all natural numbers",
				"∀x:A. x ∈ U ⇔ (∃r:num. r ∈ 𝕌 ∧ x ∈ K(r))",
				BySets(union))
			members := a.Have(
				"each c(r) is an automorphism of the subfield K(r) over F",
				"∀r:num. r ∈ 𝕌 ⇒ subfield(M, K(r)) ∧ c(r) ∈ field_automorphisms(M, F, K(r))",
				By(automorphisms))
			q, glued := a.ObtainAs[symmetric_group.Permutation[A]](
				"the compatible c(r) glue to an automorphism q of U over F",
				"∃q:permutation(A). "+
					"    q ∈ field_automorphisms(M, F, U) ∧ "+
					"    (∀r:num. ∀x:A. r ∈ 𝕌 ∧ x ∈ K(r) ⇒ permutation_map(q, x) = permutation_map(c(r), x))",
				By(
					subU,
					inU,
					cover,
					members,
					directed,
					compatible,
					At(
						DirectedUnionAutomorphism.Read(M),
						F,
						U,
						a.TermAs[Set[Nat]]("𝕌"),
						K,
						c)))
			a.Take(q)
			a.Show(
				"q agrees with c(n) on every K(n)",
				BySets(glued))
		})
	}),
})}
