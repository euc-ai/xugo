package ring_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphicColumnEquations transports one scalar per column through a ring
// isomorphism. The index set of rows can be arbitrary.
var IsomorphicColumnEquations = isomorphicColumnEquationsThm{family.Add(registry.ProofEntry{
	Name: "IsomorphicColumnEquations", Key: "prop_d5603b0bf71d74dd", Build: family.Theorem(
		Statement{
			Abbrev: Abbrev{
				{Name: "rowP", Text: "λa:(D→A). λe:C. module_sum(P.add,P.zero,G,λi:D. P.mul(a(i),T(i,e)))"},
				{Name: "rowR", Text: "λb:(D→B). λe:C. module_sum(R.add,R.zero,G,λi:D. R.mul(b(i),φ(T(i,e))))"},
			},
			Binders: "∀P:ring_ops(A). ∀R:ring_ops(B). ∀φ:(A→B). ∀E:set(C). ∀G:set(D). ∀T:(D→C→A). ∀w:(C→A).",
			Hypotheses: []string{
				"ring_isomorphism(P,R,φ)",
				"finite(G)",
				"∀i:D. ∀e:C. i∈G ∧ e∈E ⇒ T(i,e)∈P.carrier",
				"∀e:C. e∈E ⇒ w(e)∈P.carrier",
			},
			Conclusion: "(∃b:(D→B). (∀i:D. i∈G ⇒ b(i)∈R.carrier) ∧ (∀e:C. e∈E ⇒ φ(w(e))=«rowR»(b,e))) ⇔ " +
				"(∃a:(D→A). (∀i:D. i∈G ⇒ a(i)∈P.carrier) ∧ (∀e:C. e∈E ⇒ w(e)=«rowP»(a,e)))",
		}, func(
			a *Argument,
			P *Expr[RingOps[A]],
			R *Expr[RingOps[B]],
			φ *Arrow[A, B],
			E *Expr[Set[C]],
			G *Expr[Set[D]],
			T *Arrow2[D, C, A],
			w *Arrow[C, A],
			hyp Fact,
		) {
			h := a.Conjuncts(
				hyp,
				"the coefficient rings are isomorphic",
				"there are finitely many columns",
				"the matrix entries belong to the source",
				"the target entries belong to the source")
			parts := a.Conjuncts(
				a.Unfolded(h[0], RingIsomorphismDef),
				"the map preserves ring operations",
				"it is injective on the source",
				"its image is the target")
			hom, inj, onto := parts[0], parts[1], parts[2]
			ring := a.Have(
				"the source is a commutative ring",
				"comm_ring_on(P)",
				By(hom, Source.At(P, R, φ)))
			pc := a.TermAs[Set[A]]("P.carrier")
			add := a.TermAs[Op[A]]("P.add")
			zero := a.TermAs[A]("P.zero")
			monoid := a.Have(
				"source addition is a commutative monoid",
				"comm_monoid_on(P.carrier,P.add,P.zero)",
				By(ring, comm_ring.AddMonoidOn.At(P)))
			commutes := a.Have(
				"the map takes each row sum to the sum with mapped coefficients",
				"∀a:(D→A). "+
					"    (∀i:D. i∈G ⇒ a(i)∈P.carrier) ⇒ "+
					"    ∀e:C. e∈E ⇒ «rowP»(a,e)∈P.carrier ∧ φ(«rowP»(a,e))=«rowR»(λi:D. φ(a(i)),e)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[D, A]]("a")
					over := b.Assume()
					e := b.FixAs[C]("e")
					in := b.Assume()
					vals := b.Have(
						"all products in the row belong to the source",
						"∀i:D. i∈G ⇒ P.mul(a(i),T(i,e))∈P.carrier",
						b.ForEach(func(i *Expr[D]) Action {
							return By(in, over.At(i), h[2].At(i, e), ring, comm_ring.MulIn.AsFact().At(P))
						}))
					keep := b.Have(
						"the map preserves the individual products",
						"∀i:D. i∈G ⇒ φ(P.mul(a(i),T(i,e)))=R.mul(φ(a(i)),φ(T(i,e)))",
						b.ForEach(func(i *Expr[D]) Action {
							return By(hom, in, over.At(i), h[2].At(i, e), MapMul.AsFact().At(P, R, φ))
						}))
					terms := b.TermAs[Fun[D, A]]("λi:D. P.mul(a(i),T(i,e))")
					mapped := b.TermAs[Fun[D, B]]("λi:D. φ(P.mul(a(i),T(i,e)))")
					products := b.TermAs[Fun[D, B]]("λi:D. R.mul(φ(a(i)),φ(T(i,e)))")
					b.Show(
						"the finite fold lies in the source and commutes with the map",
						By(
							monoid,
							hom,
							h[1],
							vals,
							keep,
							finite_sum.ModuleSumIn.At(pc, add, zero, G, terms),
							MapSum.At(P, R, φ, G, terms),
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[B]]("R.add"), b.TermAs[B]("R.zero"), G, mapped, products)))
				}))
			a.Iff()
			a.Forward(
				"lift each coefficient through the surjection",
				func(b *Argument, rep Fact) {
					_, rows := b.UnpackAs[Fun[D, B]](rep, "b")
					lift := b.Have(
						"each target coefficient has a preimage in the source",
						"∀i:D. i∈G ⇒ ∃z:A. z∈P.carrier ∧ φ(z)=b(i)",
						b.ForEach(func(i *Expr[D]) Action { return BySets(rows, onto) }))
					relation := b.TermAs[Fun2[D, A, Bool]]("λi:D. λz:A. z∈P.carrier ∧ φ(z)=b(i)")
					c, lifted := b.ObtainAs[Fun[D, A]](
						"choose preimages for the coefficient family",
						"∃c:(D→A). ∀i:D. i∈G ⇒ c(i)∈P.carrier ∧ φ(c(i))=b(i)",
						By(lift, functions.ChooseOn.At(relation, G)))
					eq := b.Have(
						"the chosen coefficients have the prescribed images in every row",
						"∀e:C. e∈E ⇒ «rowR»(λi:D. φ(c(i)),e)=«rowR»(b,e)",
						Derive(func(d *Argument) {
							d.FixAs[C]("e")
							d.Assume()
							l, r :=
								d.TermAs[Fun[D, B]]("λi:D. R.mul(φ(c(i)),φ(T(i,e)))"),
								d.TermAs[Fun[D, B]]("λi:D. R.mul(b(i),φ(T(i,e)))")
							d.Show(
								"the summands agree on the generator indices",
								By(
									Normalized,
									lifted,
									finite_sum.ModuleSumCongruence.At(d.TermAs[Op[B]]("R.add"), d.TermAs[B]("R.zero"), G, l, r)))
						}))
					b.Show(
						"injectivity recovers the original row equalities",
						Witness(c),
						By(Normalized, lifted, commutes.At(c), eq, rows, h[3], inj, functions.InjectiveOnDef.At(pc, φ)))
				})
			a.Backward(
				"map each source coefficient",
				func(b *Argument, rep Fact) {
					c, rows := b.UnpackAs[Fun[D, A]](rep, "c")
					mapped := b.TermAs[Fun[D, B]]("λi:D. φ(c(i))")
					in := b.Have(
						"the coefficient images lie in the target",
						"∀i:D. i∈G ⇒ φ(c(i))∈R.carrier",
						By(rows, hom, MapIn.AsFact().At(P, R, φ)))
					b.Show(
						"the preserved row sums give the target representation",
						Witness(mapped),
						By(Normalized, in, rows, commutes.At(c)))
				})
		}),
})}
