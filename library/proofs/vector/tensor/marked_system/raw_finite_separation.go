package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitSeparatesFinite separates any finite set of sequences at one
// digit level. Choose a level above every weight of a difference in the
// batch. Outside the batch the ideal already requires zero padding.
var BatchDigitSeparatesFinite = batchDigitSeparatesFiniteThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitSeparatesFinite",
	Key:  "prop_f30b88b826059572",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N:num. ∀S:set(num → complex).",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "∃L:num. ∀v w:(num → complex). " +
			"    v ∈ S ∧ w ∈ S ∧ (λi:num. v(i) - w(i)) ∈ batch_digit_ideal(E, P, N, L) ⇒ v = w",
		Abbrev: Abbrev{
			{Name: "triples", Text: "set_cross(set_cross(S, S), {i:num | i < N})"},
			{Name: "weight", Text: "λv w:(num → complex). λi:num. " +
				"    &N * real_of_int(nf_order(E, P, v(i) - w(i))) + &i"},
			{Name: "tripleWeight", Text: "λt:prod(prod(num → complex, num → complex), num). " +
				"    «weight»(fst(fst(t)), snd(fst(t)), snd(t))"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N *Expr[Nat],
		S *Expr[Set[Fun[Nat, Complex]]],
		finite Fact,
	) {
		type vectorPair = Prod[Fun[Nat, Complex], Fun[Nat, Complex]]
		type triple = Prod[vectorPair, Nat]
		finiteTriples := a.Have(
			"There are finitely many pairs and batch positions",
			"finite(«triples»)",
			By(
				finite,
				num_segment.FiniteBelowStrict,
				finite_set.FiniteProduct.At(S, S),
				finite_set.FiniteProduct))
		L, above := a.UnpackAs[Nat](
			real_archimedean.ExistsNumStrictlyAbove.At(a.TermAs[Real]("sup(image(«tripleWeight», «triples»))")),
			"L")
		a.Take(L)
		v := a.FixAs[Fun[Nat, Complex]]("v")
		w := a.FixAs[Fun[Nat, Complex]]("w")
		data := a.Conjuncts(
			a.Assume(),
			"The first sequence lies in S",
			"The second sequence lies in S",
			"Their difference lies in the ideal")
		ideal := a.Unfolded(data[2], BatchDigitIdealDef)
		a.Do(Funext())
		i := a.FixAs[Nat]("i")
		vanishes := a.Have(
			"The difference vanishes at this position",
			"v(i) - w(i) = &0",
			Derive(func(b *Argument) {
				inside := b.Assuming(
					b.TermAs[Bool]("i < N"),
					"Beyond the batch the difference is zero by padding",
					Given(func(c *Argument, outside Fact) {
						c.Show(
							"Every vector in the ideal has zero tail",
							BySets(outside, ideal, BatchVectorsDef.At(E, N), nat_order.NotLessThan.At(i, N)))
					}))
				pair := b.TermAs[vectorPair]("(v, w)")
				member := b.Have(
					"The two sequences and this position give a triple",
					"((v, w), i) ∈ «triples»",
					BySets(
						inside,
						data[0],
						data[1],
						set_product.InCross.At(S, S, v, w),
						set_product.InCross.At(
							b.TermAs[Set[vectorPair]]("set_cross(S, S)"), b.TermAs[Set[Nat]]("{h:num | h < N}"), pair, i)))
				bounded := b.Have(
					"The supremum bounds each weight on this nonempty finite domain",
					Statement{
						Binders:    "∀t:prod(prod(num → complex, num → complex), num).",
						Hypotheses: []string{"t ∈ «triples»"},
						Conclusion: "«tripleWeight»(t) ≤ sup(image(«tripleWeight», «triples»))",
					},
					BySets(
						finiteTriples,
						member,
						real_sup_inf.FiniteImageExtrema.At(
							b.TermAs[Set[triple]]("«triples»"), b.TermAs[Fun[triple, Real]]("«tripleWeight»"))))
				below := b.Have(
					"The weight of this difference is below the chosen level",
					"«weight»(v, w, i) < &L",
					ByArith(
						above,
						member,
						bounded.At(b.TermAs[triple]("((v, w), i)")),
						pairs.Fst.At(pair, i),
						pairs.Snd.At(pair, i),
						pairs.Fst.At(v, w),
						pairs.Snd.At(v, w)))
				b.Show(
					"A nonzero difference would have weight at least L",
					ByArith(inside, below, ideal))
			}))
		a.Show(
			"The two coordinates agree",
			ByArith(vanishes))
	}),
})}
