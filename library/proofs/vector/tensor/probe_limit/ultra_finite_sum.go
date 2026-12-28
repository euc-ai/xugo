package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// UltraBelowFiniteSum — finite sums preserve comparison along U. Divide the
// tolerance into one more share than there are terms, then intersect the
// large sets on which each term stays within its share.
var UltraBelowFiniteSum = ultraBelowFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "UltraBelowFiniteSum",
	Key:  "prop_aac971f4fc83abf1",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀s:set(B). ∀a b:(B → D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"finite(s)",
			"∀j:B. j ∈ s ⇒ ultra_below(U, a(j), b(j))",
		},
		Conclusion: "ultra_below(U, λi:D. Σ_{j∈s} a(j, i), λi:D. Σ_{j∈s} b(j, i))",
		Abbrev: Abbrev{
			{Name: "δ", Text: "e / (&card(s) + &1)"},
			{Name: "within", Text: "λj:B. λi:D. a(j, i) < b(j, i) + «δ»"},
			{Name: "joint", Text: "{i:D | ∀j:B. j ∈ s ⇒ «within»(j, i)}"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		s *Expr[Set[B]],
		a, b *Arrow2[B, D, Real],
		filter, finite, below Fact,
	) {
		arg.Do(Simp(Fwd(UltraBelowDef)))
		arg.FixAs[Real]("e")
		positive := arg.Assume()
		shares := arg.Have(
			"Each share is positive and the sum of the shares is less than e",
			"&0 < «δ» ∧ &card(s) * «δ» < e",
			ByArith(positive))
		each := arg.Have(
			"For each term its comparison holds on a large set",
			"∀j:B. j ∈ s ⇒ {i:D | «within»(j, i)} ∈ U",
			Derive(func(c *Argument) {
				j := c.FixAs[B]("j")
				in := c.Assume()
				c.Show(
					"Use the termwise comparison at the smaller tolerance",
					By(
						below.At(j),
						in,
						shares,
						UltraBelowDef.At(U, c.TermAs[Fun[D, Real]]("a(j)"), c.TermAs[Fun[D, Real]]("b(j)"))))
			}))
		joint := arg.Have(
			"The comparisons hold simultaneously on a large set",
			"«joint» ∈ U",
			BySets(
				finite,
				filter,
				each,
				ultrafilter.UltraFiniteMeet.At(U, s, arg.TermAs[Fun2[B, D, Bool]]("λj:B. {i:D | «within»(j, i)}"))))
		total := arg.Have(
			"At each common index the sum of the differences is less than e",
			"∀i:D. (∀j:B. j ∈ s ⇒ «within»(j, i)) ⇒ Σ_{j∈s} a(j, i) < Σ_{j∈s} b(j, i) + e",
			Derive(func(c *Argument) {
				c.FixAs[D]("i")
				all := c.Assume()
				difference := c.Have(
					"Each difference is at most one share",
					"∀j:B. j ∈ s ⇒ a(j, i) - b(j, i) ≤ «δ»",
					ByArith(all))
				c.Show(
					"Bound the sum by the number of terms times one share",
					ByArith(
						finite,
						difference,
						shares,
						real_sum.Bound.At(s, c.TermAs[Fun[B, Real]]("λj:B. a(j, i) - b(j, i)"), c.TermAs[Real]("«δ»")),
						real_sum.Sub.At(
							s, c.TermAs[Fun[B, Real]]("λj:B. a(j, i)"), c.TermAs[Fun[B, Real]]("λj:B. b(j, i)"))))
			}))
		inclusion := arg.Have(
			"The common set lies in the comparison set of the sums",
			"«joint» ⊆ {i:D | Σ_{j∈s} a(j, i) < Σ_{j∈s} b(j, i) + e}",
			BySets(total))
		arg.Show(
			"The comparison set of the sums is large by upward closure",
			By(filter, joint, inclusion, ultrafilter.UltraOnDef.At(U)))
	}),
})}

// UltraEqualFiniteSum — finite sums preserve equality along an ultrafilter.
// Reserve one extra share of the tolerance so that the triangle bound
// stays strictly below it, even for the empty sum.
var UltraEqualFiniteSum = ultraEqualFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "UltraEqualFiniteSum",
	Key:  "prop_70e5478e5d99415e",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀s:set(B). ∀a b:(B → D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"finite(s)",
			"∀j:B. j ∈ s ⇒ ultra_equal(U, a(j), b(j))",
		},
		Conclusion: "ultra_equal(U, λi:D. Σ_{j∈s} a(j, i), λi:D. Σ_{j∈s} b(j, i))",
		Abbrev: Abbrev{
			{Name: "δ", Text: "e / (&card(s) + &1)"},
			{Name: "close", Text: "λj:B. λi:D. |a(j, i) - b(j, i)| < «δ»"},
			{Name: "joint", Text: "{i:D | ∀j:B. j ∈ s ⇒ «close»(j, i)}"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		s *Expr[Set[B]],
		a, b *Arrow2[B, D, Real],
		filter, finite, equal Fact,
	) {
		arg.Do(Simp(Fwd(UltraEqualDef)))
		arg.FixAs[Real]("e")
		positive := arg.Assume()
		shares := arg.Have(
			"Each share is positive and their total is less than the tolerance",
			"&0 < «δ» ∧ &card(s) * «δ» < e",
			ByArith(positive))
		each := arg.Have(
			"Each pair of terms differs by less than one share on a large set",
			"∀j:B. j ∈ s ⇒ {i:D | «close»(j, i)} ∈ U",
			Derive(func(c *Argument) {
				j := c.FixAs[B]("j")
				in := c.Assume()
				c.Show(
					"Apply equality along U at this positive tolerance",
					By(
						equal.At(j),
						in,
						shares,
						UltraEqualDef.At(U, c.TermAs[Fun[D, Real]]("a(j)"), c.TermAs[Fun[D, Real]]("b(j)"))))
			}))
		joint := arg.Have(
			"Intersect the finitely many large sets",
			"«joint» ∈ U",
			BySets(
				finite,
				filter,
				each,
				ultrafilter.UltraFiniteMeet.At(U, s, arg.TermAs[Fun2[B, D, Bool]]("λj:B. {i:D | «close»(j, i)}"))))
		total := arg.Have(
			"At every common index the sums differ by less than the tolerance",
			"∀i:D. (∀j:B. j ∈ s ⇒ «close»(j, i)) ⇒ |Σ_{j∈s} a(j, i) - Σ_{j∈s} b(j, i)| < e",
			Derive(func(c *Argument) {
				c.FixAs[D]("i")
				all := c.Assume()
				bound := c.Have(
					"One share bounds every absolute difference",
					"∀j:B. j ∈ s ⇒ |a(j, i) - b(j, i)| ≤ «δ»",
					ByArith(all))
				c.Show(
					"Apply the triangle inequality to the sum of the differences",
					ByArith(
						finite,
						bound,
						shares,
						real_sum.TriangleBound.At(
							s, c.TermAs[Fun[B, Real]]("λj:B. a(j, i) - b(j, i)"), c.TermAs[Real]("«δ»")),
						real_sum.Sub.At(
							s, c.TermAs[Fun[B, Real]]("λj:B. a(j, i)"), c.TermAs[Fun[B, Real]]("λj:B. b(j, i)"))))
			}))
		inclusion := arg.Have(
			"The set where the sums are close contains the common set",
			"«joint» ⊆ {i:D | |Σ_{j∈s} a(j, i) - Σ_{j∈s} b(j, i)| < e}",
			BySets(total))
		arg.Show(
			"Upward closure makes this set large",
			By(filter, joint, inclusion, ultrafilter.UltraOnDef.At(U)))
	}),
})}
