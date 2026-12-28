package galois_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// realizingSetting is «setting»(O, I, G) read apart: the ring O, the ideal I
// of it, and the group G acting on O.
type realizingSetting struct {
	one, ring, zero, sum, absorb, maps Fact
}

// readRealizingSetting reads «setting»(O, I, G) as its parts.
func readRealizingSetting(a *Argument, setting Fact) realizingSetting {
	parts := a.Conjuncts(
		setting,
		"one lies in O",
		"O is closed under sums, differences, products and negatives",
		"zero lies in I",
		"I is closed under sums",
		"I absorbs multiplication by O",
		"each element of G fixes one, maps O into O and is multiplicative on O")
	return realizingSetting{
		one:    parts[0],
		ring:   parts[1],
		zero:   parts[2],
		sum:    parts[3],
		absorb: parts[4],
		maps:   parts[5],
	}
}

// UnramifiedEmbeddingComponents — at a prime W above a prime p unramified in a
// number field E Galois over the rationals, every family c of integers indexed
// by the Galois group G is, modulo W^L, the family g ↦ Σ g(t(i))·b(i) for
// finitely many integers t(i), b(i). Call a function on G realized when it is
// such a family modulo W^L. Realized functions are closed under sums and under
// multiplication by g ↦ g(x)·c; two distinct elements g ≠ h differ modulo W on
// some integer x, reduction being one to one on G, so h(x) − g(x) is a unit
// modulo W^L, and multiplying the factors (g(x) − g₀(x))·v over the elements
// g₀ ≠ h gives a realized function that is one at h and zero elsewhere modulo
// W^L, and c is the sum of these scaled by its values.
var UnramifiedEmbeddingComponents = unramifiedEmbeddingComponentsThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedEmbeddingComponents",
	Key:  "prop_a846a0107193ff17",
	Reading: "At a prime W above an unramified p in a number field E Galois over the " +
		"rationals, every family of residues modulo W^L indexed by the Galois group is realized " +
		"as g ↦ Σ g(t(i)) b(i) for finitely many integers t(i), b(i). So the map sending t ⊗ b " +
		"to the family g ↦ g(t)·b, from the integers of E with coefficients extended to the " +
		"residues modulo W^L to the families of those residues indexed by the group, is onto.",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀p L:num. " +
			"∀W:set(complex). " +
			"∀c:(permutation(complex) → complex).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"W ∈ nf_above(E, p)",
			"∀g:permutation(complex). g ∈ nf_group(E).carrier ⇒ c(g) ∈ nf_integers(E).carrier",
		},
		Conclusion: "∃n:num. ∃t b:(num → complex). " +
			"    (∀i:num. i < n ⇒ t(i) ∈ nf_integers(E).carrier ∧ b(i) ∈ nf_integers(E).carrier) ∧ " +
			"    (∀g:permutation(complex). " +
			"        g ∈ nf_group(E).carrier ⇒ " +
			"        module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) - " +
			"        c(g) ∈ " +
			"        ideal_pow(nf_integers(E), W, L))",
		Abbrev: Abbrev{
			{Name: "realizes", Text: "λO I:set(complex). " +
				"λG:set(permutation(complex)). " +
				"λf:(permutation(complex) → complex). " +
				"∃n:num. " +
				"∃t b:(num → complex). " +
				"    (∀i:num. i < n ⇒ t(i) ∈ O ∧ b(i) ∈ O) ∧ " +
				"    (∀g:permutation(complex). " +
				"        g ∈ G ⇒ " +
				"        module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) - " +
				"        f(g) ∈ " +
				"        I)"},
			{Name: "setting", Text: "λO I:set(complex). λG:set(permutation(complex)). " +
				"    complex_of_real(&1) ∈ O ∧ " +
				"    (∀x y:complex. x ∈ O ∧ y ∈ O ⇒ x + y ∈ O ∧ x - y ∈ O ∧ x * y ∈ O ∧ -x ∈ O) ∧ " +
				"    complex_of_real(&0) ∈ I ∧ " +
				"    (∀x y:complex. x ∈ I ∧ y ∈ I ⇒ x + y ∈ I) ∧ " +
				"    (∀r x:complex. r ∈ O ∧ x ∈ I ⇒ r * x ∈ I) ∧ " +
				"    (∀g:permutation(complex). " +
				"        g ∈ G ⇒ " +
				"        permutation_map(g, &1) = &1 ∧ " +
				"        (∀x:complex. x ∈ O ⇒ permutation_map(g, x) ∈ O) ∧ " +
				"        (∀x y:complex. " +
				"            x ∈ O ∧ y ∈ O ⇒ " +
				"            permutation_map(g, x * y) = permutation_map(g, x) * permutation_map(g, y)))"},
			{Name: "separated", Text: "λO I:set(complex). " +
				"λG:set(permutation(complex)). " +
				"∀g h:permutation(complex). " +
				"    g ∈ G ∧ h ∈ G ∧ g ≠ h ⇒ " +
				"    ∃x v:complex. " +
				"        x ∈ O ∧ " +
				"        v ∈ O ∧ " +
				"        (permutation_map(h, x) - permutation_map(g, x)) * v - complex_of_real(&1) ∈ I"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		additive := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
		complexRing := comm_ring.RingOn.Read(complex_field.CommRingOn)
		// The sum of the first n + m terms of F spliced before G is the sum of
		// F's first n terms and G's first m.
		splice := ctx.Lemma(
			"∀F G:(num → complex). ∀n m:num. "+
				"    module_sum(complex_add, &0, {i:num | i < n + m}, λi:num. COND(i < n, F(i), G(i - n))) = "+
				"    module_sum(complex_add, &0, {i:num | i < n}, F) + "+
				"    module_sum(complex_add, &0, {i:num | i < m}, G)",
			func(a *Argument, F, G *Arrow[Nat, Complex], n *Expr[Nat]) {
				spliced := a.TermAs[Fun[Nat, Complex]]("λi:num. COND(i < n, F(i), G(i - n))")
				a.Induct("m")
				a.Base(
					"with no term of G the splice is F",
					func(b *Argument) {
						agree := b.Have(
							"below n the splice reads F",
							"∀i:num. i ∈ {j:num | j < n} ⇒ COND(i < n, F(i), G(i - n)) = F(i)",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								below := c.Assume()
								c.Show(
									"i lies below n",
									By(below))
							}))
						same := b.Have(
							"so the splice and F have one sum below n",
							"module_sum(complex_add, &0, {i:num | i < n}, λi:num. COND(i < n, F(i), G(i - n))) = "+
								"module_sum(complex_add, &0, {i:num | i < n}, F)",
							By(
								agree,
								Where(finite_sum.ModuleSumCongruence, "s", b.TermAs[Set[Nat]]("{i:num | i < n}")).Where(
									"F",
									spliced).Where("G", F)))
						empty := b.Have(
							"and the sum of G over no index is zero",
							"module_sum(complex_add, &0, {i:num | i < 0}, G) = complex_of_real(&0)",
							By(finite_sum.ModuleSumBelowClauses.Read(additive).At(G)))
						b.Show(
							"n + 0 is n",
							Simp(Fwd(nat_arith.AddZero)),
							ByArith(same, empty))
					})
				a.Step(
					"one more term of G is one more term of the splice",
					func(b *Argument, ih Fact) {
						last := b.Have(
							"the splice below n + m + 1 is the splice below n + m and its term at n + m",
							"module_sum(complex_add, &0, {i:num | i < suc(n + m)}, λi:num. COND(i < n, F(i), G(i - n))) = "+
								"module_sum(complex_add, &0, {i:num | i < n + m}, λi:num. COND(i < n, F(i), G(i - n))) + "+
								"COND(n + m < n, F(n + m), G(n + m - n))",
							By(finite_sum.ModuleSumBelowClauses.Read(additive).At(spliced), set_basic.InUniv))
						term := b.Have(
							"that term is G(m)",
							"COND(n + m < n, F(n + m), G(n + m - n)) = G(m)",
							ByArith(nat_monus.AddSubLeftCancel.At(n, b.TermAs[Nat]("m"))))
						tail := b.Have(
							"and the sum of G below m + 1 is its sum below m and G(m)",
							"module_sum(complex_add, &0, {i:num | i < suc(m)}, G) = "+
								"module_sum(complex_add, &0, {i:num | i < m}, G) + G(m)",
							By(finite_sum.ModuleSumBelowClauses.Read(additive).At(G), set_basic.InUniv))
						b.Show(
							"both sides grow by G(m)",
							Simp(Fwd(nat_arith.AddSuc)),
							ByArith(ih, last, term, tail))
					})
			})
		// The zero function is realized by the empty sum.
		zero := ctx.Lemma(Statement{
			Binders:    "∀O I:set(complex). ∀G:set(permutation(complex)).",
			Hypotheses: []string{"«setting»(O, I, G)"},
			Conclusion: "«realizes»(O, I, G, λg:permutation(complex). complex_of_real(&0))",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			setting Fact,
		) {
			s := readRealizingSetting(a, setting)
			naught := a.TermAs[Fun[Nat, Complex]]("λi:num. complex_of_real(&0)")
			a.Take(a.TermAs[Nat]("0"))
			a.Take(naught)
			a.Take(naught)
			none := a.Have(
				"no index lies below zero",
				"∀i:num. i < 0 ⇒ complex_of_real(&0) ∈ O ∧ complex_of_real(&0) ∈ O",
				ByArith())
			empty := a.Have(
				"the empty sum minus zero is zero, which lies in I",
				"∀g:permutation(complex). "+
					"    module_sum(complex_add, &0, {i:num | i < 0}, λi:num. permutation_map(g, &0) * &0) - &0 ∈ I",
				Derive(func(b *Argument) {
					b.FixAs[symmetric_group.Permutation[Complex]]("g")
					vanishes := b.Have(
						"the empty sum is zero",
						"module_sum(complex_add, &0, {i:num | i < 0}, λi:num. permutation_map(g, &0) * &0) = &0",
						By(finite_sum.ModuleSumBelowClauses.Read(additive).At(
							b.TermAs[Fun[Nat, Complex]]("λi:num. permutation_map(g, &0) * &0"))))
					b.Show(
						"so the difference is zero",
						By(
							s.zero,
							b.Have(
								"the difference is zero",
								"module_sum(complex_add, &0, {i:num | i < 0}, λi:num. permutation_map(g, &0) * &0) - &0 = &0",
								ByArith(vanishes))))
				}))
			a.Show(
				"zero is realized with no terms",
				By(none, empty))
		})
		// The constant one is realized by the one term g(1)·1.
		one := ctx.Lemma(Statement{
			Binders:    "∀O I:set(complex). ∀G:set(permutation(complex)).",
			Hypotheses: []string{"«setting»(O, I, G)"},
			Conclusion: "«realizes»(O, I, G, λg:permutation(complex). complex_of_real(&1))",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			setting Fact,
		) {
			s := readRealizingSetting(a, setting)
			unit := a.TermAs[Fun[Nat, Complex]]("λi:num. complex_of_real(&1)")
			a.Take(a.TermAs[Nat]("1"))
			a.Take(unit)
			a.Take(unit)
			members := a.Have(
				"the one term is one, which lies in O",
				"∀i:num. i < 1 ⇒ complex_of_real(&1) ∈ O ∧ complex_of_real(&1) ∈ O",
				By(s.one))
			value := a.Have(
				"the one term g(1)·1 is one",
				Statement{
					Binders:    "∀g:permutation(complex).",
					Hypotheses: []string{"g ∈ G"},
					Conclusion: "module_sum(complex_add, &0, {i:num | i < 1}, λi:num. permutation_map(g, &1) * &1) - " +
						"&1 ∈ " +
						"I",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[symmetric_group.Permutation[Complex]]("g")
					fixes := b.Conjuncts(
						GroupPremises(b.Assume(), s.maps.At(g)),
						"g fixes one",
						"maps O into O",
						"and is multiplicative on O")[0]
					term := b.TermAs[Fun[Nat, Complex]]("λi:num. permutation_map(g, &1) * &1")
					single := b.Have(
						"the sum below one is the empty sum and the term at zero",
						"module_sum(complex_add, &0, {i:num | i < 1}, λi:num. permutation_map(g, &1) * &1) = "+
							"module_sum(complex_add, &0, {i:num | i < 0}, λi:num. permutation_map(g, &1) * &1) + "+
							"permutation_map(g, &1) * &1",
						By(
							b.Have(
								"the indices below suc(0) are those below 0 and 0 itself",
								"module_sum(complex_add, &0, {i:num | i < suc(0)}, λi:num. permutation_map(g, &1) * &1) = "+
									"module_sum(complex_add, &0, {i:num | i < 0}, λi:num. permutation_map(g, &1) * &1) + "+
									"permutation_map(g, &1) * &1",
								By(finite_sum.ModuleSumBelowClauses.Read(additive).At(term), set_basic.InUniv)),
							nat_arith.OneIsSucZero))
					empty := b.Have(
						"the empty sum is zero",
						"module_sum(complex_add, &0, {i:num | i < 0}, λi:num. permutation_map(g, &1) * &1) = &0",
						By(finite_sum.ModuleSumBelowClauses.Read(additive).At(term)))
					b.Show(
						"g fixes one, so the difference is zero",
						By(
							s.zero,
							b.Have(
								"the difference is zero",
								"module_sum(complex_add, &0, {i:num | i < 1}, λi:num. permutation_map(g, &1) * &1) - &1 = &0",
								ByArith(single, empty, fixes))))
				}))
			a.Show(
				"one is realized by one term",
				By(members, value))
		})
		// Sums of realized functions are realized: splice the two families.
		sum := ctx.Lemma(Statement{
			Binders: "∀O I:set(complex). " +
				"∀G:set(permutation(complex)). " +
				"∀f₁ f₂:(permutation(complex) → complex).",
			Hypotheses: []string{
				"«realizes»(O, I, G, f₁)",
				"«realizes»(O, I, G, f₂)",
				"«setting»(O, I, G)",
			},
			Conclusion: "«realizes»(O, I, G, λg:permutation(complex). f₁(g) + f₂(g))",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			f1, f2 *Arrow[symmetric_group.Permutation[Complex], Complex],
			realized1, realized2, setting Fact,
		) {
			s := readRealizingSetting(a, setting)
			n1, _, _, data1 := a.Unpack3As[Nat, Fun[Nat, Complex], Fun[Nat, Complex]](
				realized1, "n₁", "t₁", "b₁")
			first := a.Conjuncts(
				data1,
				"t₁ and b₁ are integral below n₁",
				"and realize f₁ modulo I")
			n2, _, _, data2 := a.Unpack3As[Nat, Fun[Nat, Complex], Fun[Nat, Complex]](
				realized2, "n₂", "t₂", "b₂")
			second := a.Conjuncts(
				data2,
				"t₂ and b₂ are integral below n₂",
				"and realize f₂ modulo I")
			a.Take(a.TermAs[Nat]("n₁ + n₂"))
			a.Take(a.TermAs[Fun[Nat, Complex]]("λi:num. COND(i < n₁, t₁(i), t₂(i - n₁))"))
			a.Take(a.TermAs[Fun[Nat, Complex]]("λi:num. COND(i < n₁, b₁(i), b₂(i - n₁))"))
			members := a.Have(
				"the spliced families are integral below n₁ + n₂",
				"∀i:num. i < n₁ + n₂ ⇒ COND(i < n₁, t₁(i), t₂(i - n₁)) ∈ O ∧ COND(i < n₁, b₁(i), b₂(i - n₁)) ∈ O",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					b.Cases(b.TermAs[Bool]("i < n₁"))
					b.When(
						"below n₁ they are t₁ and b₁",
						func(c *Argument, early Fact) {
							c.Show(
								"which are integral there",
								By(early, first[0].At(i)))
						})
					b.Otherwise(
						"from n₁ on they are t₂ and b₂ shifted by n₁",
						func(c *Argument, late Fact) {
							c.Show(
								"which are integral below n₂",
								By(
									late,
									c.Have(
										"i − n₁ lies below n₂",
										"i - n₁ < n₂",
										ByArith(below, late)),
									second[0].At(c.TermAs[Nat]("i - n₁"))))
						})
				}))
			termwise := a.Have(
				"the terms of the spliced families are the splice of the terms",
				"∀g:permutation(complex). ∀i:num. "+
					"    permutation_map(g, COND(i < n₁, t₁(i), t₂(i - n₁))) * COND(i < n₁, b₁(i), b₂(i - n₁)) = "+
					"    COND(i < n₁, permutation_map(g, t₁(i)) * b₁(i), permutation_map(g, t₂(i - n₁)) * b₂(i - n₁))",
				Basic())
			errors := a.Have(
				"the spliced sum misses f₁ + f₂ by the two errors, which lie in I",
				Statement{
					Binders:    "∀g:permutation(complex).",
					Hypotheses: []string{"g ∈ G"},
					Conclusion: "module_sum(complex_add, " +
						"    &0, " +
						"    {i:num | i < n₁ + n₂}, " +
						"    λi:num. " +
						"        permutation_map(g, COND(i < n₁, t₁(i), t₂(i - n₁))) * " +
						"        COND(i < n₁, b₁(i), b₂(i - n₁))) - " +
						"(f₁(g) + f₂(g)) ∈ " +
						"I",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[symmetric_group.Permutation[Complex]]("g")
					gIn := b.Assume()
					terms1 := b.TermAs[Fun[Nat, Complex]]("λi:num. permutation_map(g, t₁(i)) * b₁(i)")
					terms2 := b.TermAs[Fun[Nat, Complex]]("λi:num. permutation_map(g, t₂(i)) * b₂(i)")
					same := b.Have(
						"the spliced sum is the sum of the spliced terms",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < n₁ + n₂}, "+
							"    λi:num. "+
							"        permutation_map(g, COND(i < n₁, t₁(i), t₂(i - n₁))) * "+
							"        COND(i < n₁, b₁(i), b₂(i - n₁))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < n₁ + n₂}, "+
							"    λi:num. "+
							"        COND(i < n₁, "+
							"            permutation_map(g, t₁(i)) * b₁(i), "+
							"            permutation_map(g, t₂(i - n₁)) * b₂(i - n₁)))",
						By(
							termwise,
							Where(finite_sum.ModuleSumCongruence, "s", b.TermAs[Set[Nat]]("{i:num | i < n₁ + n₂}")).Where(
								"F",
								b.TermAs[Fun[Nat, Complex]](
									"λi:num. "+
										"    permutation_map(g, COND(i < n₁, t₁(i), t₂(i - n₁))) * COND(i < n₁, b₁(i), b₂(i - n₁))")).Where(
								"G",
								b.TermAs[Fun[Nat, Complex]](
									"λi:num. "+
										"    COND(i < n₁, "+
										"        permutation_map(g, t₁(i)) * b₁(i), "+
										"        permutation_map(g, t₂(i - n₁)) * b₂(i - n₁))"))))
					split := b.Have(
						"which splits into the two sums",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < n₁ + n₂}, "+
							"    λi:num. "+
							"        permutation_map(g, COND(i < n₁, t₁(i), t₂(i - n₁))) * "+
							"        COND(i < n₁, b₁(i), b₂(i - n₁))) - "+
							"(f₁(g) + f₂(g)) = "+
							"(module_sum(complex_add, &0, {i:num | i < n₁}, λi:num. permutation_map(g, t₁(i)) * b₁(i)) - "+
							"    f₁(g)) + "+
							"(module_sum(complex_add, &0, {i:num | i < n₂}, λi:num. permutation_map(g, t₂(i)) * b₂(i)) - "+
							"    f₂(g))",
						ByArith(same, At(splice, terms1, terms2, n1, n2)))
					b.Show(
						"each error lies in I, so their sum does",
						By(
							split,
							gIn,
							first[1].At(g),
							second[1].At(g),
							s.sum.At(
								b.TermAs[Complex](
									"module_sum(complex_add, &0, {i:num | i < n₁}, λi:num. permutation_map(g, t₁(i)) * b₁(i)) - f₁(g)"),
								b.TermAs[Complex](
									"module_sum(complex_add, &0, {i:num | i < n₂}, λi:num. permutation_map(g, t₂(i)) * b₂(i)) - "+
										"f₂(g)"))))
				}))
			a.Show(
				"the spliced families realize f₁ + f₂",
				By(members, errors))
		})
		// A realized function times g ↦ g(x)·c is realized: multiply each t(i) by
		// x and each b(i) by c. At x = 1 this scales by the constant c, g fixing 1.
		multiplied := ctx.Lemma(Statement{
			Binders: "∀O I:set(complex). " +
				"∀G:set(permutation(complex)). " +
				"∀f:(permutation(complex) → complex). " +
				"∀x c:complex.",
			Hypotheses: []string{
				"«realizes»(O, I, G, f)",
				"«setting»(O, I, G)",
				"x ∈ O",
				"c ∈ O",
			},
			Conclusion: "«realizes»(O, I, G, λg:permutation(complex). f(g) * permutation_map(g, x) * c)",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			f *Arrow[symmetric_group.Permutation[Complex], Complex],
			x, c *Expr[Complex],
			realized, setting, xIn, cIn Fact,
		) {
			s := readRealizingSetting(a, setting)
			n, _, _, data := a.Unpack3As[Nat, Fun[Nat, Complex], Fun[Nat, Complex]](realized, "n", "t", "b")
			given := a.Conjuncts(
				data,
				"t and b are integral below n",
				"and realize f modulo I")
			a.Take(n)
			a.Take(a.TermAs[Fun[Nat, Complex]]("λi:num. t(i) * x"))
			a.Take(a.TermAs[Fun[Nat, Complex]]("λi:num. b(i) * c"))
			members := a.Have(
				"t(i)·x and b(i)·c are integral",
				"∀i:num. i < n ⇒ t(i) * x ∈ O ∧ b(i) * c ∈ O",
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					below := d.Assume()
					d.Show(
						"O is closed under products",
						By(
							below,
							xIn,
							cIn,
							given[0].At(i),
							s.ring.At(d.TermAs[Complex]("t(i)"), x),
							s.ring.At(d.TermAs[Complex]("b(i)"), c)))
				}))
			errors := a.Have(
				"the new sum misses f(g)·g(x)·c by the old error times g(x)·c",
				Statement{
					Binders:    "∀g:permutation(complex).",
					Hypotheses: []string{"g ∈ G"},
					Conclusion: "module_sum(complex_add, " +
						"    &0, " +
						"    {i:num | i < n}, " +
						"    λi:num. permutation_map(g, t(i) * x) * (b(i) * c)) - " +
						"f(g) * permutation_map(g, x) * c ∈ " +
						"I",
				},
				Derive(func(d *Argument) {
					g := d.FixAs[symmetric_group.Permutation[Complex]]("g")
					gIn := d.Assume()
					maps := d.Conjuncts(
						GroupPremises(gIn, s.maps.At(g)),
						"g fixes one",
						"g maps O into O",
						"g is multiplicative on O")
					below := d.TermAs[Set[Nat]]("{i:num | i < n}")
					gx := d.TermAs[Complex]("permutation_map(g, x)")
					scale := d.TermAs[Complex]("permutation_map(g, x) * c")
					terms := d.TermAs[Fun[Nat, Complex]]("λi:num. permutation_map(g, t(i)) * b(i)")
					termwise := d.Have(
						"each new term is the old one times g(x)·c",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {j:num | j < n}",
							},
							Conclusion: "permutation_map(g, t(i) * x) * (b(i) * c) = " +
								"permutation_map(g, t(i)) * b(i) * (permutation_map(g, x) * c)",
						},
						Derive(func(e *Argument) {
							i := e.FixAs[Nat]("i")
							inBelow := e.Assume()
							e.Show(
								"g is multiplicative on O",
								ByArith(
									e.Have(
										"g(t(i)·x) = g(t(i))·g(x)",
										"permutation_map(g, t(i) * x) = permutation_map(g, t(i)) * permutation_map(g, x)",
										By(inBelow, xIn, given[0].At(i), maps[2].At(e.TermAs[Complex]("t(i)"), x)))))
						}))
					moved := d.Have(
						"so the new sum is the sum of the old terms times g(x)·c",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < n}, "+
							"    λi:num. permutation_map(g, t(i) * x) * (b(i) * c)) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < n}, "+
							"    λi:num. permutation_map(g, t(i)) * b(i) * (permutation_map(g, x) * c))",
						By(
							termwise,
							Where(finite_sum.ModuleSumCongruence, "s", below).Where(
								"F",
								d.TermAs[Fun[Nat, Complex]]("λi:num. permutation_map(g, t(i) * x) * (b(i) * c)")).Where(
								"G",
								d.TermAs[Fun[Nat, Complex]](
									"λi:num. permutation_map(g, t(i)) * b(i) * (permutation_map(g, x) * c)"))))
					pulled := d.Have(
						"which is the old sum times g(x)·c",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < n}, "+
							"    λi:num. permutation_map(g, t(i)) * b(i) * (permutation_map(g, x) * c)) = "+
							"module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) * "+
							"(permutation_map(g, x) * c)",
						By(
							num_segment.FiniteBelowStrict.At(n),
							set_basic.InUniv,
							ring.RightDistribSumOn.Read(complexRing).AsFact().At(below, scale, terms)))
					scaleIn := d.Have(
						"g(x)·c is integral",
						"permutation_map(g, x) * c ∈ O",
						By(xIn, cIn, maps[1].At(x), s.ring.At(gx, c)))
					d.Show(
						"I absorbs the integral factor g(x)·c",
						By(
							scaleIn,
							given[1].At(g),
							gIn,
							d.Have(
								"the new error is g(x)·c times the old",
								"module_sum(complex_add, "+
									"    &0, "+
									"    {i:num | i < n}, "+
									"    λi:num. permutation_map(g, t(i) * x) * (b(i) * c)) - "+
									"f(g) * permutation_map(g, x) * c = "+
									"permutation_map(g, x) * "+
									"c * "+
									"(module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) - f(g))",
								ByArith(moved, pulled)),
							s.absorb.At(
								scale,
								d.TermAs[Complex](
									"module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) - f(g)"))))
				}))
			a.Show(
				"the rescaled families realize f(g)·g(x)·c",
				By(members, errors))
		})
		// A function congruent modulo I to a realized one is realized, by the
		// same family.
		congruent := ctx.Lemma(Statement{
			Binders: "∀O I:set(complex). " +
				"∀G:set(permutation(complex)). " +
				"∀f f':(permutation(complex) → complex).",
			Hypotheses: []string{
				"«realizes»(O, I, G, f)",
				"«setting»(O, I, G)",
				"∀g:permutation(complex). g ∈ G ⇒ f(g) - f'(g) ∈ I",
			},
			Conclusion: "«realizes»(O, I, G, f')",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			f, fPrime *Arrow[symmetric_group.Permutation[Complex], Complex],
			realized, setting, nearby Fact,
		) {
			s := readRealizingSetting(a, setting)
			n, t, b, data := a.Unpack3As[Nat, Fun[Nat, Complex], Fun[Nat, Complex]](realized, "n", "t", "b")
			given := a.Conjuncts(
				data,
				"t and b are integral below n",
				"and realize f modulo I")
			a.Take(n)
			a.Take(t)
			a.Take(b)
			errors := a.Have(
				"the error against f' is the error against f plus f − f'",
				Statement{
					Binders:    "∀g:permutation(complex).",
					Hypotheses: []string{"g ∈ G"},
					Conclusion: "module_sum(complex_add, " +
						"    &0, " +
						"    {i:num | i < n}, " +
						"    λi:num. permutation_map(g, t(i)) * b(i)) - " +
						"f'(g) ∈ " +
						"I",
				},
				Derive(func(d *Argument) {
					g := d.FixAs[symmetric_group.Permutation[Complex]]("g")
					gIn := d.Assume()
					d.Show(
						"both lie in I",
						By(
							gIn,
							given[1].At(g),
							nearby.At(g),
							d.Have(
								"the error splits",
								"module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) - f'(g) = "+
									"(module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) - "+
									"    f(g)) + "+
									"(f(g) - f'(g))",
								ByArith()),
							s.sum.At(
								d.TermAs[Complex](
									"module_sum(complex_add, &0, {i:num | i < n}, λi:num. permutation_map(g, t(i)) * b(i)) - f(g)"),
								d.TermAs[Complex]("f(g) - f'(g)"))))
				}))
			a.Show(
				"the same families realize f'",
				By(given[0], errors))
		})
		// For h in G and a finite set S of other elements of G there is a realized
		// function that is one at h and vanishes on S modulo I.
		separating := ctx.Lemma(Statement{
			Binders: "∀O I:set(complex). " +
				"∀G:set(permutation(complex)). " +
				"∀h:permutation(complex). " +
				"∀S:set(permutation(complex)).",
			Hypotheses: []string{
				"h ∈ G",
				"«setting»(O, I, G)",
				"«separated»(O, I, G)",
				"finite(S)",
				"∀g:permutation(complex). g ∈ S ⇒ g ∈ G ∧ g ≠ h",
			},
			Conclusion: "∃f:(permutation(complex) → complex). " +
				"    «realizes»(O, I, G, f) ∧ " +
				"    f(h) - complex_of_real(&1) ∈ I ∧ " +
				"    (∀g:permutation(complex). g ∈ S ⇒ f(g) ∈ I)",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			h *Expr[symmetric_group.Permutation[Complex]],
			S *Expr[Set[symmetric_group.Permutation[Complex]]],
			hIn, setting, separated, finiteS, others Fact,
		) {
			s := readRealizingSetting(a, setting)
			hFixes := a.Conjuncts(
				GroupPremises(hIn, s.maps.At(h)),
				"h fixes one",
				"h maps O into O",
				"h is multiplicative on O")
			a.Show(
				"by induction on the finite set S",
				ByInduction(finite_set.FiniteInductFreshOn, finiteS, others,
					Case(
						"with S empty the constant one serves",
						Derive(func(b *Argument) {
							b.Take(b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
								"λg:permutation(complex). complex_of_real(&1)"))
							b.Show(
								"one is realized, one minus one lies in I, and nothing lies in the empty set",
								By(
									At(one, O, I, G),
									setting,
									s.zero,
									b.Have(
										"one minus one is zero",
										"complex_of_real(&1) - complex_of_real(&1) = complex_of_real(&0)",
										ByArith()),
									set_basic.NotInEmpty))
						})),
					Case(
						"adjoining g₀ multiplies by (g(x) − g₀(x))·v, zero at g₀ and one at h modulo I",
						Derive(func(b *Argument) {
							g0 := b.FixAs[symmetric_group.Permutation[Complex]]("g₀")
							T := b.FixAs[Set[symmetric_group.Permutation[Complex]]]("T")
							step := b.Conjuncts(
								b.Assume(),
								"some f serves for T",
								"g₀ is not in T",
								"T is finite",
								"g₀ lies in G",
								"g₀ is not h",
								"the elements of T lie in G and are not h")
							f, served := b.UnpackAs[Fun[symmetric_group.Permutation[Complex], Complex]](step[0], "f")
							fParts := b.Conjuncts(
								served,
								"f is realized",
								"f(h) is one modulo I",
								"f vanishes on T modulo I")
							x, v, apart := b.Unpack2As[Complex, Complex](
								GroupPremises(step[3], hIn, step[4], separated.At(g0, h)),
								"x",
								"v")
							xv := b.Conjuncts(
								apart,
								"x is integral",
								"v is integral",
								"(h(x) − g₀(x))·v is one modulo I")
							g0Maps := b.Conjuncts(
								GroupPremises(step[3], s.maps.At(g0)),
								"g₀ fixes one",
								"g₀ maps O into O",
								"g₀ is multiplicative on O")
							g0x := b.TermAs[Complex]("permutation_map(g₀, x)")
							product := b.TermAs[Complex]("permutation_map(g₀, x) * v")
							g0xIn := b.Have(
								"g₀(x) is integral",
								"permutation_map(g₀, x) ∈ O",
								By(xv[0], g0Maps[1].At(x)))
							coefficient := b.Have(
								"so is −(g₀(x)·v)",
								"-(permutation_map(g₀, x) * v) ∈ O",
								By(g0xIn, xv[1], s.ring.At(g0x, v), s.ring.At(product, product)))
							unit := b.TermAs[Complex]("&1")
							negative := b.TermAs[Complex]("-(permutation_map(g₀, x) * v)")
							scaled := b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
								"λg:permutation(complex). f(g) * permutation_map(g, x) * v")
							shifted := b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
								"λg:permutation(complex). f(g) * permutation_map(g, &1) * -(permutation_map(g₀, x) * v)")
							realized := b.Have(
								"f(g)·g(x)·v − f(g)·g(1)·g₀(x)·v is realized",
								"«realizes»(O, "+
									"    I, "+
									"    G, "+
									"    λg:permutation(complex). "+
									"        f(g) * permutation_map(g, x) * v + "+
									"        f(g) * permutation_map(g, &1) * -(permutation_map(g₀, x) * v))",
								By(
									setting,
									fParts[0],
									xv[0],
									xv[1],
									s.one,
									coefficient,
									At(multiplied, O, I, G, f, x, v),
									At(multiplied, O, I, G, f, unit, negative),
									At(sum, O, I, G, scaled, shifted)))
							b.Take(b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
								"λg:permutation(complex). " +
									"    f(g) * permutation_map(g, x) * v + " +
									"    f(g) * permutation_map(g, &1) * -(permutation_map(g₀, x) * v)"))
							hx := b.TermAs[Complex]("permutation_map(h, x)")
							u := b.TermAs[Complex]("(permutation_map(h, x) - permutation_map(g₀, x)) * v")
							hxIn := b.Have(
								"h(x) is integral",
								"permutation_map(h, x) ∈ O",
								By(xv[0], hFixes[1].At(x)))
							difference := b.TermAs[Complex]("permutation_map(h, x) - permutation_map(g₀, x)")
							uIn := b.Have(
								"(h(x) − g₀(x))·v is integral",
								"(permutation_map(h, x) - permutation_map(g₀, x)) * v ∈ O",
								By(hxIn, g0xIn, xv[1], s.ring.At(hx, g0x), s.ring.At(difference, v)))
							atH := b.Have(
								"at h the product is one modulo I",
								"f(h) * permutation_map(h, x) * v + "+
									"f(h) * permutation_map(h, &1) * -(permutation_map(g₀, x) * v) - "+
									"complex_of_real(&1) ∈ "+
									"I",
								By(
									uIn,
									fParts[1],
									xv[2],
									b.Have(
										"it is (h(x) − g₀(x))·v times f(h) − 1, plus (h(x) − g₀(x))·v − 1",
										"f(h) * permutation_map(h, x) * v + "+
											"f(h) * permutation_map(h, &1) * -(permutation_map(g₀, x) * v) - "+
											"complex_of_real(&1) = "+
											"(permutation_map(h, x) - permutation_map(g₀, x)) * v * (f(h) - complex_of_real(&1)) + "+
											"((permutation_map(h, x) - permutation_map(g₀, x)) * v - complex_of_real(&1))",
										ByArith(hFixes[0])),
									s.absorb.At(u, b.TermAs[Complex]("f(h) - complex_of_real(&1)")),
									s.sum.At(
										b.TermAs[Complex](
											"(permutation_map(h, x) - permutation_map(g₀, x)) * v * (f(h) - complex_of_real(&1))"),
										b.TermAs[Complex]("(permutation_map(h, x) - permutation_map(g₀, x)) * v - complex_of_real(&1)"))))
							vanishing := b.Have(
								"on insert(g₀, T) the product vanishes modulo I",
								Statement{
									Binders:    "∀g:permutation(complex).",
									Hypotheses: []string{"g ∈ insert(g₀, T)"},
									Conclusion: "f(g) * permutation_map(g, x) * v + " +
										"f(g) * permutation_map(g, &1) * -(permutation_map(g₀, x) * v) ∈ " +
										"I",
								},
								Derive(func(c *Argument) {
									g := c.FixAs[symmetric_group.Permutation[Complex]]("g")
									inserted := c.Assume()
									c.Cases(c.TermAs[Bool]("g = g₀"))
									c.When(
										"at g₀ the factor g₀(x) − g₀(x) is zero",
										func(d *Argument, same Fact) {
											d.Do(same.Rw())
											d.Show(
												"zero lies in I",
												By(
													s.zero,
													d.Have(
														"the two terms cancel, g₀ fixing one",
														"f(g₀) * permutation_map(g₀, x) * v + "+
															"f(g₀) * permutation_map(g₀, &1) * -(permutation_map(g₀, x) * v) = "+
															"complex_of_real(&0)",
														ByArith(g0Maps[0]))))
										})
									c.Otherwise(
										"on T, f(g) lies in I",
										func(d *Argument, other Fact) {
											inT := d.Have(
												"g lies in T",
												"g ∈ T",
												By(inserted, other, set_basic.InInsert.At(T, g0, g)))
											gParts := d.Conjuncts(
												GroupPremises(inT, step[5].At(g)),
												"g lies in G",
												"g is not h")
											gMaps := d.Conjuncts(
												GroupPremises(gParts[0], s.maps.At(g)),
												"g fixes one",
												"g maps O into O",
												"g is multiplicative on O")
											gx := d.TermAs[Complex]("permutation_map(g, x)")
											gDifference := d.TermAs[Complex]("permutation_map(g, x) - permutation_map(g₀, x)")
											factor := d.Have(
												"(g(x) − g₀(x))·v is integral",
												"(permutation_map(g, x) - permutation_map(g₀, x)) * v ∈ O",
												By(xv[0], xv[1], g0xIn, gMaps[1].At(x), s.ring.At(gx, g0x), s.ring.At(gDifference, v)))
											d.Show(
												"it is (g(x) − g₀(x))·v times f(g)",
												By(
													factor,
													inT,
													fParts[2].At(g),
													d.Have(
														"the product is (g(x) − g₀(x))·v·f(g)",
														"f(g) * permutation_map(g, x) * v + "+
															"f(g) * permutation_map(g, &1) * -(permutation_map(g₀, x) * v) = "+
															"(permutation_map(g, x) - permutation_map(g₀, x)) * v * f(g)",
														ByArith(gMaps[0])),
													s.absorb.At(
														d.TermAs[Complex]("(permutation_map(g, x) - permutation_map(g₀, x)) * v"),
														d.TermAs[Complex]("f(g)"))))
										})
								}))
							b.Show(
								"the product serves for insert(g₀, T)",
								By(realized, atH, vanishing))
						}))))
		})
		// Every function on G with integral values is the sum of the functions
		// one at h and zero elsewhere, scaled by its values: by induction on the
		// part of G already covered.
		assemble := ctx.Lemma(Statement{
			Binders: "∀O I:set(complex). " +
				"∀G:set(permutation(complex)). " +
				"∀c:(permutation(complex) → complex). " +
				"∀T:set(permutation(complex)).",
			Hypotheses: []string{
				"∀g:permutation(complex). g ∈ G ⇒ c(g) ∈ O",
				"«setting»(O, I, G)",
				"∀h:permutation(complex). " +
					"    h ∈ G ⇒ " +
					"    ∃f:(permutation(complex) → complex). " +
					"        «realizes»(O, I, G, f) ∧ " +
					"        f(h) - complex_of_real(&1) ∈ I ∧ " +
					"        (∀g:permutation(complex). g ∈ G ∧ g ≠ h ⇒ f(g) ∈ I)",
				"finite(T)",
				"∀g:permutation(complex). g ∈ T ⇒ g ∈ G",
			},
			Conclusion: "«realizes»(O, I, G, λg:permutation(complex). COND(g ∈ T, c(g), complex_of_real(&0)))",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			c *Arrow[symmetric_group.Permutation[Complex], Complex],
			T *Expr[Set[symmetric_group.Permutation[Complex]]],
			integral, setting, indicators, finiteT, inG Fact,
		) {
			s := readRealizingSetting(a, setting)
			a.Show(
				"by induction on the finite set T",
				ByInduction(finite_set.FiniteInductFreshOn, finiteT, inG,
					Case(
						"over the empty set the function is zero",
						By(At(zero, O, I, G), setting, set_basic.NotInEmpty)),
					Case(
						"adjoining h adds c(h) times the function one at h",
						Derive(func(b *Argument) {
							h := b.FixAs[symmetric_group.Permutation[Complex]]("h")
							U := b.FixAs[Set[symmetric_group.Permutation[Complex]]]("U")
							step := b.Conjuncts(
								b.Assume(),
								"the claim holds for U",
								"h is not in U",
								"U is finite",
								"h lies in G",
								"the elements of U lie in G")
							f, served := b.UnpackAs[Fun[symmetric_group.Permutation[Complex], Complex]](
								GroupPremises(step[3], indicators.At(h)),
								"f")
							fParts := b.Conjuncts(
								served,
								"f is realized",
								"f(h) is one modulo I",
								"f vanishes off h modulo I")
							ch := b.TermAs[Complex]("c(h)")
							chIn := b.Have(
								"c(h) is integral",
								"c(h) ∈ O",
								By(step[3], integral.At(h)))
							covered := b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
								"λg:permutation(complex). COND(g ∈ U, c(g), complex_of_real(&0))")
							added := b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
								"λg:permutation(complex). f(g) * permutation_map(g, &1) * c(h)")
							realized := b.Have(
								"the sum is realized",
								"«realizes»(O, "+
									"    I, "+
									"    G, "+
									"    λg:permutation(complex). "+
									"        COND(g ∈ U, c(g), complex_of_real(&0)) + f(g) * permutation_map(g, &1) * c(h))",
								By(
									setting,
									step[0],
									fParts[0],
									s.one,
									chIn,
									At(multiplied, O, I, G, f, b.TermAs[Complex]("&1"), ch),
									At(sum, O, I, G, covered, added)))
							agree := b.Have(
								"it agrees with the function for insert(h, U) modulo I",
								Statement{
									Binders:    "∀g:permutation(complex).",
									Hypotheses: []string{"g ∈ G"},
									Conclusion: "COND(g ∈ U, c(g), complex_of_real(&0)) + " +
										"f(g) * permutation_map(g, &1) * c(h) - " +
										"COND(g ∈ insert(h, U), c(g), complex_of_real(&0)) ∈ " +
										"I",
								},
								Derive(func(d *Argument) {
									g := d.FixAs[symmetric_group.Permutation[Complex]]("g")
									gIn := d.Assume()
									gFixes := d.Conjuncts(
										GroupPremises(gIn, s.maps.At(g)),
										"g fixes one",
										"g maps O into O",
										"g is multiplicative on O")[0]
									d.Cases(d.TermAs[Bool]("g = h"))
									d.When(
										"at h the difference is c(h)·(f(h) − 1)",
										func(e *Argument, same Fact) {
											e.Show(
												"which lies in I",
												By(
													chIn,
													fParts[1],
													e.Have(
														"the difference is c(h)·(f(h) − 1), h being new to U",
														"COND(g ∈ U, c(g), complex_of_real(&0)) + "+
															"f(g) * permutation_map(g, &1) * c(h) - "+
															"COND(g ∈ insert(h, U), c(g), complex_of_real(&0)) = "+
															"c(h) * (f(h) - complex_of_real(&1))",
														Derive(func(k *Argument) {
															k.Do(same.Rw())
															k.Show(
																"h is not in U and is in insert(h, U)",
																ByArith(
																	gFixes,
																	k.Have(
																		"h is not in U",
																		"COND(h ∈ U, c(h), complex_of_real(&0)) = complex_of_real(&0)",
																		By(step[1])),
																	k.Have(
																		"h is in insert(h, U)",
																		"COND(h ∈ insert(h, U), c(h), complex_of_real(&0)) = c(h)",
																		By(set_basic.InInsert.At(U, h, h)))))
														})),
													s.absorb.At(ch, e.TermAs[Complex]("f(h) - complex_of_real(&1)"))))
										})
									d.Otherwise(
										"off h the difference is c(h)·f(g)",
										func(e *Argument, other Fact) {
											e.Show(
												"which lies in I, f vanishing at g",
												By(
													chIn,
													gIn,
													other,
													fParts[2].At(g),
													e.Have(
														"the difference is c(h)·f(g), g lying in insert(h, U) just when it lies in U",
														"COND(g ∈ U, c(g), complex_of_real(&0)) + "+
															"f(g) * permutation_map(g, &1) * c(h) - "+
															"COND(g ∈ insert(h, U), c(g), complex_of_real(&0)) = "+
															"c(h) * f(g)",
														ByArith(
															gFixes,
															e.Have(
																"g lies in insert(h, U) just when it lies in U",
																"COND(g ∈ insert(h, U), c(g), complex_of_real(&0)) = COND(g ∈ U, c(g), complex_of_real(&0))",
																By(Normalized, other, set_basic.InInsert.At(U, h, g))))),
													s.absorb.At(ch, e.TermAs[Complex]("f(g)"))))
										})
								}))
							b.Show(
								"so the function for insert(h, U) is realized",
								By(
									setting,
									realized,
									agree,
									At(
										congruent,
										O,
										I,
										G,
										b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
											"λg:permutation(complex). "+
												"    COND(g ∈ U, c(g), complex_of_real(&0)) + f(g) * permutation_map(g, &1) * c(h)"),
										b.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
											"λg:permutation(complex). COND(g ∈ insert(h, U), c(g), complex_of_real(&0))"))))
						}))))
		})
		// Over a finite G whose distinct elements are separated, every function with
		// integral values is realized.
		interpolate := ctx.Lemma(Statement{
			Binders: "∀O I:set(complex). ∀G:set(permutation(complex)). ∀c:(permutation(complex) → complex).",
			Hypotheses: []string{
				"finite(G)",
				"«setting»(O, I, G)",
				"«separated»(O, I, G)",
				"∀g:permutation(complex). g ∈ G ⇒ c(g) ∈ O",
			},
			Conclusion: "«realizes»(O, I, G, c)",
		}, func(
			a *Argument,
			O, I *Expr[Set[Complex]],
			G *Expr[Set[symmetric_group.Permutation[Complex]]],
			c *Arrow[symmetric_group.Permutation[Complex], Complex],
			finiteG, setting, separated, integral Fact,
		) {
			s := readRealizingSetting(a, setting)
			indicators := a.Have(
				"for each h in G a realized function is one at h and zero elsewhere modulo I",
				Statement{
					Binders: "∀h:permutation(complex).",
					Hypotheses: []string{
						"h ∈ G",
					},
					Conclusion: "∃f:(permutation(complex) → complex). " +
						"    «realizes»(O, I, G, f) ∧ " +
						"    f(h) - complex_of_real(&1) ∈ I ∧ " +
						"    (∀g:permutation(complex). g ∈ G ∧ g ≠ h ⇒ f(g) ∈ I)",
				},
				Derive(func(b *Argument) {
					h := b.FixAs[symmetric_group.Permutation[Complex]]("h")
					hIn := b.Assume()
					others := b.TermAs[Set[symmetric_group.Permutation[Complex]]](
						"{g:permutation(complex) | g ∈ G ∧ g ≠ h}")
					b.Show(
						"take S the elements of G other than h",
						By(
							setting,
							separated,
							hIn,
							b.Have(
								"they are finitely many",
								"finite({g:permutation(complex) | g ∈ G ∧ g ≠ h})",
								By(
									finiteG,
									b.Have(
										"they lie in G",
										"{g:permutation(complex) | g ∈ G ∧ g ≠ h} ⊆ G",
										BySets()),
									finite_set.FiniteSubset.At(others, G))),
							At(separating, O, I, G, h, others)))
				}))
			everywhere := a.Have(
				"the function equal to c on G is realized",
				"«realizes»(O, I, G, λg:permutation(complex). COND(g ∈ G, c(g), complex_of_real(&0)))",
				By(setting, indicators, integral, finiteG, At(assemble, O, I, G, c, G)))
			a.Show(
				"which is c on G",
				By(
					setting,
					everywhere,
					a.Have(
						"on G it differs from c by zero",
						"∀g:permutation(complex). g ∈ G ⇒ COND(g ∈ G, c(g), complex_of_real(&0)) - c(g) ∈ I",
						Derive(func(b *Argument) {
							b.FixAs[symmetric_group.Permutation[Complex]]("g")
							gIn := b.Assume()
							b.Show(
								"zero lies in I",
								By(
									s.zero,
									b.Have(
										"the difference is zero",
										"COND(g ∈ G, c(g), complex_of_real(&0)) - c(g) = complex_of_real(&0)",
										ByArith(
											b.Have(
												"g lies in G",
												"COND(g ∈ G, c(g), complex_of_real(&0)) = c(g)",
												By(gIn))))))
						})),
					At(
						congruent,
						O,
						I,
						G,
						a.TermAs[Fun[symmetric_group.Permutation[Complex], Complex]](
							"λg:permutation(complex). COND(g ∈ G, c(g), complex_of_real(&0))"),
						c)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p, L *Expr[Nat],
			W *Expr[Set[Complex]],
			c *Arrow[symmetric_group.Permutation[Complex], Complex],
			galois, unramified, above, integral Fact,
		) {
			integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			O := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
			I := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), W, L)")
			G := a.TermAs[Set[symmetric_group.Permutation[Complex]]]("nf_group(E).carrier")
			overQ := a.Conjuncts(
				a.Unfolded(galois, number_field_places.NfGaloisDef),
				"E is a number field inside ℂ",
				"Galois over the rationals")
			host := overQ[0]
			unramifiedP := a.Conjuncts(
				a.Unfolded(unramified, number_field_places.NfUnramifiedDef),
				"p is prime",
				"every prime of E above p has ramification index one")
			F, P0, rational := a.Unpack2As[FieldOps[Complex], Set[Complex]](
				GroupPremises(host, unramifiedP[0], relative_primes.RationalPrimeFibre.At(E, p)),
				"F",
				"P₀")
			base := a.Conjuncts(
				rational,
				"E extends F",
				"F is the field of rationals",
				"P₀ is a prime of F",
				"with ramification index one",
				"of norm p",
				"the primes of E above P₀ are those above p")
			galoisF := a.Have(
				"E is Galois over F",
				"galois_over(E, F.carrier, E.carrier)",
				By(Normalized, overQ[1], base[1]))
			groupSetting := ReadGaloisSetting(
				a,
				GroupPremises(base[0], base[2], galoisF, GaloisPrimeSetting.At(F, E, P0)))
			arithmetic := number_field_places.HostComplexArithmetic.At(E)
			ring := a.Have(
				"the integers of E form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(groupSetting.Domain, integral_domain.Ring.At(integers)))
			primeW := a.Have(
				"W is a prime of E",
				"nf_prime(E, W)",
				BySets(above, number_field_places.NfAboveDef.At(E, p)))
			maximal := a.Have(
				"W is a maximal ideal of the integers",
				"maximal_ideal(nf_integers(E), W)",
				By(host, primeW, number_field_places.NonzeroPrimeMaximal.At(E, W)))
			power := a.Have(
				"W^L is an ideal of the integers",
				"ring_ideal(nf_integers(E), ideal_pow(nf_integers(E), W, L))",
				By(host, primeW, number_field_places.PrimePowerExponents.At(E, W, L)))
			distinct := a.Have(
				"distinct elements of the group differ modulo W on some integer",
				Statement{
					Binders: "∀g h:permutation(complex).",
					Hypotheses: []string{
						"g ∈ nf_group(E).carrier",
						"h ∈ nf_group(E).carrier",
						"g ≠ h",
					},
					Conclusion: "∃x:complex. " +
						"    x ∈ nf_integers(E).carrier ∧ permutation_map(g, x) - permutation_map(h, x) ∉ W",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[symmetric_group.Permutation[Complex]]("g")
					h := b.FixAs[symmetric_group.Permutation[Complex]]("h")
					pair := b.Conjuncts(
						b.Assume(),
						"g lies in the group",
						"so does h",
						"g is not h")
					agree := b.SupposeNot()
					b.Show(
						"else g and h agree modulo W on the integers, so are equal",
						By(
							galois,
							unramified,
							above,
							pair[0],
							pair[1],
							pair[2],
							agree,
							At(UnramifiedCongruentEqual, E, p, W, g, h)))
				}))
			oneIn := a.Have(
				"one is an integer",
				"complex_of_real(&1) ∈ nf_integers(E).carrier",
				By(Normalized, host, arithmetic, comm_ring.OneIn.Read(ring)))
			closed := a.Have(
				"the integers are closed under sums, differences, products and negatives",
				Statement{
					Binders: "∀x y:complex.",
					Hypotheses: []string{
						"x ∈ nf_integers(E).carrier",
						"y ∈ nf_integers(E).carrier",
					},
					Conclusion: "x + y ∈ nf_integers(E).carrier ∧ " +
						"x - y ∈ nf_integers(E).carrier ∧ " +
						"x * y ∈ nf_integers(E).carrier ∧ " +
						"-x ∈ nf_integers(E).carrier",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					y := b.FixAs[Complex]("y")
					both := b.Assume()
					b.Show(
						"the ring operations of the integers are those of ℂ",
						By(
							Normalized,
							host,
							arithmetic,
							groupSetting.Sub,
							both,
							comm_ring.AddIn.Read(ring).AsFact().At(x, y),
							comm_ring.SubIn.Read(ring).AsFact().At(x, y),
							comm_ring.MulIn.Read(ring).AsFact().At(x, y),
							comm_ring.NegIn.Read(ring).AsFact().At(x)))
				}))
			zeroIn := a.Have(
				"W^L contains zero",
				"complex_of_real(&0) ∈ ideal_pow(nf_integers(E), W, L)",
				By(Normalized, host, arithmetic, power, ring_ideal.IdealZero.At(integers, I)))
			sums := a.Have(
				"W^L is closed under sums",
				Statement{
					Binders: "∀x y:complex.",
					Hypotheses: []string{
						"x ∈ ideal_pow(nf_integers(E), W, L)",
						"y ∈ ideal_pow(nf_integers(E), W, L)",
					},
					Conclusion: "x + y ∈ ideal_pow(nf_integers(E), W, L)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					y := b.FixAs[Complex]("y")
					both := b.Assume()
					b.Show(
						"an ideal is closed under sums",
						By(Normalized, host, arithmetic, power, both, ring_ideal.IdealAdd.At(integers, I, x, y)))
				}))
			absorbs := a.Have(
				"W^L absorbs multiplication by integers",
				Statement{
					Binders: "∀r x:complex.",
					Hypotheses: []string{
						"r ∈ nf_integers(E).carrier",
						"x ∈ ideal_pow(nf_integers(E), W, L)",
					},
					Conclusion: "r * x ∈ ideal_pow(nf_integers(E), W, L)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Complex]("r")
					x := b.FixAs[Complex]("x")
					both := b.Assume()
					b.Show(
						"an ideal absorbs multiplication",
						By(Normalized, host, arithmetic, power, both, ring_ideal.IdealMul.At(integers, I, r, x)))
				}))
			automorphisms := a.Have(
				"each element of the group fixes one, maps the "+
					"integers into themselves and is multiplicative there",
				Statement{
					Binders: "∀g:permutation(complex).",
					Hypotheses: []string{
						"g ∈ nf_group(E).carrier",
					},
					Conclusion: "permutation_map(g, &1) = &1 ∧ " +
						"(∀x:complex. x ∈ nf_integers(E).carrier ⇒ permutation_map(g, x) ∈ nf_integers(E).carrier) ∧ " +
						"(∀x y:complex. " +
						"    x ∈ nf_integers(E).carrier ∧ y ∈ nf_integers(E).carrier ⇒ " +
						"    permutation_map(g, x * y) = permutation_map(g, x) * permutation_map(g, y))",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[symmetric_group.Permutation[Complex]]("g")
					gIn := b.Assume()
					automorphism := b.Conjuncts(
						GroupPremises(
							b.Have(
								"g lies in the Galois group of E over F",
								"g ∈ nf_relative_group(F, E).carrier",
								By(Normalized, gIn, base[1])),
							groupSetting.Automorphisms.At(g)),
						"g is a ring automorphism of the integers",
						"fixing F")[0]
					homomorphism := b.Conjuncts(
						GroupPremises(automorphism, ring_homomorphism.AutomorphismHomomorphisms.At(integers, g)),
						"g is a ring homomorphism of the integers",
						"and so is its inverse")[0]
					fixesOne := b.Have(
						"a ring homomorphism fixes one",
						"permutation_map(g, &1) = &1",
						By(Normalized, host, arithmetic, ring_homomorphism.MapOne.Read(homomorphism)))
					into := b.Have(
						"it maps the integers into themselves",
						"∀x:complex. x ∈ nf_integers(E).carrier ⇒ permutation_map(g, x) ∈ nf_integers(E).carrier",
						By(ring_homomorphism.MapIn.Read(homomorphism)))
					multiplicative := b.Have(
						"and is multiplicative",
						Statement{
							Binders: "∀x y:complex.",
							Hypotheses: []string{
								"x ∈ nf_integers(E).carrier",
								"y ∈ nf_integers(E).carrier",
							},
							Conclusion: "permutation_map(g, x * y) = permutation_map(g, x) * permutation_map(g, y)",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Complex]("x")
							y := c.FixAs[Complex]("y")
							both := c.Assume()
							c.Show(
								"the integers multiply as ℂ does",
								By(
									Normalized,
									host,
									arithmetic,
									both,
									ring_homomorphism.MapMul.Read(homomorphism).AsFact().At(x, y)))
						}))
					b.Show(
						"so g fixes one, maps the integers into themselves and is multiplicative there",
						By(fixesOne, into, multiplicative))
				}))
			setting := a.Have(
				"the integers, W^L and the group satisfy the setting",
				"«setting»(nf_integers(E).carrier, ideal_pow(nf_integers(E), W, L), nf_group(E).carrier)",
				By(oneIn, closed, zeroIn, sums, absorbs, automorphisms))
			separated := a.Have(
				"distinct elements of the group are separated by a unit modulo W^L",
				"«separated»(nf_integers(E).carrier, ideal_pow(nf_integers(E), W, L), nf_group(E).carrier)",
				Derive(func(b *Argument) {
					g := b.FixAs[symmetric_group.Permutation[Complex]]("g")
					h := b.FixAs[symmetric_group.Permutation[Complex]]("h")
					pair := b.Conjuncts(
						b.Assume(),
						"g lies in the group",
						"so does h",
						"g is not h")
					x, outside := b.UnpackAs[Complex](
						GroupPremises(pair[1], pair[0], b.Have(
							"h is not g",
							"h ≠ g",
							By(pair[2])), distinct.At(h, g)),
						"x")
					xParts := b.Conjuncts(
						outside,
						"x is an integer",
						"h(x) − g(x) lies outside W")
					u := b.TermAs[Complex]("permutation_map(h, x) - permutation_map(g, x)")
					uIn := b.Have(
						"h(x) − g(x) is an integer",
						"permutation_map(h, x) - permutation_map(g, x) ∈ nf_integers(E).carrier",
						By(xParts[0], pair[0], pair[1], automorphisms.At(h), automorphisms.At(g), closed))
					v, t, unit := b.Unpack2As[Complex, Complex](
						GroupPremises(
							maximal, uIn, xParts[1], ring_ideal.MaximalPowerUnitModulo.Read(ring).AsFact().At(W, u, L)),
						"v",
						"t")
					parts := b.Conjuncts(
						unit,
						"v is an integer",
						"t lies in W^L",
						"1 = v·(h(x) − g(x)) + t")
					b.Take(x)
					b.Take(v)
					b.Show(
						"(h(x) − g(x))·v − 1 is −t, which lies in W^L",
						By(
							xParts[0],
							parts[0],
							b.Have(
								"(h(x) − g(x))·v − 1 = −t",
								"(permutation_map(h, x) - permutation_map(g, x)) * v - complex_of_real(&1) = -t",
								ByArith(host, arithmetic, parts[2])),
							b.Have(
								"−t lies in W^L",
								"-t ∈ ideal_pow(nf_integers(E), W, L)",
								By(Normalized, arithmetic, host, power, parts[1], ring_ideal.IdealNeg.Read(ring).At(I, t)))))
				}))
			finiteG := a.Have(
				"the group is finite",
				"finite(nf_group(E).carrier)",
				By(Normalized, groupSetting.FiniteGroup, base[1]))
			a.Show(
				"every family of integers indexed by the group is realized modulo W^L, by interpolation",
				By(setting, separated, finiteG, integral, At(interpolate, O, I, G, c)))
		})
	}),
})}
