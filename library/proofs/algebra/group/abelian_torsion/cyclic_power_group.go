// cyclic_power_group.go — the group (ℤ/n)^s on sequences of residues: it is
// an abelian group, a cyclic group of order n is isomorphic to its case s = 1,
// and reduction modulo n carries the additive group of the integers onto that
// case with kernel nℤ; so every finite nonempty set is the carrier of an
// abelian group.

package abelian_torsion

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_congruence"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CyclicPowerGroupAbelian — for n > 0 the sequences of s residues modulo n,
// added coordinate by coordinate, form an abelian group: below s each group
// law is a law of addition modulo n, and beyond s every member is zero.
var CyclicPowerGroupAbelian = cyclicPowerGroupAbelianThm{family.Add(registry.ProofEntry{
	Name: "CyclicPowerGroupAbelian",
	Key:  "prop_3ef068a231e9739b",
	Build: family.Theorem(Statement{
		Binders:    "∀n s:num.",
		Hypotheses: []string{"0 < n"},
		Conclusion: "abelian_group_on(cyclic_power_group(n, s))",
	}, func(a *Argument, n, s *Expr[Nat], positive Fact) {
		residue := a.Have(
			"a residue modulo n lies below n",
			"∀m:num. rem(m, n) < n",
			a.ForEach(func(m *Expr[Nat]) Action { return ByArith(positive, nat_div_mod.Division.At(m, n)) }))
		a.Show(
			"each group law holds coordinate by coordinate",
			Unfold(abelian_group.AbelianGroupOn),
			Unfold(group.GroupOn),
			SplitConjAll(
				Case(
					"the zero sequence is a member",
					By(positive)),
				Case(
					"a sum, reduced modulo n below s and zero beyond, is a member",
					By(residue, nat_order.NotLessThan)),
				Case(
					"so is a negative",
					By(residue, nat_order.NotLessThan)),
				Case(
					"reduction after each addition associates, coordinate by coordinate",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("x")
						b.FixAs[Fun[Nat, Nat]]("y")
						b.FixAs[Fun[Nat, Nat]]("z")
						b.Assume()
						b.Do(Funext())
						b.FixAs[Nat]("i")
						b.Show(
							"at coordinate i the two sums reduce alike",
							By(nat_div_mod.ModAddAssoc.At(
								b.TermAs[Nat]("x(i)"),
								b.TermAs[Nat]("y(i)"),
								b.TermAs[Nat]("z(i)"),
								n)))
					})),
				Case(
					"zero is a left identity: a member's coordinates are residues below s and zero beyond",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("x")
						coordinates := b.Conjuncts(
							b.Assume(),
							"below s, x is a residue",
							"beyond s, x is zero")
						b.Do(Funext())
						i := b.FixAs[Nat]("i")
						b.Show(
							"a residue reduces to itself",
							ByArith(
								coordinates[0].At(i),
								coordinates[1].At(i),
								nat_div_mod.ModLessThan.At(b.TermAs[Nat]("x(i)"), n)))
					})),
				Case(
					"the negative of a member is a left inverse",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("x")
						coordinates := b.Conjuncts(
							b.Assume(),
							"below s, x is a residue",
							"beyond s, x is zero")
						b.Do(Funext())
						i := b.FixAs[Nat]("i")
						b.Show(
							"below s the coordinate and its negative add up to n, a residue of zero",
							ByArith(
								coordinates[0].At(i),
								coordinates[1].At(i),
								nat_div_mod.ModAddModLeft.At(b.TermAs[Nat]("n - x(i)"), b.TermAs[Nat]("x(i)"), n),
								nat_div_mod.ModRefl.At(n)))
					})),
				Case(
					"addition commutes",
					ByArith())))
	}),
})}

// CyclicPowerGroupOneCarrier — the members of (ℤ/n)^1 are the sequences
// (k, 0, 0, …) with k < n: a residue below n at 0, and zero beyond.
var CyclicPowerGroupOneCarrier = cyclicPowerGroupOneCarrierThm{family.Add(registry.ProofEntry{
	Name: "CyclicPowerGroupOneCarrier",
	Key:  "prop_6f6fb708c1e0324e",
	Build: family.Theorem(
		"∀n:num. cyclic_power_group(n, 1).carrier = {λi:num. COND(i = 0, k, 0) | k:num | k < n}",
		func(a *Argument, n *Expr[Nat]) {
			a.Do(Unfold(CyclicPowerGroupDef), Simp(Fwd(set_basic.Extension)))
			a.FixAs[Fun[Nat, Nat]]("x")
			a.Iff()
			a.Forward(
				"a member is the sequence (x(0), 0, 0, …)",
				func(b *Argument, member Fact) {
					coordinates := b.Conjuncts(
						member,
						"at 0, x is a residue",
						"from 1 on, x vanishes")
					b.Do(Simp(
						Fwd(set_basic.SetMemberDef),
						Fwd(set_basic.SetComprehensionDef),
						Fwd(set_basic.ComprehensionSpecDef)))
					b.Take(b.TermAs[Nat]("x(0)"))
					b.Do(Funext())
					b.Show(
						"x(0) is below n, and x vanishes away from 0",
						SplitConj(
							Case(
								"x(0) is a residue",
								ByArith(coordinates[0].At(b.TermAs[Nat]("0")))),
							Case(
								"x vanishes at every positive index",
								By(Normalized, coordinates[1], nat_order.OneLessEqIffNonzero))))
				})
			a.Backward(
				"a sequence (k, 0, 0, …) with k < n is a member",
				func(b *Argument, image Fact) {
					_, defining := b.UnpackAs[Nat](image, "k")
					parts := b.Conjuncts(
						defining,
						"k is a residue",
						"x is (k, 0, 0, …)")
					b.Show(
						"its first coordinate is the residue and the rest vanish",
						ByArith(parts[0], parts[1]))
				})
		}),
})}

// CyclicIsomorphicResidues — a cyclic group of order n is isomorphic to the
// residues modulo n: a generator g has order n, and (k, 0, 0, …) ↦ g^k carries
// (ℤ/n)^1 one to one onto the group, so its inverse is an isomorphism.
var CyclicIsomorphicResidues = cyclicIsomorphicResiduesThm{family.Add(registry.ProofEntry{
	Name: "CyclicIsomorphicResidues",
	Key:  "prop_126fbc394499aa49",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀n:num.",
		Hypotheses: []string{"cyclic_group(G)", "has_size(G.carrier, n)"},
		Conclusion: "group_isomorphic(G, cyclic_power_group(n, 1))",
	}, func(a *Argument, G *Expr[GroupOps[A]], n *Expr[Nat], cyclic, size Fact) {
		generated := a.Conjuncts(
			a.Unfolded(cyclic, cyclic_group.CyclicGroupDef),
			"G is a group",
			"some member generates G")
		g, gIn := a.UnpackAs[A](generated[1], "g")
		generator := a.Conjuncts(
			gIn,
			"g lies in G",
			"the powers of g fill G")
		order := a.Conjuncts(
			a.Have(
				"g has order n, the size of G",
				"0 < n ∧ group_element_order(G, g) = n",
				By(
					Normalized,
					generated[0],
					generator[0],
					generator[1],
					size,
					cyclic_group.FiniteOrderPositive.At(G, g),
					cyclic_group.CardCyclicSubgroup.At(G, g),
					cardinality.HasSizeDef)),
			"n is positive",
			"g has order n")
		homomorphism := a.Have(
			"(k, 0, 0, …) ↦ g^k is a homomorphism, g having order n",
			"group_homomorphism(cyclic_power_group(n, 1), G, λb:num → num. «power»(G, g, b(0)))",
			Unfold(group_homomorphism.GroupHomomorphism),
			SplitConjAll(
				Case(
					"the residues form a group",
					By(order[0], At(CyclicPowerGroupAbelian, n, a.TermAs[Nat]("1")), abelian_group.GroupOn)),
				Case(
					"so does G",
					By(generated[0])),
				Case(
					"a power of g lies in G",
					By(generated[0], generator[0], group.PowIn)),
				Case(
					"g^(rem(k + m, n)) = g^k · g^m",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("x")
						b.FixAs[Fun[Nat, Nat]]("y")
						b.Show(
							"reducing the exponent modulo the order of g leaves the power",
							ByArith(
								generated[0],
								generator[0],
								order[1],
								cyclic_group.PowRemOrder.At(G, g, b.TermAs[Nat]("x(0) + y(0)")),
								group.PowAdd.At(G, g, b.TermAs[Nat]("x(0)"), b.TermAs[Nat]("y(0)"))))
					}))))
		oneToOne := a.Have(
			"it is one to one: g^k = g^m with k, m < n forces k = m",
			Statement{
				Binders: "∀x y:num → num.",
				Hypotheses: []string{
					"x ∈ cyclic_power_group(n, 1).carrier",
					"y ∈ cyclic_power_group(n, 1).carrier",
					"«power»(G, g, x(0)) = «power»(G, g, y(0))",
				},
				Conclusion: "x = y",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				given := b.Conjuncts(
					b.Assume(),
					"x is a residue sequence",
					"so is y",
					"they give one power of g")
				_, xk := b.UnpackAs[Nat](b.Simplified(given[0], Fwd(CyclicPowerGroupOneCarrier)), "k")
				_, ym := b.UnpackAs[Nat](b.Simplified(given[1], Fwd(CyclicPowerGroupOneCarrier)), "m")
				b.Show(
					"x = (k, 0, 0, …) and y = (m, 0, 0, …) with g^k = g^m, so k = m",
					BySets(
						given[2],
						xk,
						ym,
						generated[0],
						generator[0],
						order[1],
						cyclic_group.PowersBelowOrderInjective.At(G, g),
						functions.InjectiveOnDef))
			}))
		onto := a.Have(
			"it is onto: its image is the powers of g below n, which fill G",
			"image(λb:num → num. «power»(G, g, b(0)), cyclic_power_group(n, 1).carrier) = G.carrier",
			Simp(
				Fwd(CyclicPowerGroupOneCarrier),
				Fwd(set_image.SimpleImageGen),
				Rev(set_image.ImageCompose),
				Fwd(functions.ComposeApply)),
			By(
				generated[0],
				generator[0],
				generator[1],
				order[0],
				order[1],
				cyclic_group.CyclicSubgroupPowersBelowOrder.At(G, g)))
		isomorphism := a.Have(
			"so it is an isomorphism of the residues onto G",
			"group_isomorphism(cyclic_power_group(n, 1), G, λb:num → num. «power»(G, g, b(0)))",
			By(homomorphism, oneToOne, onto, functions.InjectiveOnDef, group_homomorphism.GroupIsomorphismDef))
		a.Show(
			"and its inverse is an isomorphism of G onto the residues",
			By(isomorphism, group_isomorphism.IsomorphismInverse, group_isomorphism.GroupIsomorphicDef))
	}),
})}

// IntegerResidueHomomorphism — for n > 0, reduction modulo n is a
// homomorphism of the additive group of the integers onto the residues
// (ℤ/n)^1 whose kernel is the multiples of n: the residue of a sum is the sum
// of the residues reduced, and a residue k < n is the residue of k itself.
var IntegerResidueHomomorphism = integerResidueHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "IntegerResidueHomomorphism",
	Key:  "prop_e904056644f290f0",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Hypotheses: []string{"0 < n"},
		Conclusion: "group_homomorphism(additive_group(int_ring), cyclic_power_group(n, 1), «residue») ∧ " +
			"image(«residue», 𝕌) = cyclic_power_group(n, 1).carrier ∧ " +
			"(∀z:int. «residue»(z) = cyclic_power_group(n, 1).one ⇔ &n ∣ z)",
		Abbrev: Abbrev{
			{Name: "residue", Text: "λz:int. λi:num. COND(i = 0, num_of_int(rem(z, &n)), 0)"},
		},
	}, func(a *Argument, n *Expr[Nat], positive Fact) {
		modulus := a.TermAs[Int]("&n")
		residue := a.Have(
			"the residue of z modulo n is a natural number below n",
			"∀z:int. &num_of_int(rem(z, &n)) = rem(z, &n) ∧ num_of_int(rem(z, &n)) < n",
			Derive(func(b *Argument) {
				z := b.FixAs[Int]("z")
				b.Show(
					"a remainder lies in [0, n)",
					ByArith(
						positive,
						int_div_rem.RemNonneg.At(z, modulus),
						int_div_rem.RemBelowDivisor.At(z, modulus),
						int_embed.NumOfInt.At(b.TermAs[Int]("rem(z, &n)"))))
			}))
		lifted := a.Have(
			"a natural number below n is its own residue",
			"∀k:num. k < n ⇒ num_of_int(rem(&k, &n)) = k",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				below := b.Assume()
				b.Show(
					"the remainder of k is k, read in the integers",
					By(
						Normalized,
						below,
						int_div_rem.OfNumRem.At(k, n),
						nat_div_mod.ModLessThan.At(k, n),
						int_embed.OfNumRetract.At(k)))
			}))
		a.Show(
			"reduction is a homomorphism onto the residues with kernel nℤ",
			SplitConjAll(
				Case(
					"reduction is a homomorphism",
					Unfold(group_homomorphism.GroupHomomorphism),
					SplitConjAll(
						Case(
							"the integers form an additive group",
							By(int_ring.AddGroupOn)),
						Case(
							"the residues form a group",
							By(positive, At(CyclicPowerGroupAbelian, n, a.TermAs[Nat]("1")), abelian_group.GroupOn)),
						Case(
							"a residue sequence is a member",
							Derive(func(b *Argument) {
								x := b.FixAs[Int]("x")
								b.Show(
									"its first coordinate lies below n",
									ByArith(residue.At(x)))
							})),
						Case(
							"the residue of a sum is the sum of the residues, reduced",
							Derive(func(b *Argument) {
								x := b.FixAs[Int]("x")
								y := b.FixAs[Int]("y")
								b.Assume()
								rx := b.TermAs[Nat]("num_of_int(rem(x, &n))")
								ry := b.TermAs[Nat]("num_of_int(rem(y, &n))")
								sum := b.Have(
									"in the first coordinate",
									"num_of_int(rem(x + y, &n)) = rem(num_of_int(rem(x, &n)) + num_of_int(rem(y, &n)), n)",
									ByArith(
										residue.At(x),
										residue.At(y),
										residue.At(b.TermAs[Int]("x + y")),
										int_congruence.RemOfSum.At(x, y, modulus),
										int_div_rem.OfNumRem.At(b.TermAs[Nat]("num_of_int(rem(x, &n)) + num_of_int(rem(y, &n))"), n),
										int_embed.OfNumAdd.At(rx, ry)))
								b.Do(Funext())
								b.FixAs[Nat]("i")
								b.Show(
									"and zero beyond it",
									ByArith(sum))
							})))),
				Case(
					"every residue sequence (k, 0, 0, …) is reached, from k itself",
					Simp(Fwd(CyclicPowerGroupOneCarrier)),
					BySets(residue, lifted)),
				Case(
					"the kernel is the multiples of n",
					Derive(func(b *Argument) {
						z := b.FixAs[Int]("z")
						b.Show(
							"a residue vanishes exactly when n divides",
							By(
								residue.At(z),
								int_div_rem.DividesIffRemZero.At(z, modulus),
								int_embed.OfNumRetract.At(b.TermAs[Nat]("0"))))
					}))))
	}),
})}

// FiniteSetAbelianGroup — a finite nonempty set S carries an abelian group: it
// is listed as δ(0), …, δ(n − 1), n its size, with an inverse π
// (FiniteListing), so the map reading a residue modulo n at its coordinate as an
// index of the list takes the cyclic group of order n one-to-one onto S, and
// carries the group to S (AbelianGroupTransport).
var FiniteSetAbelianGroup = finiteSetAbelianGroupThm{family.Add(registry.ProofEntry{
	Name: "FiniteSetAbelianGroup",
	Key:  "prop_654fbc48c0dda6bc",
	Reading: "Every finite nonempty set is the carrier of an abelian group: " +
		"the cyclic group of its order, carried along a listing of the set.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "∃G:group_ops(A). abelian_group_on(G) ∧ G.carrier = S",
		Abbrev: Abbrev{
			{Name: "residues", Text: "cyclic_power_group(card(S), 1)"},
		},
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		finite, nonempty Fact,
	) {
		listed := a.Have(
			"S is listed by the numbers below its size, with an inverse",
			"∃δ:(num → A). ∃π:(A → num). "+
				"    (∀i:num. i < card(S) ⇒ δ(i) ∈ S ∧ π(δ(i)) = i) ∧ (∀d:A. d ∈ S ⇒ π(d) < card(S) ∧ δ(π(d)) = d)",
			By(finite, num_segment.FiniteListing))
		_, _, listing := a.Unpack2(listed, "δ", "π")
		parts := a.Conjuncts(
			listing,
			"the list runs in S, read back by π",
			"every point of S is listed at its index")
		runs, covers := parts[0], parts[1]
		positive := a.Have(
			"S has a point, so its size is positive",
			"0 < card(S)",
			ByArith(finite, nonempty, At(cardinality.CardEqZero, S)))
		abelian := a.Have(
			"the residues modulo the size form an abelian group",
			"abelian_group_on(«residues»)",
			By(positive, CyclicPowerGroupAbelian))
		oneToOne := a.Have(
			"reading a residue at its coordinate as an index of the list is one-to-one",
			"injective_on(«residues».carrier, λr:(num → num). δ(r(0)))",
			Simp(Fwd(CyclicPowerGroupOneCarrier), Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				given := b.Assume()
				b.Show(
					"residues listed at one point have one coordinate, read back by π",
					BySets(runs, given))
			}))
		onto := a.Have(
			"and takes the residues onto S",
			"image(λr:(num → num). δ(r(0)), «residues».carrier) = S",
			Simp(Fwd(CyclicPowerGroupOneCarrier)),
			BySets(covers, runs))
		a.Show(
			"carried along the list, the residues are an abelian group on S",
			By(abelian, oneToOne, onto, abelian_group.AbelianGroupTransport))
	}),
})}
