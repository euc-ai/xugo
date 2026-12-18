// field_automorphism.go — the chapter: the automorphisms of a subfield M
// fixing a subfield K, as permutations of the field's type that move no
// point outside M; the group they form, where over a finite extension each
// member has an order dividing the group's size, a map of a finite extension
// that keeps its operations and fixes the base is one of them, and two of
// them that agree on generators are equal; the automorphisms of a field over
// k read as its ring automorphisms fixing k; and the field a set of them
// fixes.

package field_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The definitions
// ---------------------------------------------------------------------------

// FieldAutomorphismsDef — `field_automorphisms(L, K, M)`, Aut_K(M): the
// permutations of the type that move no point outside M (the symmetric
// group of M), keep the sum and the product of members of M, and fix
// every member of K. A permutation fixing the complement of M carries M
// onto itself, so these are the automorphisms of M fixing K, each made a
// permutation of the whole type by the identity outside M.
var FieldAutomorphismsDef = fieldAutomorphismsDefThm{family.Define(registry.DefEntry{
	Name:  "FieldAutomorphismsDef",
	Key:   "prop_edccfa909457a95e",
	Const: "field_automorphisms",
	Type:  "field_ops(A) → set(A) → set(A) → set(permutation(A))",
	Equations: []string{
		"∀L:field_ops(A). ∀K M:set(A). " +
			"    field_automorphisms(L, K, M) = " +
			"    {p:permutation(A) | " +
			"        p ∈ symmetric_group(M) ∧ " +
			"        (∀x y:A. " +
			"            x ∈ M ∧ y ∈ M ⇒ " +
			"            permutation_map(p, L.add(x, y)) = " +
			"            L.add(permutation_map(p, x), permutation_map(p, y))) ∧ " +
			"        (∀x y:A. " +
			"            x ∈ M ∧ y ∈ M ⇒ " +
			"            permutation_map(p, L.mul(x, y)) = " +
			"            L.mul(permutation_map(p, x), permutation_map(p, y))) ∧ " +
			"        (∀x:A. x ∈ K ⇒ permutation_map(p, x) = x)}",
	},
})}

// GaloisGroupDef — `galois_group(L, K, M)`: the automorphisms of M fixing K
// as a group of permutations, under composition. It is Aut_K(M) for any
// K ⊆ M, whether or not M is Galois over K.
var GaloisGroupDef = galoisGroupDefThm{family.Define(registry.DefEntry{
	Name:  "GaloisGroupDef",
	Key:   "prop_e76ac631412bbd8a",
	Const: "galois_group",
	Type:  "field_ops(A) → set(A) → set(A) → group_ops(permutation(A))",
	Equations: []string{
		"∀L:field_ops(A). ∀K M:set(A). " +
			"    galois_group(L, K, M) = restrict_group(permutation_group, field_automorphisms(L, K, M))",
	},
	Deps: []registry.EntryLike{FieldAutomorphismsDef},
})}

// FixedFieldDef — `fixed_field(M, H)`: the members of M every
// permutation of H fixes.
var FixedFieldDef = fixedFieldDefThm{family.Define(registry.DefEntry{
	Name:  "FixedFieldDef",
	Key:   "prop_2ebe0d53db330207",
	Const: "fixed_field",
	Type:  "set(A) → set(permutation(A)) → set(A)",
	Equations: []string{
		"∀M:set(A). ∀H:set(permutation(A)). " +
			"    fixed_field(M, H) = {x:A | x ∈ M ∧ (∀p:permutation(A). p ∈ H ⇒ permutation_map(p, x) = x)}",
	},
})}

// ---------------------------------------------------------------------------
// The automorphisms form a group
// ---------------------------------------------------------------------------

// AutomorphismMapsInto — an automorphism of M over K sends each member of M
// into M: it is a permutation moving no point outside M, which keeps M in M.
var AutomorphismMapsInto = automorphismMapsIntoThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismMapsInto",
	Key:  "prop_4a186d69ac0d329a",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_ops(A). ∀K M:set(A). ∀p:permutation(A). ∀x:A.",
		Hypotheses: []string{
			"p ∈ field_automorphisms(L, K, M)",
			"x ∈ M",
		},
		Conclusion: "permutation_map(p, x) ∈ M",
	},
		func(
			a *Argument,
			L *Expr[FieldOps[A]],
			K, M *Expr[Set[A]],
			p *Expr[Permutation[A]],
			x *Expr[A],
			automorphism, member Fact,
		) {
			a.Show(
				"p lies in the symmetric group of M, which keeps M in M",
				By(
					a.Unfolded(automorphism, FieldAutomorphismsDef),
					member,
					symmetric_group.SymmetricGroupMapsInto.At(M, p, x)))
		}),
})}

// AutomorphismsSubgroup — Aut_K(M) is a subgroup of the permutations of
// the type, inside the symmetric group of M. Composition preserves the
// defining laws; for the inverse, apply them to inverse images in M.
var AutomorphismsSubgroup = automorphismsSubgroupThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismsSubgroup",
	Key:  "prop_2d8c5317c79e1cb5",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A).",
		Conclusion: "subgroup(permutation_group, field_automorphisms(L, K, M)) ∧ " +
			"field_automorphisms(L, K, M) ⊆ symmetric_group(M)",
	},
		func(a *Argument, L field.FieldFact[on.L], K, M *Expr[Set[A]]) {
			permutationGroup := a.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
			symmetric := a.TermAs[Set[Permutation[A]]]("symmetric_group(M)")
			inside := a.Have(
				"an automorphism of M lies in its symmetric group",
				"field_automorphisms(L, K, M) ⊆ symmetric_group(M)",
				Unfold(FieldAutomorphismsDef),
				BySets())
			identity := a.Have(
				"the identity preserves the operations and fixes K",
				"permutation_identity ∈ field_automorphisms(L, K, M)",
				Unfold(FieldAutomorphismsDef),
				Unfold(symmetric_group.SymmetricGroupDef),
				By(symmetric_group.MapIdentity))
			compose := a.Have(
				"the composite of two automorphisms fixing K is another",
				Statement{
					Binders: "∀p q:permutation(A).",
					Hypotheses: []string{
						"p ∈ field_automorphisms(L, K, M)",
						"q ∈ field_automorphisms(L, K, M)",
					},
					Conclusion: "permutation_compose(p, q) ∈ field_automorphisms(L, K, M)",
				},
				Derive(func(b *Argument) {
					p, q := b.FixAs[Permutation[A]]("p"), b.FixAs[Permutation[A]]("q")
					both := b.Assume()
					unfolded := b.Unfolded(both, FieldAutomorphismsDef)
					laws := b.Have(
						"p and q permute M, preserve its operations and fix K",
						"p ∈ symmetric_group(M) ∧ "+
							"(∀u v:A. "+
							"    u ∈ M ∧ v ∈ M ⇒ "+
							"    permutation_map(p, u + v) = permutation_map(p, u) + permutation_map(p, v)) ∧ "+
							"(∀u v:A. "+
							"    u ∈ M ∧ v ∈ M ⇒ "+
							"    permutation_map(p, u * v) = permutation_map(p, u) * permutation_map(p, v)) ∧ "+
							"(∀u:A. u ∈ K ⇒ permutation_map(p, u) = u) ∧ "+
							"q ∈ symmetric_group(M) ∧ "+
							"(∀u v:A. "+
							"    u ∈ M ∧ v ∈ M ⇒ "+
							"    permutation_map(q, u + v) = permutation_map(q, u) + permutation_map(q, v)) ∧ "+
							"(∀u v:A. "+
							"    u ∈ M ∧ v ∈ M ⇒ "+
							"    permutation_map(q, u * v) = permutation_map(q, u) * permutation_map(q, v)) ∧ "+
							"(∀u:A. u ∈ K ⇒ permutation_map(q, u) = u)",
						BySets(unfolded))
					parts := b.Conjuncts(
						laws,
						"p permutes M",
						"p preserves sums",
						"p preserves products",
						"p fixes K",
						"q permutes M",
						"q preserves sums",
						"q preserves products",
						"q fixes K")
					pSym, pSum, pProduct, pFix := parts[0], parts[1], parts[2], parts[3]
					qSym, qSum, qProduct, qFix := parts[4], parts[5], parts[6], parts[7]
					composed := b.Have(
						"the composite satisfies the four automorphism conditions",
						"permutation_compose(p, q) ∈ symmetric_group(M) ∧ "+
							"(∀x y:A. "+
							"    x ∈ M ∧ y ∈ M ⇒ "+
							"    permutation_map(permutation_compose(p, q), x + y) = "+
							"    permutation_map(permutation_compose(p, q), x) + "+
							"    permutation_map(permutation_compose(p, q), y)) ∧ "+
							"(∀x y:A. "+
							"    x ∈ M ∧ y ∈ M ⇒ "+
							"    permutation_map(permutation_compose(p, q), x * y) = "+
							"    permutation_map(permutation_compose(p, q), x) * "+
							"    permutation_map(permutation_compose(p, q), y)) ∧ "+
							"(∀x:A. x ∈ K ⇒ permutation_map(permutation_compose(p, q), x) = x)",
						SplitConjAll(
							Case(
								"the composite still permutes M",
								By(
									pSym,
									qSym,
									symmetric_group.SymmetricGroupSubgroup.At(M),
									group.SubgroupMul.At(permutationGroup, symmetric, p, q))),
							Case(
								"the composite preserves sums",
								Derive(func(c *Argument) {
									x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
									points := c.Assume()
									qx, qy := c.TermAs[A]("permutation_map(q, x)"), c.TermAs[A]("permutation_map(q, y)")
									c.Show(
										"q preserves the sum and p preserves the sum of its images in M",
										Simp(Fwd(symmetric_group.MapCompose)),
										By(
											qSym,
											points,
											qSum.At(x, y),
											pSum.At(qx, qy),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, x),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, y)))
								})),
							Case(
								"the composite preserves products",
								Derive(func(c *Argument) {
									x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
									points := c.Assume()
									qx, qy := c.TermAs[A]("permutation_map(q, x)"), c.TermAs[A]("permutation_map(q, y)")
									c.Show(
										"q preserves the product and p preserves the product of its images in M",
										Simp(Fwd(symmetric_group.MapCompose)),
										By(
											qSym,
											points,
											qProduct.At(x, y),
											pProduct.At(qx, qy),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, x),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, y)))
								})),
							Case(
								"the composite fixes K",
								Derive(func(c *Argument) {
									x := c.FixAs[A]("x")
									inK := c.Assume()
									c.Show(
										"both factors fix x",
										Simp(Fwd(symmetric_group.MapCompose)),
										By(Normalized, inK, pFix.At(x), qFix.At(x)))
								}))))
					conditions := b.Conjuncts(
						composed,
						"the composite permutes M",
						"the composite preserves sums",
						"the composite preserves products",
						"the composite fixes K")
					b.Show(
						"the composite is an automorphism fixing K",
						Unfold(FieldAutomorphismsDef),
						BySets(conditions[0], conditions[1], conditions[2], conditions[3]))
				}))
			inverse := a.Have(
				"the inverse of an automorphism fixing K is another",
				Statement{
					Binders: "∀p:permutation(A).",
					Hypotheses: []string{
						"p ∈ field_automorphisms(L, K, M)",
					},
					Conclusion: "permutation_inverse(p) ∈ field_automorphisms(L, K, M)",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[Permutation[A]]("p")
					aut := b.Assume()
					unfolded := b.Unfolded(aut, FieldAutomorphismsDef)
					laws := b.Have(
						"p permutes M, preserves its operations and fixes K",
						"p ∈ symmetric_group(M) ∧ "+
							"(∀u v:A. "+
							"    u ∈ M ∧ v ∈ M ⇒ "+
							"    permutation_map(p, u + v) = permutation_map(p, u) + permutation_map(p, v)) ∧ "+
							"(∀u v:A. "+
							"    u ∈ M ∧ v ∈ M ⇒ "+
							"    permutation_map(p, u * v) = permutation_map(p, u) * permutation_map(p, v)) ∧ "+
							"(∀u:A. u ∈ K ⇒ permutation_map(p, u) = u)",
						BySets(unfolded))
					parts := b.Conjuncts(
						laws,
						"p permutes M",
						"p preserves sums",
						"p preserves products",
						"p fixes K")
					pSym, pSum, pProduct, pFix := parts[0], parts[1], parts[2], parts[3]
					q := b.TermAs[Permutation[A]]("permutation_inverse(p)")
					qSym := b.Have(
						"the inverse still permutes M",
						"permutation_inverse(p) ∈ symmetric_group(M)",
						By(
							pSym,
							symmetric_group.SymmetricGroupSubgroup.At(M),
							group.SubgroupInv.At(permutationGroup, symmetric, p)))
					preserved := b.Have(
						"the inverse preserves the operations and fixes K",
						"(∀x y:A. "+
							"    x ∈ M ∧ y ∈ M ⇒ "+
							"    permutation_map(permutation_inverse(p), x + y) = "+
							"    permutation_map(permutation_inverse(p), x) + permutation_map(permutation_inverse(p), y)) ∧ "+
							"(∀x y:A. "+
							"    x ∈ M ∧ y ∈ M ⇒ "+
							"    permutation_map(permutation_inverse(p), x * y) = "+
							"    permutation_map(permutation_inverse(p), x) * permutation_map(permutation_inverse(p), y)) ∧ "+
							"(∀x:A. x ∈ K ⇒ permutation_map(permutation_inverse(p), x) = x)",
						SplitConjAll(
							Case(
								"the inverse preserves sums",
								Derive(func(c *Argument) {
									x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
									points := c.Assume()
									qx, qy :=
										c.TermAs[A]("permutation_map(permutation_inverse(p), x)"),
										c.TermAs[A]("permutation_map(permutation_inverse(p), y)")
									forward := c.Have(
										"p sends the sum of inverse images to x + y",
										"permutation_map(p, "+
											"    permutation_map(permutation_inverse(p), x) + permutation_map(permutation_inverse(p), y)) = "+
											"x + y",
										By(
											qSym,
											points,
											symmetric_group.MapInverseRight.At(p, x),
											symmetric_group.MapInverseRight.At(p, y),
											pSum.At(qx, qy),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, x),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, y)))
									c.Show(
										"the left inverse returns the sum of inverse images",
										By(
											forward,
											symmetric_group.MapInverse.At(
												p,
												c.TermAs[A](
													"permutation_map(permutation_inverse(p), x) + permutation_map(permutation_inverse(p), y)"))))
								})),
							Case(
								"the inverse preserves products",
								Derive(func(c *Argument) {
									x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
									points := c.Assume()
									qx, qy :=
										c.TermAs[A]("permutation_map(permutation_inverse(p), x)"),
										c.TermAs[A]("permutation_map(permutation_inverse(p), y)")
									forward := c.Have(
										"p sends the product of inverse images to x * y",
										"permutation_map(p, "+
											"    permutation_map(permutation_inverse(p), x) * permutation_map(permutation_inverse(p), y)) = "+
											"x * y",
										By(
											qSym,
											points,
											symmetric_group.MapInverseRight.At(p, x),
											symmetric_group.MapInverseRight.At(p, y),
											pProduct.At(qx, qy),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, x),
											symmetric_group.SymmetricGroupMapsInto.At(M, q, y)))
									c.Show(
										"the left inverse returns the product of inverse images",
										By(
											forward,
											symmetric_group.MapInverse.At(
												p,
												c.TermAs[A](
													"permutation_map(permutation_inverse(p), x) * permutation_map(permutation_inverse(p), y)"))))
								})),
							Case(
								"the inverse fixes K",
								Derive(func(c *Argument) {
									x := c.FixAs[A]("x")
									inK := c.Assume()
									c.Show(
										"the inverse returns a point already fixed by p",
										By(Normalized, inK, pFix.At(x), symmetric_group.MapInverse.At(p, x)))
								}))))
					conditions := b.Conjuncts(
						preserved,
						"the inverse preserves sums",
						"the inverse preserves products",
						"the inverse fixes K")
					b.Show(
						"the inverse is an automorphism fixing K",
						Unfold(FieldAutomorphismsDef),
						BySets(conditions[0], conditions[1], conditions[2], qSym))
				}))
			a.Show(
				"the defining subgroup conditions hold, inside the symmetric group of M",
				Unfold(group.SubgroupDef),
				BySets(compose, inverse, identity, inside))
		}),
})}

// GaloisGroupCarrier — the Galois group's carrier is the set of
// automorphisms it is made of.
var GaloisGroupCarrier = galoisGroupCarrierThm{family.Add(registry.ProofEntry{
	Name: "GaloisGroupCarrier",
	Key:  "prop_49361f4cfe25afa1",
	Build: family.Theorem("∀L:field_ops(A). ∀K M:set(A). "+
		"    galois_group(L, K, M).carrier = field_automorphisms(L, K, M)",
		func(a *Argument, L *Expr[FieldOps[A]], K, M *Expr[Set[A]]) {
			a.Show(
				"restricting the permutation group to the automorphisms gives them as its carrier",
				Simp(Fwd(GaloisGroupDef)),
				Basic())
		}),
})}

// GaloisGroupOn — the Galois group Aut_K(M) is a group on its set, under
// composition: it is a subgroup of the permutation group on the universe.
var GaloisGroupOn = galoisGroupOnThm{family.Add(registry.ProofEntry{
	Name: "GaloisGroupOn",
	Key:  "prop_e0ae9e5b24bc146d",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀K M:set(A).",
		Conclusion: "group_on(galois_group(L, K, M))",
	},
		func(a *Argument, L field.FieldFact[on.L], K, M *Expr[Set[A]]) {
			permutations := a.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
			automorphisms := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, K, M)")
			subgroup := a.Have(
				"the automorphisms fixing K form a subgroup",
				"subgroup(permutation_group, field_automorphisms(L, K, M))",
				By(L, AutomorphismsSubgroup))
			a.Show(
				"the subgroup is a group on its own set",
				By(
					Normalized,
					symmetric_group.PermutationGroupOn,
					subgroup,
					GaloisGroupDef.At(a.TermAs[FieldOps[A]]("L"), K, M),
					group.SubgroupGroupOn.At(permutations, automorphisms)))
		}),
})}

// GaloisGroupSubgroup — the subgroups of the Galois group Aut_K(M) are the
// groups of permutations made of automorphisms of M fixing K. Both sides say
// that H holds the identity and is closed under composition and inverse; the
// Galois group's carrier is Aut_K(M), and the permutation group's is every
// permutation.
var GaloisGroupSubgroup = galoisGroupSubgroupThm{family.Add(registry.ProofEntry{
	Name: "GaloisGroupSubgroup",
	Key:  "prop_785bb63211a8ea72",
	Build: family.Theorem("∀L:field_ops(A). ∀K M:set(A). ∀H:set(permutation(A)). "+
		"    subgroup(galois_group(L, K, M), H) ⇔ "+
		"    subgroup(permutation_group, H) ∧ H ⊆ field_automorphisms(L, K, M)",
		func(a *Argument, L *Expr[FieldOps[A]], K, M *Expr[Set[A]], H *Expr[Set[Permutation[A]]]) {
			a.Show(
				"both sides ask that H hold the identity and be "+
					"closed under composition and inverse, inside Aut_K(M)",
				Simp(Fwd(group.SubgroupDef), Fwd(GaloisGroupDef)),
				By(set_order.SubsetUniv.At(H)))
		}),
})}

// GaloisGroupPower — the powers of any permutation s taken in the Galois
// group are its powers under composition, whether or not s is an
// automorphism: the Galois group multiplies as the permutation group does,
// with the same identity.
var GaloisGroupPower = galoisGroupPowerThm{family.Add(registry.ProofEntry{
	Name: "GaloisGroupPower",
	Key:  "prop_58bf09c55caaa49",
	Build: family.Theorem("∀L:field_ops(A). ∀K M:set(A). ∀s:permutation(A). ∀n:num. "+
		"    monoid_pow(galois_group(L, K, M).mul, galois_group(L, K, M).one, s, n) = "+
		"    permutation_pow(s, n)",
		func(a *Argument, L *Expr[FieldOps[A]], K, M *Expr[Set[A]], s *Expr[Permutation[A]], n *Expr[Nat]) {
			a.Show(
				"the Galois group keeps the composition and the identity of the permutation group",
				Simp(Fwd(GaloisGroupDef), Fwd(group.RestrictGroupDef)),
				By(symmetric_group.PermutationGroupPower.At(s), symmetric_group.PermutationGroupDef))
		}),
})}

// AutomorphismPowerIn — each power of an automorphism of M over K is one:
// the automorphisms are a group of permutations (AutomorphismsSubgroup),
// which holds the powers of its members.
var AutomorphismPowerIn = automorphismPowerInThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismPowerIn",
	Key:  "prop_1b97e9784d4feb5",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀n:num.",
		Hypotheses: []string{
			"p ∈ field_automorphisms(L, K, M)",
		},
		Conclusion: "permutation_pow(p, n) ∈ field_automorphisms(L, K, M)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			p *Expr[Permutation[A]],
			n *Expr[Nat],
			automorphism Fact,
		) {
			a.Show(
				"a group of permutations holds the powers of its members",
				By(
					automorphism,
					AutomorphismsSubgroup.Read(L).At(K, M),
					symmetric_group.PermutationPowerIn.At(
						a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, K, M)"),
						p,
						n)))
		}),
})}

// AutomorphismsTowerSubgroup — for K ⊆ E, the automorphisms fixing E form a
// subgroup of the Galois group of M over K: they fix K too, and they form a
// group of permutations.
var AutomorphismsTowerSubgroup = automorphismsTowerSubgroupThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismsTowerSubgroup",
	Key:  "prop_fd9a8bafd43a97aa",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E M:set(A).",
		Hypotheses: []string{
			"K ⊆ E",
		},
		Conclusion: "subgroup(galois_group(L, K, M), field_automorphisms(L, E, M))",
	},
		func(a *Argument, L field.FieldFact[on.L], K, E, M *Expr[Set[A]], smaller Fact) {
			autE := a.TermAs[Set[Permutation[A]]]("field_automorphisms(L, E, M)")
			a.Show(
				"Aut_E(M) lies in Aut_K(M) and is a subgroup of the permutations",
				By(
					smaller,
					AutomorphismsAntitone.Read(L).At(K, E, M),
					AutomorphismsSubgroup.Read(L).At(E, M),
					GaloisGroupSubgroup.At(a.TermAs[FieldOps[A]]("L"), K, M, autE)))
		}),
})}

// AutomorphismOrderFacts — an automorphism of a finite extension has an order,
// and the order divides the size of the automorphism group. In the finite
// Galois group s has a positive order dividing the group's size
// (cyclic_group.OrderDividesCard), the least positive exponent whose power is
// the identity; the powers there are the powers under composition
// (GaloisGroupPower), so that order is the order of s as a permutation.
var AutomorphismOrderFacts = automorphismOrderFactsThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismOrderFacts",
	Key:  "prop_7f650d4cc980e6e7",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀s:permutation(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"finite_extension(L, K, M)",
			"s ∈ field_automorphisms(L, K, M)",
		},
		Conclusion: "0 < permutation_order(s) ∧ " +
			"permutation_pow(s, permutation_order(s)) = permutation_identity ∧ " +
			"permutation_order(s) ∣ card(field_automorphisms(L, K, M))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			s *Expr[Permutation[A]],
			subK, subM, KInM, finiteM, inG Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("L")
			G := a.TermAs[group.GroupOps[Permutation[A]]]("galois_group(L, K, M)")
			e, eDef := a.LetAs[Nat]("e", "group_element_order(galois_group(L, K, M), s)")
			groupOn := a.Have(
				"the automorphisms form the Galois group",
				"group_on(galois_group(L, K, M))",
				By(GaloisGroupOn.Read(L).At(K, M)))
			inFinite := a.Have(
				"s lies in the Galois group, which is finite",
				"s ∈ galois_group(L, K, M).carrier ∧ finite(galois_group(L, K, M).carrier)",
				By(
					inG,
					subK,
					subM,
					KInM,
					finiteM,
					AutomorphismsBound.Read(L).At(K, M),
					GaloisGroupCarrier.At(ops, K, M)))
			divides := a.Have(
				"so the order e of s there is positive and divides the group's size",
				"0 < e ∧ e ∣ card(field_automorphisms(L, K, M))",
				By(
					Normalized,
					eDef,
					inFinite,
					GaloisGroupCarrier.At(ops, K, M),
					cyclic_group.OrderDividesCard.Read(groupOn).AsFact().At(s)))
			identity := a.Have(
				"the Galois group's identity is the identity permutation: each "+
					"is the zeroth power of s in its group, and the two powers agree",
				"galois_group(L, K, M).one = permutation_identity",
				By(
					GaloisGroupPower.At(ops, K, M, s, a.TermAs[Nat]("0")),
					comm_monoid.MonoidPowDef,
					symmetric_group.PermutationPowDef))
			returns := a.Have(
				"s^e is the identity",
				"permutation_pow(s, e) = permutation_identity",
				By(
					Normalized,
					eDef,
					identity,
					GaloisGroupPower.At(ops, K, M, s, e),
					cyclic_group.PowOrderIsOne.At(G, s)))
			least := a.Have(
				"no smaller positive power of s is the identity",
				"∀d:num. 0 < d ∧ permutation_pow(s, d) = permutation_identity ⇒ e ≤ d",
				Derive(func(b *Argument) {
					d := b.FixAs[Nat]("d")
					annihilates := b.Assume()
					b.Show(
						"the order is the least exponent whose power is the identity",
						By(
							Normalized,
							eDef,
							annihilates,
							identity,
							GaloisGroupPower.At(ops, K, M, s, d),
							cyclic_group.OrderLeast.At(G, s, d)))
				}))
			order := a.Have(
				"e is the order of s",
				"permutation_order(s) = e",
				By(divides, returns, least, symmetric_group.PermutationOrderUnique.At(s, e)))
			a.Do(order.Rw())
			a.Show(
				"e is positive, s^e is the identity, and e divides |G|",
				By(divides, returns))
		}),
})}

// EmbeddingPermutation — an embedding of M in L that fixes K and maps M
// onto M is represented on M by an automorphism of M over K: extend it by
// the identity off M and take the permutation of that bijection.
var EmbeddingPermutation = embeddingPermutationThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingPermutation",
	Key:  "prop_179619e2803daf90",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀f:(A → A).",
		Hypotheses: []string{
			"subfield(L, M)",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), f)",
			"∀x:A. x ∈ K ⇒ f(x) = x",
			"image(f, M) = M",
		},
		Conclusion: "∃p:permutation(A). " +
			"    p ∈ field_automorphisms(L, K, M) ∧ (∀x:A. x ∈ M ⇒ permutation_map(p, x) = f(x))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			f *Arrow[A, A],
			subfield, hom, fixesK, onto Fact,
		) {
			w, wDef := a.LetAs[Fun[A, A]]("w", "λx:A. COND(x ∈ M, f(x), x)")
			h, hDef := a.LetAs[Fun[A, A]]("h", "λy:A. COND(y ∈ M, inverse_on(M, f, y), y)")
			r, rDef := a.LetAs[Permutation[A]]("r", "permutation_of_map(w)")
			embeddingInjective := a.Have(
				"the field embedding is injective, as every homomorphism out of a subfield is",
				"injective_on(M, f)",
				By(
					L,
					subfield,
					hom,
					ring_homomorphism.SubfieldHomomorphismEmbedding.Read(L).At(a.TermAs[FieldOps[A]]("L"), M, f)))
			embeddingStable := a.Have(
				"the embedding maps M into itself",
				"∀x:A. x ∈ M ⇒ f(x) ∈ M",
				BySets(onto))
			mutualInverses := a.Have(
				"the extended map and its chosen inverse are mutual inverses",
				"∀x:A. h(w(x)) = x ∧ w(h(x)) = x",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.Cases(b.TermAs[Bool]("x ∈ M"))
					b.When(
						"x lies in M, where w is f and h inverts it",
						func(c *Argument, inM Fact) {
							c.Show(
								"f and its inverse on M undo each other at x",
								By(
									Normalized,
									embeddingStable.At(x),
									hDef,
									wDef,
									onto,
									embeddingInjective,
									inM,
									functions.InverseOnLeft.At(M, f, x),
									functions.InverseOnRight.At(M, f, x),
									functions.InverseOnIn.At(M, f, x)))
						})
					b.Otherwise(
						"x lies off M, where w and h are the identity",
						func(c *Argument, outside Fact) {
							c.Show(
								"neither map moves x",
								By(Normalized, outside, hDef, wDef))
						})
				}))
			globalBijection := a.Have(
				"extending by the identity gives a bijection of the ambient type",
				"injective_on(𝕌, w) ∧ image(w, 𝕌) = 𝕌",
				By(
					mutualInverses,
					functions.TwoSidedInverseBijection.At(a.TermAs[Set[A]]("𝕌"), a.TermAs[Set[A]]("𝕌"), w, h),
					set_basic.InUniv))
			permutationRepresentsMap := a.Have(
				"the canonical permutation represents the extended map",
				"permutation_map(r) = w",
				By(Normalized, rDef, globalBijection, symmetric_group.PermutationMembership.At(w)))
			permutationValues := a.Have(
				"the permutation is the embedding on M and the identity outside it",
				"∀x:A. (x ∈ M ⇒ permutation_map(r, x) = f(x)) ∧ (x ∉ M ⇒ permutation_map(r, x) = x)",
				By(Normalized, wDef, permutationRepresentsMap))
			fieldPermutation := a.Have(
				"the permutation belongs to the symmetric group of M",
				"r ∈ symmetric_group(M)",
				By(permutationValues, symmetric_group.InSymmetricGroup.At(M, r)))
			permutationOperations := a.Have(
				"the permutation preserves field addition and multiplication",
				Statement{
					Binders: "∀x y:A.",
					Hypotheses: []string{
						"x ∈ M",
						"y ∈ M",
					},
					Conclusion: "permutation_map(r, x + y) = permutation_map(r, x) + permutation_map(r, y) ∧ " +
						"permutation_map(r, x * y) = permutation_map(r, x) * permutation_map(r, y)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					bothIn := b.Assume()
					b.Show(
						"on M the permutation is f, which preserves both operations",
						By(
							Normalized,
							permutationValues.At(x),
							permutationValues.At(y),
							permutationValues.At(b.TermAs[A]("x + y")),
							permutationValues.At(b.TermAs[A]("x * y")),
							bothIn,
							subfield,
							field.SubfieldAdd.At(b.TermAs[FieldOps[A]]("L"), M, x, y),
							field.SubfieldMul.At(b.TermAs[FieldOps[A]]("L"), M, x, y),
							ring_homomorphism.MapAdd.Read(hom).AsFact().At(x, y),
							ring_homomorphism.MapMul.Read(hom).AsFact().At(x, y)))
				}))
			permutationFixesK := a.Have(
				"the permutation fixes K",
				"∀x:A. x ∈ K ⇒ permutation_map(r, x) = x",
				BySets(fixesK, permutationValues))
			automorphism := a.Have(
				"the permutation is an automorphism over K",
				"r ∈ field_automorphisms(L, K, M)",
				Unfold(FieldAutomorphismsDef),
				BySets(permutationOperations, permutationFixesK, fieldPermutation))
			a.Take(r)
			a.Show(
				"r is an automorphism over K and agrees with f on M",
				By(automorphism, permutationValues))
		}),
})}

// FiniteSubfieldAutomorphism — a map on M that keeps sums, products and one,
// fixes K and carries M into itself is an automorphism of M over K, when M is
// finite over K: it is a K-linear injection of a finite-dimensional space, so
// onto (field_extension.FiniteEmbeddingOnto).
var FiniteSubfieldAutomorphism = finiteSubfieldAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "FiniteSubfieldAutomorphism",
	Key:  "prop_9bbb89d3353e7304",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀f:(A → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"finite_extension(L, K, M)",
			"∀x y:A. x ∈ M ∧ y ∈ M ⇒ f(x + y) = f(x) + f(y)",
			"∀x y:A. x ∈ M ∧ y ∈ M ⇒ f(x * y) = f(x) * f(y)",
			"f(L.one) = L.one",
			"∀x:A. x ∈ K ⇒ f(x) = x",
			"∀x:A. x ∈ M ⇒ f(x) ∈ M",
		},
		Conclusion: "∃p:permutation(A). " +
			"    p ∈ field_automorphisms(L, K, M) ∧ (∀x:A. x ∈ M ⇒ permutation_map(p, x) = f(x))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			f *Expr[Fun[A, A]],
			subK, subM, KInM, finiteM, sums, products, unit, fixesK, into Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("L")
			inCarrier := a.Have(
				"M lies in L",
				"M ⊆ L.carrier",
				By(subM, field.SubfieldSubset.At(ops, M)))
			rings := a.Have(
				"M and L are commutative rings",
				"comm_ring_on(restrict_ring(field_ring(L), M)) ∧ comm_ring_on(field_ring(L))",
				By(subM, field.RingOn.Read(L), field.SubfieldCommRing.Read(L).At(M)))
			values := a.Have(
				"f carries M into L",
				"∀x:A. x ∈ M ⇒ f(x) ∈ L.carrier",
				BySets(into, inCarrier))
			ringsSpelled := a.Simplified(rings, Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef))
			homomorphism := a.Have(
				"f is a ring homomorphism from M to L",
				"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), f)",
				Simp(
					Fwd(ring_homomorphism.RingHomomorphism),
					Fwd(module_record.RestrictRingDef),
					Fwd(field.FieldRingDef)),
				By(ringsSpelled, values, sums, products, unit))
			inside := a.Have(
				"its image lies in M",
				"image(f, M) ⊆ M",
				BySets(into))
			onto := a.Have(
				"a K-linear embedding of a finite extension is onto",
				"image(f, M) = M",
				By(
					subK,
					subM,
					KInM,
					finiteM,
					homomorphism,
					fixesK,
					inside,
					field_extension.FiniteEmbeddingOnto.Read(L).At(K, M, f)))
			a.Show(
				"so it comes from an automorphism of M over K",
				By(subM, homomorphism, fixesK, onto, EmbeddingPermutation.Read(L).At(K, M, f)))
		}),
})}

// AutomorphismFixesUnits — an automorphism of a subfield M fixes zero and
// one: p(zero) is its own double, so zero; p(one) is its own square, and
// not zero since p is one-to-one, so one.
var AutomorphismFixesUnits = automorphismFixesUnitsThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismFixesUnits",
	Key:  "prop_aa69fad0ded70b61",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
		},
		Conclusion: "permutation_map(p, L.zero) = L.zero ∧ permutation_map(p, L.one) = L.one",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			p *Expr[Permutation[A]],
			subfield, aut Fact,
		) {
			ring := field.RingOn.Read(L)
			laws := a.Have(
				"p keeps the sums and products of M",
				"(∀u v:A. "+
					"    u ∈ M ∧ v ∈ M ⇒ "+
					"    permutation_map(p, u + v) = permutation_map(p, u) + permutation_map(p, v)) ∧ "+
					"(∀u v:A. "+
					"    u ∈ M ∧ v ∈ M ⇒ permutation_map(p, u * v) = permutation_map(p, u) * permutation_map(p, v))",
				BySets(a.Unfolded(aut, FieldAutomorphismsDef)))
			kept := a.Conjuncts(
				laws,
				"p keeps sums on M",
				"p keeps products on M")
			sums, products := kept[0], kept[1]
			ops := a.TermAs[FieldOps[A]]("L")
			inL := a.Have(
				"M lies in L",
				"M ⊆ L.carrier",
				By(subfield, field.SubfieldSubset))
			units := a.Have(
				"zero and one lie in the subfield M",
				"L.zero ∈ M ∧ L.one ∈ M",
				By(subfield, field.SubfieldZero, field.SubfieldOne))
			zero, one := a.TermAs[A]("L.zero"), a.TermAs[A]("L.one")
			values := a.Have(
				"so p(zero) and p(one) lie in M, and in L",
				"permutation_map(p, L.zero) ∈ L.carrier ∧ permutation_map(p, L.one) ∈ L.carrier",
				BySets(
					aut,
					units,
					inL,
					AutomorphismMapsInto.At(ops, K, M, p, zero),
					AutomorphismMapsInto.At(ops, K, M, p, one)))
			sumAtZero := a.Have(
				"p keeps the sum zero + zero",
				"permutation_map(p, L.zero + L.zero) = permutation_map(p, L.zero) + permutation_map(p, L.zero)",
				By(units, sums.At(zero, zero)))
			zeroDoubled := a.Have(
				"zero is its own double",
				"L.zero + L.zero = L.zero",
				ByArith(ring))
			doubled := a.Have(
				"so p(zero) is its own double",
				"permutation_map(p, L.zero) = permutation_map(p, L.zero) + permutation_map(p, L.zero)",
				By(sumAtZero, zeroDoubled))
			fixesZero := a.Have(
				"so p(zero) = zero",
				"permutation_map(p, L.zero) = L.zero",
				ByArith(ring, doubled, values))
			nonzero := a.Have(
				"p is one-to-one and one ≠ zero, so p(one) ≠ p(zero) = zero",
				"permutation_map(p, L.one) ≠ L.zero",
				By(
					Normalized,
					fixesZero,
					symmetric_group.MapInverse.At(p, one),
					symmetric_group.MapInverse.At(p, zero),
					field.OneNotZeroOn.Read(L)))
			oneSquared := a.Have(
				"one is its own square",
				"L.one * L.one = L.one",
				ByArith(ring))
			idempotent := a.Have(
				"p keeps the product one · one, so p(one) p(one) = p(one)",
				"permutation_map(p, L.one) * permutation_map(p, L.one) = permutation_map(p, L.one)",
				By(oneSquared, units, products.At(one, one)))
			inverse := a.Have(
				"p(one) ≠ zero has an inverse in L",
				"L.inv(permutation_map(p, L.one)) * permutation_map(p, L.one) = L.one",
				By(nonzero, values, field.MulLeftInverseOn.Read(L)))
			inverseIn := a.Have(
				"which lies in L",
				"L.inv(permutation_map(p, L.one)) ∈ L.carrier",
				By(values, field.InvIn.Read(L)))
			pOne := a.TermAs[A]("permutation_map(p, L.one)")
			fixesOne := a.Have(
				"cancel p(one) from p(one) p(one) = p(one)",
				"permutation_map(p, L.one) = L.one",
				ByArith(
					ring,
					Scaled(a.TermAs[A]("L.inv(permutation_map(p, L.one))"), idempotent),
					Scaled(pOne, inverse),
					inverse,
					inverseIn,
					values))
			a.Show(
				"p fixes zero and one",
				By(fixesZero, fixesOne))
		}),
})}

// AutomorphismRingHomomorphism — an automorphism of M is a ring
// homomorphism of the field M: it keeps M, sums and products by its
// definition, and it fixes one.
var AutomorphismRingHomomorphism = automorphismRingHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismRingHomomorphism",
	Key:  "prop_51533e61e51cdc4d",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀q:permutation(A).",
		Hypotheses: []string{
			"subfield(L, M)",
			"q ∈ field_automorphisms(L, K, M)",
		},
		Conclusion: "ring_homomorphism(field_ring(restrict_field(L, M)), " +
			"    field_ring(restrict_field(L, M)), " +
			"    permutation_map(q))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			q *Expr[Permutation[A]],
			subfield, aut Fact,
		) {
			restricted := a.Have(
				"M carries the restricted field",
				"field_on(restrict_field(L, M))",
				By(subfield, field.SubfieldFieldOn.Read(L).At(M)))
			laws := a.Have(
				"q preserves the sums and products of M",
				"(∀u v:A. "+
					"    u ∈ M ∧ v ∈ M ⇒ "+
					"    permutation_map(q, u + v) = permutation_map(q, u) + permutation_map(q, v)) ∧ "+
					"(∀u v:A. "+
					"    u ∈ M ∧ v ∈ M ⇒ permutation_map(q, u * v) = permutation_map(q, u) * permutation_map(q, v))",
				BySets(a.Unfolded(aut, FieldAutomorphismsDef)))
			into := a.Have(
				"q maps M into M",
				"∀y:A. y ∈ M ⇒ permutation_map(q, y) ∈ M",
				By(aut, AutomorphismMapsInto.Inst[A]().At(a.TermAs[FieldOps[A]]("L"), K, M, q)))
			units := a.Have(
				"q fixes zero and one",
				"permutation_map(q, L.zero) = L.zero ∧ permutation_map(q, L.one) = L.one",
				By(subfield, aut, AutomorphismFixesUnits.Read(L).At(K, M, q)))
			a.Show(
				"these are the unital ring homomorphism laws on the restricted field",
				Simp(Fwd(ring_homomorphism.RingHomomorphism)),
				By(field.RingOn.Read(restricted), into, units, laws))
		}),
})}

// AutomorphismRingIsomorphism — a field automorphism restricts to a ring
// isomorphism on the subfield it permutes: a ring homomorphism there
// (AutomorphismRingHomomorphism), one-to-one as every permutation is, and
// onto M because it moves no point outside M.
var AutomorphismRingIsomorphism = automorphismRingIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismRingIsomorphism",
	Key:  "prop_643c0fddd349551c",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀q:permutation(A).",
		Hypotheses: []string{
			"subfield(L, M)",
			"q ∈ field_automorphisms(L, K, M)",
		},
		Conclusion: "ring_isomorphism(field_ring(restrict_field(L, M)), " +
			"    field_ring(restrict_field(L, M)), " +
			"    permutation_map(q))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			q *Expr[Permutation[A]],
			subfield, aut Fact,
		) {
			f := a.TermAs[Fun[A, A]]("permutation_map(q)")
			r := a.TermAs[module_record.RingOps[A]]("field_ring(restrict_field(L, M))")
			supported := a.Have(
				"the automorphism belongs to the permutations supported on M",
				"q ∈ symmetric_group(M)",
				BySets(aut, FieldAutomorphismsDef.At(a.TermAs[FieldOps[A]]("L"), K, M)))
			injection := a.Have(
				"a permutation is one-to-one, on M as everywhere",
				"injective_on(M, permutation_map(q))",
				BySets(
					symmetric_group.MapBijective.At(q),
					functions.InjectiveOnSubset.At(f, M, a.TermAs[Set[A]]("𝕌"))))
			a.Show(
				"a ring homomorphism of M, one-to-one on M and onto M",
				By(
					subfield,
					aut,
					AutomorphismRingHomomorphism.Read(L).At(K, M, q),
					injection,
					supported,
					symmetric_group.SymmetricGroupMapsOnto.At(M, q),
					ring_homomorphism.RingIsomorphismDef.At(r, r, f)))
		}),
})}

// FieldAutomorphismsAsRingAutomorphisms — the automorphisms of a field L over
// k are its ring automorphisms fixing k, and an automorphism is determined by
// its values on L: a ring automorphism of L fixing k agrees on L with one of
// them, each of them is a ring automorphism of L fixing k, and two of them
// agreeing on L, both fixing every point outside L, are equal.
var FieldAutomorphismsAsRingAutomorphisms = fieldAutomorphismsAsRingAutomorphismsThm{family.Add(registry.ProofEntry{
	Name: "FieldAutomorphismsAsRingAutomorphisms",
	Key:  "prop_7030e79c4f6ad723",
	Build: family.Theorem(
		"∀L:field_on(A). ∀k:set(A). "+
			"    (∀u:(A → A). "+
			"        ring_isomorphism(field_ring(L), field_ring(L), u) ∧ (∀x:A. x ∈ k ⇒ u(x) = x) ⇒ "+
			"        ∃p:permutation(A). "+
			"            p ∈ field_automorphisms(L, k, L.carrier) ∧ "+
			"            (∀c:A. c ∈ L.carrier ⇒ permutation_map(p, c) = u(c))) ∧ "+
			"    (∀p:permutation(A). "+
			"        p ∈ field_automorphisms(L, k, L.carrier) ⇒ "+
			"        ring_isomorphism(field_ring(L), field_ring(L), permutation_map(p)) ∧ "+
			"        (∀x:A. x ∈ k ⇒ permutation_map(p, x) = x)) ∧ "+
			"    (∀p q:permutation(A). "+
			"        p ∈ field_automorphisms(L, k, L.carrier) ∧ "+
			"        q ∈ field_automorphisms(L, k, L.carrier) ∧ "+
			"        (∀x:A. x ∈ L.carrier ⇒ permutation_map(p, x) = permutation_map(q, x)) ⇒ "+
			"        p = q)",
		func(a *Argument, L field.FieldFact[on.L], k *Expr[Set[A]]) {
			f := a.TermAs[FieldOps[A]]("L")
			ringL := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			carrier := a.TermAs[Set[A]]("L.carrier")
			whole := field.CarrierSubfield.Read(L)
			ringCarrier := a.Have(
				"the field ring of L has carrier L",
				"field_ring(L).carrier = L.carrier",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
				Basic())
			unrestricted := a.Have(
				"restricting the field ring of L to L changes nothing",
				"restrict_ring(field_ring(L), L.carrier) = field_ring(L)",
				Simp(
					Fwd(module_record.RingOpsData.Ext),
					Fwd(module_record.RestrictRingDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef)),
				Basic())
			unrestrictedField := a.Have(
				"restricting L to its carrier changes nothing",
				"restrict_field(L, L.carrier) = L",
				Simp(
					Fwd(field.FieldOpsData.Ext),
					Fwd(field.RestrictFieldDef),
					Fwd(field.FieldCarrierDef),
					Fwd(field.FieldAddDef),
					Fwd(field.FieldZeroDef),
					Fwd(field.FieldNegDef),
					Fwd(field.FieldMulDef),
					Fwd(field.FieldOneDef),
					Fwd(field.FieldSubDef),
					Fwd(field.FieldInvDef),
					Fwd(field.FieldDivDef)),
				Basic())
			ringToField := a.Have(
				"a ring automorphism of L fixing k is a field automorphism over k on L",
				Statement{
					Binders: "∀u:(A → A).",
					Hypotheses: []string{
						"ring_isomorphism(field_ring(L), field_ring(L), u)",
						"∀x:A. x ∈ k ⇒ u(x) = x",
					},
					Conclusion: "∃p:permutation(A). " +
						"    p ∈ field_automorphisms(L, k, L.carrier) ∧ " +
						"    (∀c:A. c ∈ L.carrier ⇒ permutation_map(p, c) = u(c))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[A, A]]("u")
					given := b.Conjuncts(
						b.Assume(),
						"u is a ring automorphism of L",
						"u fixes k")
					onto := b.Have(
						"u is a ring homomorphism of L onto L",
						"ring_homomorphism(restrict_ring(field_ring(L), L.carrier), field_ring(L), u) ∧ "+
							"image(u, L.carrier) = L.carrier",
						By(
							Normalized,
							ringCarrier,
							unrestricted,
							given[0],
							ring_homomorphism.RingIsomorphismDef.At(ringL, ringL, u)))
					b.Show(
						"so u is a permutation of L fixing k",
						By(whole, onto, given[1], EmbeddingPermutation.Read(L).At(k, carrier, u)))
				}))
			fieldToRing := a.Have(
				"a field automorphism over k is a ring automorphism of L fixing k",
				Statement{
					Binders: "∀p:permutation(A).",
					Hypotheses: []string{
						"p ∈ field_automorphisms(L, k, L.carrier)",
					},
					Conclusion: "ring_isomorphism(field_ring(L), field_ring(L), permutation_map(p)) ∧ " +
						"(∀x:A. x ∈ k ⇒ permutation_map(p, x) = x)",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[Permutation[A]]("p")
					automorphism := b.Assume()
					isomorphism := b.Have(
						"p is a ring automorphism of L",
						"ring_isomorphism(field_ring(L), field_ring(L), permutation_map(p))",
						By(
							Normalized,
							whole,
							unrestrictedField,
							automorphism,
							AutomorphismRingIsomorphism.Read(L).At(k, carrier, p)))
					b.Show(
						"and it fixes k by definition",
						BySets(isomorphism, automorphism, FieldAutomorphismsDef.At(f, k, carrier)))
				}))
			determined := a.Have(
				"two field automorphisms over k agreeing on L are equal: both fix every point outside L",
				Statement{
					Binders: "∀p q:permutation(A).",
					Hypotheses: []string{
						"p ∈ field_automorphisms(L, k, L.carrier)",
						"q ∈ field_automorphisms(L, k, L.carrier)",
						"∀x:A. x ∈ L.carrier ⇒ permutation_map(p, x) = permutation_map(q, x)",
					},
					Conclusion: "p = q",
				},
				Derive(func(b *Argument) {
					p, q := b.FixAs[Permutation[A]]("p"), b.FixAs[Permutation[A]]("q")
					agree := b.Assume()
					permutations := b.Have(
						"p and q permute L",
						"p ∈ symmetric_group(L.carrier) ∧ q ∈ symmetric_group(L.carrier)",
						BySets(agree, FieldAutomorphismsDef.At(f, k, carrier)))
					everywhere := b.Have(
						"so they agree everywhere",
						"∀x:A. permutation_map(p, x) = permutation_map(q, x)",
						BySets(agree, permutations, symmetric_group.SymmetricGroupDef.At(carrier)))
					b.Show(
						"permutations agreeing everywhere are equal",
						By(everywhere, symmetric_group.PermutationEq.At(p, q)))
				}))
			a.Show(
				"so the automorphisms over k are the ring automorphisms fixing k, each determined on L",
				By(ringToField, fieldToRing, determined))
		}),
})}

// AutomorphismPermutesRoots — an automorphism of M fixing K carries a
// root in M of a polynomial over K to another root of it: polynomial
// evaluation commutes with its ring map, and its coefficients are fixed.
var AutomorphismPermutesRoots = automorphismPermutesRootsThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismPermutesRoots",
	Key:  "prop_2e62c07a5628e436",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀f:(num → A). ∀p:permutation(A). ∀x:A.",
		Hypotheses: []string{
			"subfield(L, M)",
			"K ⊆ M",
			"p ∈ field_automorphisms(L, K, M)",
			"polynomial_over(K, f)",
			"x ∈ M",
			"polynomial_eval(f, x) = L.zero",
		},
		Conclusion: "polynomial_eval(f, permutation_map(p, x)) = L.zero",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			f *Arrow[Nat, A],
			p *Expr[Permutation[A]],
			x *Expr[A],
			h Fact,
		) {
			restricted := a.Have(
				"M carries the restricted field",
				"field_on(restrict_field(L, M))",
				By(h, field.SubfieldFieldOn.Read(L).At(M)))
			parts := a.Conjuncts(
				h,
				"M is a subfield of L",
				"K lies in M",
				"p is an automorphism of M fixing K",
				"f is a polynomial over K",
				"x lies in M",
				"f vanishes at x")
			subM, nested, aut, over, inM, root := parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
			fixesK := a.Have(
				"p fixes every coefficient in K",
				"∀u:A. u ∈ K ⇒ permutation_map(p, u) = u",
				BySets(a.Unfolded(aut, FieldAutomorphismsDef)))
			units := a.Have(
				"p fixes zero and one",
				"permutation_map(p, L.zero) = L.zero ∧ permutation_map(p, L.one) = L.one",
				By(subM, aut, AutomorphismFixesUnits.Read(L).At(K, M, p)))
			F := a.TermAs[FieldOps[A]]("restrict_field(L, M)")
			π := a.TermAs[Fun[A, A]]("permutation_map(p)")
			coefficientsFixed := a.Have(
				"mapping the coefficients leaves f unchanged",
				"(λi:num. permutation_map(p, f(i))) = f",
				Derive(func(b *Argument) {
					b.Do(Funext())
					i := b.FixAs[Nat]("i")
					b.Show(
						"the coefficient lies in K and is fixed by p",
						By(polynomial.CoefficientIn.Read(over).At(i), fixesK.At(f.Apply(i))))
				}))
			xInRestricted := a.Have(
				"x is a point of the restricted field",
				"x ∈ restrict_field(L, M).carrier",
				Simp(Fwd(field.RestrictFieldDef)),
				By(inM))
			xM := a.MemberOf[on.Any](x, xInRestricted)
			naturality := a.Have(
				"polynomial evaluation commutes with p",
				"permutation_map(p, polynomial_eval(f, x)) = "+
					"polynomial_eval(λi:num. permutation_map(p, f(i)), permutation_map(p, x))",
				By(
					restricted,
					field.CarrierSubfield.Read(restricted),
					over,
					nested,
					polynomial.PolynomialOverMono.At(a.TermAs[A]("L.zero"), K, M, f),
					subM,
					aut,
					AutomorphismRingHomomorphism.Read(L).At(K, M, p),
					xM,
					algebraic_element.FieldEmbeddingPolynomials.At(F, F, π, M, f)))
			a.Show(
				"fixed coefficients and zero transport the root",
				naturality.Simp(Fwd(coefficientsFixed), Fwd(root), Fwd(units)),
				By(naturality))
		}),
})}

// ---------------------------------------------------------------------------
// Fixed fields
// ---------------------------------------------------------------------------

// FixedFieldSubfield — the members of M fixed by a set H of automorphisms
// of M, over any base K, form a subfield. Each member of H is a ring
// homomorphism of the field M, as the identity is, and where two
// homomorphisms of fields agree is a subfield
// (ring_homomorphism.FieldMapEqualizerSubfield); the fixed field is the
// intersection of these subfields, one for each member of H, or M itself
// when H is empty.
var FixedFieldSubfield = fixedFieldSubfieldThm{family.Add(registry.ProofEntry{
	Name: "FixedFieldSubfield",
	Key:  "prop_93cae8a1bd4ca1e3",
	Reading: "H ⊆ field_automorphisms(L, K, M) is load-bearing: the set H " +
		"holding only the swap of zero and one fixes exactly the points of M " +
		"other than those two, and a set missing zero and one is no subfield.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀H:set(permutation(A)).",
		Hypotheses: []string{
			"subfield(L, M)",
			"H ⊆ field_automorphisms(L, K, M)",
		},
		Conclusion: "subfield(L, fixed_field(M, H))",
		Abbrev: Abbrev{
			{Name: "equalizer", Text: "λp:permutation(A). {x:A | x ∈ M ∧ permutation_map(p, x) = x}"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			H *Expr[Set[Permutation[A]]],
			subfield, onAut Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("L")
			F := a.TermAs[FieldOps[A]]("restrict_field(L, M)")
			equalizer := a.TermAs[Fun2[Permutation[A], A, Bool]]("«equalizer»")
			restricted := a.Have(
				"M carries the restricted field",
				"field_on(restrict_field(L, M))",
				By(subfield, field.SubfieldFieldOn.Read(L).At(M)))
			equalizers := a.Have(
				"where a member of H agrees with the identity is a subfield of L",
				"∀p:permutation(A). p ∈ H ⇒ subfield(L, «equalizer»(p))",
				Derive(func(b *Argument) {
					p := b.FixAs[Permutation[A]]("p")
					pIn := b.Assume()
					inM := b.Have(
						"p and the identity are ring homomorphisms of the "+
							"field M, and where they agree is a subfield of it",
						"subfield(restrict_field(L, M), «equalizer»(p))",
						By(
							pIn,
							onAut,
							subfield,
							restricted,
							ring_homomorphism.RingHomIdentity.Read(field.RingOn.Read(restricted)),
							set_basic.SubsetDef,
							AutomorphismRingHomomorphism.Read(L).At(K, M, p),
							field.RestrictFieldDef,
							ring_homomorphism.FieldMapEqualizerSubfield.Read(restricted).At(
								F,
								b.TermAs[Fun[A, A]]("permutation_map(p)"),
								b.TermAs[Fun[A, A]]("λx:A. x"))))
					b.Show(
						"a subfield of the subfield M is a subfield of L",
						By(subfield, inM, field.SubfieldTrans.At(ops, M, b.TermAs[Set[A]]("«equalizer»(p)"))))
				}))
			a.Cases(a.TermAs[Bool]("H = ∅"))
			a.When(
				"H is empty: every point of M is fixed, and the fixed field is M",
				func(b *Argument, empty Fact) {
					whole := b.Have(
						"the fixed field is M",
						"fixed_field(M, H) = M",
						BySets(empty, FixedFieldDef.At(M, H)))
					b.Show(
						"M is a subfield",
						By(Normalized, subfield, whole))
				})
			a.Otherwise(
				"H has members: the fixed field is the intersection of their equalizers with the identity",
				func(b *Argument, inhabited Fact) {
					cut := b.Have(
						"a point is fixed by H exactly when it lies in each of those subfields",
						"fixed_field(M, H) = ⋂image(«equalizer», H)",
						Simp(Fwd(set_image.IntersImage)),
						BySets(inhabited, FixedFieldDef.At(M, H)))
					b.Show(
						"a nonempty intersection of subfields is a subfield",
						By(
							cut,
							inhabited,
							equalizers,
							set_image.ImageEqEmpty.At(equalizer, H),
							set_image.ForallInImage.At(
								equalizer,
								H,
								b.TermAs[Set[Set[A]]]("λk:set(A). subfield(L, k)")),
							field.SubfieldInters.At(ops, b.TermAs[Set[Set[A]]]("image(«equalizer», H)"))))
				})
		}),
})}

// AutomorphismsAgreeOnGenerators — two automorphisms of E(S), over any base
// K, that agree on E and on S are equal. On E(S) they are two ring homomorphisms out of the
// subfield E(S) agreeing on its generators, so they agree there
// (algebraic_element.SubfieldMapsAgreeOnAdjoin); off E(S) both are the
// identity.
var AutomorphismsAgreeOnGenerators = automorphismsAgreeOnGeneratorsThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismsAgreeOnGenerators",
	Key:  "prop_116f8267f258d513",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E S:set(A). ∀p q:permutation(A).",
		Hypotheses: []string{
			"E ⊆ L.carrier",
			"S ⊆ L.carrier",
			"p ∈ field_automorphisms(L, K, field_adjoin(L, E, S))",
			"q ∈ field_automorphisms(L, K, field_adjoin(L, E, S))",
			"∀x:A. x ∈ E ⇒ permutation_map(p, x) = permutation_map(q, x)",
			"∀x:A. x ∈ S ⇒ permutation_map(p, x) = permutation_map(q, x)",
		},
		Conclusion: "p = q",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, E, S *Expr[Set[A]],
			p, q *Expr[Permutation[A]],
			EIn, SIn, pAuto, qAuto, onE, onS Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("L")
			adjoined := a.TermAs[Set[A]]("field_adjoin(L, E, S)")
			adjoin := a.Have(
				"E(S) is a subfield holding E and S",
				"subfield(L, field_adjoin(L, E, S)) ∧ E ⊆ field_adjoin(L, E, S) ∧ S ⊆ field_adjoin(L, E, S)",
				By(EIn, SIn, algebraic_element.AdjoinSubfield.Read(L).At(E, S)))
			restricted := a.Have(
				"E(S) carries the restricted field",
				"field_on(restrict_field(L, field_adjoin(L, E, S)))",
				By(adjoin, field.SubfieldFieldOn.Read(L).At(adjoined)))
			homomorphisms := a.Have(
				"p and q are ring homomorphisms out of the subfield E(S)",
				"ring_homomorphism(restrict_ring(field_ring(L), field_adjoin(L, E, S)), "+
					"    field_ring(restrict_field(L, field_adjoin(L, E, S))), "+
					"    permutation_map(p)) ∧ "+
					"ring_homomorphism(restrict_ring(field_ring(L), field_adjoin(L, E, S)), "+
					"    field_ring(restrict_field(L, field_adjoin(L, E, S))), "+
					"    permutation_map(q))",
				By(
					Normalized,
					adjoin,
					pAuto,
					qAuto,
					field.RestrictFieldRing.At(ops, adjoined),
					AutomorphismRingHomomorphism.Read(L).At(K, adjoined, p),
					AutomorphismRingHomomorphism.Read(L).At(K, adjoined, q)))
			agreeEverywhere := a.Have(
				"p and q agree at every point",
				"∀x:A. permutation_map(p, x) = permutation_map(q, x)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.Cases(b.Term("x ∈ field_adjoin(L, E, S)"))
					b.When(
						"on E(S) two homomorphisms agreeing on E and on S agree",
						func(c *Argument, inside Fact) {
							c.Show(
								"E(S) is generated by E and S",
								By(
									restricted,
									adjoin,
									homomorphisms,
									onE,
									onS,
									inside,
									algebraic_element.SubfieldMapsAgreeOnAdjoin.Read(L).At(
										c.TermAs[FieldOps[A]]("restrict_field(L, field_adjoin(L, E, S))"),
										adjoined,
										E,
										S,
										c.TermAs[Fun[A, A]]("permutation_map(p)"),
										c.TermAs[Fun[A, A]]("permutation_map(q)"),
										x)))
						})
					b.Otherwise(
						"off E(S) both are the identity",
						func(c *Argument, outside Fact) {
							c.Show(
								"each moves no point off E(S)",
								BySets(
									outside,
									pAuto,
									qAuto,
									FieldAutomorphismsDef.At(ops, K, adjoined),
									symmetric_group.InSymmetricGroup.At(adjoined, p),
									symmetric_group.InSymmetricGroup.At(adjoined, q)))
						})
				}))
			a.Show(
				"permutations with the same values are equal",
				By(agreeEverywhere, symmetric_group.PermutationEq.At(p, q)))
		}),
})}

// FixedFieldAntitone — more automorphisms fix fewer points: a point of M
// fixed by every member of H' is fixed by every member of its subset H.
var FixedFieldAntitone = fixedFieldAntitoneThm{family.Add(registry.ProofEntry{
	Name: "FixedFieldAntitone",
	Key:  "prop_605225b1d0fac23a",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(A). ∀H H':set(permutation(A)).",
		Hypotheses: []string{
			"H ⊆ H'",
		},
		Conclusion: "fixed_field(M, H') ⊆ fixed_field(M, H)",
	},
		func(a *Argument, M *Expr[Set[A]], H, HPrime *Expr[Set[Permutation[A]]], smaller Fact) {
			a.Show(
				"a point of M fixed by every member of H' is fixed by every member of H",
				Unfold(FixedFieldDef),
				BySets(smaller))
		}),
})}

// AutomorphismsAntitone — fixing more points leaves fewer
// automorphisms: a permutation fixing K' fixes its subset K.
var AutomorphismsAntitone = automorphismsAntitoneThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismsAntitone",
	Key:  "prop_bb2e6332aaab8d30",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K K' M:set(A).",
		Hypotheses: []string{
			"K ⊆ K'",
		},
		Conclusion: "field_automorphisms(L, K', M) ⊆ field_automorphisms(L, K, M)",
	},
		func(a *Argument, L field.FieldFact[on.L], K, KPrime, M *Expr[Set[A]], smaller Fact) {
			a.Show(
				"an automorphism fixing K' keeps its permutation "+
					"and preservation laws, and fixes every member of K",
				Unfold(FieldAutomorphismsDef),
				BySets(smaller))
		}),
})}

// SubfieldFixed — the automorphisms fixing K fix at least K: members
// of K lie in M and every such automorphism fixes them.
var SubfieldFixed = subfieldFixedThm{family.Add(registry.ProofEntry{
	Name: "SubfieldFixed",
	Key:  "prop_dab87cd3d138a5a8",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A).",
		Hypotheses: []string{
			"K ⊆ M",
		},
		Conclusion: "K ⊆ fixed_field(M, field_automorphisms(L, K, M))",
	},
		func(a *Argument, L field.FieldFact[on.L], K, M *Expr[Set[A]], inM Fact) {
			a.Show(
				"members of K lie in M and every automorphism fixing K fixes them",
				Unfold(FixedFieldDef),
				Unfold(FieldAutomorphismsDef),
				BySets(inM))
		}),
})}

// FixedFieldAutomorphisms — each automorphism in H, over any base K, fixes
// every point that all of H fixes, so H lies among the automorphisms of M
// fixing its fixed field: the unit of the Galois connection on the side of
// the groups, as SubfieldFixed is on the side of the fields.
var FixedFieldAutomorphisms = fixedFieldAutomorphismsThm{family.Add(registry.ProofEntry{
	Name: "FixedFieldAutomorphisms",
	Key:  "prop_e4c730a7c50dd942",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀H:set(permutation(A)).",
		Hypotheses: []string{
			"H ⊆ field_automorphisms(L, K, M)",
		},
		Conclusion: "H ⊆ field_automorphisms(L, fixed_field(M, H), M)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			H *Expr[Set[Permutation[A]]],
			onAut Fact,
		) {
			fixing := a.Have(
				"each member of H is an automorphism of M fixing the field H fixes",
				"∀p:permutation(A). p ∈ H ⇒ p ∈ field_automorphisms(L, fixed_field(M, H), M)",
				Derive(func(b *Argument) {
					b.FixAs[Permutation[A]]("p")
					pIn := b.Assume()
					aut := b.Have(
						"p is an automorphism of M",
						"p ∈ field_automorphisms(L, K, M)",
						By(pIn, onAut, set_basic.SubsetDef))
					b.Show(
						"p permutes M keeping sums and products, and fixes what every member of H fixes",
						Unfold(FieldAutomorphismsDef),
						Unfold(FixedFieldDef),
						BySets(pIn, b.Unfolded(aut, FieldAutomorphismsDef)))
				}))
			a.Show(
				"so H lies among them",
				By(fixing, set_basic.SubsetDef))
		}),
})}
