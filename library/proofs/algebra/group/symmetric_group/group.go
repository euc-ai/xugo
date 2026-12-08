// group.go — the permutations of a type form a group, and it is not
// commutative once the type has three points; the powers of a permutation:
// their exponents add and multiply, a subgroup holds them, they act as the
// iterates of any map the permutation agrees with on a set the map keeps, a
// repeated power returns to the identity, and the least positive exponent
// that returns to the identity is the order. The permutation group is a
// group on its carrier whose powers and orders of an element are the
// permutation's, so the cyclic groups' laws read there: the powers below the
// order form a subgroup with that many members, fill a subgroup of that size
// holding the permutation, and index the iterates of a map whose period is
// the order.

package symmetric_group

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SymmetricGroup — the permutations of A form a group under composition,
// with the identity permutation and the inverse. Each axiom is an
// equation between permutations, so each is read point by point
// (PermutationEq), where the operations are the operations on maps: the
// composite runs one map after the other, the identity moves nothing,
// and the inverse sends each point back.
var SymmetricGroup = symmetricGroupThm{family.Add(registry.ProofEntry{
	Name: "SymmetricGroup",
	Key:  "prop_6397ccf3fc600511",
	Build: family.Instance(group.Group, "group(permutation_group⟨A:A⟩)",
		Case(
			"composition associates: both sides move a point by z, then y, then x",
			Derive(func(b *Argument) {
				b.FixAs[Permutation[A]]("x")
				b.FixAs[Permutation[A]]("y")
				b.FixAs[Permutation[A]]("z")
				pointwise := b.Have(
					"the two sides agree at every point",
					"∀u:A. permutation_map(x * (y * z), u) = permutation_map(x * y * z, u)",
					Simp(Fwd(MapCompose)),
					Basic())
				b.Show(
					"so they are one permutation",
					By(pointwise, PermutationEq))
			})),
		Case(
			"the identity is a left identity: it moves nothing after x has moved a point",
			Derive(func(b *Argument) {
				b.FixAs[Permutation[A]]("x")
				pointwise := b.Have(
					"the two sides agree at every point",
					"∀u:A. permutation_map(permutation_identity * x, u) = permutation_map(x, u)",
					Simp(Fwd(MapCompose), Fwd(MapIdentity)),
					Basic())
				b.Show(
					"so they are one permutation",
					By(pointwise, PermutationEq))
			})),
		Case(
			"the inverse is a left inverse: it sends back each point x has moved",
			Derive(func(b *Argument) {
				b.FixAs[Permutation[A]]("x")
				pointwise := b.Have(
					"the two sides agree at every point",
					"∀u:A. permutation_map(permutation_inverse(x) * x, u) = permutation_map(permutation_identity, u)",
					Simp(Fwd(MapCompose), Fwd(MapInverse), Fwd(MapIdentity)),
					Basic())
				b.Show(
					"so they are one permutation",
					By(pointwise, PermutationEq))
			}))),
})}

// RestrictPermutationGroupUniverse — the permutation group restricted to
// the whole type is the permutation group: its carrier is already 𝕌. A
// law of subgroups, such as Lagrange's theorem, asks for the group
// restricted to the carrier it is read at, and at 𝕌 that is this group.
var RestrictPermutationGroupUniverse = restrictPermutationGroupUniverseThm{family.Add(registry.ProofEntry{
	Name: "RestrictPermutationGroupUniverse",
	Key:  "prop_3d630d7688437896",
	Build: family.Theorem("restrict_group(permutation_group⟨A:A⟩, 𝕌) = permutation_group⟨A:A⟩",
		func(a *Argument) {
			a.Show(
				"both sides are composition, the identity and the inverse on 𝕌",
				Simp(
					Fwd(PermutationGroupDef),
					Fwd(group.RestrictGroupDef),
					Fwd(group.GroupMulDef),
					Fwd(group.GroupOneDef),
					Fwd(group.GroupInvDef)),
				Refl())
		}),
})}

// TranspositionSelfInverse — a transposition undoes itself: swapping a
// and b twice returns every point, a and b included.
var TranspositionSelfInverse = transpositionSelfInverseThm{family.Add(registry.ProofEntry{
	Name: "TranspositionSelfInverse",
	Key:  "prop_2260f0885d88c8f0",
	Build: family.Theorem("∀a b:A. transposition(a, b) * transposition(a, b) = permutation_identity",
		func(arg *Argument, a, b *Expr[A]) {
			pointwise := arg.Have(
				"swapping twice moves every point as the identity does",
				"∀u:A. "+
					"    permutation_map(transposition(a, b) * transposition(a, b), u) = "+
					"    permutation_map(permutation_identity, u)",
				Simp(Fwd(MapCompose), Fwd(MapTransposition), Fwd(MapIdentity)),
				BySets())
			arg.Show(
				"so it is the identity",
				By(pointwise, PermutationEq))
		}),
})}

// TranspositionsDoNotCommute — two transpositions sharing a point do not
// commute: (a b)(b c) sends a to b, and (b c)(a b) sends it to c. Were
// the two products one permutation, they would send a to one point.
var TranspositionsDoNotCommute = transpositionsDoNotCommuteThm{family.Add(registry.ProofEntry{
	Name: "TranspositionsDoNotCommute",
	Key:  "prop_c1d4976c3a8e97ad",
	Build: family.Theorem(Statement{
		Binders: "∀a b c:A.",
		Hypotheses: []string{
			"a ≠ b",
			"b ≠ c",
			"a ≠ c",
		},
		Conclusion: "transposition(a, b) * transposition(b, c) ≠ transposition(b, c) * transposition(a, b)",
	},
		func(arg *Argument, a, b, c *Expr[A], distinct Fact) {
			left := arg.Have(
				"(a b)(b c) sends a to b: (b c) leaves a where it is, and (a b) moves it to b",
				"permutation_map(transposition(a, b) * transposition(b, c), a) = b",
				Simp(Fwd(MapCompose), Fwd(MapTransposition)),
				By(distinct))
			right := arg.Have(
				"(b c)(a b) sends a to c: (a b) moves it to b, and (b c) moves b on to c",
				"permutation_map(transposition(b, c) * transposition(a, b), a) = c",
				Simp(Fwd(MapCompose), Fwd(MapTransposition)),
				By(distinct))
			arg.Show(
				"so the two products send a to different points: equal "+
					"products would send it to one point, and b is not c",
				By(distinct, left, right))
		}),
})}

// TranspositionConjugate — conjugating the transposition of a and b by
// the transposition of b and c gives the transposition of a and c, when
// a differs from b and from c. Read from the right, the product sends a
// to a, then b, then c, and c to b, then a, then a; it sends b, where b
// is not c, to c and back, and returns every other point to itself.
var TranspositionConjugate = transpositionConjugateThm{family.Add(registry.ProofEntry{
	Name: "TranspositionConjugate",
	Key:  "prop_97f0d70d28a3fab3",
	Build: family.Theorem(Statement{
		Binders: "∀a b c:A.",
		Hypotheses: []string{
			"a ≠ b",
			"a ≠ c",
		},
		Conclusion: "transposition(a, c) = transposition(b, c) * transposition(a, b) * transposition(b, c)",
	}, func(arg *Argument, a, b, c *Expr[A], apart Fact) {
		pointwise := arg.Have(
			"the two sides move every point alike",
			"∀u:A. "+
				"    permutation_map(transposition(a, c), u) = "+
				"    permutation_map(transposition(b, c) * transposition(a, b) * transposition(b, c), u)",
			Derive(func(d *Argument) {
				d.FixAs[A]("u")
				d.Unless(
					d.Term("u = a"),
					"a stays at a, goes to b, then to c, where (a c) sends it",
					Given(func(e *Argument, atA Fact) {
						e.Show(
							"both sides send a to c",
							atA.Rw(),
							Simp(Fwd(MapCompose), Fwd(MapTransposition)),
							Basic())
					}))
				d.Unless(
					d.Term("u = c"),
					"c goes to b, then to a, and stays at a, where (a c) sends it",
					Given(func(e *Argument, atC Fact) {
						e.Show(
							"both sides send c to a",
							atC.Rw(),
							Simp(Fwd(MapCompose), Fwd(MapTransposition)),
							By(apart))
					}))
				d.Unless(
					d.Term("u = b"),
					"b, here not c, goes to c, stays at c and comes back to b, which (a c) fixes",
					Given(func(e *Argument, atB Fact) {
						e.Show(
							"both sides fix b",
							atB.Rw(),
							Simp(Fwd(MapCompose), Fwd(MapTransposition)),
							Basic())
					}))
				d.Show(
					"every other point stays put on both sides",
					Simp(Fwd(MapCompose), Fwd(MapTransposition)),
					Basic())
			}))
		arg.Show(
			"so they are one permutation",
			By(pointwise, PermutationEq))
	}),
})}

// TranspositionSymmetric — the transposition of a and b is the
// transposition of b and a: both exchange the two points and fix every
// other.
var TranspositionSymmetric = transpositionSymmetricThm{family.Add(registry.ProofEntry{
	Name: "TranspositionSymmetric",
	Key:  "prop_50a9980032a401bf",
	Build: family.Theorem("∀a b:A. transposition(a, b) = transposition(b, a)",
		func(arg *Argument, a, b *Expr[A]) {
			pointwise := arg.Have(
				"the two sides move every point alike",
				"∀u:A. permutation_map(transposition(a, b), u) = permutation_map(transposition(b, a), u)",
				Simp(Fwd(MapTransposition)),
				BySets())
			arg.Show(
				"so they are one permutation",
				By(pointwise, PermutationEq))
		}),
})}

// NotAbelian — on a type with three distinct points the symmetric group
// is not abelian: an abelian group's operation commutes, and two
// transpositions sharing a point do not.
var NotAbelian = notAbelianThm{family.Add(registry.ProofEntry{
	Name: "NotAbelian",
	Key:  "prop_405751ec9a2eba4e",
	Build: family.Theorem(Statement{
		Binders: "∀a b c:A.",
		Hypotheses: []string{
			"a ≠ b",
			"b ≠ c",
			"a ≠ c",
		},
		Conclusion: "¬abelian_group(permutation_group⟨A:A⟩)",
	},
		func(arg *Argument, a, b, c *Expr[A], distinct Fact) {
			commute := arg.Have(
				"in an abelian group (a b) and (b c) would commute",
				Statement{
					Hypotheses: []string{
						"abelian_group(permutation_group⟨A:A⟩)",
					},
					Conclusion: "transposition(a, b) * transposition(b, c) = transposition(b, c) * transposition(a, b)",
				},
				By(abelian_group.Comm))
			arg.Show(
				"and they do not",
				By(distinct, commute, TranspositionsDoNotCommute.At(a, b, c)))
		}),
})}

// PermutationPowerAdd — the exponents of a permutation add: by induction on
// i, one more factor of s associates across the product.
var PermutationPowerAdd = permutationPowerAddThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerAdd",
	Key:  "prop_c7b0aac0bf9527b0",
	Build: family.Theorem(
		"∀s:permutation(A). ∀i j:num. "+
			"    permutation_pow(s, i + j) = permutation_pow(s, i) * permutation_pow(s, j)",
		func(a *Argument, s *Expr[Permutation[A]], i, j *Expr[Nat]) {
			a.Induct(i)
			a.Base(
				"the zeroth power is the identity",
				Simp(Fwd(PermutationPowDef), Fwd(group.LeftIdentity.Read(SymmetricGroup))),
				ByArith())
			a.Step(
				"one more factor of s associates across the product",
				func(b *Argument, sum Fact) {
					b.Do(Simp(Fwd(nat_arith.Add), Fwd(PermutationPowDef)))
					b.Show(
						"regroup the extra factor",
						By(sum, group.Assoc.Read(SymmetricGroup)))
				})
		}),
})}

// PermutationPowerMul — a power of a power of a permutation is the power
// at the product of the exponents: by induction on n, m · suc(n) being
// m + m · n, which PermutationPowerAdd splits.
var PermutationPowerMul = permutationPowerMulThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerMul",
	Key:  "prop_d18d71b06466a019",
	Build: family.Theorem(
		"∀p:permutation(A). ∀m n:num. "+
			"    permutation_pow(permutation_pow(p, m), n) = permutation_pow(p, m * n)",
		func(a *Argument, p *Expr[Permutation[A]], m, n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"both powers are the identity, m · 0 being 0",
				Simp(Fwd(nat_arith.MulZero), Fwd(PermutationPowDef)),
				Refl())
			a.Step(
				"one more factor of the m-th power, and m · suc(n) = m + m · n",
				func(b *Argument, ih Fact) {
					b.Show(
						"exponents add",
						Simp(Fwd(nat_arith.MulSuc), Fwd(PermutationPowDef)),
						ih.Rw(),
						By(PermutationPowerAdd))
				})
		}),
})}

// PermutationPowerOne — the first power of a permutation is the
// permutation: 1 is the successor of 0, and p after the identity is p.
var PermutationPowerOne = permutationPowerOneThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerOne",
	Key:  "prop_1e4c2d2859fd4617",
	Build: family.Theorem("∀p:permutation(A). permutation_pow(p, 1) = p",
		func(a *Argument, p *Expr[Permutation[A]]) {
			a.Show(
				"p ^ suc(0) is p after the identity",
				Simp(Fwd(nat_arith.OneIsSucZero)),
				Simp(Fwd(PermutationPowDef)),
				By(group.RightIdentity.Read(SymmetricGroup)))
		}),
})}

// PermutationPowerOfIdentity — every power of the identity permutation is
// the identity: one more factor of the identity changes nothing.
var PermutationPowerOfIdentity = permutationPowerOfIdentityThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerOfIdentity",
	Key:  "prop_551a8844d012548b",
	Build: family.Theorem("∀n:num. "+
		"    permutation_pow(permutation_identity⟨A:A⟩, n) = permutation_identity",
		func(a *Argument, n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"the zeroth power is the identity",
				Simp(Fwd(PermutationPowDef)),
				Refl())
			a.Step(
				"the identity after the identity is the identity",
				func(b *Argument, ih Fact) {
					b.Show(
						"one more factor of the identity",
						Simp(Fwd(PermutationPowDef)),
						ih.Rw(),
						By(group.LeftIdentity.Read(SymmetricGroup)))
				})
		}),
})}

// PermutationPowerAgrees — a permutation p that agrees with a map f on a
// set S that f maps into itself agrees there, power by power, with the
// iterates of f. By induction on n the n-th iterate of f keeps each point
// of S in S and is the n-th power of p there; one more factor applies p,
// which is f on S.
var PermutationPowerAgrees = permutationPowerAgreesThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerAgrees",
	Key:  "prop_7a4e9ca7e438a7f5",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀f:(A → A). ∀S:set(A). ∀n:num. ∀x:A.",
		Hypotheses: []string{
			"∀y:A. y ∈ S ⇒ f(y) ∈ S",
			"∀y:A. y ∈ S ⇒ permutation_map(p, y) = f(y)",
			"x ∈ S",
		},
		Conclusion: "permutation_map(permutation_pow(p, n), x) = function_iterate(f, n, x)",
	}, func(
		a *Argument,
		p *Expr[Permutation[A]],
		f *Arrow[A, A],
		S *Expr[Set[A]],
		stable, agrees Fact,
	) {
		iterates := a.Have(
			"each iterate of f keeps S, and is the power of p there",
			Statement{
				Binders:    "∀n:num. ∀x:A.",
				Hypotheses: []string{"x ∈ S"},
				Conclusion: "function_iterate(f, n, x) ∈ S ∧ " +
					"permutation_map(permutation_pow(p, n), x) = function_iterate(f, n, x)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Induct(n)
				b.Base(
					"the zeroth power and the zeroth iterate fix every point",
					Simp(Fwd(PermutationPowDef), Fwd(MapIdentity), Fwd(nat_arith.FunctionIterateZero)),
					Basic())
				b.Step(
					"one more factor applies p, which is f on S",
					func(c *Argument, ih Fact) {
						c.FixAs[A]("x")
						inS := c.Assume()
						previous := c.Have(
							"the preceding iterate lies in S, and is the preceding power",
							"function_iterate(f, n, x) ∈ S ∧ "+
								"permutation_map(permutation_pow(p, n), x) = function_iterate(f, n, x)",
							By(inS, ih))
						c.Show(
							"apply f to the preceding iterate",
							Simp(Fwd(PermutationPowDef), Fwd(MapCompose), Fwd(nat_arith.FunctionIterateSuc)),
							By(previous, stable, agrees))
					})
			}))
		n := a.FixAs[Nat]("n")
		x := a.FixAs[A]("x")
		inS := a.Assume()
		a.Show(
			"read the induction at x",
			By(inS, iterates.At(n, x)))
	}),
})}

// PermutationPowerMap — the map of the n-th power of a permutation is the
// n-th iterate of its map: on the whole type the permutation agrees with
// its own map, which keeps every point.
var PermutationPowerMap = permutationPowerMapThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerMap",
	Key:  "prop_bc63c66d06bd13b2",
	Build: family.Theorem(
		"∀p:permutation(A). ∀n:num. ∀x:A. "+
			"    permutation_map(permutation_pow(p, n), x) = function_iterate(permutation_map(p), n, x)",
		func(a *Argument, p *Expr[Permutation[A]], n *Expr[Nat], x *Expr[A]) {
			a.Show(
				"read PermutationPowerAgrees on the whole type",
				BySets(PermutationPowerAgrees.At(
					p, a.TermAs[Fun[A, A]]("permutation_map(p)"), a.TermAs[Set[A]]("𝕌"), n, x)))
		}),
})}

// PermutationPowerFixes — a point a permutation fixes, each of its powers
// fixes: one more factor applies p to the point again.
var PermutationPowerFixes = permutationPowerFixesThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerFixes",
	Key:  "prop_613e5eefaf4650fc",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀n:num. ∀x:A.",
		Hypotheses: []string{
			"permutation_map(p, x) = x",
		},
		Conclusion: "permutation_map(permutation_pow(p, n), x) = x",
	}, func(a *Argument, p *Expr[Permutation[A]], n *Expr[Nat], x *Expr[A], fixed Fact) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the identity",
			Simp(Fwd(PermutationPowDef), Fwd(MapIdentity)),
			Basic())
		a.Step(
			"p fixes the value of the preceding power",
			func(b *Argument, ih Fact) {
				b.Show(
					"apply p once more",
					Simp(Fwd(PermutationPowDef), Fwd(MapCompose)),
					By(Normalized, ih, fixed))
			})
	}),
})}

// PermutationPowerIn — a subgroup of permutations holds the powers of its
// members: the identity at 0, and one more factor of s at each step.
var PermutationPowerIn = permutationPowerInThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerIn",
	Key:  "prop_98f1c507c9b90b65",
	Build: family.Theorem(Statement{
		Binders: "∀h:set(permutation(A)). ∀s:permutation(A). ∀n:num.",
		Hypotheses: []string{
			"subgroup(permutation_group, h)",
			"s ∈ h",
		},
		Conclusion: "permutation_pow(s, n) ∈ h",
	},
		func(
			a *Argument,
			h *Expr[Set[Permutation[A]]],
			s *Expr[Permutation[A]],
			n *Expr[Nat],
			inGroup, member Fact,
		) {
			permutations := a.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
			a.Induct(n)
			a.Base(
				"the zeroth power is the identity",
				By(Normalized, inGroup, group.SubgroupOne.At(permutations, h), PermutationPowDef))
			a.Step(
				"one more factor of s stays in the subgroup",
				func(b *Argument, inside Fact) {
					b.Show(
						"the subgroup is closed under composition",
						By(
							Normalized,
							inside,
							member,
							inGroup,
							group.SubgroupMul.At(permutations, h, s, b.TermAs[Permutation[A]]("permutation_pow(s, n)")),
							PermutationPowDef))
				})
		}),
})}

// PermutationPowerRepeat — a repeated power of a permutation is a return to
// the identity: if s^i = s^j with i < j, then s^(j − i) cancels s^i from
// s^i = s^i ∘ s^(j − i).
var PermutationPowerRepeat = permutationPowerRepeatThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerRepeat",
	Key:  "prop_94b5f8f38f9115d9",
	Build: family.Theorem(Statement{
		Binders: "∀s:permutation(A). ∀i j:num.",
		Hypotheses: []string{
			"i < j",
			"permutation_pow(s, i) = permutation_pow(s, j)",
		},
		Conclusion: "0 < j - i ∧ permutation_pow(s, j - i) = permutation_identity",
	},
		func(a *Argument, s *Expr[Permutation[A]], i, j *Expr[Nat], ordered, repeated Fact) {
			gap := a.Have(
				"the gap is positive and i plus the gap is j",
				"0 < j - i ∧ i + (j - i) = j",
				ByArith(ordered))
			split := a.Have(
				"s^j splits as s^i ∘ s^(j − i)",
				"permutation_pow(s, i) = permutation_pow(s, i) * permutation_pow(s, j - i)",
				By(gap, repeated, At(PermutationPowerAdd, s, i, a.TermAs[Nat]("j - i"))))
			a.Show(
				"cancel s^i on the left",
				By(
					gap,
					split,
					group.RightIdentity.Read(SymmetricGroup).At(a.TermAs[Permutation[A]]("permutation_pow(s, i)")),
					group.LeftCancel.Read(SymmetricGroup).At(
						a.TermAs[Permutation[A]]("permutation_pow(s, i)"),
						a.TermAs[Permutation[A]]("permutation_pow(s, j - i)"),
						a.TermAs[Permutation[A]]("permutation_identity"))))
		}),
})}

// PermutationOrderUnique — a least positive exponent at which s is the
// identity is the order of s: the choice in the definition meets the same
// description, and two least ones agree.
var PermutationOrderUnique = permutationOrderUniqueThm{family.Add(registry.ProofEntry{
	Name: "PermutationOrderUnique",
	Key:  "prop_4e5fbf75432428d5",
	Build: family.Theorem(Statement{
		Binders: "∀s:permutation(A). ∀e:num.",
		Hypotheses: []string{
			"0 < e",
			"permutation_pow(s, e) = permutation_identity",
			"∀d:num. 0 < d ∧ permutation_pow(s, d) = permutation_identity ⇒ e ≤ d",
		},
		Conclusion: "permutation_order(s) = e",
	},
		func(a *Argument, s *Expr[Permutation[A]], e *Expr[Nat], positive, annihilates, least Fact) {
			met := a.Have(
				"e meets the description of the order",
				"∃o:num. "+
					"    0 < o ∧ "+
					"    permutation_pow(s, o) = permutation_identity ∧ "+
					"    (∀d:num. 0 < d ∧ permutation_pow(s, d) = permutation_identity ⇒ o ≤ d)",
				Witness(e),
				By(positive, annihilates, least))
			order, chosen := a.ObtainChosen(
				"so the choice in the definition meets it",
				"∃o:num. "+
					"    0 < o ∧ "+
					"    permutation_pow(s, o) = permutation_identity ∧ "+
					"    (∀d:num. 0 < d ∧ permutation_pow(s, d) = permutation_identity ⇒ o ≤ d)",
				met)
			description := a.Conjuncts(
				chosen,
				"the chosen exponent is positive",
				"it annihilates s",
				"it is at most every positive annihilator")
			a.Show(
				"two least positive annihilators are equal",
				By(
					PermutationOrderDef.At(s),
					description[0],
					description[1],
					positive,
					annihilates,
					least.At(order),
					description[2].At(e),
					At(nat_order.LessEqAntisym, order, e)))
		}),
})}

// ---------------------------------------------------------------------------
// The permutations as a group on a set
// ---------------------------------------------------------------------------

// PermutationGroupOn — the permutation group is a group on its carrier, the
// whole type, so the laws of a group on a set read at it: a group on the
// whole type is one on 𝕌 (group.GroupOnUniverse), and restricting the
// permutation group to 𝕌 changes nothing.
var PermutationGroupOn = permutationGroupOnThm{family.Add(registry.ProofEntry{
	Name: "PermutationGroupOn",
	Key:  "prop_bfcdb2026e3024b0",
	Build: family.Theorem("group_on(permutation_group⟨A:A⟩)",
		func(a *Argument) {
			onUniverse := a.Have(
				"the permutation group restricted to the whole type is a group on it",
				"group_on(restrict_group(permutation_group⟨A:A⟩, 𝕌))",
				By(SymmetricGroup, group.GroupOnUniverse))
			a.Show(
				"and that restriction is the permutation group",
				By(a.Simplified(onUniverse, Fwd(RestrictPermutationGroupUniverse))))
		}),
})}

// PermutationGroupPower — a permutation is an element of the permutation
// group, whose powers there are its powers and whose order there is its
// order, so cyclic_group's laws of an element read at the permutation group
// speak of them. The group's carrier is the whole type, and its product and
// identity are composition and the identity permutation, which both powers
// multiply by; once some positive power of p is the identity, the order of p
// in the group is a least positive exponent at which p is the identity
// (cyclic_group.OrderLeast), which is the order of p (PermutationOrderUnique).
var PermutationGroupPower = permutationGroupPowerThm{family.Add(registry.ProofEntry{
	Name: "PermutationGroupPower",
	Key:  "prop_acce34755a0ab4bf",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A).",
		Conclusion: "p ∈ permutation_group.carrier ∧ " +
			"(∀n:num. " +
			"    permutation_pow(p, n) = monoid_pow(permutation_group.mul, permutation_group.one, p, n)) ∧ " +
			"(∀n:num. " +
			"    0 < n ∧ permutation_pow(p, n) = permutation_identity ⇒ " +
			"    permutation_order(p) = group_element_order(permutation_group, p))",
	}, func(a *Argument, p *Expr[Permutation[A]]) {
		G := a.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
		member := a.Have(
			"the permutation group's carrier is every permutation",
			"p ∈ permutation_group.carrier",
			Simp(Fwd(PermutationGroupDef), Fwd(group.GroupCarrierDef)),
			By(set_basic.InUniv))
		operations := a.Have(
			"the permutation group multiplies by composition, with the identity permutation as its identity",
			"permutation_group⟨A:A⟩.mul = permutation_compose ∧ "+
				"permutation_group⟨A:A⟩.one = permutation_identity",
			Simp(Fwd(PermutationGroupDef), Fwd(group.GroupMulDef), Fwd(group.GroupOneDef)),
			Basic())
		powers := a.Have(
			"each power of p is its power in the group",
			"∀n:num. permutation_pow(p, n) = monoid_pow(permutation_group.mul, permutation_group.one, p, n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Do(Simp(Fwd(operations)))
				b.Induct(n)
				b.Base(
					"both zeroth powers are the identity",
					Simp(Fwd(PermutationPowDef), Fwd(comm_monoid.MonoidPowDef)),
					Refl())
				b.Step(
					"both take one more factor of p",
					func(c *Argument, previous Fact) {
						c.Show(
							"one more factor on each side",
							Simp(Fwd(PermutationPowDef), Fwd(comm_monoid.MonoidPowDef)),
							By(Normalized, previous))
					})

			}))
		order := a.Have(
			"once a positive power of p is the identity, its order in the group is its order",
			Statement{
				Binders: "∀n:num.",
				Hypotheses: []string{
					"0 < n",
					"permutation_pow(p, n) = permutation_identity",
				},
				Conclusion: "permutation_order(p) = group_element_order(permutation_group, p)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				period := b.Assume()
				e := b.TermAs[Nat]("group_element_order(permutation_group, p)")
				reached := b.Have(
					"the order in the group is positive, and p to it is the identity",
					"0 < group_element_order(permutation_group, p) ∧ "+
						"permutation_pow(p, group_element_order(permutation_group, p)) = permutation_identity",
					By(Normalized, period, powers, operations, cyclic_group.OrderLeast.At(G, p, n)))
				least := b.Have(
					"and it is at most every positive exponent at which p is the identity",
					Statement{
						Binders: "∀d:num.",
						Hypotheses: []string{
							"0 < d",
							"permutation_pow(p, d) = permutation_identity",
						},
						Conclusion: "group_element_order(permutation_group, p) ≤ d",
					},
					Derive(func(c *Argument) {
						d := c.FixAs[Nat]("d")
						returns := c.Assume()
						c.Show(
							"OrderLeast at d",
							By(Normalized, returns, powers, operations, cyclic_group.OrderLeast.At(G, p, d)))
					}))
				b.Show(
					"so it is the order of p",
					By(reached, least, PermutationOrderUnique.At(p, e)))
			}))
		a.Show(
			"the three readings",
			By(member, powers, order))
	}),
})}

// PowersSubgroup — the powers of s below its order form a subgroup with that
// many members: e is the order of s in the permutation group
// (PermutationGroupPower), where the powers below it are the subgroup s
// generates (cyclic_group.CyclicSubgroupPowersBelowOrder), a subgroup with
// as many members as the order (cyclic_group.CardCyclicSubgroup).
var PowersSubgroup = powersSubgroupThm{family.Add(registry.ProofEntry{
	Name: "PowersSubgroup",
	Key:  "prop_a0672922cedabb01",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "powers", Text: "λs:permutation(A). λe:num. {permutation_pow(s, j) | j:num | j < e}"},
		},
		Binders: "∀s:permutation(A). ∀e:num.",
		Hypotheses: []string{
			"0 < e",
			"permutation_pow(s, e) = permutation_identity",
			"permutation_order(s) = e",
		},
		Conclusion: "subgroup(permutation_group, «powers»(s, e)) ∧ has_size(«powers»(s, e), e)",
	},
		func(a *Argument, s *Expr[Permutation[A]], e *Expr[Nat], positive, annihilates, orderIs Fact) {
			G := a.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
			bridge := PermutationGroupPower.At(s)
			order := a.Have(
				"e is the order of s in the permutation group",
				"group_element_order(permutation_group, s) = e",
				By(Normalized, positive, annihilates, orderIs, bridge))
			image := a.Have(
				"so the subgroup s generates there is the image of the exponents below e",
				"cyclic_subgroup(permutation_group, s) = image(permutation_pow(s), {k:num | k < e})",
				By(
					Normalized,
					PermutationGroupOn,
					bridge,
					order,
					positive,
					cyclic_group.CyclicSubgroupPowersBelowOrder.At(G, s)))
			generated := a.Have(
				"which is the powers of s below e",
				"cyclic_subgroup(permutation_group, s) = «powers»(s, e)",
				BySets(image))
			a.Show(
				"a subgroup with as many members as the order",
				By(
					PermutationGroupOn,
					bridge,
					order,
					positive,
					generated,
					cyclic_group.CyclicSubgroupSubgroup.At(G, s),
					cyclic_group.CardCyclicSubgroup.At(G, s)))
		}),
})}

// PowersFillSubgroup — a subgroup h of e permutations holding a permutation p
// of order e is the powers of p below e: those powers are a subgroup of e
// members (PowersSubgroup) lying in h, and a part of a finite set as large
// as the set is all of it.
var PowersFillSubgroup = powersFillSubgroupThm{family.Add(registry.ProofEntry{
	Name: "PowersFillSubgroup",
	Key:  "prop_c1ac167e378b6122",
	Build: family.Theorem(Statement{
		Binders: "∀h:set(permutation(A)). ∀p:permutation(A). ∀e:num.",
		Hypotheses: []string{
			"subgroup(permutation_group, h)",
			"has_size(h, e)",
			"p ∈ h",
			"0 < e",
			"permutation_pow(p, e) = permutation_identity",
			"permutation_order(p) = e",
		},
		Conclusion: "{permutation_pow(p, j) | j:num | j < e} = h",
	}, func(
		a *Argument,
		h *Expr[Set[Permutation[A]]],
		p *Expr[Permutation[A]],
		e *Expr[Nat],
		inGroup, size, member, positive, annihilates, orderIs Fact,
	) {
		powers := a.TermAs[Set[Permutation[A]]]("{permutation_pow(p, j) | j:num | j < e}")
		cyclic := a.Have(
			"the powers of p below e are a subgroup of e members",
			"subgroup(permutation_group, {permutation_pow(p, j) | j:num | j < e}) ∧ "+
				"has_size({permutation_pow(p, j) | j:num | j < e}, e)",
			By(positive, annihilates, orderIs, PowersSubgroup.At(p, e)))
		each := a.Have(
			"every power of p lies in h",
			"∀j:num. permutation_pow(p, j) ∈ h",
			By(inGroup, member, At(PermutationPowerIn, h, p)))
		included := a.Have(
			"so the powers below e lie in h",
			"{permutation_pow(p, j) | j:num | j < e} ⊆ h",
			BySets(each))
		a.Show(
			"a part of h with as many members as h is h",
			By(
				cyclic,
				size,
				included,
				cardinality.HasSizeDef.At(powers, e),
				cardinality.HasSizeDef.At(h, e),
				cardinality.CardSubsetEq.At(powers, h)))
	}),
})}

// CyclicWeightsOnPowers — when p has order n and the iterates of f at y
// return to y at n, the u-th iterate of f at y depends on pᵘ alone: some F
// sends each power pᵘ to fᵘ(y). It is cyclic_group.IterateOnPowers read at
// the permutation group, where n is the order of p.
var CyclicWeightsOnPowers = cyclicWeightsOnPowersThm{family.Add(registry.ProofEntry{
	Name: "CyclicWeightsOnPowers",
	Key:  "prop_65fef62d520e7b93",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀n:num. ∀f:(B → B). ∀y:B.",
		Hypotheses: []string{
			"0 < n",
			"permutation_pow(p, n) = permutation_identity",
			"permutation_order(p) = n",
			"function_iterate(f, n, y) = y",
		},
		Conclusion: "∃F:(permutation(A) → B). ∀u:num. F(permutation_pow(p, u)) = function_iterate(f, u, y)",
	}, func(
		a *Argument,
		p *Expr[Permutation[A]],
		n *Expr[Nat],
		f *Arrow[B, B],
		y *Expr[B],
		positive, period, orderIs, returns Fact,
	) {
		G := a.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
		bridge := PermutationGroupPower.At(p)
		order := a.Have(
			"n is the order of p in the permutation group",
			"group_element_order(permutation_group, p) = n",
			By(Normalized, positive, period, orderIs, bridge))
		a.Show(
			"the iterates of f at y are read off the powers of p in the permutation group",
			By(
				Normalized,
				PermutationGroupOn,
				bridge,
				order,
				positive,
				returns,
				cyclic_group.IterateOnPowers.At(G, p, f, y)))
	}),
})}
