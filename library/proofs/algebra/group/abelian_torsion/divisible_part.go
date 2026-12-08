// divisible_part.go — the divisible part of an abelian group, the intersection of the images of the ℓ^k-th
// powers: a subgroup (DivisiblePartSubgroup), mapped onto itself by the ℓ-th power when the ℓ-torsion is finite
// (DivisiblePartPowerSurjective), of finite index in a group of ℓ-power order (DivisiblePartFiniteIndex); the
// images of the ℓ^j-th powers descending with j (PowerImagesDescend); and a finite kernel on a part of a group of
// ℓ-power order read on a high enough torsion layer (FiniteKernelInTorsionLayer).

package abelian_torsion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DivisiblePartSubgroup — the intersection of the power images in an abelian group is a subgroup.
var DivisiblePartSubgroup = divisiblePartSubgroupThm{family.Add(registry.ProofEntry{
	Name: "DivisiblePartSubgroup", Key: "prop_e3c3709c0177b267",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
		},
		Conclusion: "subgroup(G, group_divisible_part(G, l))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		abelian abelian_group.AbelianGroupFact[on.G],
	) {
		_, iDef := a.LetAs[Fun[Nat, Set[A]]](
			"I", "λk:num. image(λx:A. monoid_pow(G.mul,G.one,x,l ^ k),G.carrier)")
		images := a.Have(
			"each power image is the image of a homomorphism",
			"∀k:num. subgroup(G,I(k))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Show(
					"powers are homomorphisms because the group is abelian",
					By(
						Normalized,
						abelian,
						iDef,
						group_homomorphism.PowerHomomorphism.At(G, b.TermAs[Nat]("l ^ k")),
						group_homomorphism.ImageSubgroup.At(
							G, G, b.TermAs[Fun[A, A]]("λx:A. monoid_pow(G.mul,G.one,x,l ^ k)"))))
			}))
		intersection := a.Have(
			"a divisible point lies in every power image",
			"group_divisible_part(G,l) = {x:A | x ∈ G.carrier ∧ (∀k:num. x ∈ I(k))}",
			BySets(iDef, GroupDivisiblePartDef.At(G, l)))
		laws := a.Unfolded(images, group.SubgroupDef)
		a.Do(Unfold(group.SubgroupDef), SplitConjAll(
			Case(
				"the intersection lies in G",
				BySets(intersection)),
			Case(
				"each power image contains the identity",
				BySets(laws, intersection)),
			Case(
				"each power image is closed under products",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					b.FixAs[A]("y")
					inside := b.Assume()
					b.Show(
						"each image is closed under products, so their intersection is",
						BySets(laws, intersection, inside))
				})),
			Case(
				"each power image is closed under inverse",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					inside := b.Assume()
					b.Show(
						"each image is closed under inverses, so their intersection is",
						BySets(laws, intersection, inside))
				}))))
	}),
})}

// PowerImagesDescend — the images of the ℓ^j-th powers of a group descend with j: for i ≤ j, ℓ^j is
// ℓ^(j − i)·ℓ^i, so an ℓ^j-th power is the ℓ^i-th power of an ℓ^(j − i)-th power.
var PowerImagesDescend = powerImagesDescendThm{family.Add(registry.ProofEntry{
	Name: "PowerImagesDescend",
	Key:  "prop_256e9934c9c6c889",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀l i j:num.",
		Hypotheses: []string{
			"group_on(G)",
			"i ≤ j",
		},
		Conclusion: "image(λx:A. monoid_pow(G.mul, G.one, x, l ^ j), G.carrier) ⊆ " +
			"image(λx:A. monoid_pow(G.mul, G.one, x, l ^ i), G.carrier)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		l, i, j *Expr[Nat],
		given Fact,
	) {
		d, gap := a.ObtainAs[Nat](
			"the larger index differs by a natural number",
			"∃d:num. j = i + d",
			By(given, nat_order.LessEqExists.At(j, i)))
		quotient := a.TermAs[Nat]("l ^ d")
		divisor := a.TermAs[Nat]("l ^ i")
		exponent := a.Have(
			"the later exponent is a multiple of the earlier exponent",
			"l ^ j = (l ^ d) * (l ^ i)",
			By(Normalized, gap, nat_arith.PowAdd.At(l, i, d), nat_arith.MulSym.At(divisor, quotient)))
		lift := a.Have(
			"every later power is an earlier power in the group",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ G.carrier",
				},
				Conclusion: "∃y:A. " +
					"    y ∈ G.carrier ∧ monoid_pow(G.mul, G.one, y, l ^ i) = monoid_pow(G.mul, G.one, x, l ^ j)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inside := b.Assume()
				b.Take(b.TermAs[A]("monoid_pow(G.mul,G.one,x,l ^ d)"))
				b.Show(
					"use the quotient power as a root",
					By(
						exponent,
						inside,
						given,
						group.PowIn.At(G, x, quotient),
						group.PowPow.At(G, x, quotient, divisor)))
			}))
		a.Show(
			"the inclusion follows from these roots",
			BySets(lift))
	}),
})}

// DivisiblePartPowerSurjective — in an abelian group with finite ℓ-torsion, the ℓ-th power maps the divisible
// part onto itself. The ℓ-th roots of x form a finite fibre; its intersections with the images of the ℓ^j-th
// powers descend with j, each is nonempty as x has a root one level deeper, and the least of them supplies a
// root that lies in every image.
var DivisiblePartPowerSurjective = divisiblePartPowerSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "DivisiblePartPowerSurjective", Key: "prop_61b20dbe319d2d06",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀l:num. ∀x:A.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(group_torsion(G,l))",
			"x ∈ group_divisible_part(G,l)",
		},
		Conclusion: "∃y:A. y ∈ group_divisible_part(G,l) ∧ monoid_pow(G.mul,G.one,y,l) = x",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		x *Expr[A],
		given Fact,
	) {
		inD := a.Conjuncts(
			given,
			"G is abelian",
			"the l-torsion is finite",
			"x is divisible by every l-power")[2]
		f, fDef := a.LetAs[Fun[A, A]]("f", "λy:A. monoid_pow(G.mul,G.one,y,l)")
		S, sDef := a.LetAs[Set[A]]("S", "{y:A | y ∈ G.carrier ∧ f(y) = x}")
		_, iDef := a.LetAs[Fun[Nat, Set[A]]](
			"I", "λj:num. image(λy:A. monoid_pow(G.mul,G.one,y,l ^ j),G.carrier)")
		P, pDef := a.LetAs[Fun[Nat, Set[A]]]("P", "λj:num. S ∩ I(j)")
		finite := a.Have(
			"the set of l-th roots of x is finite",
			"finite(S)",
			By(
				sDef,
				fDef,
				given,
				group_homomorphism.PowerHomomorphism.At(G, l),
				GroupTorsionKernel.At(G, l),
				group_homomorphism.FibreFinite.At(G, G, f, x)))
		bounded := a.Have(
			"each possible root lies in this finite fibre",
			"∀j:num. P(j) ⊆ S",
			BySets(pDef))
		decreasing := a.Have(
			"requiring more divisibility only removes roots",
			"∀i j:num. i ≤ j ⇒ P(j) ⊆ P(i)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				ordered := b.Assume()
				inclusion := b.Have(
					"the images of the power maps decrease",
					"I(j) ⊆ I(i)",
					By(
						Normalized,
						iDef,
						given,
						ordered,
						abelian_group.GroupOn.At(G),
						At(PowerImagesDescend, G, l, i, j)))
				b.Show(
					"intersect with the fibre of x",
					BySets(inclusion, pDef))
			}))
		populated := a.Have(
			"each finite divisibility requirement has a solution",
			"∀j:num. ∃y:A. y ∈ P(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				z, root := b.ObtainAs[A](
					"take a root one level deeper",
					"∃z:A. z ∈ G.carrier ∧ monoid_pow(G.mul,G.one,z,l ^ suc(j)) = x",
					BySets(inD, GroupDivisiblePartDef.At(G, l)))
				power := b.TermAs[Nat]("l ^ j")
				b.Take(b.TermAs[A]("monoid_pow(G.mul,G.one,z,l ^ j)"))
				exponent := b.Have(
					"factor off the last l",
					"l ^ suc(j) = (l ^ j) * l",
					By(Normalized, nat_arith.NatPow, nat_arith.MulSym.At(l, power)))
				member := b.Have(
					"the j-th power of z is still an l-th root of x",
					"monoid_pow(G.mul,G.one,z,l ^ j) ∈ G.carrier ∧ f(monoid_pow(G.mul,G.one,z,l ^ j)) = x",
					By(
						fDef,
						given,
						root,
						exponent,
						abelian_group.GroupOn.At(G),
						group.PowIn.At(G, z, power),
						group.PowPow.At(G, z, power, l)))
				b.Show(
					"that root lies in the j-th power image",
					BySets(sDef, iDef, pDef, root, member))
			}))
		N, minimum := a.ObtainAs[Nat](
			"some level of the finite fibre is contained in every other",
			"∃N:num. ∀j:num. P(N) ⊆ P(j)",
			By(finite, decreasing, bounded, At(finite_set.FiniteDescendingStabilizes, S, P)))
		y, atN := a.ObtainAs[A](
			"choose a root at this minimum",
			"∃y:A. y ∈ P(N)",
			By(populated.At(N)))
		a.Take(y)
		all := a.Have(
			"the chosen root belongs to every power image",
			"y ∈ S ∧ (∀j:num. y ∈ I(j))",
			BySets(atN, minimum, pDef))
		a.Show(
			"it is an l-th root in the divisible part itself",
			BySets(all, sDef, iDef, GroupDivisiblePartDef.At(G, l)))
	}),
})}

// divisiblePartHigherRoots — with finite ℓ-torsion, a member of the divisible part has an ℓ^k-th root in it for
// every k: by induction on k, an ℓ-th root in the divisible part of the previous root.
func divisiblePartHigherRoots(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀G:group_ops(A). ∀l:num. "+
		"    abelian_group_on(G) ∧ finite(group_torsion(G,l)) ⇒ "+
		"    ∀k:num. ∀x:A. "+
		"        x ∈ group_divisible_part(G,l) ⇒ "+
		"        ∃y:A. y ∈ group_divisible_part(G,l) ∧ monoid_pow(G.mul,G.one,y,l ^ k) = x", func(
		a *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		given Fact,
	) {
		_, dDef := a.LetAs[Set[A]]("D", "group_divisible_part(G,l)")
		subset := a.Have(
			"the divisible part lies in the group",
			"D ⊆ G.carrier",
			BySets(dDef, GroupDivisiblePartDef.At(G, l)))
		k := a.FixAs[Nat]("k")
		x := a.FixAs[A]("x")
		inD := a.Assume()
		a.Induct(k)
		a.Base(
			"at level zero the point itself is a root",
			func(b *Argument) {
				b.Take(x)
				b.Show(
					"the first exponent is one",
					BySets(inD, subset, given, abelian_group.GroupOn.At(G), group.PowOne.At(G, x), nat_arith.NatPow))
			})
		a.Step(
			"choose an l-th root of the previous root",
			func(b *Argument, ih Fact) {
				y, old := b.UnpackAs[A](ih, "y")
				z, next := b.ObtainAs[A](
					"the previous root has an l-th root in D",
					"∃z:A. z ∈ D ∧ monoid_pow(G.mul,G.one,z,l) = y",
					By(dDef, given, old, At(DivisiblePartPowerSurjective, G, l, y)))
				b.Take(z)
				member := b.Have(
					"the new root lies in G",
					"z ∈ G.carrier",
					BySets(next, subset))
				b.Show(
					"composing powers gives the successor exponent",
					By(
						Normalized,
						next,
						old,
						member,
						given,
						abelian_group.GroupOn.At(G),
						group.PowPow.At(G, z, l, b.TermAs[Nat]("l ^ k")),
						nat_arith.NatPow))
			})
	})
}

// preimageOfDivisibleSubgroup — a subgroup D inside a subgroup J, mapped onto itself by an endomorphism f whose
// kernel in J lies in D, is its own preimage under f in J: a point y of J with f(y) in D differs from a root of
// f(y) in D by a member of the kernel.
func preimageOfDivisibleSubgroup(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → A). ∀D J:set(A).",
		Hypotheses: []string{
			"group_homomorphism(G,G,f)",
			"subgroup(G,D)",
			"subgroup(G,J)",
			"D ⊆ J",
			"∀x:A. x ∈ D ⇒ ∃d:A. d ∈ D ∧ f(d) = x",
			"J ∩ group_kernel(G.one,G.carrier,f) ⊆ D",
		},
		Conclusion: "∀y:A. y ∈ J ∧ f(y) ∈ D ⇒ y ∈ D",
	}, func(a *Argument, G *Expr[GroupOps[A]], f *Arrow[A, A], D, J *Expr[Set[A]], given Fact) {
		y := a.FixAs[A]("y")
		inside := a.Assume()
		d, root := a.ObtainAs[A](
			"lift the image of y inside D",
			"∃d:A. d ∈ D ∧ f(d) = f(y)",
			By(given, inside))
		members := a.Have(
			"the two points lie in the ambient group",
			"d ∈ J ∧ d ∈ G.carrier ∧ y ∈ G.carrier",
			BySets(given, inside, root, group.SubgroupSubset.At(G, J)))
		correction := a.TermAs[A]("G.mul(G.inv(d),y)")
		inJ := a.Have(
			"the difference lies in J",
			"G.mul(G.inv(d),y) ∈ J",
			By(
				given,
				members,
				inside,
				group.SubgroupInv.At(G, J, d),
				group.SubgroupMul.At(G, J, a.TermAs[A]("G.inv(d)"), y)))
		inKernel := a.Have(
			"equal images put the difference in the kernel",
			"G.mul(G.inv(d),y) ∈ group_kernel(G.one,G.carrier,f)",
			By(given, root, members, group_homomorphism.EqIffInKernel.At(G, G, f, d, y)))
		inD := a.Have(
			"the kernel inside J is contained in D",
			"G.mul(G.inv(d),y) ∈ D",
			BySets(given, inJ, inKernel))
		a.Show(
			"multiply the difference by d to recover y in D",
			By(
				Normalized,
				inD,
				root,
				members,
				given,
				group.SubgroupMul.At(G, D, d, correction),
				group_homomorphism.Source.At(G, G, f),
				group.MulInvCancelLeftOn.At(G, d, y)))
	})
}

// eventualPowerImage — in an abelian group of ℓ-power order with finite ℓ-torsion, the image of the ℓ^N-th power
// is the divisible part for some N. The images cut to the ℓ-torsion descend in a finite set and stabilize at N;
// there the image's ℓ-torsion lies in the divisible part, and, the divisible part being its own preimage under
// the ℓ-th power, so does each of its torsion layers, by induction, so all of the image.
func eventualPowerImage(
	ctx *Script, pullback *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"G.carrier ⊆ group_primary_part(G, l)",
			"finite(group_torsion(G,l))",
		},
		Conclusion: "∃N:num. " +
			"    image(λx:A. monoid_pow(G.mul,G.one,x,l ^ N),G.carrier) = group_divisible_part(G,l)",
	}, func(a *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
		orders := a.Have(
			"every member of G has ℓ-power order",
			"∀x:A. x ∈ G.carrier ⇒ ∃k:num. x ∈ group_torsion(G, l ^ k)",
			BySets(given, GroupPrimaryPartDef.At(G, l), GroupTorsionDef))
		D, dDef := a.LetAs[Set[A]]("D", "group_divisible_part(G,l)")
		_, iDef := a.LetAs[Fun[Nat, Set[A]]](
			"I", "λj:num. image(λy:A. monoid_pow(G.mul,G.one,y,l ^ j),G.carrier)")
		T, tDef := a.LetAs[Set[A]]("T", "group_torsion(G,l)")
		P, pDef := a.LetAs[Fun[Nat, Set[A]]]("P", "λj:num. I(j) ∩ T")
		f, fDef := a.LetAs[Fun[A, A]]("f", "λy:A. monoid_pow(G.mul,G.one,y,l)")
		intersection := a.Have(
			"the divisible part is the intersection of the power images",
			"D = {x:A | x ∈ G.carrier ∧ (∀j:num. x ∈ I(j))}",
			Simp(Fwd(dDef)),
			BySets(iDef, GroupDivisiblePartDef.At(G, l)))
		bounded := a.Have(
			"the intersections lie in the finite first layer",
			"∀j:num. P(j) ⊆ T",
			BySets(pDef))
		decreases := a.Have(
			"the intersections decrease with j",
			"∀i j:num. i ≤ j ⇒ P(j) ⊆ P(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				le := b.Assume()
				inc := b.Have(
					"the higher power image lies in the lower one",
					"I(j) ⊆ I(i)",
					By(Normalized, iDef, given, le, abelian_group.GroupOn.At(G), At(PowerImagesDescend, G, l, i, j)))
				b.Show(
					"intersection preserves this inclusion",
					BySets(pDef, inc))
			}))
		N, stable := a.ObtainAs[Nat](
			"the finite descending family has a least member",
			"∃N:num. ∀j:num. P(N) ⊆ P(j)",
			By(bounded, decreases, given, tDef, At(finite_set.FiniteDescendingStabilizes, T, P)))
		a.Take(N)
		J := a.TermAs[Set[A]]("I(N)")
		subJ := a.Have(
			"the stable power image is a subgroup",
			"subgroup(G,I(N))",
			By(
				Normalized,
				iDef,
				given,
				group_homomorphism.PowerHomomorphism.At(G, a.TermAs[Nat]("l ^ N")),
				group_homomorphism.ImageSubgroup.At(
					G, G, a.TermAs[Fun[A, A]]("λx:A. monoid_pow(G.mul,G.one,x,l ^ N)"))))
		onJ := a.Have(
			"the stable power image is a group under the operations of G",
			"group_on(restrict_group(G, I(N)))",
			By(given, abelian_group.GroupOn.At(G), subJ, group.SubgroupGroupOn.At(G, J)))
		inGroup := a.Have(
			"the image lies in the group",
			"I(N) ⊆ G.carrier",
			By(subJ, group.SubgroupSubset.At(G, J)))
		small := a.Have(
			"the first layer of the image lies in D",
			"I(N) ∩ T ⊆ D",
			BySets(inGroup, stable, pDef, intersection))
		inImage := a.Have(
			"D lies in the N-th image",
			"D ⊆ I(N)",
			BySets(intersection))
		subD := a.Have(
			"the divisible part is a subgroup",
			"subgroup(G,D)",
			By(Normalized, dDef, given, At(DivisiblePartSubgroup, G, l)))
		onto := a.Have(
			"the power map is onto D",
			"∀x:A. x ∈ D ⇒ ∃d:A. d ∈ D ∧ f(d) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				b.Show(
					"the divisible part supplies a root",
					By(dDef, tDef, fDef, given, member, At(DivisiblePartPowerSurjective, G, l, x)))
			}))
		back := a.Have(
			"membership in D pulls back inside this image",
			"∀y:A. y ∈ I(N) ∧ f(y) ∈ D ⇒ y ∈ D",
			By(
				Normalized,
				tDef,
				fDef,
				given,
				group_homomorphism.PowerHomomorphism.At(G, l),
				GroupTorsionKernel.At(G, l),
				subD,
				subJ,
				inImage,
				small,
				onto,
				At(pullback, G, f, D, J)))
		layers := a.Have(
			"every torsion layer of this image lies in D",
			"∀m:num. I(N) ∩ group_torsion(G,l ^ m) ⊆ D",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"at exponent one only the identity occurs",
					BySets(
						subD,
						given,
						group.SubgroupOne.At(G, D),
						GroupTorsionDef.At(G, b.TermAs[Nat]("l ^ 0")),
						nat_arith.NatPow,
						At(group.PowOne, G),
						abelian_group.GroupOn.At(G)))
				b.Step(
					"take the l-th power to reach the preceding layer",
					func(c *Argument, ih Fact) {
						c.Do(Simp(Fwd(set_basic.SubsetDef)))
						x := c.FixAs[A]("x")
						member := c.Assume()
						inside := c.Have(
							"the successor power kills x",
							"x ∈ I(N) ∧ x ∈ G.carrier ∧ monoid_pow(G.mul,G.one,x,l ^ suc(m)) = G.one",
							BySets(member, GroupTorsionDef.At(G, c.TermAs[Nat]("l ^ suc(m)"))))
						closed := c.Have(
							"raising x to a power preserves the subgroup",
							"f(x) ∈ I(N) ∧ f(x) ∈ G.carrier",
							By(
								Normalized,
								fDef,
								inside,
								given,
								At(group.PowIn.Read(onJ), x, l),
								group.PowIn.At(G, x, l),
								abelian_group.GroupOn.At(G)))
						killed := c.Have(
							"the previous exponent kills the l-th power",
							"monoid_pow(G.mul,G.one,f(x),l ^ m) = G.one",
							By(
								Normalized,
								fDef,
								inside,
								given,
								nat_arith.NatPow,
								group.PowPow.At(G, x, l, c.TermAs[Nat]("l ^ m")),
								abelian_group.GroupOn.At(G)))
						smaller := c.Have(
							"the induction hypothesis puts the power in D",
							"f(x) ∈ D",
							BySets(closed, killed, ih, GroupTorsionDef.At(G, c.TermAs[Nat]("l ^ m"))))
						c.Show(
							"pull membership back to x",
							By(smaller, inside, back))
					})
			}))
		a.Show(
			"so the ℓ^N-th power image is the divisible part",
			BySets(layers, inGroup, inImage, orders, iDef, dDef))
	})
}

// DivisiblePartFiniteIndex — in a primary abelian group with finite first torsion, the divisible part has finite index.
var DivisiblePartFiniteIndex = divisiblePartFiniteIndexThm{family.Add(registry.ProofEntry{
	Name: "DivisiblePartFiniteIndex", Key: "prop_b71a5045b26286d5",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"G.carrier ⊆ group_primary_part(G, l)",
			"finite(group_torsion(G,l))",
		},
		Conclusion: "finite(left_cosets(G.mul,G.carrier,group_divisible_part(G,l)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		roots := divisiblePartHigherRoots(ctx)
		stable := eventualPowerImage(ctx, preimageOfDivisibleSubgroup(ctx))
		return ctx.Theorem(headline, func(a *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
			D, dDef := a.LetAs[Set[A]]("D", "group_divisible_part(G,l)")
			N, eventual := a.ObtainAs[Nat](
				"one power image equals D",
				"∃N:num. image(λx:A. monoid_pow(G.mul,G.one,x,l ^ N),G.carrier) = D",
				By(dDef, given, At(stable, G, l)))
			f, fDef := a.LetAs[Fun[A, A]]("f", "λx:A. monoid_pow(G.mul,G.one,x,l ^ N)")
			K, kDef := a.LetAs[Set[A]]("K", "group_torsion(G,l ^ N)")
			finite := a.Have(
				"the kernel is a finite torsion layer",
				"finite(K)",
				By(Normalized, kDef, given, At(FiniteTorsionLayers, G, l, N)))
			subgroup := a.Have(
				"the divisible part is a subgroup",
				"subgroup(G,D)",
				By(Normalized, dDef, given, At(DivisiblePartSubgroup, G, l)))
			subset := a.Have(
				"D lies in the group",
				"D ⊆ G.carrier",
				By(subgroup, group.SubgroupSubset.At(G, D)))
			reps := a.Have(
				"each coset has a representative in K",
				"∀x:A. x ∈ G.carrier ⇒ ∃y:A. y ∈ K ∧ left_coset(G.mul, x, D) = left_coset(G.mul, y, D)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					inD := b.Have(
						"the power of x lies in D",
						"f(x) ∈ D",
						BySets(eventual, fDef, member))
					d, root := b.ObtainAs[A](
						"choose a root within D",
						"∃d:A. d ∈ D ∧ f(d) = f(x)",
						By(inD, dDef, fDef, given, At(roots, G, l, N, b.TermAs[A]("f(x)"))))
					y, yDef := b.LetAs[A]("y", "G.mul(x,G.inv(d))")
					b.Take(y)
					inv := b.TermAs[A]("G.inv(d)")
					dInside := b.Have(
						"the inverse root lies in D",
						"d ∈ G.carrier ∧ G.inv(d) ∈ D",
						BySets(subset, root, subgroup, group.SubgroupInv.At(G, D, d)))
					invInside := b.Have(
						"the inverse lies in the ambient group",
						"G.inv(d) ∈ G.carrier",
						BySets(subset, dInside))
					difference := b.Have(
						"move the inverse to the left using commutativity",
						"y ∈ G.carrier ∧ y = G.mul(G.inv(d),x)",
						By(
							Normalized,
							yDef,
							member,
							invInside,
							given,
							abelian_group.GroupOn.At(G),
							group.MulIn.At(G, x, inv),
							abelian_group.CommOn.At(G, x, inv)))
					inK := b.Have(
						"the two powers coincide, so their difference lies in K",
						"y ∈ K",
						By(
							difference,
							kDef,
							fDef,
							given,
							group_homomorphism.PowerHomomorphism.At(G, b.TermAs[Nat]("l ^ N")),
							GroupTorsionKernel.At(G, b.TermAs[Nat]("l ^ N")),
							root,
							dInside,
							member,
							group_homomorphism.EqIffInKernel.At(G, G, f, d, x)))
					b.Show(
						"multiplying by an element of D preserves the coset",
						By(
							inK,
							yDef,
							difference,
							member,
							dInside,
							invInside,
							subgroup,
							given,
							abelian_group.GroupOn.At(G),
							group.InvMulCancelLeftOn.At(G, x, inv),
							group.LeftCosetEqOn.At(G, x, y, D)))
				}))
			coset := a.TermAs[Fun[A, Set[A]]]("λx:A. left_coset(G.mul,x,D)")
			cover := a.Have(
				"the coset map on the kernel covers the quotient",
				"left_cosets(G.mul,G.carrier,D) ⊆ image(λx:A. left_coset(G.mul,x,D),K)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(set_basic.SubsetDef)))
					c := b.FixAs[Set[A]]("c")
					member := b.Assume()
					_, point := b.ObtainAs[A](
						"choose an ambient representative",
						"∃z:A. c = left_coset(G.mul,z,D) ∧ z ∈ G.carrier",
						By(
							member,
							given,
							subgroup,
							abelian_group.GroupOn.At(G),
							group.SubgroupSubset.At(G, D),
							quotient_group.InLeftCosets.At(G, D, c)))
					b.Show(
						"a kernel representative has the same coset",
						By(point, reps, set_basic.InImage.At(coset, K, c)))
				}))
			a.Show(
				"a subset of the finite image is finite",
				By(
					finite,
					cover,
					dDef,
					finite_set.FiniteImage.At(coset, K),
					finite_set.FiniteSubset.At(
						a.TermAs[Set[Set[A]]]("left_cosets(G.mul,G.carrier,D)"),
						a.TermAs[Set[Set[A]]]("image(λx:A. left_coset(G.mul,x,D),K)"))))
		})
	}),
})}

// FiniteKernelInTorsionLayer — in a group whose members have ℓ-power order, a finite kernel of a map on a part D of
// the group is its kernel on D cut to every high enough ℓ^k-torsion layer: the layers increase with k and cover
// the finite kernel, so from some layer on each of them holds all of it. The divisible part is the D it is read at.
var FiniteKernelInTorsionLayer = finiteKernelInTorsionLayerThm{family.Add(registry.ProofEntry{
	Name: "FiniteKernelInTorsionLayer",
	Key:  "prop_393ec5cbb44ec9a8",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀l:num. ∀D:set(A). ∀ψ:(A → A).",
		Hypotheses: []string{
			"group_on(G)",
			"G.carrier ⊆ group_primary_part(G, l)",
			"D ⊆ G.carrier",
			"finite(group_kernel(G.one, D, ψ))",
		},
		Conclusion: "∃m:num. ∀k:num. " +
			"    m ≤ k ⇒ group_kernel(G.one, D, ψ) = group_kernel(G.one, D ∩ group_torsion(G, l ^ k), ψ)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		D *Expr[Set[A]],
		ψ *Arrow[A, A],
		group, primary, inGroup, finiteKernel Fact,
	) {
		K, kDef := a.LetAs[Set[A]]("K", "group_kernel(G.one, D, ψ)")
		kernelDef := group_homomorphism.GroupKernelDef.At(a.TermAs[A]("G.one"), D, ψ)
		inside := a.Have(
			"the kernel lies in the group",
			"K ⊆ G.carrier",
			BySets(kDef, inGroup, kernelDef))
		covered := a.Have(
			"every member of the kernel lies in some torsion layer",
			"∀x:A. x ∈ K ⇒ ∃n:num. x ∈ group_torsion(G, l ^ n)",
			BySets(inside, primary, GroupPrimaryPartDef.At(G, l), GroupTorsionDef))
		nested := a.Have(
			"the torsion layers increase with the exponent",
			"∀i j:num. i ≤ j ⇒ group_torsion(G, l ^ i) ⊆ group_torsion(G, l ^ j)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				order := b.Assume()
				b.Show(
					"ℓ^i divides ℓ^j, so the lower torsion layer lies in the higher one",
					By(
						group,
						nat_divides.PowDividesPow.At(l, i, j),
						order,
						TorsionLayerInclusion.At(G, b.TermAs[Nat]("l ^ i"), b.TermAs[Nat]("l ^ j"))))
			}))
		m, bound := a.ObtainAs[Nat](
			"from some layer m on, every layer holds the finite kernel",
			"∃m:num. ∀k:num. m ≤ k ⇒ K ⊆ group_torsion(G, l ^ k)",
			By(
				covered,
				finiteKernel,
				nested,
				finite_set.FiniteSubsetIncreasingUnion.At(
					a.TermAs[Fun[Nat, Set[A]]]("λn:num. group_torsion(G, l ^ n)"), K)))
		a.Take(m)
		k := a.FixAs[Nat]("k")
		order := a.Assume()
		kernelInLayer := a.Have(
			"the kernel lies in the layer k",
			"{x:A | x ∈ D ∧ ψ(x) = G.one} ⊆ group_torsion(G, l ^ k)",
			By(order, bound.At(k), kDef, kernelDef))
		a.Show(
			"so cutting D to the layer keeps every member of the kernel",
			kDef.Rw(),
			Unfold(group_homomorphism.GroupKernelDef),
			BySets(kernelInLayer))
	}),
})}
