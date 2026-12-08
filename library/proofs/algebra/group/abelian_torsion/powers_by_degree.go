// powers_by_degree.go — roots of every order ℓ^k from roots of order ℓ, and an
// abelian group with a degree onto the integers whose kernel is n-divisible:
// its n-th powers are the points of degree divisible by n, and the quotient by
// them is the cyclic group of order n.

package abelian_torsion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerRootIterate — in a group where every point is an ℓ-th power, every
// point is an ℓ^k-th power for each k. By induction on k: a point is its own
// first power, and if x = y^(ℓ^k) with y = z^ℓ then x = z^(ℓ·ℓ^k) (group.PowPow).
var PowerRootIterate = powerRootIterateThm{family.Add(registry.ProofEntry{
	Name: "PowerRootIterate",
	Key:  "prop_7f395e19628a4e4e",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀l k:num. ∀x:A.",
		Hypotheses: []string{
			"group_on(G)",
			"∀z:A. z ∈ G.carrier ⇒ ∃y:A. y ∈ G.carrier ∧ «power»(G, y, l) = z",
			"x ∈ G.carrier",
		},
		Conclusion: "∃y:A. y ∈ G.carrier ∧ «power»(G, y, l ^ k) = x",
	}, func(a *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], grp group.GroupFact[on.G], roots Fact) {
		a.Induct("k")
		a.Base(
			"a point is its own first power",
			func(b *Argument) {
				x := b.FixAs[A]("x")
				xm := b.MemberOf[on.G](x, b.Assume())
				b.Take(x)
				b.Show(
					"x ^ (ℓ ^ 0) = x ^ 1 = x",
					By(Normalized, xm, nat_arith.NatPow, group.PowOne.Read(grp).At(xm)))
			})
		a.Step(
			"an ℓ-th root of an ℓ^k-th root is an ℓ^(k + 1)-th root",
			func(b *Argument, ih Fact) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				y, ofY := b.ObtainAs[A](
					"x is y^(ℓ^k)",
					"∃y:A. y ∈ G.carrier ∧ «power»(G, y, l ^ k) = x",
					By(xIn, ih.At(x)))
				yParts := b.Conjuncts(
					ofY,
					"y lies in G",
					"x is y^(ℓ^k)")
				z, ofZ := b.ObtainAs[A](
					"y is z^ℓ",
					"∃z:A. z ∈ G.carrier ∧ «power»(G, z, l) = y",
					By(yParts[0], roots.At(y)))
				zParts := b.Conjuncts(
					ofZ,
					"z lies in G",
					"y is z^ℓ")
				zm := b.MemberOf[on.G](z, zParts[0])
				b.Take(z)
				b.Show(
					"x = (z^ℓ)^(ℓ^k) = z^(ℓ · ℓ^k) = z^(ℓ^(k + 1))",
					By(
						Normalized,
						zm,
						yParts[1],
						zParts[1],
						nat_arith.NatPow,
						group.PowPow.Read(grp).At(zm, l, b.TermAs[Nat]("l ^ k"))))
			})
	}),
})}

// QuotientByPowersCyclic — let d be a homomorphism of an abelian group G onto
// the integers whose kernel consists of n-th powers. Then the n-th powers of G
// form a subgroup, they are exactly the points whose degree n divides, and G
// modulo them is the cyclic group of order n. A power yⁿ has degree n·d(y). Conversely, if
// d(x) = n·c, pick z of degree c: x·(zⁿ)⁻¹ has degree zero, so it is some yⁿ,
// and x = yⁿ·zⁿ = (y·z)ⁿ. So the n-th powers are the kernel of d reduced
// modulo n, a homomorphism onto (ℤ/n)^1 (IntegerResidueHomomorphism), and the
// first isomorphism theorem identifies the quotient with (ℤ/n)^1.
var QuotientByPowersCyclic = quotientByPowersCyclicThm{family.Add(registry.ProofEntry{
	Name: "QuotientByPowersCyclic",
	Key:  "prop_458b5ed7bd05262b",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀d:(A → int). ∀n:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"group_homomorphism(G, additive_group(int_ring), d)",
			"image(d, G.carrier) = 𝕌",
			"0 < n",
			"∀x:A. x ∈ G.carrier ∧ d(x) = &0 ⇒ ∃y:A. y ∈ G.carrier ∧ «power»(G, y, n) = x",
		},
		Conclusion: "subgroup(G, «powers») ∧ " +
			"(∀x:A. x ∈ G.carrier ⇒ (x ∈ «powers» ⇔ &n ∣ d(x))) ∧ " +
			"group_isomorphic(quotient_group(G, «powers»), cyclic_power_group(n, 1))",
		Abbrev: Abbrev{
			// The n-th powers of G.
			{Name: "powers", Text: "{«power»(G, y, n) | y:A | y ∈ G.carrier}"},
			// Reduction of an integer modulo n, as a member of (ℤ/n)^1.
			{Name: "residue", Text: "λz:int. λi:num. COND(i = 0, num_of_int(rem(z, &n)), 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		multiples := ctx.Lemma(
			"∀a:int. ∀m:num. monoid_pow(int_add, &0, a, m) = &m * a",
			func(arg *Argument, a *Expr[Int]) {
				arg.Induct("m")
				arg.Base(
					"no copies of a add up to zero",
					ByArith(comm_monoid.MonoidPowDef))
				arg.Step(
					"one more copy of a adds a",
					func(b *Argument, ih Fact) {
						b.Show(
							"a + m·a = (m + 1)·a",
							ByArith(ih, comm_monoid.MonoidPowDef))
					})
			})
		return ctx.Theorem(headline, func(
			arg *Argument,
			G *Expr[GroupOps[A]],
			d *Arrow[A, Int],
			n *Expr[Nat],
			abelian abelian_group.AbelianGroupFact[on.G],
			hom, onto, positive, divisible Fact,
		) {
			grp := abelian_group.GroupOn.Read(abelian)
			cyclic := arg.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(n, 1)")
			residueMap := arg.TermAs[Fun[Int, Fun[Nat, Nat]]]("«residue»")
			carrier := arg.TermAs[Set[A]]("G.carrier")
			degreeOfPower := arg.Have(
				"d carries an n-th power to n times the degree",
				"∀y:A. y ∈ G.carrier ⇒ d(«power»(G, y, n)) = &n * d(y)",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					ym := b.MemberOf[on.Any](y, b.Assume())
					b.Show(
						"d(yⁿ) is the n-th power of d(y) in the additive integers",
						By(
							hom,
							group_homomorphism.MapPow.Read(hom).At(ym, n),
							At(multiples, d.Apply(y), n),
							module_record.AdditiveGroupDef))
				}))
			byDegree := arg.Have(
				"the n-th powers are the points whose degree n divides",
				"∀x:A. x ∈ G.carrier ⇒ (x ∈ «powers» ⇔ &n ∣ d(x))",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					xIn := b.Assume()
					b.Iff()
					b.Forward(
						"a power yⁿ has degree n·d(y)",
						func(c *Argument, power Fact) {
							y, ofY := c.UnpackAs[A](power, "y")
							c.Show(
								"d(x) is n times d(y)",
								By(
									Normalized,
									ofY,
									degreeOfPower.At(y),
									int_divides.IntDividesDef.At(c.TermAs[Int]("&n"), d.Apply(x))))
						})
					b.Backward(
						"if d(x) = n·c, then x is (y·z)ⁿ for z of degree c and yⁿ = x·(zⁿ)⁻¹",
						func(c *Argument, divides Fact) {
							cofactor, multiple := c.UnpackAs[Int](c.Unfolded(divides, int_divides.IntDividesDef), "c")
							z, ofZ := c.ObtainAs[A](
								"the cofactor c is the degree of some z of G",
								"∃z:A. z ∈ G.carrier ∧ d(z) = c",
								By(Normalized, onto, set_basic.InImage.At(d, carrier, cofactor), set_basic.InUniv.At(cofactor)))
							zParts := c.Conjuncts(
								ofZ,
								"z lies in G",
								"of degree c")
							zm := c.MemberOf[on.G](z, zParts[0])
							xm := c.MemberOf[on.G](x, xIn)
							zPower := group.PowIn.Read(grp).At(zm, n)
							remainderIn := c.Have(
								"x·(zⁿ)⁻¹ lies in G",
								"G.mul(x, G.inv(«power»(G, z, n))) ∈ G.carrier",
								By(xm, group.MulIn.Read(grp), group.InvIn.Read(grp).At(zPower)))
							remainderZero := c.Have(
								"x·(zⁿ)⁻¹ has degree n·c − n·c = 0",
								"d(G.mul(x, G.inv(«power»(G, z, n)))) = &0",
								ByArith(
									xIn,
									ofZ,
									multiple,
									degreeOfPower.At(z),
									zPower,
									group.InvIn.Read(grp).At(zPower),
									group_homomorphism.MapMul.Read(hom).AsFact().At(
										x,
										c.TermAs[A]("G.inv(«power»(G, z, n))")),
									group_homomorphism.MapInv.Read(hom).AsFact().At(c.TermAs[A]("«power»(G, z, n)")),
									module_record.AdditiveGroupDef))
							y, ofY := c.ObtainAs[A](
								"so x·(zⁿ)⁻¹ is an n-th power yⁿ",
								"∃y:A. y ∈ G.carrier ∧ «power»(G, y, n) = G.mul(x, G.inv(«power»(G, z, n)))",
								By(remainderIn, remainderZero, divisible.At(c.TermAs[A]("G.mul(x, G.inv(«power»(G, z, n)))"))))
							yParts := c.Conjuncts(
								ofY,
								"y lies in G",
								"yⁿ = x·(zⁿ)⁻¹")
							ym := c.MemberOf[on.G](y, yParts[0])
							c.Show(
								"x = x·(zⁿ)⁻¹·zⁿ = yⁿ·zⁿ = (y·z)ⁿ",
								By(
									yParts[1],
									group.InvMulCancelRightOn.Read(grp).At(zPower, xm),
									group.MulIn.Read(grp).At(ym, zm),
									comm_monoid.MulPowOn.Read(abelian_group.MonoidOn.Read(abelian)).At(ym, zm, n)))
						})
				}))
			residue := arg.Conjuncts(
				GroupPremises(positive, IntegerResidueHomomorphism.At(n)),
				"reduction modulo n is a homomorphism",
				"onto the residues",
				"whose kernel is the multiples of n")
			reduced := arg.Have(
				"the degree reduced modulo n is a homomorphism onto the residues",
				"group_homomorphism(G, cyclic_power_group(n, 1), «residue» ∘ d)",
				By(hom, residue[0], group_homomorphism.ComposeHom.Read(hom).At(cyclic, residueMap)))
			powersIn := arg.Have(
				"an n-th power lies in G",
				"∀x:A. x ∈ «powers» ⇒ x ∈ G.carrier",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					y, ofY := b.UnpackAs[A](b.Assume(), "y")
					yParts := b.Conjuncts(
						ofY,
						"y lies in G",
						"x is yⁿ")
					b.Show(
						"a power of a point of G lies in G",
						By(Normalized, yParts[1], group.PowIn.Read(grp).At(b.MemberOf[on.G](y, yParts[0]), n)))
				}))
			kernelPoints := arg.Have(
				"a point reduces to zero exactly when it is an n-th power",
				"∀x:A. x ∈ group_kernel(cyclic_power_group(n, 1).one, G.carrier, «residue» ∘ d) ⇔ x ∈ «powers»",
				arg.ForEach(func(x *Expr[A]) Action {
					return By(
						byDegree.At(x),
						powersIn.At(x),
						residue[2],
						group_homomorphism.InKernel.At(
							arg.TermAs[Fun[Nat, Nat]]("cyclic_power_group(n, 1).one"),
							carrier,
							arg.TermAs[Fun[A, Fun[Nat, Nat]]]("«residue» ∘ d"),
							x),
						functions.ComposeApply)
				}))
			kernel := arg.Have(
				"so the kernel of the reduced degree is the n-th powers",
				"group_kernel(cyclic_power_group(n, 1).one, G.carrier, «residue» ∘ d) = «powers»",
				By(
					kernelPoints,
					set_basic.Extension.At(
						arg.TermAs[Set[A]]("group_kernel(cyclic_power_group(n, 1).one, G.carrier, «residue» ∘ d)"),
						arg.TermAs[Set[A]]("«powers»"))))
			image := arg.Have(
				"and its image is every residue, d being onto",
				"image(«residue» ∘ d, G.carrier) = cyclic_power_group(n, 1).carrier",
				By(onto, residue[1], set_image.ImageCompose.At(residueMap, d, carrier)))
			whole := arg.Have(
				"the residues restricted to all residues are the residues",
				"restrict_group(cyclic_power_group(n, 1), cyclic_power_group(n, 1).carrier) = "+
					"cyclic_power_group(n, 1)",
				By(
					group.RestrictGroupDef.At(
						cyclic, arg.TermAs[Set[Fun[Nat, Nat]]]("cyclic_power_group(n, 1).carrier")),
					group.GroupOpsData.Ext))
			arg.Show(
				"the n-th powers are a kernel, so a subgroup, and the first "+
					"isomorphism theorem identifies G modulo them with the residues",
				By(
					reduced,
					byDegree,
					kernel,
					group_homomorphism.KernelSubgroup.Read(reduced),
					image,
					whole,
					quotient_group.FirstIsomorphism.Read(reduced),
					group_isomorphism.GroupIsomorphicDef.At(
						arg.TermAs[GroupOps[Set[A]]]("quotient_group(G, «powers»)"),
						cyclic)))
		})
	}),
})}
