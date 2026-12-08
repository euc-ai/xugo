// A module structure read off representatives: where every three elements
// of a module_ops are the images of three vectors of one module of a
// family, under a map that keeps zero, sums, negatives and scalar
// multiples, each module law holds for them because it holds for the
// representatives. Germs of a presheaf of modules, and Čech classes over
// the covering families of an object, are modules this way.

package module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleOnFromCommonImages — a module_ops N is a module when some family
// of modules M(i) maps into it keeping the operations, and every three
// elements of N are images of three vectors of one M(i).
var ModuleOnFromCommonImages = moduleOnFromCommonImagesThm{family.Add(registry.ProofEntry{
	Name: "ModuleOnFromCommonImages",
	Key:  "prop_e996de25c8018959",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀I:set(D). " +
			"∀M:(D → module_ops(A, B)). " +
			"∀π:(D → B → C).",
		Hypotheses: []string{
			"∃i:D. i ∈ I",
			"∀i:D. i ∈ I ⇒ module_on(R, M(i))",
			"∀i:D. ∀u:B. i ∈ I ∧ u ∈ M(i).carrier ⇒ π(i, u) ∈ N.carrier",
			"∀i:D. i ∈ I ⇒ π(i, M(i).zero) = N.zero",
			"∀i:D. ∀u v:B. " +
				"    i ∈ I ∧ u ∈ M(i).carrier ∧ v ∈ M(i).carrier ⇒ π(i, M(i).add(u, v)) = N.add(π(i, u), π(i, v))",
			"∀i:D. ∀u:B. i ∈ I ∧ u ∈ M(i).carrier ⇒ π(i, M(i).neg(u)) = N.neg(π(i, u))",
			"∀i:D. ∀c:A. ∀u:B. " +
				"    i ∈ I ∧ c ∈ R.carrier ∧ u ∈ M(i).carrier ⇒ π(i, M(i).smul(c, u)) = N.smul(c, π(i, u))",
			"∀x y z:C. " +
				"    x ∈ N.carrier ∧ y ∈ N.carrier ∧ z ∈ N.carrier ⇒ " +
				"    ∃i:D. ∃u v w:B. " +
				"        i ∈ I ∧ " +
				"        u ∈ M(i).carrier ∧ " +
				"        v ∈ M(i).carrier ∧ " +
				"        w ∈ M(i).carrier ∧ " +
				"        π(i, u) = x ∧ " +
				"        π(i, v) = y ∧ " +
				"        π(i, w) = z",
		},
		Conclusion: "module_on(R, N)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			I *Expr[Set[D]],
			M *Arrow[D, ModuleOps[A, B]],
			π *Arrow2[D, B, C],
			nonempty, modules, into, zero, add, neg, smul, common Fact,
		) {
			// represent writes x, y and z as the images of u, v and w in one M(i).
			represent := func(
				b *Argument,
				x, y, z *Expr[C],
				members Fact,
			) (*Expr[D], *Expr[B], *Expr[B], *Expr[B], Fact, Fact) {
				i, u, v, w, rep := b.Unpack4As[D, B, B, B](
					GroupPremises(members, common.At(x, y, z)), "i", "u", "v", "w")
				local := b.Have(
					"the representing module is a module",
					"module_on(R, M(i))",
					By(rep, modules.At(i)))
				return i, u, v, w, rep, local
			}
			o, inI := a.UnpackAs[D](nonempty, "o")
			some := a.Have(
				"some M(o) is a module",
				"module_on(R, M(o))",
				By(inI, modules.At(o)))
			additive := a.Have(
				"N is a group under addition",
				"group_on(module_additive_group(N))",
				Simp(Fwd(group.GroupOn), Fwd(module_record.ModuleAdditiveGroupDef)),
				SplitConjAll(
					Case(
						"the zero of N is the image of a zero",
						By(
							Normalized,
							inI,
							zero.At(o),
							into.At(o, a.TermAs[B]("M(o).zero")),
							group.OneIn.Read(AddGroupOn.Read(some)))),
					Case(
						"a sum of images is the image of the sum",
						Derive(func(b *Argument) {
							x, y := b.FixAs[C]("x"), b.FixAs[C]("y")
							i, u, v, _, rep, local := represent(b, x, y, y, b.Assume())
							b.Show(
								"the sum of u and v lies in M(i)",
								By(
									rep,
									add.At(i, u, v),
									into.At(i, b.TermAs[B]("M(i).add(u, v)")),
									group.MulIn.Read(AddGroupOn.Read(local)).AsFact().At(u, v)))
						})),
					Case(
						"a negative of an image is the image of the negative",
						Derive(func(b *Argument) {
							x := b.FixAs[C]("x")
							i, u, _, _, rep, local := represent(b, x, x, x, b.Assume())
							b.Show(
								"the negative of u lies in M(i)",
								By(
									rep,
									neg.At(i, u),
									into.At(i, b.TermAs[B]("M(i).neg(u)")),
									group.InvIn.Read(AddGroupOn.Read(local)).AsFact().At(u)))
						})),
					Case(
						"addition is associative",
						Derive(func(b *Argument) {
							x, y, z := b.FixAs[C]("x"), b.FixAs[C]("y"), b.FixAs[C]("z")
							i, u, v, w, rep, local := represent(b, x, y, z, b.Assume())
							sums := group.MulIn.Read(AddGroupOn.Read(local)).AsFact()
							left := b.Have(
								"the left-grouped sum is the image of the left-grouped sum",
								"N.add(x, N.add(y, z)) = π(i, M(i).add(u, M(i).add(v, w)))",
								By(rep, sums.At(v, w), add.At(i, v, w), add.At(i, u, b.TermAs[B]("M(i).add(v, w)"))))
							right := b.Have(
								"the right-grouped sum is the image of the right-grouped sum",
								"N.add(N.add(x, y), z) = π(i, M(i).add(M(i).add(u, v), w))",
								By(rep, sums.At(u, v), add.At(i, u, v), add.At(i, b.TermAs[B]("M(i).add(u, v)"), w)))
							b.Show(
								"addition in M(i) is associative",
								By(rep, left, right, group.AssocOn.Read(AddGroupOn.Read(local)).AsFact().At(u, v, w)))
						})),
					Case(
						"zero is a left identity",
						Derive(func(b *Argument) {
							x := b.FixAs[C]("x")
							i, u, _, _, rep, local := represent(b, x, x, x, b.Assume())
							b.Show(
								"the zero of M(i) is a left identity",
								By(
									Normalized,
									rep,
									zero.At(i),
									add.At(i, b.TermAs[B]("M(i).zero"), u),
									group.OneIn.Read(AddGroupOn.Read(local)),
									group.LeftIdentityOn.Read(AddGroupOn.Read(local)).AsFact().At(u)))
						})),
					Case(
						"a negative is a left inverse",
						Derive(func(b *Argument) {
							x := b.FixAs[C]("x")
							i, u, _, _, rep, local := represent(b, x, x, x, b.Assume())
							b.Show(
								"the negative of u is its left inverse in M(i)",
								By(
									rep,
									zero.At(i),
									neg.At(i, u),
									add.At(i, b.TermAs[B]("M(i).neg(u)"), u),
									group.InvIn.Read(AddGroupOn.Read(local)).AsFact().At(u),
									group.LeftInverseOn.Read(AddGroupOn.Read(local)).AsFact().At(u)))
						}))))
			a.Show(
				"each module law holds for representatives",
				Simp(Fwd(ModuleOn)),
				SplitConjAll(
					Case(
						"the scalars are a commutative ring",
						By(RingOn.Read(some))),
					Case(
						"N is a group under addition",
						By(additive)),
					Case(
						"addition is commutative",
						Derive(func(b *Argument) {
							x, y := b.FixAs[C]("x"), b.FixAs[C]("y")
							i, u, v, _, rep, local := represent(b, x, y, y, b.Assume())
							b.Show(
								"addition in M(i) is commutative",
								By(rep, add.At(i, u, v), add.At(i, v, u), AddComm.Read(local).AsFact().At(u, v)))
						})),
					Case(
						"a scalar multiple of an image is the image of the scalar multiple",
						Derive(func(b *Argument) {
							c, x := b.FixAs[A]("c"), b.FixAs[C]("x")
							members := b.Assume()
							i, u, _, _, rep, local := represent(b, x, x, x, members)
							b.Show(
								"the scalar multiple of u lies in M(i)",
								By(
									members,
									rep,
									smul.At(i, c, u),
									into.At(i, b.TermAs[B]("M(i).smul(c, u)")),
									SmulIn.Read(local).AsFact().At(c, u)))
						})),
					Case(
						"scaling distributes over a sum",
						Derive(func(b *Argument) {
							c, x, y := b.FixAs[A]("c"), b.FixAs[C]("x"), b.FixAs[C]("y")
							members := b.Assume()
							i, u, v, _, rep, local := represent(b, x, y, y, members)
							scaled := SmulIn.Read(local).AsFact()
							left := b.Have(
								"the scaled sum is the image of the scaled sum",
								"N.smul(c, N.add(x, y)) = π(i, M(i).smul(c, M(i).add(u, v)))",
								By(
									members,
									rep,
									add.At(i, u, v),
									group.MulIn.Read(AddGroupOn.Read(local)).AsFact().At(u, v),
									smul.At(i, c, b.TermAs[B]("M(i).add(u, v)"))))
							right := b.Have(
								"the sum of the scaled images is the image of the sum of the scaled vectors",
								"N.add(N.smul(c, x), N.smul(c, y)) = π(i, M(i).add(M(i).smul(c, u), M(i).smul(c, v)))",
								By(
									members,
									rep,
									smul.At(i, c, u),
									smul.At(i, c, v),
									scaled.At(c, u),
									scaled.At(c, v),
									add.At(i, b.TermAs[B]("M(i).smul(c, u)"), b.TermAs[B]("M(i).smul(c, v)"))))
							b.Show(
								"scaling distributes in M(i)",
								By(members, rep, left, right, SmulAddLeft.Read(local).AsFact().At(c, u, v)))
						})),
					Case(
						"a sum of scalars distributes",
						Derive(func(b *Argument) {
							c, d, x := b.FixAs[A]("c"), b.FixAs[A]("d"), b.FixAs[C]("x")
							members := b.Assume()
							i, u, _, _, rep, local := represent(b, x, x, x, members)
							scaled := SmulIn.Read(local).AsFact()
							left := b.Have(
								"scaling by the sum is the image of scaling by the sum",
								"N.smul(R.add(c, d), x) = π(i, M(i).smul(R.add(c, d), u))",
								By(
									members,
									rep,
									comm_ring.AddIn.Read(RingOn.Read(local)).AsFact().At(c, d),
									smul.At(i, b.TermAs[A]("R.add(c, d)"), u)))
							right := b.Have(
								"the sum of the two multiples is the image of the sum of the two multiples",
								"N.add(N.smul(c, x), N.smul(d, x)) = π(i, M(i).add(M(i).smul(c, u), M(i).smul(d, u)))",
								By(
									members,
									rep,
									smul.At(i, c, u),
									smul.At(i, d, u),
									scaled.At(c, u),
									scaled.At(d, u),
									add.At(i, b.TermAs[B]("M(i).smul(c, u)"), b.TermAs[B]("M(i).smul(d, u)"))))
							b.Show(
								"scalars distribute in M(i)",
								By(members, rep, left, right, SmulAddRight.Read(local).AsFact().At(c, d, u)))
						})),
					Case(
						"a product of scalars acts by composition",
						Derive(func(b *Argument) {
							c, d, x := b.FixAs[A]("c"), b.FixAs[A]("d"), b.FixAs[C]("x")
							members := b.Assume()
							i, u, _, _, rep, local := represent(b, x, x, x, members)
							left := b.Have(
								"scaling by the product is the image of scaling by the product",
								"N.smul(R.mul(c, d), x) = π(i, M(i).smul(R.mul(c, d), u))",
								By(
									members,
									rep,
									comm_ring.MulIn.Read(RingOn.Read(local)).AsFact().At(c, d),
									smul.At(i, b.TermAs[A]("R.mul(c, d)"), u)))
							right := b.Have(
								"scaling twice is the image of scaling twice",
								"N.smul(c, N.smul(d, x)) = π(i, M(i).smul(c, M(i).smul(d, u)))",
								By(
									members,
									rep,
									smul.At(i, d, u),
									SmulIn.Read(local).AsFact().At(d, u),
									smul.At(i, c, b.TermAs[B]("M(i).smul(d, u)"))))
							b.Show(
								"scalars compose in M(i)",
								By(members, rep, left, right, SmulMul.Read(local).AsFact().At(c, d, u)))
						})),
					Case(
						"one fixes every element",
						Derive(func(b *Argument) {
							x := b.FixAs[C]("x")
							i, u, _, _, rep, local := represent(b, x, x, x, b.Assume())
							b.Show(
								"one fixes u",
								By(
									Normalized,
									rep,
									comm_ring.OneIn.Read(RingOn.Read(local)),
									smul.At(i, b.TermAs[A]("R.one"), u),
									SmulOne.Read(local).AsFact().At(u)))
						}))))
		}),
})}
