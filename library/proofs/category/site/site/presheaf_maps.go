// Maps of presheaves of modules built from others: multiplication by a
// scalar, and a map restricted to sub-presheaves it carries into each other.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalingSheafMap — multiplying every section by a scalar r is a map of a
// presheaf of modules to itself: over each object it is linear, the ring
// being commutative, and it commutes with each restriction, which is linear.
var ScalingSheafMap = scalingSheafMapThm{family.Add(registry.ProofEntry{
	Name: "ScalingSheafMap",
	Key:  "prop_1e5bd5c3cf95f544",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀r:B.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"r ∈ R.carrier",
		},
		Conclusion: "site_sheaf_map(R, C, F, res, F, res, λU:A. λs:D. F(U).smul(r, s))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		r *Expr[B],
		presheaf, scalar Fact,
	) {
		modules := ModulePresheafModule.Read(presheaf).AsFact()
		restrictions := ModulePresheafLinear.Read(presheaf).AsFact()
		b.Show(
			"scaling by r is linear over each object and commutes with the restrictions",
			SiteSheafMapDef.Intro(
				Case(
					"scaling the sections over an object is linear",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						sections := c.Have(
							"the sections over U form a module",
							"module_on(R, F(U))",
							By(c.Assume(), modules.At(U)))
						c.Show(
							"r distributes over sums and commutes with the scalars",
							Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
							ByChase(Depth(0), sections, scalar, ModulePresheafRing.Read(presheaf)))
					})),
				Case(
					"each restriction commutes with scaling, being linear",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						c.FixAs[D]("s")
						c.Show(
							"a linear map carries r times s to r times its image",
							By(c.Assume(), scalar, restrictions.At(f), module_homomorphism.HomSmul))
					}))))
	}),
})}

// RestrictedSheafMap — a map φ of presheaves of modules restricts to
// sets of sections it carries into each other: when the sections in S(U)
// and T(U), under the operations of F(U) and G(U), form modules over each
// object, S(U) lies in F(U) and φ carries S(U) into T(U), then φ is a map
// of the two with the same restrictions. Over an object φ is linear on
// S(U) because it is on F(U), and it commutes with the restrictions on S
// because it does on F.
var RestrictedSheafMap = restrictedSheafMapThm{family.Add(registry.ProofEntry{
	Name: "RestrictedSheafMap",
	Key:  "prop_8d7130a6d7b022ff",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀S:(A → set(D)). " +
			"∀T:(A → set(E)).",
		Hypotheses: []string{
			"category(C)",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"∀U:A. U ∈ C.objects ⇒ module_on(R, restrict_module(F(U), S(U)))",
			"∀U:A. U ∈ C.objects ⇒ module_on(R, restrict_module(G(U), T(U)))",
			"∀U:A. U ∈ C.objects ⇒ S(U) ⊆ F(U).carrier",
			"∀U:A. ∀s:D. U ∈ C.objects ∧ s ∈ S(U) ⇒ φ(U, s) ∈ T(U)",
		},
		Conclusion: "site_sheaf_map(R, C, «subF», res, «subG», res', φ)",
		Abbrev: Abbrev{
			{Name: "subF", Text: "λU:A. restrict_module(F(U), S(U))"},
			{Name: "subG", Text: "λU:A. restrict_module(G(U), T(U))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		S *Arrow[A, Set[D]],
		T *Arrow[A, Set[E]],
		given Fact,
	) {
		parts := b.Conjuncts(
			given,
			"C is a category",
			"φ is a map of presheaves of modules",
			"the sections in S form a module over each object",
			"the sections in T form a module over each object",
			"S lies in the sections of F",
			"φ carries S into T")
		linear := SheafMapLinear.Read(parts[1]).AsFact()
		natural := SheafMapNatural.Read(parts[1]).AsFact()
		source, target := parts[2], parts[3]
		ends := category.MorphismEnds.Read(parts[0]).AsFact()
		b.Show(
			"φ restricted to S is a map of presheaves of modules into T",
			SiteSheafMapDef.Intro(
				Case(
					"over an object φ is linear on S, whose operations are those of F",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						object := c.Assume()
						c.Show(
							"φ over U is linear on F(U), which holds S(U)",
							Simp(Fwd(module_homomorphism.ModuleHomomorphismDef), Fwd(module_record.RestrictModuleFields)),
							BySets(
								object,
								parts[5],
								parts[4].At(U),
								source.At(U),
								target.At(U),
								linear.At(U),
								module_homomorphism.HomAdd,
								module_homomorphism.HomSmul))
					})),
				Case(
					"φ commutes with the restrictions on S, as it does on F",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						s := c.FixAs[D]("s")
						in := c.Assume()
						c.Show(
							"s is a section of F over the target of f",
							BySets(in, ends.At(f), parts[4].At(c.TermAs[A]("C.target(f)")), natural.At(f, s)))
					}))))
	}),
})}
