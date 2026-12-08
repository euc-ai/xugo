package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// godementCounitOnGerm — the evaluation of the germ of a germ family s at a
// lift (i, x) is the value s((i, x)).
var godementCounitOnGerm = godementCounitOnGermThm{family.Add(registry.ProofEntry{
	Name: "godementCounitOnGerm",
	Key:  "prop_be1b4f1a9f89cdbd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀i:I. " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R, C, F, res)",
			"i ∈ X",
			"U ∈ C.objects",
			"x ∈ P(i, U)",
			"s ∈ «germFamilies»(U).carrier",
		},
		Conclusion: "«evaluate»(i, «pointGerm»(i, U, x, s)) = s((i, x))",
		Abbrev: Abbrev{
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "pointGerm", Text: "λi:I. " +
				"    site_germ(C, P(i), a(i), λV:A. «germFamilies»(V).carrier, «germRestriction»)"},
			{Name: "representativeValues", Text: "λi:I. " +
				"λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    {r((i, z)):set(prod(A, prod(Z, D))) | " +
				"        V:A, " +
				"        z:Z, " +
				"        r:prod(I, Z) → set(prod(A, prod(Z, D))) | " +
				"        V ∈ C.objects ∧ " +
				"        z ∈ P(i, V) ∧ " +
				"        r ∈ «germFamilies»(V).carrier ∧ " +
				"        «pointGerm»(i, V, z, r) = β}"},
			{Name: "evaluate", Text: "λi:I. λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    big_union(«representativeValues»(i, β))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		i *Expr[I],
		U *Expr[A],
		x *Expr[Z],
		s *Expr[germFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the original module presheaf",
			"the point index",
			"the object",
			"the lift",
			"the section")
		agrees := At(godementStalkEvaluationAgrees, R, C, J, X, P, a, F, res, i, U)
		values := b.Have(
			"all representatives of the germ have the same value at their lift",
			Statement{
				Binders: "∀V:A. ∀z:Z. ∀r:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"V ∈ C.objects",
					"z ∈ P(i, V)",
					"r ∈ «germFamilies»(V).carrier",
					"«pointGerm»(i, V, z, r) = «pointGerm»(i, U, x, s)",
				},
				Conclusion: "r((i, z)) = s((i, x))",
			},
			Derive(func(c *Argument) {
				V, z, r := c.FixAs[A]("V"), c.FixAs[Z]("z"), c.FixAs[germFamily]("r")
				c.Show(
					"equal germs of families have equal values at the point's lifts",
					By(h[0], h[1], h[2], h[3], h[4], h[5], h[6], c.Assume(), agrees.At(V, x, z, s, r)))
			}))
		inhabited := b.Have(
			"the specified evaluation comes from the given representative",
			"s((i,x))∈«representativeValues»(i,«pointGerm»(i,U,x,s))",
			Simp(
				Fwd(set_basic.SetMemberDef),
				Fwd(set_basic.SetComprehensionDef),
				Fwd(set_basic.ComprehensionSpecDef)),
			Derive(func(c *Argument) {
				c.Take(U)
				c.Take(x)
				c.Take(s)
				c.Show(
					"the chosen data represent the given germ",
					SplitConjAll(
						Case(
							"the object",
							Simp(Fwd(h[4]), Fwd(c.Simplified(h[4], Fwd(set_basic.SetMemberDef)))),
							Basic()),
						Case(
							"the lift",
							Simp(Fwd(h[5]), Fwd(c.Simplified(h[5], Fwd(set_basic.SetMemberDef)))),
							Basic()),
						Case(
							"the section",
							Simp(
								Fwd(h[6]),
								Fwd(c.Simplified(
									h[6],
									Fwd(set_basic.SetMemberDef),
									Fwd(set_basic.SetComprehensionDef),
									Fwd(set_basic.ComprehensionSpecDef)))),
							Basic()),
						Case(
							"the germ is unchanged",
							Basic()),
						Case(
							"the value is unchanged",
							Basic()),
					))
			}))
		members := b.Have(
			"each member of the set of evaluations is the specified value",
			"∀g:set(prod(A,prod(Z,D))). g∈«representativeValues»(i,«pointGerm»(i,U,x,s)) ⇔ g∈{s((i,x))}",
			Derive(func(c *Argument) {
				c.FixAs[pointGerm]("g")
				c.Iff()
				c.Forward(
					"all representatives have the same evaluation",
					func(d *Argument, in Fact) {
						exists := d.Have(
							"membership supplies a family and a lift representing the germ",
							"∃V:A. ∃z:Z. ∃r:(prod(I,Z)→set(prod(A,prod(Z,D)))). "+
								"    V∈C.objects ∧ "+
								"    z∈P(i,V) ∧ "+
								"    r∈«germFamilies»(V).carrier ∧ "+
								"    «pointGerm»(i,V,z,r)=«pointGerm»(i,U,x,s) ∧ "+
								"    g=r((i,z))",
							Simp(
								Fwd(set_basic.SetMemberDef),
								Fwd(set_basic.SetComprehensionDef),
								Fwd(set_basic.ComprehensionSpecDef)),
							By(d.Simplified(
								in,
								Fwd(set_basic.SetMemberDef),
								Fwd(set_basic.SetComprehensionDef),
								Fwd(set_basic.ComprehensionSpecDef))))
						V, z, r, rep := d.Unpack3As[A, Z, germFamily](exists, "V", "z", "r")
						equal := d.Have(
							"the chosen representative's evaluated germ is the given value",
							"g=s((i,x))",
							By(rep, values.At(V, z, r)))
						d.Show(
							"the evaluation lies in the singleton",
							BySets(equal))
					})
				c.Backward(
					"the one value is represented by the given family",
					func(d *Argument, in Fact) {
						equal := d.Have(
							"the member of the singleton is its defining value",
							"g=s((i,x))",
							BySets(in))
						d.Show(
							"the given evaluation has the required representative",
							Simp(Fwd(equal)),
							By(inhabited))
					})
			}))
		forward := b.Have(
			"all representative evaluations lie in the singleton",
			"«representativeValues»(i,«pointGerm»(i,U,x,s))⊆{s((i,x))}",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				g := c.FixAs[pointGerm]("g")
				c.Show(
					"each represented value is the specified value",
					By(c.Assume(), members.At(g)))
			}))
		backward := b.Have(
			"the singleton value comes from a representative",
			"{s((i,x))}⊆«representativeValues»(i,«pointGerm»(i,U,x,s))",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				g := c.FixAs[pointGerm]("g")
				c.Show(
					"the specified value is represented",
					By(c.Assume(), members.At(g)))
			}))
		single := b.Have(
			"the set of evaluations at representatives is the one value",
			"«representativeValues»(i,«pointGerm»(i,U,x,s))={s((i,x))}",
			By(forward, backward, set_order.SubsetAntisym))
		b.Show(
			"evaluation recovers the value of the representative at the lift",
			single.Rw(),
			Simp(Fwd(set_algebra.UnionsSing)),
			Basic())
	}),
})}
