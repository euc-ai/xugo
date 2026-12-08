// germ_combinations.go — linear combinations of germs of a presheaf of
// modules: a combination of germs is the germ of the combination of their
// restrictions to a pointed common refinement, an equation between germs
// is an equation between sections on one, and a germ contained in an
// element of the stalk is that element.

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GermCombinationOnSpan — on a pointed span refining two lifts at a point,
// the combination u·s + v·t of the restricted sections is a section over the
// span's source, and its germ is u times the germ of s plus v times the germ
// of t.
var GermCombinationOnSpan = germCombinationOnSpanThm{family.Add(registry.ProofEntry{
	Name: "GermCombinationOnSpan",
	Key:  "prop_e7b8e261a6a68ed8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U V:A. " +
			"∀x y:Z. " +
			"∀g h:M. " +
			"∀z:Z. " +
			"∀u v:B. " +
			"∀s t:D.",
		Hypotheses: []string{
			"site_point(C,J,P,a)",
			"module_site_presheaf(R,C,F,res)",
			"site_point_span(C,P,a,U,x,V,y,g,h,z)",
			"u∈R.carrier",
			"v∈R.carrier",
			"s∈F(U).carrier",
			"t∈F(V).carrier",
		},
		Conclusion: "«sumOnSpan»∈F(C.source(g)).carrier ∧ " +
			"«germs»(C.source(g),z,«sumOnSpan»)=«stalk».add(«stalk».smul(u,«germs»(U,x,s)),«stalk».smul( " +
			"        v,«germs»(V,y,t)))",
		Abbrev: Abbrev{
			{Name: "germs", Text: "site_germ(C,P,a,λW:A. F(W).carrier,res)"},
			{Name: "stalk", Text: "site_stalk(C,P,a,F,res)"},
			{Name: "sumOnSpan", Text: "F(C.source(g)).add(F(C.source(g)).smul(u,res(g,s)),F( " +
				"        C.source(g)).smul(v,res(h,t)))"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		P *Arrow2[A, Z, Bool], a *Arrow2[M, Z, Z], F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		U, V *Expr[A], x, y *Expr[Z], g, h *Expr[M], z *Expr[Z], u, v *Expr[B], s, t *Expr[D], given Fact,
	) {
		input := b.Conjuncts(
			given,
			"the point",
			"the module presheaf",
			"the pointed span",
			"first scalar",
			"second scalar",
			"first section",
			"second section")
		span := b.Conjuncts(
			b.Unfolded(input[2], SitePointSpanDef),
			"first leg is a morphism",
			"second leg is a morphism",
			"common source",
			"first target",
			"second target",
			"the refining lift",
			"the first leg carries the lift to x",
			"the second leg carries the lift to y")
		base := b.TermAs[A]("C.source(g)")
		carriers := b.TermAs[Fun[A, Set[D]]]("λW:A. F(W).carrier")
		siteAxioms := site.ModuleSitePresheafDef.At(R, C, F, res)
		sections := b.Have(
			"the underlying sets form a presheaf",
			"site_presheaf(C,λW:A. F(W).carrier,res)",
			By(input[1], siteAxioms))
		siteLaws := b.Conjuncts(
			b.Unfolded(sections, site.SitePresheafDef),
			"the underlying category",
			"restriction preserves sections",
			"identity restrictions",
			"composite restrictions")
		source := b.Have(
			"the source of the span is an object",
			"C.source(g)∈C.objects",
			By(span[0], category.MorphismEnds.Read(siteLaws[0]).AsFact().At(g)))
		stalkLaws := StalkModule.At[B, A, M, Z, D, D](R, C, P, a, F, res)
		lifts := SitePointFiltering.Read(input[0])
		germMaps := b.Have(
			"taking the germ at a lift is linear",
			"∀W:A. ∀z:Z. W∈C.objects ∧ z∈P(W) ⇒ module_homomorphism(R,F(W),«stalk»,λs:D. «germs»(W,z,s))",
			By(lifts, input[1], stalkLaws))
		linear := b.Have(
			"the germ map at the common refinement is a module homomorphism",
			"module_homomorphism(R,F(C.source(g)),«stalk»,λs:D. «germs»(C.source(g),z,s))",
			By(source, span[5], germMaps.At(base, z)))
		moduleOnBase := module_homomorphism.HomSource.Read(linear).AsFact()
		left := b.TermAs[D]("res(g,s)")
		right := b.TermAs[D]("res(h,t)")
		leftIn := b.Have(
			"the first restriction is a section over the common source",
			"res(g,s)∈F(C.source(g)).carrier",
			By(Normalized, siteLaws[1].At(g, s), span[0], span[3], input[5]))
		rightIn := b.Have(
			"the second restriction is a section over the common source",
			"res(h,t)∈F(C.source(g)).carrier",
			By(Normalized, siteLaws[1].At(h, t), span[1], span[2], span[4], input[6]))
		leftSmul := b.TermAs[D]("F(C.source(g)).smul(u,res(g,s))")
		rightSmul := b.TermAs[D]("F(C.source(g)).smul(v,res(h,t))")
		smulsIn := module.SmulIn.Read(moduleOnBase).AsFact()
		leftSmulIn := b.Have(
			"the first scaled section lies in the common module",
			"F(C.source(g)).smul(u,res(g,s))∈F(C.source(g)).carrier",
			By(smulsIn.At(u, left), leftIn, input[3]))
		rightSmulIn := b.Have(
			"the second scaled section lies in the common module",
			"F(C.source(g)).smul(v,res(h,t))∈F(C.source(g)).carrier",
			By(smulsIn.At(v, right), rightIn, input[4]))
		leftGerm := b.Have(
			"the germ of the first restriction is the first germ",
			"«germs»(C.source(g),z,res(g,s))=«germs»(U,x,s)",
			By(
				Normalized,
				lifts,
				sections,
				span[0],
				span[3],
				span[5],
				span[6],
				input[5],
				SiteGermRestrict.At(C, P, a, carriers, res, g, z, s)))
		rightGerm := b.Have(
			"the germ of the second restriction is the second germ",
			"«germs»(C.source(g),z,res(h,t))=«germs»(V,y,t)",
			By(
				Normalized,
				lifts,
				sections,
				span[1],
				span[2],
				span[4],
				span[5],
				span[7],
				input[6],
				SiteGermRestrict.At(C, P, a, carriers, res, h, z, t)))
		firstScaledGerm := b.Have(
			"the first scaled restriction represents scalar multiplication of the first germ",
			"«germs»(C.source(g),z,F(C.source(g)).smul(u,res(g,s))) = «stalk».smul(u,«germs»(U,x,s))",
			By(leftIn, input[3], leftGerm, module_homomorphism.HomSmul.Read(linear).AsFact().At(u, left)))
		secondScaledGerm := b.Have(
			"the second scaled restriction represents scalar multiplication of the second germ",
			"«germs»(C.source(g),z,F(C.source(g)).smul(v,res(h,t))) = «stalk».smul(v,«germs»(V,y,t))",
			By(rightIn, input[4], rightGerm, module_homomorphism.HomSmul.Read(linear).AsFact().At(v, right)))
		sumGerm := b.Have(
			"the germ of the sum adds the scaled germs",
			"«germs»(C.source(g),z,«sumOnSpan») = "+
				"«stalk».add(«germs»(C.source(g),z,F(C.source(g)).smul(u,res(g,s))), "+
				"    «germs»(C.source(g),z,F(C.source(g)).smul(v,res(h,t))))",
			By(
				leftSmulIn,
				rightSmulIn,
				module_homomorphism.HomAdd.Read(linear).AsFact().At(leftSmul, rightSmul)))
		b.Show(
			"the section combination represents the stalk combination",
			SplitConjAll(
				Case(
					"the sum of the scaled sections belongs to the common module",
					By(
						leftSmulIn,
						rightSmulIn,
						module_record.ModuleAdditiveGroupDef,
						group.MulIn.Read(module.AddGroupOn.Read(moduleOnBase)).AsFact().At(leftSmul, rightSmul))),
				Case(
					"the two scaled germs give the claimed sum",
					By(sumGerm, firstScaledGerm, secondScaledGerm)),
			))
	}),
})}

// GermCombinationEquation — a germ is u times a second germ plus v times a
// third exactly when, on some pointed span refining the lifts of the second and
// third and mapping to the lift of the first, the restricted sections satisfy
// the equation.
var GermCombinationEquation = germCombinationEquationThm{family.Add(registry.ProofEntry{
	Name: "GermCombinationEquation",
	Key:  "prop_74c4ea56d328f9a7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U V W:A. " +
			"∀x y w:Z. " +
			"∀u v:B. " +
			"∀s t p:D.",
		Hypotheses: []string{
			"site_point(C,J,P,a)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"V∈C.objects",
			"W∈C.objects",
			"x∈P(U)",
			"y∈P(V)",
			"w∈P(W)",
			"u∈R.carrier",
			"v∈R.carrier",
			"s∈F(U).carrier",
			"t∈F(V).carrier",
			"p∈F(W).carrier",
		},
		Conclusion: "«germs»(W,w,p)=«stalk».add(«stalk».smul(u,«germs»(U,x,s)),«stalk».smul(v,«germs»( " +
			"            V,y,t))) ⇔ " +
			"∃g h k:M. ∃z:Z. " +
			"    site_point_span(C,P,a,U,x,V,y,g,h,z) ∧ " +
			"    k∈C.morphisms ∧ " +
			"    C.source(k)=C.source(g) ∧ " +
			"    C.target(k)=W ∧ " +
			"    a(k,z)=w ∧ " +
			"    res(k,p)=«sumOnSpan»(g,h)",
		Abbrev: Abbrev{
			{Name: "germs", Text: "site_germ(C,P,a,λW:A. F(W).carrier,res)"},
			{Name: "stalk", Text: "site_stalk(C,P,a,F,res)"},
			{Name: "sumOnSpan", Text: "λg:M. λh:M. " +
				"    F(C.source(g)).add(F(C.source(g)).smul(u,res(g,s)),F(C.source(g)).smul(v,res(h,t)))"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		P *Arrow2[A, Z, Bool], a *Arrow2[M, Z, Z], F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		U, V, W *Expr[A], x, y, w *Expr[Z], u, v *Expr[B], s, t, p *Expr[D], given Fact,
	) {
		in := b.Conjuncts(
			given,
			"the point",
			"the module presheaf",
			"first object",
			"second object",
			"third object",
			"first lift",
			"second lift",
			"third lift",
			"first scalar",
			"second scalar",
			"first section",
			"second section",
			"third section")
		carriers := b.TermAs[Fun[A, Set[D]]]("λW:A. F(W).carrier")
		sections := b.Have(
			"the underlying sets form a presheaf",
			"site_presheaf(C,λW:A. F(W).carrier,res)",
			By(in[1], site.ModuleSitePresheafDef.At(R, C, F, res)))
		sectionLaws := b.Conjuncts(
			b.Unfolded(sections, site.SitePresheafDef),
			"category",
			"restriction keeps sections",
			"identity restriction",
			"restriction composition")
		lifts := SitePointFiltering.Read(in[0])
		pointLaws := b.Conjuncts(
			b.Unfolded(lifts.AsFact(), FilteringCopresheaf),
			"the copresheaf of lifts",
			"the point has a lift",
			"two lifts have a common refinement",
			"parallel arrows can be equalized")
		copresheaf := b.Conjuncts(
			b.Unfolded(pointLaws[0], SiteCopresheafDef),
			"category",
			"push preserves lifts",
			"identity push",
			"composition of pushforward")
		edges := category.MorphismEnds.Read(sectionLaws[0]).AsFact()
		comp := category.CompositeMorphism.Read(sectionLaws[0]).AsFact()
		germEquality := b.Have(
			"equality of germs is agreement on a common refinement",
			Statement{
				Binders: "∀U V:A. ∀x y:Z. ∀s t:D.",
				Hypotheses: []string{
					"U ∈ C.objects",
					"V ∈ C.objects",
					"x ∈ P(U)",
					"y ∈ P(V)",
					"s ∈ F(U).carrier",
					"t ∈ F(V).carrier",
				},
				Conclusion: "«germs»(U, x, s) = «germs»(V, y, t) ⇔ " +
					"∃g h:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, g, h, z) ∧ res(g, s) = res(h, t)",
			},
			By(lifts, in[1], StalkModule.At[B, A, M, Z, D, D](R, C, P, a, F, res)))
		linear := b.Have(
			"restriction along every morphism is linear",
			"∀g:M. g∈C.morphisms ⇒ module_homomorphism(R,F(C.target(g)),F(C.source(g)),res(g))",
			By(in[1], site.ModuleSitePresheafDef.At(R, C, F, res)))
		b.Iff()
		b.Forward(
			"refine the two inputs, then refine the equation with the result",
			func(c *Argument, equation Fact) {
				g, h, z, span := c.Obtain3As[M, M, Z](
					"refine the two input lifts",
					"∃g h:M. ∃z:Z. site_point_span(C,P,a,U,x,V,y,g,h,z)",
					By(in[2], in[3], in[5], in[6], pointLaws[2].At(U, V, x, y)))
				legs := c.Conjuncts(
					c.Unfolded(span, SitePointSpanDef),
					"left leg",
					"right leg",
					"the legs have a common source",
					"left target",
					"right target",
					"lift to the common source",
					"first lift is pushed forward",
					"second lift is pushed forward")
				source := c.TermAs[A]("C.source(g)")
				sum := c.TermAs[D]("«sumOnSpan»(g,h)")
				sumRep := c.Have(
					"the section combination on the span represents the claimed result germ",
					"«sumOnSpan»(g,h)∈F(C.source(g)).carrier ∧ «germs»(C.source(g),z,«sumOnSpan»(g,h))=«germs»(W,w,p)",
					By(
						in[0],
						in[1],
						in[8],
						in[9],
						in[10],
						in[11],
						span,
						equation,
						At(GermCombinationOnSpan, R, C, J, P, a, F, res, U, V, x, y, g, h, z, u, v, s, t)))
				l, k, z1, refine := c.Obtain3As[M, M, Z](
					"refine the sum and the result to sections that agree",
					"∃l k:M. ∃z₁:Z. site_point_span(C,P,a,C.source(g),z,W,w,l,k,z₁) ∧ res(l,«sumOnSpan»(g,h))=res(k,p)",
					By(
						sumRep,
						legs[0],
						legs[5],
						edges.At(g),
						in[4],
						in[7],
						in[12],
						germEquality.At(source, W, z, w, sum, p)))
				finer := c.Have(
					"the finer span relates the common input refinement to the result",
					"site_point_span(C,P,a,C.source(g),z,W,w,l,k,z₁)",
					By(refine))
				finerLegs := c.Conjuncts(
					c.Unfolded(finer, SitePointSpanDef),
					"the finer first leg",
					"the finer second leg",
					"the finer common source",
					"the first finer target",
					"the second finer target",
					"the finer lift",
					"the first finer point equation",
					"the second finer point equation")
				left, right := c.TermAs[M]("C.compose(g,l)"), c.TermAs[M]("C.compose(h,l)")
				leftComp := c.Have(
					"the composite to the first input has the stated source and target",
					"C.compose(g,l)∈C.morphisms ∧ C.source(C.compose(g,l))=C.source(l) ∧ C.target(C.compose(g,l))=U",
					By(legs[0], legs[3], finerLegs[0], finerLegs[3], comp.At(l, g)))
				rightComp := c.Have(
					"the composite to the second input has the stated source and target",
					"C.compose(h,l)∈C.morphisms ∧ C.source(C.compose(h,l))=C.source(l) ∧ C.target(C.compose(h,l))=V",
					By(legs[1], legs[2], legs[4], finerLegs[0], finerLegs[3], comp.At(l, h)))
				leftPush := c.Have(
					"the composite first leg gives the first lift",
					"a(C.compose(g,l),z₁)=x",
					By(
						legs[0],
						legs[6],
						finerLegs[0],
						finerLegs[3],
						finerLegs[5],
						finerLegs[6],
						copresheaf[3].At(l, g, z1)))
				rightPush := c.Have(
					"the composite second leg gives the second lift",
					"a(C.compose(h,l),z₁)=y",
					By(
						legs[1],
						legs[2],
						legs[7],
						finerLegs[0],
						finerLegs[3],
						finerLegs[5],
						finerLegs[6],
						copresheaf[3].At(l, h, z1)))
				lin := c.Have(
					"restriction to the finer neighbourhood is a linear map",
					"module_homomorphism(R,F(C.source(g)),F(C.source(l)),res(l))",
					By(finerLegs[0], finerLegs[3], linear.At(l)))
				leftRes, rightRes := c.TermAs[D]("res(g,s)"), c.TermAs[D]("res(h,t)")
				leftIn := c.Have(
					"the first section restricts to the input refinement",
					"res(g,s)∈F(C.source(g)).carrier",
					By(legs[0], legs[3], in[10], sectionLaws[1].At(g, s)))
				rightIn := c.Have(
					"the second section restricts to the input refinement",
					"res(h,t)∈F(C.source(g)).carrier",
					By(legs[1], legs[2], legs[4], in[11], sectionLaws[1].At(h, t)))
				leftScaled, rightScaled :=
					c.TermAs[D]("F(C.source(g)).smul(u,res(g,s))"), c.TermAs[D]("F(C.source(g)).smul(v,res(h,t))")
				preserves := module.SmulIn.Read(module_homomorphism.HomSource.Read(lin)).AsFact()
				scaled := c.Have(
					"both scaled sections lie over the input refinement",
					"F(C.source(g)).smul(u,res(g,s))∈F(C.source(g)).carrier ∧ "+
						"F(C.source(g)).smul(v,res(h,t))∈F(C.source(g)).carrier",
					By(preserves.At(u, leftRes), preserves.At(v, rightRes), leftIn, rightIn, in[8], in[9]))
				restrictedSum := c.Have(
					"restrict the two scaled sections and their sum to the finer neighbourhood",
					"res(l,«sumOnSpan»(g,h))=F(C.source(l)).add(F(C.source(l)).smul(u,res(l,res(g,s))),F( "+
						"        C.source(l)).smul(v,res(l,res(h,t))))",
					By(
						Normalized,
						scaled,
						leftIn,
						rightIn,
						in[8],
						in[9],
						module_homomorphism.HomAdd.Read(lin).AsFact().At(leftScaled, rightScaled),
						module_homomorphism.HomSmul.Read(lin).AsFact().At(u, leftRes),
						module_homomorphism.HomSmul.Read(lin).AsFact().At(v, rightRes)))
				restrictedLeft := c.Have(
					"the first section restricts along the composite",
					"res(l,res(g,s))=res(C.compose(g,l),s)",
					By(legs[0], legs[3], finerLegs[0], finerLegs[3], in[10], sectionLaws[3].At(l, g, s)))
				restrictedRight := c.Have(
					"the second section restricts along the composite",
					"res(l,res(h,t))=res(C.compose(h,l),t)",
					By(legs[1], legs[2], legs[4], finerLegs[0], finerLegs[3], in[11], sectionLaws[3].At(l, h, t)))
				common := c.Have(
					"the composite arrows form a pointed span for the two inputs",
					"site_point_span(C,P,a,U,x,V,y,C.compose(g,l),C.compose(h,l),z₁)",
					By(
						leftComp,
						rightComp,
						leftPush,
						rightPush,
						finerLegs[5],
						SitePointSpanDef.At(C, P, a, U, x, V, y, left, right, z1)))
				c.Take(left)
				c.Take(right)
				c.Take(k)
				c.Take(z1)
				c.Show(
					"the three sections agree with the required linear equation on the finer neighbourhood",
					By(
						Normalized,
						common,
						leftComp,
						finer,
						refine,
						finerLegs[1],
						finerLegs[2],
						finerLegs[4],
						finerLegs[7],
						restrictedSum,
						restrictedLeft,
						restrictedRight))
			})
		b.Backward(
			"a section equation on a common refinement gives the germ equation",
			func(c *Argument, witness Fact) {
				g, h, k, z, refines := c.Unpack4As[M, M, M, Z](witness, "g", "h", "k", "z")
				span := c.Have(
					"the refinement spans the two input lifts",
					"site_point_span(C,P,a,U,x,V,y,g,h,z)",
					By(refines))
				lift := c.Have(
					"the lift to the common refinement is also a lift to the source of k",
					"z∈P(C.source(k))",
					By(refines, span, SitePointSpanDef.At(C, P, a, U, x, V, y, g, h, z)))
				result := c.Have(
					"the result germ is represented by the restriction to the common refinement",
					"«germs»(W,w,p)=«germs»(C.source(g),z,res(k,p))",
					By(
						Normalized,
						refines,
						lift,
						lifts,
						sections,
						in[12],
						SiteGermRestrict.At(C, P, a, carriers, res, k, z, p)))
				sum := c.Have(
					"the combination of germs is represented by the combination on the span",
					"«germs»(C.source(g),z,«sumOnSpan»(g,h))=«stalk».add( "+
						"    «stalk».smul(u,«germs»(U,x,s)),«stalk».smul(v,«germs»(V,y,t)))",
					By(
						in[0],
						in[1],
						in[8],
						in[9],
						in[10],
						in[11],
						span,
						At(GermCombinationOnSpan, R, C, J, P, a, F, res, U, V, x, y, g, h, z, u, v, s, t)))
				c.Show(
					"the two representatives coincide by the section equation",
					By(result, sum, refines))
			})
	}),
})}

// StalkElementContainingGerm — an element of the stalk that contains the germ
// of a section is that germ: two germs that meet are equal.
var StalkElementContainingGerm = stalkElementContainingGermThm{family.Add(registry.ProofEntry{
	Name: "StalkElementContainingGerm",
	Key:  "prop_f7da01b9c5c96f13",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀P:(A→set(Z)). " +
			"∀a:(M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀V:A. " +
			"∀y:Z. " +
			"∀s:D. " +
			"∀γ:set(prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"site_point(C,J,P,a)",
			"module_site_presheaf(R,C,F,res)",
			"V∈C.objects",
			"y∈P(V)",
			"s∈F(V).carrier",
			"γ∈site_stalk(C,P,a,F,res).carrier",
			"«germ»(V,y,s)⊆γ",
		},
		Conclusion: "γ=«germ»(V,y,s)",
		Abbrev:     Abbrev{{Name: "germ", Text: "site_germ(C,P,a,λV:A. F(V).carrier,res)"}},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		P *Arrow[A, Set[Z]],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		V *Expr[A],
		y *Expr[Z],
		s *Expr[D],
		γ *Expr[Set[Prod[A, Prod[Z, D]]]],
		h Fact,
	) {
		hyp := b.Conjuncts(
			h,
			"the point",
			"the module presheaf",
			"the object",
			"the lift",
			"the section",
			"the stalk element",
			"the germ inclusion")
		carrier := b.TermAs[Fun[A, Set[D]]]("λV:A. F(V).carrier")
		presheaf := b.Have(
			"the carriers form a presheaf",
			"site_presheaf(C,λV:A. F(V).carrier,res)",
			By(hyp[1], site.ModuleSitePresheafDef.At(R, C, F, res)))
		root := b.Have(
			"the representing triple is in its own germ",
			"(V,y,s)∈«germ»(V,y,s)",
			By(
				SitePointFiltering.Read(hyp[0]),
				hyp[2],
				hyp[3],
				hyp[4],
				presheaf,
				SiteGermEqual.At(C, P, a, carrier, res, V, V, y, y, s, s),
				InSiteGerm.At(C, P, a, carrier, res, V, V, y, y, s, s)))
		member := b.Have(
			"the representing triple is in the larger germ",
			"(V,y,s)∈γ",
			BySets(root, hyp[6]))
		W, z, t, rep := b.Obtain3As[A, Z, D](
			"choose a section representing the other germ",
			"∃W:A. ∃z:Z. ∃t:D. γ=«germ»(W,z,t) ∧ W∈C.objects ∧ z∈P(W) ∧ t∈F(W).carrier",
			By(hyp[5], InSiteStalk.At(C, P, a, F, res, γ)))
		b.Show(
			"membership of a lawful representative identifies the germ",
			By(
				Normalized,
				SitePointFiltering.Read(hyp[0]),
				hyp[2],
				hyp[3],
				hyp[4],
				presheaf,
				rep,
				member,
				SiteGermEqual.At(C, P, a, carrier, res, W, V, z, y, t, s),
				InSiteGerm.At(C, P, a, carrier, res, W, V, z, y, t, s)))
	}),
})}
