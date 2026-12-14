// godement_degree_evaluation.go — a Godement cochain supported in one
// degree is its class there: evaluation at the degree is an isomorphism
// from the supported term onto the classes.

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

type cochainTreeFamily = Fun[Nat, treeClass]

// GodementDegreeEvaluation is the isomorphism between the supported cochain term and its active class.
var GodementDegreeEvaluation = godementDegreeEvaluationThm{family.Add(registry.ProofEntry{
	Name: "GodementDegreeEvaluation",
	Key:  "prop_c8a504f30182ad51",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{"cochain_complex(R,«termComplex»)", "module_on(R,«termLevel»(n))"},
		Conclusion: "module_isomorphism(R,«termComplexModule»,«termLevel»(n),«readTerm») ∧ " +
			"module_homomorphism(R,«termLevel»(n),«termComplexModule»,«putTerm») ∧ " +
			"(∀s:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    s∈«termLevel»(n).carrier ⇒ " +
			"    «putTerm»(s)∈«termComplexModule».carrier ∧ «readTerm»(«putTerm»(s))=s)",
		Abbrev: Abbrev{
			{Name: "termLevel", Text: "λk:num. godement_module(R,C,X,P,a,F,res,k,U)"},
			{Name: "termComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "termComplexModule", Text: "complex_module(«termComplex»,n)"},
			{Name: "readTerm", Text: "λγ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). γ(n)"},
			{Name: "putTerm", Text: "λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λk:num. " +
				"    COND(k=n,s,«termLevel»(k).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		h Fact,
	) {
		hyp := b.Conjuncts(
			h,
			"the cochain complex",
			"the class module in degree n")
		src := b.TermAs[ModuleOps[B, cochainTreeFamily]]("«termComplexModule»")
		dst := b.TermAs[ModuleOps[B, treeClass]]("«termLevel»(n)")
		ev := b.TermAs[Fun[cochainTreeFamily, treeClass]]("«readTerm»")
		put := b.TermAs[Fun[treeClass, cochainTreeFamily]]("«putTerm»")
		srcOn := b.Have(
			"the supported term is a module",
			"module_on(R,«termComplexModule»)",
			By(cochain_complex.CochainModules.Read(hyp[0]).At(n)))
		support := At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n)
		embed := b.Have(
			"inserting a class gives a supported family with that active class",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «termLevel»(n).carrier",
				},
				Conclusion: "«putTerm»(s) ∈ «termComplexModule».carrier ∧ «readTerm»(«putTerm»(s)) = s",
			},
			Derive(func(c *Argument) {
				c.FixAs[treeClass]("s")
				in := c.Assume()
				c.Show(
					"read the principal entry and the zero entries",
					By(in, support.At(c.TermAs[cochainTreeFamily]("«putTerm»(s)"))))
			}))
		readIn := b.Have(
			"evaluation lands in the class carrier",
			Statement{
				Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ «termComplexModule».carrier",
				},
				Conclusion: "«readTerm»(γ) ∈ «termLevel»(n).carrier",
			},
			By(support))
		add := b.Have(
			"evaluation commutes with addition and scalar multiplication",
			"(∀γ δ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). "+
				"    «readTerm»(«termComplexModule».add(γ,δ))=«termLevel»(n).add(γ(n),δ(n))) ∧ "+
				"(∀r:B. ∀γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). "+
				"    «readTerm»(«termComplexModule».smul(r,γ))=«termLevel»(n).smul(r,γ(n)))",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(GodementComplexDef),
				Fwd(cochain_complex.SupportedComplexDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModSmulDef),
				Fwd(chain_complex.ComplexAddDef),
				Fwd(chain_complex.ComplexSmulDef)),
			Basic())
		linear := b.Have(
			"evaluation is linear",
			"module_homomorphism(R,«termComplexModule»,«termLevel»(n),«readTerm»)",
			By(srcOn, hyp[1], readIn, add, module_homomorphism.ModuleHomomorphismDef.At(R, src, dst, ev)))
		inverse := b.Have(
			"a supported family is determined by its value in degree n",
			Statement{
				Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ «termComplexModule».carrier",
				},
				Conclusion: "«putTerm»(«readTerm»(γ)) = γ",
			},
			Derive(func(c *Argument) {
				γ := c.FixAs[cochainTreeFamily]("γ")
				in := c.Assume()
				c.Do(Funext())
				c.FixAs[Nat]("k")
				off := c.Have(
					"outside degree n the family has the prescribed zero",
					"k≠n ⇒ γ(k)=«termLevel»(k).zero",
					By(in, support.At(γ)))
				c.Show(
					"the reconstructed family agrees in both cases",
					By(off))
			}))
		srcCarrier := b.TermAs[Set[cochainTreeFamily]]("«termComplexModule».carrier")
		unique := b.Have(
			"families with the same active value are equal",
			Statement{
				Binders: "∀γ δ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ «termComplexModule».carrier",
					"δ ∈ «termComplexModule».carrier",
					"γ(n) = δ(n)",
				},
				Conclusion: "γ = δ",
			},
			Derive(func(c *Argument) {
				γ, δ := c.FixAs[cochainTreeFamily]("γ"), c.FixAs[cochainTreeFamily]("δ")
				c.Show(
					"insert the common class into the two supported families",
					By(c.Assume(), inverse.At(γ), inverse.At(δ)))
			}))
		injective := b.Have(
			"evaluation is injective on supported families",
			"injective_on(«termComplexModule».carrier,«readTerm»)",
			By(unique, functions.InjectiveOnDef.At(srcCarrier, ev)))
		imageIn := b.Have(
			"every active value of a supported family is a class in the carrier",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ image(«readTerm», «termComplexModule».carrier)",
				},
				Conclusion: "s ∈ «termLevel»(n).carrier",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[treeClass]("s")
				γ, preimage := c.ObtainAs[cochainTreeFamily](
					"read an image element as an evaluation",
					"∃γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). "+
						"    s=«readTerm»(γ) ∧ γ∈«termComplexModule».carrier",
					By(c.Assume(), set_basic.InImage.At(ev, srcCarrier, s)))
				c.Show(
					"apply the evaluation carrier law",
					By(preimage, readIn.At(γ)))
			}))
		imageContains := b.Have(
			"every class is the active value of a supported family",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «termLevel»(n).carrier",
				},
				Conclusion: "s ∈ image(«readTerm», «termComplexModule».carrier)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[treeClass]("s")
				in := c.Assume()
				γ := c.TermAs[cochainTreeFamily]("«putTerm»(s)")
				c.Show(
					"evaluate the insertion to obtain image membership",
					By(in, embed.At(s), set_image.FunInImage.At(ev, srcCarrier, γ)))
			}))
		sameElements := b.Have(
			"the image and the class carrier have exactly the same elements",
			"∀s:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    s∈image(«readTerm»,«termComplexModule».carrier) ⇔ s∈«termLevel»(n).carrier",
			Derive(func(c *Argument) {
				s := c.FixAs[treeClass]("s")
				c.Show(
					"combine the two implications for this class",
					By(imageIn.At(s), imageContains.At(s)))
			}))
		imageSet := b.TermAs[Set[treeClass]]("image(«readTerm»,«termComplexModule».carrier)")
		classSet := b.TermAs[Set[treeClass]]("«termLevel»(n).carrier")
		onto := b.Have(
			"evaluation is onto the class carrier",
			"image(«readTerm»,«termComplexModule».carrier)=«termLevel»(n).carrier",
			Funext(),
			Derive(func(c *Argument) {
				s := c.FixAs[treeClass]("s")
				c.Show(
					"the two membership predicates agree at this class",
					By(
						sameElements.At(s),
						set_basic.SetMemberDef.At(s, imageSet),
						set_basic.SetMemberDef.At(s, classSet)))
			}))
		iso := b.Have(
			"evaluation is a linear isomorphism",
			"module_isomorphism(R,«termComplexModule»,«termLevel»(n),«readTerm»)",
			By(linear, injective, onto, module_homomorphism.ModuleIsomorphismDef.At(R, src, dst, ev)))
		inverseMap := b.TermAs[Fun[treeClass, cochainTreeFamily]](
			"inverse_on(«termComplexModule».carrier,«readTerm»)")
		inverseIso := b.Have(
			"the carrier inverse is a linear isomorphism",
			"module_isomorphism(R,«termLevel»(n),«termComplexModule»,inverse_on( "+
				"        «termComplexModule».carrier,«readTerm»))",
			By(iso, module_homomorphism.IsomorphismInverse.At(R, src, dst, ev)))
		inverseLinear := b.Have(
			"the carrier inverse is linear",
			"module_homomorphism(R,«termLevel»(n),«termComplexModule»,inverse_on( "+
				"        «termComplexModule».carrier,«readTerm»))",
			By(inverseIso, module_homomorphism.ModuleIsomorphismDef.At(R, dst, src, inverseMap)))
		congruent := b.Have(
			"insertion agrees with the carrier inverse",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «termLevel»(n).carrier",
				},
				Conclusion: "«putTerm»(s) = inverse_on(«termComplexModule».carrier, «readTerm», s)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[treeClass]("s")
				inserted := c.Conjuncts(
					GroupPremises(c.Assume(), embed.At(s)),
					"the inserted family lies in the term",
					"evaluation recovers the class")
				leftInverse := c.Have(
					"evaluate the inverse on this inserted family",
					"inverse_on(«termComplexModule».carrier,«readTerm»,«readTerm»(«putTerm»(s)))=«putTerm»(s)",
					By(
						injective,
						inserted[0],
						functions.InverseOnLeft.At(srcCarrier, ev, c.TermAs[cochainTreeFamily]("«putTerm»(s)"))))
				c.Show(
					"the left inverse recovers the specified preimage",
					By(inserted[1], leftInverse))
			}))
		insertion := b.Have(
			"insertion is linear because it agrees with the carrier inverse",
			"module_homomorphism(R,«termLevel»(n),«termComplexModule»,«putTerm»)",
			By(inverseLinear, congruent, module_homomorphism.HomCongruence.At(R, dst, src, inverseMap, put)))
		b.Show(
			"evaluation and insertion give the carrier equivalence",
			By(iso, insertion, embed))
	}),
})}
