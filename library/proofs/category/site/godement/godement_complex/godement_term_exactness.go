package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementPaddedCycle — a section of the n-th Godement term killed by the
// differential, padded by zeros, is a degree-n cocycle of the Godement complex
// over U.
var GodementPaddedCycle = godementPaddedCycleThm{family.Add(registry.ProofEntry{
	Name: "GodementPaddedCycle", Key: "prop_6fd340a694683d04",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"s ∈ «cycles»(n, U)",
		},
		Conclusion: "«pad»(U, n, s) ∈ cocycles(«Q»(U), n)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "pad", Text: "λU:A. " +
				"λn:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND(m = n, s, «godementTerm»(m, U).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		n *Expr[Nat],
		s *Expr[Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]],
		kernel Fact,
	) {
		type Class = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]
		cochain := b.TermAs[Fun[Nat, Class]]("«pad»(U, n, s)")
		coordinates := b.Have(
			"the padded family has the stated support and differential",
			"(«pad»(U, n, s) ∈ «Q»(U).terms(n) ⇔ "+
				"    «pad»(U, n, s)(n) ∈ «godementTerm»(n, U).carrier ∧ "+
				"    (∀m:num. m ≠ n ⇒ «pad»(U, n, s)(m) = «godementTerm»(m, U).zero)) ∧ "+
				"(∀m:num. «Q»(U).zero(m) = «godementTerm»(m, U).zero) ∧ "+
				"«Q»(U).d(n, «pad»(U, n, s)) = «pad»(U, n + 1, «godementDifferential»(n, U, «pad»(U, n, s)(n)))",
			By(At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, cochain)))
		parts := b.Conjuncts(
			coordinates,
			"support of the padded cochain",
			"zero of the complex",
			"differential of the padded cochain")
		data := b.Conjuncts(
			b.Have(
				"s lies in the term and is killed by the differential",
				"s ∈ «godementTerm»(n, U).carrier ∧ "+
					"«godementDifferential»(n, U, s) = «godementTerm»(n + 1, U).zero",
				BySets(b.Unfolded(kernel, group_homomorphism.GroupKernelDef))),
			"s is in the term",
			"d kills s")
		same := b.Have(
			"the padded cochain reads s at n",
			"«pad»(U, n, s)(n) = s",
			CondRewrite(),
			Basic())
		off := b.Have(
			"the padded cochain is zero in other coordinates",
			"∀m:num. m ≠ n ⇒ «pad»(U, n, s)(m) = «godementTerm»(m, U).zero",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("m")
				c.Show(
					"the cochain is padded with zero",
					CondRewrite(),
					By(c.Assume()))
			}))
		kill := b.Have(
			"the differential of the padded family is the zero cochain",
			"«Q»(U).d(n, «pad»(U, n, s)) = «Q»(U).zero",
			parts[2].Rw(),
			same.Rw(),
			data[1].Rw(),
			Funext(),
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				c.Cases(c.Term("m = n + 1"))
				c.When(
					"at n plus one the differential is zero by the kernel condition",
					func(d *Argument, next Fact) {
						d.Show(
							"the zero values agree",
							CondRewrite(),
							By(next, parts[1].At(m)))
					})
				c.Otherwise(
					"at other degrees the differential is padded with zero",
					func(d *Argument, off Fact) {
						d.Show(
							"the zero values agree",
							CondRewrite(),
							By(off, parts[1].At(m)))
					})
			}))
		support := b.Have(
			"the padded family belongs to degree n",
			"«pad»(U, n, s) ∈ «Q»(U).terms(n)",
			By(parts[0], same, data[0], off))
		type Cochain = Fun[Nat, Class]
		Q := b.TermAs[chain_complex.ComplexOps[B, Cochain]]("«Q»(U)")
		Qzero := b.TermAs[Cochain]("«Q»(U).zero")
		Qdegree := b.TermAs[Set[Cochain]]("«Q»(U).terms(n)")
		Qd := b.TermAs[Fun[Cochain, Cochain]]("«Q»(U).d(n)")
		b.Show(
			"the supported cochain is a cocycle",
			By(
				support,
				kill,
				group_homomorphism.InKernel.At(Qzero, Qdegree, Qd, cochain),
				cochain_complex.CocyclesKernel.At(Q, n)))
	}),
})}

// GodementExactIffTermOnto — the Godement complex over U is exact in degree
// n + 1 exactly when every section of degree n + 1 that the differential
// kills is the differential of a section of degree n: a cocycle of degree
// n + 1 is such a section padded with zeros (GodementPaddedCycle), and a
// coboundary is the differential of a padded section of degree n.
var GodementExactIffTermOnto = godementExactIffTermOntoThm{family.Add(registry.ProofEntry{
	Name: "GodementExactIffTermOnto",
	Key:  "prop_d90485b79c4c5371",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, «Q»(U))",
		},
		Conclusion: "cocycles(«Q»(U), n + 1) = coboundaries(«Q»(U), n + 1) ⇔ " +
			"«cycles»(n + 1, U) ⊆ image(«godementDifferential»(n, U), «godementTerm»(n, U).carrier)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "pad", Text: "λU:A. " +
				"λn:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND(m = n, s, «godementTerm»(m, U).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		n *Expr[Nat],
		complex Fact,
	) {
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»(U)")
		next := b.TermAs[Nat]("n + 1")
		differential := b.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n, U)")
		terms := b.TermAs[Set[treeClass]]("«godementTerm»(n, U).carrier")
		boundaries := b.Have(
			"the coboundaries of degree n + 1 are the image of the differential of degree n",
			"coboundaries(«Q»(U), n + 1) = image(«Q»(U).d(n), «Q»(U).terms(n))",
			By(At(cochain_complex.CoboundariesSucc.Read(complex), n)))
		b.Iff()
		b.Forward(
			"a cycle padded with zeros is a cocycle, so the differential of a cochain of degree n",
			func(c *Argument, exact Fact) {
				c.Show(
					"each cycle is the differential of the active section of that cochain",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(d *Argument) {
						s := d.FixAs[treeClass]("s")
						cycle := d.Assume()
						padded := d.TermAs[cochainTreeFamily]("«pad»(U, n + 1, s)")
						inImage := d.Have(
							"the padded cycle is the differential of a cochain of degree n",
							"«pad»(U, n + 1, s) ∈ image(«Q»(U).d(n), «Q»(U).terms(n))",
							boundaries.RwRev(),
							exact.RwRev(),
							By(cycle, At(GodementPaddedCycle, R, C, X, P, a, F, res, U, next, s)))
						theta, data := d.ObtainAs[cochainTreeFamily](
							"take that cochain",
							"∃θ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
								"    «pad»(U, n + 1, s) = «Q»(U).d(n, θ) ∧ θ ∈ «Q»(U).terms(n)",
							By(
								inImage,
								set_basic.InImage.At(
									d.TermAs[Fun[cochainTreeFamily, cochainTreeFamily]]("«Q»(U).d(n)"),
									d.TermAs[Set[cochainTreeFamily]]("«Q»(U).terms(n)"),
									padded)))
						input := d.Conjuncts(
							data,
							"the padded cycle is its differential",
							"it lies in degree n")
						coordinates := d.Conjuncts(
							At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, theta),
							"its active coordinate is a section and the others are zero",
							"the zero cochain",
							"its differential is the padded term differential")
						isSection := d.Have(
							"its active coordinate is a section of degree n",
							"θ(n) ∈ «godementTerm»(n, U).carrier",
							By(input[1], coordinates[0]))
						pads := d.Simplified(input[0], Fwd(GodementComplexDef), Fwd(chain_complex.ComplexDifferentialDef))
						evaluated := d.Have(
							"the two padded sections agree in their active coordinate",
							"«pad»(U, n + 1, s)(n + 1) = «pad»(U, n + 1, «godementDifferential»(n, U, θ(n)))(n + 1)",
							Simp(Fwd(godement_trees.GodementModuleDef), Fwd(module_record.ModZeroDef)),
							pads.CongrArg(
								d.Term("λu:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). u(n + 1)")),
							Basic())
						requested := d.Have(
							"the padded cycle reads back s",
							"«pad»(U, n + 1, s)(n + 1) = s",
							CondRewrite(),
							Basic())
						actual := d.Have(
							"the padded differential reads back the differential of θ(n)",
							"«pad»(U, n + 1, «godementDifferential»(n, U, θ(n)))(n + 1) = «godementDifferential»(n, U, θ(n))",
							CondRewrite(),
							Basic())
						d.Show(
							"s is the differential of θ(n)",
							By(
								isSection,
								evaluated,
								requested,
								actual,
								set_image.FunInImage.At(differential, terms, d.TermAs[treeClass]("θ(n)"))))
					}))
			})
		b.Backward(
			"a cocycle of degree n + 1 is its active section padded, the differential of a padded preimage",
			func(c *Argument, onto Fact) {
				back := c.Have(
					"each cocycle of degree n + 1 is a coboundary",
					"cocycles(«Q»(U), n + 1) ⊆ coboundaries(«Q»(U), n + 1)",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(d *Argument) {
						gamma := d.FixAs[cochainTreeFamily]("γ")
						cycle := d.Assume()
						v := d.TermAs[treeClass]("γ(n + 1)")
						cochainZero := d.TermAs[cochainTreeFamily]("«Q»(U).zero")
						degree := d.TermAs[Set[cochainTreeFamily]]("«Q»(U).terms(n + 1)")
						cochainDifferential := d.TermAs[Fun[cochainTreeFamily, cochainTreeFamily]]("«Q»(U).d(n + 1)")
						data := d.Conjuncts(
							d.Have(
								"the cocycle lies in degree n + 1 and the differential kills it",
								"γ ∈ «Q»(U).terms(n + 1) ∧ «Q»(U).d(n + 1, γ) = «Q»(U).zero",
								By(
									cycle,
									cochain_complex.CocyclesKernel.At(Q, next),
									group_homomorphism.InKernel.At(cochainZero, degree, cochainDifferential, gamma))),
							"the cocycle lies in degree n + 1",
							"the differential kills it")
						coords := d.Conjuncts(
							At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, next, gamma),
							"its active coordinate is a section and the others are zero",
							"the zero cochain",
							"its differential is the padded term differential")
						read := d.Conjuncts(
							d.Have(
								"the cocycle has its section at n + 1 and zero elsewhere",
								"γ(n + 1) ∈ «godementTerm»(n + 1, U).carrier ∧ "+
									"(∀m:num. m ≠ n + 1 ⇒ γ(m) = «godementTerm»(m, U).zero)",
								By(data[0], coords[0])),
							"the active coordinate is a section",
							"the other coordinates are zero")
						kill := d.Simplified(
							data[1],
							Fwd(GodementComplexDef),
							Fwd(chain_complex.ComplexDifferentialDef),
							Fwd(chain_complex.ComplexZeroDef))
						evaluated := d.Have(
							"the differential of the cocycle vanishes at n + 2",
							"«pad»(U, (n + 1) + 1, «godementDifferential»(n + 1, U, γ(n + 1)))((n + 1) + 1) = "+
								"«godementTerm»((n + 1) + 1, U).zero",
							Simp(Fwd(godement_trees.GodementModuleDef), Fwd(module_record.ModZeroDef)),
							kill.CongrArg(
								d.Term("λu:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). u((n + 1) + 1)")),
							Basic())
						active := d.Have(
							"where it is the term differential of the active section",
							"«pad»(U, (n + 1) + 1, «godementDifferential»(n + 1, U, γ(n + 1)))((n + 1) + 1) = "+
								"«godementDifferential»(n + 1, U, γ(n + 1))",
							CondRewrite(),
							Basic())
						inImage := d.Have(
							"so the active section is a cycle, the differential of a section of degree n",
							"γ(n + 1) ∈ image(«godementDifferential»(n, U), «godementTerm»(n, U).carrier)",
							By(
								onto,
								read[0],
								evaluated,
								active,
								set_basic.SubsetDef.At(
									d.TermAs[Set[treeClass]]("«cycles»(n + 1, U)"),
									d.TermAs[Set[treeClass]]("image(«godementDifferential»(n, U), «godementTerm»(n, U).carrier)")),
								group_homomorphism.InKernel.At(
									d.TermAs[treeClass]("«godementTerm»((n + 1) + 1, U).zero"),
									d.TermAs[Set[treeClass]]("«godementTerm»(n + 1, U).carrier"),
									d.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n + 1, U)"),
									v)))
						_, lift := d.ObtainAs[treeClass](
							"take a section of degree n lifting it",
							"∃u:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
								"    u ∈ «godementTerm»(n, U).carrier ∧ γ(n + 1) = «godementDifferential»(n, U, u)",
							By(inImage, set_basic.InImage.At(differential, terms, v)))
						liftData := d.Conjuncts(
							lift,
							"the lift is a section",
							"its differential is the active section")
						beta := d.TermAs[cochainTreeFamily]("«pad»(U, n, u)")
						betaRead := d.Have(
							"the padded lift reads back the lift",
							"«pad»(U, n, u)(n) = u",
							CondRewrite(),
							Basic())
						betaOff := d.Have(
							"and is zero elsewhere",
							"∀m:num. m ≠ n ⇒ «pad»(U, n, u)(m) = «godementTerm»(m, U).zero",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("m")
								e.Show(
									"the other coordinate is zero",
									CondRewrite(),
									By(e.Assume()))
							}))
						betaCoords := d.Conjuncts(
							At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, beta),
							"its active coordinate is a section and the others are zero",
							"the zero cochain",
							"its differential is the padded term differential")
						betaIn := d.Have(
							"the padded lift lies in degree n",
							"«pad»(U, n, u) ∈ «Q»(U).terms(n)",
							By(betaCoords[0], betaRead, betaOff, liftData[0]))
						pad := d.Have(
							"the cocycle is its active section padded with zeros",
							"γ = «pad»(U, n + 1, γ(n + 1))",
							Funext(),
							Derive(func(e *Argument) {
								m := e.FixAs[Nat]("m")
								e.Cases(e.Term("m = n + 1"))
								e.When(
									"the active coordinate reads its section",
									func(f *Argument, same Fact) {
										f.Show(
											"the active values agree",
											CondRewrite(),
											By(same))
									})
								e.Otherwise(
									"the other coordinates are zero",
									func(f *Argument, off Fact) {
										f.Show(
											"the other values agree",
											CondRewrite(),
											By(off, read[1].At(m)))
									})
							}))
						boundary := d.Have(
							"the padded lift has the cocycle as its differential",
							"«Q»(U).d(n, «pad»(U, n, u)) = γ",
							By(betaCoords[2], betaRead, liftData[1], pad))
						d.Show(
							"so the cocycle is a coboundary",
							By(
								betaIn,
								boundary,
								boundaries,
								set_image.FunInImage.At(
									d.TermAs[Fun[cochainTreeFamily, cochainTreeFamily]]("«Q»(U).d(n)"),
									d.TermAs[Set[cochainTreeFamily]]("«Q»(U).terms(n)"),
									beta)))
					}))
				c.Show(
					"cocycles and coboundaries of degree n + 1 coincide",
					By(
						back,
						At(cochain_complex.CoboundariesSubsetCocycles.Read(complex), next),
						set_order.SubsetAntisym.At(
							c.TermAs[Set[cochainTreeFamily]]("cocycles(«Q»(U), n + 1)"),
							c.TermAs[Set[cochainTreeFamily]]("coboundaries(«Q»(U), n + 1)"))))
			})
	}),
})}

// GodementTermsLocallyExact — on a site with conservative points, a cycle of a
// Godement term is locally a boundary: on some cover of U each restriction is
// the differential of a section of the term before.
var GodementTermsLocallyExact = godementTermsLocallyExactThm{family.Add(registry.ProofEntry{
	Name: "GodementTermsLocallyExact", Key: "prop_6a274d8e39a629de",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"s ∈ «cycles»(n + 1, U)",
		},
		Conclusion: "∃S:set(M). " +
			"    S ∈ J(U) ∧ " +
			"    (∀f:M. " +
			"        f ∈ S ⇒ " +
			"        ∃v:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"            v ∈ «godementTerm»(n, C.source(f)).carrier ∧ " +
			"            «godementDifferential»(n, C.source(f), v) = «godementRestriction»(n + 1, f, s))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "pad", Text: "λU:A. " +
				"λn:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND(m = n, s, «godementTerm»(m, U).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		n *Expr[Nat],
		s *Expr[Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]],
		coverage, points, presheaf, obj, isCycle Fact,
	) {
		type Class = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]
		type Cochain = Fun[Nat, Class]
		succ := b.TermAs[Nat]("n + 1")
		gamma := b.TermAs[Cochain]("«pad»(U, n + 1, s)")
		cycle := b.Have(
			"the padded class gives a positive-degree cocycle",
			"«pad»(U, n + 1, s) ∈ cocycles(«Q»(U), n + 1)",
			By(isCycle, At(GodementPaddedCycle, R, C, X, P, a, F, res, U, succ, s)))
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		local := b.Have(
			"the positive-degree Godement cocycle is locally a coboundary",
			"∃S:set(M). "+
				"    S ∈ J(U) ∧ "+
				"    (∀f:M. "+
				"        f ∈ S ⇒ "+
				"        (λm:num. «godementRestriction»(m, f, «pad»(U, n + 1, s)(m))) ∈ "+
				"        coboundaries(«Q»(C.source(f)), n + 1))",
			By(
				coverage,
				points,
				presheaf,
				obj,
				cycle,
				At(GodementExactOnCover, R, C, J, X, P, a, F, res, n, U, gamma)))
		S, loc := b.UnpackAs[Set[M]](local, "S")
		data := b.Conjuncts(
			loc,
			"S covers U",
			"the cochain restrictions are coboundaries")
		b.Take(S)
		b.Show(
			"the covering family supplies a term preimage over each member",
			SplitConjAll(
				Case(
					"S covers U",
					By(data[0])),
				Case(
					"each term restriction has a preimage under the preceding differential",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						member := c.Assume()
						W := c.TermAs[A]("C.source(f)")
						sourceObj := c.Have(
							"the source of a covering arrow is an object",
							"C.source(f) ∈ C.objects",
							By(member, obj, data[0], c.Unfolded(coverage, site.CoverageDef), category.MorphismEnds))
						sourceComplex := c.Have(
							"the Godement sections at the source form a cochain complex",
							"cochain_complex(R, «Q»(C.source(f)))",
							By(coverage, eachPoint, presheaf, sourceObj, At(GodementComplexes, R, C, J, X, P, a, F, res, W)))
						localBound := c.Have(
							"the restricted family is a cochain coboundary",
							"(λm:num. «godementRestriction»(m, f, «pad»(U, n + 1, s)(m))) ∈ "+
								"coboundaries(«Q»(C.source(f)), n + 1)",
							By(member, data[1].At(f)))
						imageDef := c.Have(
							"successor coboundaries are the image of the preceding differential",
							"coboundaries(«Q»(C.source(f)),n+1) = image(«Q»(C.source(f)).d(n),«Q»(C.source(f)).terms(n))",
							By(At(cochain_complex.CoboundariesSucc.Read(sourceComplex), n)))
						image := c.Have(
							"the restricted family belongs to the preceding differential image",
							"(λm:num. «godementRestriction»(m, f, «pad»(U, n + 1, s)(m))) ∈ "+
								"image(«Q»(C.source(f)).d(n),«Q»(C.source(f)).terms(n))",
							imageDef.RwRev(),
							By(localBound))
						differential := c.TermAs[Fun[Cochain, Cochain]]("«Q»(C.source(f)).d(n)")
						carrier := c.TermAs[Set[Cochain]]("«Q»(C.source(f)).terms(n)")
						restricted := c.TermAs[Cochain]("λm:num. «godementRestriction»(m, f, «pad»(U, n + 1, s)(m))")
						theta, preimage := c.ObtainAs[Cochain](
							"unpack the preceding cochain in the differential image",
							"∃θ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
								"    (λm:num. «godementRestriction»(m, f, «pad»(U, n + 1, s)(m)))=«Q»(C.source(f)).d(n,θ) ∧ "+
								"    θ∈«Q»(C.source(f)).terms(n)",
							By(image, set_basic.InImage.At(differential, carrier, restricted)))
						frame := c.Have(
							"the degree n coordinate belongs to the term and the differential is the padded term differential",
							"θ(n) ∈ «godementTerm»(n, C.source(f)).carrier ∧ "+
								"«Q»(C.source(f)).d(n, θ) = "+
								"«pad»(C.source(f), n + 1, «godementDifferential»(n, C.source(f), θ(n)))",
							By(preimage, At(GodementCochainCoordinates, R, C, X, P, a, F, res, W, n, theta)))
						preimageParts := c.Conjuncts(
							preimage,
							"its differential is the restricted cochain",
							"the preceding cochain is supported")
						frameParts := c.Conjuncts(
							frame,
							"its degree n value is in the term carrier",
							"its differential is the padded term differential")
						padded := c.Have(
							"the padded term differential equals the restricted cochain",
							"«pad»(C.source(f), n + 1, «godementDifferential»(n, C.source(f), θ(n))) = "+
								"(λm:num. «godementRestriction»(m, f, «pad»(U, n + 1, s)(m)))",
							frameParts[1].RwRev(),
							By(preimageParts[0]))
						coord := c.Have(
							"the padded term differential agrees with the restricted cochain at degree n plus one",
							"«pad»(C.source(f), n + 1, «godementDifferential»(n, C.source(f), θ(n)))(n + 1) = "+
								"«godementRestriction»(n + 1, f, «pad»(U, n + 1, s)(n + 1))",
							padded.CongrArg(
								c.Term("λh:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). h(n+1)")),
							Basic())
						v := c.TermAs[Class]("θ(n)")
						left := c.Have(
							"the left padded cochain at n plus one reads the term differential",
							"«pad»(C.source(f), n + 1, «godementDifferential»(n, C.source(f), θ(n)))(n + 1) = "+
								"«godementDifferential»(n, C.source(f), θ(n))",
							CondRewrite(),
							Basic())
						right := c.Have(
							"the original padded cochain at n plus one reads s",
							"«pad»(U, n + 1, s)(n + 1) = s",
							CondRewrite(),
							Basic())
						c.Take(v)
						c.Show(
							"the coordinate n plus one gives the required equality",
							By(frameParts[0], coord, left, right))
					}))))
	}),
})}
