package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// godementTermDifferential — the Godement differential over U is linear from
// each term to the next, and twice the differential is zero.
var godementTermDifferential = godementTermDifferentialThm{family.Add(registry.ProofEntry{
	Name: "godementTermDifferential", Key: "prop_a30352914defaa36",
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
			"∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, «Q»(U))",
			"∀m:num. module_on(R, «godementTerm»(m, U))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    «godementTerm»(n, U), " +
			"    «godementTerm»(n + 1, U), " +
			"    «godementDifferential»(n, U)) ∧ " +
			"(∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    s ∈ «godementTerm»(n, U).carrier ⇒ " +
			"    «godementDifferential»(n + 1, U, «godementDifferential»(n, U, s)) = " +
			"    «godementTerm»(n + 1 + 1, U).zero)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "pad", Text: "λU:A. " +
				"λn:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND(m = n, s, «godementTerm»(m, U).zero)"},
			{Name: "coordinate", Text: "λn:num. " +
				"λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    γ(n)"},
			{Name: "degree", Text: "complex_module(«Q»(U), n)"},
			{Name: "degreeNext", Text: "complex_module(«Q»(U), n + 1)"},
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
		complex, terms Fact,
	) {
		type Class = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]
		type Cochain = Fun[Nat, Class]
		next := b.TermAs[Nat]("n + 1")
		Q := b.TermAs[chain_complex.ComplexOps[B, Cochain]]("«Q»(U)")
		current := b.TermAs[ModuleOps[B, Class]]("«godementTerm»(n, U)")
		following := b.TermAs[ModuleOps[B, Class]]("«godementTerm»(n + 1, U)")
		currentCochains := b.TermAs[ModuleOps[B, Cochain]]("«degree»")
		followingCochains := b.TermAs[ModuleOps[B, Cochain]]("«degreeNext»")
		pad := b.TermAs[Fun[Class, Cochain]]("«pad»(U, n)")
		diff := b.TermAs[Fun[Cochain, Cochain]]("«Q»(U).d(n)")
		eval := b.TermAs[Fun[Cochain, Class]]("«coordinate»(n + 1)")
		sectionDiff := b.TermAs[Fun[Class, Class]]("«godementDifferential»(n, U)")
		padLinear := b.Have(
			"padding a term section to the degree n cochain is linear",
			"module_homomorphism(R, «godementTerm»(n, U), «degree», «pad»(U, n))",
			By(
				complex,
				terms.At(n),
				At(godementTermCoordinateIsomorphisms, R, C, X, P, a, F, res, U, n),
				module_homomorphism.ModuleIsomorphismDef))
		diffLinear := b.Have(
			"the degree n cochain differential is linear",
			"module_homomorphism(R, «degree», «degreeNext», «Q»(U).d(n))",
			By(At(cochain_complex.CochainCoboundaryHom.Read(complex), n)))
		evalLinear := b.Have(
			"evaluating the degree n plus one cochain coordinate is linear",
			"module_homomorphism(R, «degreeNext», «godementTerm»(n + 1, U), «coordinate»(n + 1))",
			By(
				complex,
				terms.At(next),
				At(godementTermCoordinateIsomorphisms, R, C, X, P, a, F, res, U, next),
				module_homomorphism.ModuleIsomorphismDef))
		composite1 := b.Have(
			"padding and applying the cochain differential are linear",
			"module_homomorphism(R, «godementTerm»(n, U), «degreeNext», «Q»(U).d(n) ∘ «pad»(U, n))",
			By(
				padLinear,
				diffLinear,
				At(module_homomorphism.HomCompose, R, current, currentCochains, followingCochains, pad, diff)))
		paddedDifferential := b.TermAs[Fun[Class, Cochain]]("«Q»(U).d(n) ∘ «pad»(U, n)")
		composite := b.Have(
			"padding, taking the differential, and projecting are linear",
			"module_homomorphism(R, "+
				"    «godementTerm»(n, U), "+
				"    «godementTerm»(n + 1, U), "+
				"    «coordinate»(n + 1) ∘ («Q»(U).d(n) ∘ «pad»(U, n)))",
			By(
				composite1,
				evalLinear,
				At(
					module_homomorphism.HomCompose,
					R,
					current,
					followingCochains,
					following,
					paddedDifferential,
					eval)))
		padReads := b.Have(
			"padding reads the original section at its degree",
			"∀m:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). «pad»(U, m, s)(m) = s",
			CondRewrite(),
			Basic())
		read := b.Have(
			"the cochain differential of the padded section pads the term differential",
			"∀m:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
				"    «Q»(U).d(m, «pad»(U, m, s)) = «pad»(U, m + 1, «godementDifferential»(m, U, s))",
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				s := c.FixAs[Class]("s")
				padded := c.TermAs[Cochain]("«pad»(U, m, s)")
				c.Show(
					"use the degree m coordinate of the padded section",
					By(
						padReads.At(m, s),
						At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, m, padded)))
			}))
		agree := b.Have(
			"the linear composite agrees with the term differential",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "«godementDifferential»(n, U, s) = " +
					"(«coordinate»(n + 1) ∘ «Q»(U).d(n) ∘ «pad»(U, n))(s)",
			},
			Simp(Fwd(functions.ComposeApply)),
			Derive(func(c *Argument) {
				s := c.FixAs[Class]("s")
				c.Assume()
				output := c.TermAs[Class]("«godementDifferential»(n, U, s)")
				differential := c.Have(
					"the cochain differential is the padded term differential",
					"«Q»(U).d(n,«pad»(U,n,s))=«pad»(U,n+1,«godementDifferential»(n,U,s))",
					By(read.At(n, s)))
				readDifferential := c.Have(
					"the differential reads its padded term value at every index",
					"∀j:num. «Q»(U).d(n, «pad»(U, n, s))(j)=«pad»(U, n+1, «godementDifferential»(n,U,s))(j)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						d.Show(
							"evaluate the cochain identity",
							differential.CongrArg(
								d.Term("λh:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). h(j)")),
							Basic())
					}))
				c.Show(
					"read the differential at its active coordinate",
					By(readDifferential.At(next), padReads.At(next, output)))
			}))
		actual := b.Have(
			"the term differential is linear",
			"module_homomorphism(R, "+
				"    «godementTerm»(n, U), "+
				"    «godementTerm»(n + 1, U), "+
				"    «godementDifferential»(n, U))",
			By(
				composite,
				agree,
				At(module_homomorphism.HomCongruence, R, current, following,
					b.TermAs[Fun[Class, Class]]("«coordinate»(n + 1) ∘ («Q»(U).d(n) ∘ «pad»(U, n))"), sectionDiff)))
		b.Show(
			"the term differential is linear and two successive differentials are zero",
			SplitConjAll(
				Case(
					"the term differential is linear",
					By(actual)),
				Case(
					"the cochain complex identity gives the identity on terms",
					Derive(func(c *Argument) {
						s := c.FixAs[Class]("s")
						member := c.Assume()
						gamma := c.TermAs[Cochain]("«pad»(U, n, s)")
						ds := c.TermAs[Class]("«godementDifferential»(n, U, s)")
						dds := c.TermAs[Class]("«godementDifferential»(n + 1, U, «godementDifferential»(n, U, s))")
						k := c.TermAs[Nat]("(n + 1) + 1")
						support := c.Have(
							"the padded section is a cochain in its degree",
							"«pad»(U, n, s) ∈ «Q»(U).terms(n)",
							By(
								member,
								module_homomorphism.HomIn.Read(padLinear).AsFact().At(s),
								chain_complex.ComplexModuleDef.At(Q, n),
								module_record.ModCarrierDef))
						twice := c.Have(
							"two cochain differentials kill the padded section",
							"«Q»(U).d(n + 1, «Q»(U).d(n, «pad»(U, n, s))) = «Q»(U).zero",
							By(support, At(cochain_complex.CochainCoboundaryTwice.Read(complex), n, gamma)))
						res := c.Have(
							"the padded second term differential is the zero cochain",
							"«pad»(U, (n + 1) + 1, «godementDifferential»(n + 1, U, «godementDifferential»(n, U, s))) = "+
								"«Q»(U).zero",
							By(twice, read.At(n, s), read.At(next, ds)))
						zero := c.Have(
							"the cochain zero at the last degree is its zero section",
							"«Q»(U).zero((n + 1) + 1) = «godementTerm»((n + 1) + 1, U).zero",
							By(At(
								godement_complex.GodementCochainCoordinates,
								R,
								C,
								X,
								P,
								a,
								F,
								c.TermAs[Fun2[M, D, D]]("res"),
								U,
								n,
								gamma)))
						readSecond := c.Have(
							"the padded second differential reads zero at every index",
							"∀j:num. "+
								"    «pad»(U, (n+1)+1, «godementDifferential»(n+1, U, «godementDifferential»(n, U, s)))(j) = "+
								"    «Q»(U).zero(j)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								d.Show(
									"evaluate the zero cochain identity",
									res.CongrArg(d.Term("λh:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). h(j)")),
									Basic())
							}))
						c.Show(
							"evaluate the zero cochain identity at the affected degree",
							By(readSecond.At(k), zero, padReads.At(k, dds)))
					}))))
	}),
})}
