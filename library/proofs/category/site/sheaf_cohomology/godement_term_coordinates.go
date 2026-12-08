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
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// godementTermCoordinateIsomorphisms — the degree-n coordinate of the Godement
// complex over U and the padding of a section by zeros are inverse
// isomorphisms between the degree-n cochains and the n-th Godement term.
var godementTermCoordinateIsomorphisms = godementTermCoordinateIsomorphismsThm{family.Add(registry.ProofEntry{
	Name: "godementTermCoordinateIsomorphisms", Key: "prop_afd894866787e2cc",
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
			"module_on(R, «godementTerm»(n, U))",
		},
		Conclusion: "module_isomorphism(R, «degree», «godementTerm»(n, U), «coordinate»(n)) ∧ " +
			"module_isomorphism(R, «godementTerm»(n, U), «degree», «pad»(U, n))",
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
		complex, term Fact,
	) {
		type Class = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]
		type Cochain = Fun[Nat, Class]
		cochains := b.TermAs[ModuleOps[B, Cochain]]("«degree»")
		sections := b.TermAs[ModuleOps[B, Class]]("«godementTerm»(n, U)")
		project := b.TermAs[Fun[Cochain, Class]]("«coordinate»(n)")
		pad := b.TermAs[Fun[Class, Cochain]]("«pad»(U, n)")
		carrier := b.Have(
			"the degree carrier is specified by its nth coordinate and padding",
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"    γ ∈ «degree».carrier ⇔ "+
				"    γ(n) ∈ «godementTerm»(n, U).carrier ∧ (∀m:num. m ≠ n ⇒ γ(m) = «godementTerm»(m, U).zero)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Derive(func(c *Argument) {
				gamma := c.FixAs[Cochain]("γ")
				c.Show(
					"read the cochain carrier coordinates",
					By(At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma)))
			}))
		degree := b.Have(
			"the degree cochains form a module",
			"module_on(R, «degree»)",
			By(At(cochain_complex.CochainModules.Read(complex), n)))
		projectLinear := b.Have(
			"projection to the nth coordinate is linear",
			"module_homomorphism(R, «degree», «godementTerm»(n, U), «coordinate»(n))",
			Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
			SplitConjAll(
				Case(
					"the cochains form a module",
					By(degree)),
				Case(
					"the sections form a module",
					By(term)),
				Case(
					"projection has values in the term carrier",
					By(carrier)),
				Case(
					"projection preserves addition",
					Basic()),
				Case(
					"projection preserves scalar multiplication",
					Basic())))
		zeroPad := b.Have(
			"the padding at degree n reads its input",
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). «pad»(U, n, s)(n) = s",
			CondRewrite(),
			Basic())
		right := b.Have(
			"each term section has a cochain preimage under evaluation",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "«pad»(U, n, s) ∈ «degree».carrier ∧ «coordinate»(n, «pad»(U, n, s)) = s",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[Class]("s")
				in := c.Assume()
				other := c.Have(
					"the padded cochain is zero away from its degree",
					"∀m:num. m ≠ n ⇒ «pad»(U, n, s)(m) = «godementTerm»(m, U).zero",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("m")
						d.Show(
							"zero padding holds in every other degree",
							CondRewrite(),
							By(d.Assume()))
					}))
				c.Show(
					"the padded cochain projects back to the section",
					By(in, zeroPad.At(s), other, carrier.At(c.TermAs[Cochain]("«pad»(U, n, s)"))))
			}))
		left := b.Have(
			"each cochain in its degree is recovered from its nth value",
			Statement{
				Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ «degree».carrier",
				},
				Conclusion: "«pad»(U, n, «coordinate»(n, γ)) = γ",
			},
			Derive(func(c *Argument) {
				gamma := c.FixAs[Cochain]("γ")
				in := c.Assume()
				padding := c.Have(
					"the cochain is zero outside degree n",
					"∀m:num. m≠n ⇒ γ(m)=«godementTerm»(m,U).zero",
					By(in, carrier.At(gamma)))
				c.Show(
					"the padded evaluation and the cochain agree in all degrees",
					Funext(),
					Derive(func(d *Argument) {
						m := d.FixAs[Nat]("m")
						d.Cases(d.Term("m = n"))
						d.When(
							"on degree n both sides are the nth coordinate",
							func(e *Argument, at Fact) {
								e.Show(
									"apply the equality of the indices",
									CondRewrite(),
									By(at))
							})
						d.Otherwise(
							"outside degree n both sides are zero",
							func(e *Argument, off Fact) {
								e.Show(
									"use the cochain's required padding",
									CondRewrite(),
									By(off, padding.At(m)))
							})
					}))
			}))
		inject := b.Have(
			"the left inverse makes evaluation injective on the cochains",
			"injective_on(«degree».carrier, «coordinate»(n))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				u := c.FixAs[Cochain]("u")
				v := c.FixAs[Cochain]("v")
				args := c.Conjuncts(
					c.Assume(),
					"u is a degree n cochain",
					"v is a degree n cochain",
					"the active coordinates are equal")
				padded := c.Have(
					"the padded active coordinates agree",
					"«pad»(U,n,u(n))=«pad»(U,n,v(n))",
					args[2].CongrArg(pad),
					Basic())
				c.Show(
					"both cochains are recovered from their active coordinates",
					By(args[0], args[1], left.At(u), left.At(v), padded))
			}))
		cochainCarrier := b.TermAs[Set[Cochain]]("«degree».carrier")
		termCarrier := b.TermAs[Set[Class]]("«godementTerm»(n,U).carrier")
		image := b.TermAs[Set[Class]]("image(«coordinate»(n),«degree».carrier)")
		into := b.Have(
			"the projection image lies in the term carrier",
			"image(«coordinate»(n),«degree».carrier)⊆«godementTerm»(n,U).carrier",
			By(
				module_homomorphism.HomIn.Read(projectLinear),
				set_image.ImageSubsetIff.At(project, cochainCarrier, termCarrier)))
		lifts := b.Have(
			"a term section lies in the projection image",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "s ∈ image(«coordinate»(n), «degree».carrier)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[Class]("s")
				section := c.Assume()
				supported := c.Have(
					"the padded term belongs to the degree carrier",
					"«pad»(U,n,s)∈«degree».carrier",
					By(section, right.At(s)))
				c.Show(
					"the padded term witnesses image membership",
					By(
						supported,
						zeroPad.At(s),
						set_image.FunInImage.At(project, cochainCarrier, c.TermAs[Cochain]("«pad»(U,n,s)"))))
			}))
		backInto := b.Have(
			"the term carrier lies in the projection image",
			"«godementTerm»(n,U).carrier⊆image(«coordinate»(n),«degree».carrier)",
			By(lifts, set_basic.SubsetDef.At(termCarrier, image)))
		onto := b.Have(
			"the right inverse makes evaluation onto the term carrier",
			"image(«coordinate»(n), «degree».carrier) = «godementTerm»(n,U).carrier",
			By(into, backInto, set_order.SubsetAntisym.At(image, termCarrier)))
		iso := b.Have(
			"the projection identifies the cochain and section modules",
			"module_isomorphism(R, «degree», «godementTerm»(n, U), «coordinate»(n))",
			By(projectLinear, inject, onto, module_homomorphism.ModuleIsomorphismDef))
		back := b.Have(
			"the inverse selection is an isomorphism in the reverse direction",
			"module_isomorphism(R, "+
				"    «godementTerm»(n, U), "+
				"    «degree», "+
				"    inverse_on(«degree».carrier, «coordinate»(n)))",
			By(iso, At(module_homomorphism.IsomorphismInverse, R, cochains, sections, project)))
		matches := b.Have(
			"the inverse selection agrees with padding on the term carrier",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "«pad»(U, n, s) = inverse_on(«degree».carrier, «coordinate»(n), s)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[Class]("s")
				in := c.Assume()
				data := c.Conjuncts(
					GroupPremises(in, right.At(s)),
					"the padded section is a supported cochain",
					"evaluation reads the padded section")
				inverse := c.Have(
					"the inverse returns the padded cochain from its active coordinate",
					"inverse_on(«degree».carrier,«coordinate»(n),«pad»(U,n,s)(n))=«pad»(U,n,s)",
					By(
						inject,
						data[0],
						functions.InverseOnLeft.At(cochainCarrier, project, c.TermAs[Cochain]("«pad»(U,n,s)"))))
				c.Show(
					"the left inverse takes the projected padded term back to the padded term",
					By(data[1], inverse))
			}))
		backLater := b.TermAs[Fun[Class, Cochain]]("inverse_on(«degree».carrier, «coordinate»(n))")
		b.Show(
			"both coordinate identification and padding are isomorphisms",
			By(
				iso,
				back,
				matches,
				At(module_homomorphism.IsomorphismCongruence, R, sections, cochains, backLater, pad)))
	}),
})}
