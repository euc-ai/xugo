// sheaf_complexes.go — sheaves of cochain complexes on a site and their
// maps, a map of them from cochain maps over each object that commute with
// the restrictions, and a resolution of a sheaf of modules by a sheaf of
// cochain complexes.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteSheafComplexDef — `site_sheaf_complex(R, C, J, E, r)`: E, with the
// restriction r(j) in each degree, is a sheaf of cochain complexes on the
// site.
var SiteSheafComplexDef = siteSheafComplexDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteSheafComplexDef",
	Key:     "prop_fa414ab31fbad007",
	Const:   "site_sheaf_complex",
	Subject: "E",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → complex_ops(B, H)) → " +
		"(num → M → H → H) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"    site_sheaf_complex(R, C, J, E, r) ⇔ " +
			"    (∀W:A. W ∈ C.objects ⇒ cochain_complex(R, E(W))) ∧ " +
			"    (∀j:num. module_site_sheaf(R, C, J, «complexTerm»(j), r(j))) ∧ " +
			"    (∀j:num. " +
			"        site_sheaf_map(R, " +
			"            C, " +
			"            «complexTerm»(j), " +
			"            r(j), " +
			"            «complexTerm»(j + 1), " +
			"            r(j + 1), " +
			"            λW:A. E(W).d(j)))",
	},
	Deps: []registry.EntryLike{ModuleSiteSheafDef, SiteSheafMapDef},
	Reading: "A sheaf of cochain complexes: over each object E(W) is a cochain " +
		"complex, its degree-j sheaf is λW. complex_module(E(W), j) with restriction r(j), " +
		"and its differentials are maps of sheaves. Each complex_module(E(W), j) is a " +
		"module and each E(W).d(j) is linear by the first conjunct, and again by the other " +
		"two. All degrees and objects share the host type H, and no exactness is asked.",
})}

// SheafComplexCochainComplex — over each object a sheaf of cochain complexes is a
// cochain complex.
var SheafComplexCochainComplex = sheafComplexCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexCochainComplex",
	Key:  "prop_fd6323c073d0e602",
	Build: SiteSheafComplexDef.Axiom(Statement{
		Binders:    "∀W:A.",
		Hypotheses: []string{"W ∈ C.objects"},
		Conclusion: "cochain_complex(R, E(W))",
	}),
})}

// SheafComplexTermSheaf — each degree of a sheaf of cochain complexes is a
// sheaf of modules under its restriction.
var SheafComplexTermSheaf = sheafComplexTermSheafThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexTermSheaf",
	Key:  "prop_88c4c1fe54e8c32c",
	Build: SiteSheafComplexDef.Axiom(Statement{
		Binders:    "∀j:num.",
		Conclusion: "module_site_sheaf(R, C, J, «complexTerm»(j), r(j))",
	}),
})}

// SheafComplexDifferentialMap — the differential of a sheaf of cochain
// complexes in each degree is a map of sheaves.
var SheafComplexDifferentialMap = sheafComplexDifferentialMapThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexDifferentialMap",
	Key:  "prop_cba4cfa0d2150449",
	Build: SiteSheafComplexDef.Axiom(Statement{
		Binders: "∀j:num.",
		Conclusion: "site_sheaf_map(R, " +
			"    C, " +
			"    «complexTerm»(j), " +
			"    r(j), " +
			"    «complexTerm»(j + 1), " +
			"    r(j + 1), " +
			"    λW:A. E(W).d(j))",
	}),
})}

// SheafComplexRestrictionCochainMap combines the term restrictions of a
// sheaf of cochain complexes into the restriction map of its sections.
var SheafComplexRestrictionCochainMap = sheafComplexRestrictionCochainMapThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexRestrictionCochainMap",
	Key:  "prop_d1f06dd801d39dc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀g:M.",
		Hypotheses: []string{
			"site_sheaf_complex(R, C, J, E, r)",
			"g ∈ C.morphisms",
		},
		Conclusion: "cochain_map(R, E(C.target(g)), E(C.source(g)), λj:num. r(j, g))",
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
			E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], g *Expr[M], complex, arrow Fact,
		) {
			U, V := b.TermAs[A]("C.target(g)"), b.TermAs[A]("C.source(g)")
			homs := b.Have(
				"every term restriction is linear",
				"∀n:num. "+
					"    module_homomorphism(R, «complexTerm»(n, C.target(g)), «complexTerm»(n, C.source(g)), r(n, g))",
				Derive(func(d *Argument) {
					n := d.FixAs[Nat]("n")
					term := d.Have(
						"the term is a sheaf of modules",
						"module_site_sheaf(R, C, J, «complexTerm»(n), r(n))",
						By(SheafComplexTermSheaf.Read(complex).AsFact().At(n)))
					presheaf := d.Have(
						"the term sheaf is a module presheaf",
						"module_site_presheaf(R, C, «complexTerm»(n), r(n))",
						By(ModuleSheafPresheaf.Read(term)))
					d.Show(
						"the term is a presheaf, so restriction is linear",
						By(arrow, ModulePresheafLinear.Read(presheaf).AsFact().At(g)))
				}))
			squares := b.Have(
				"the restrictions commute with the differentials",
				Statement{
					Binders:    "∀n:num. ∀u:H.",
					Hypotheses: []string{"u ∈ E(C.target(g)).terms(n)"},
					Conclusion: "r(n + 1, g, E(C.target(g)).d(n, u)) = E(C.source(g)).d(n, r(n, g, u))",
				},
				Derive(func(d *Argument) {
					n := d.FixAs[Nat]("n")
					u := d.FixAs[H]("u")
					supported := d.Assume()
					section := d.Have(
						"the vector is a section of the term sheaf",
						"u ∈ «complexTerm»(n, C.target(g)).carrier",
						By(supported, chain_complex.ComplexModuleDef.At(E.Apply(U), n), module_record.ModCarrierDef))
					diff := d.Have(
						"the differential is a map of term sheaves",
						"site_sheaf_map(R, C, «complexTerm»(n), r(n), «complexTerm»(n + 1), r(n + 1), λW:A. E(W).d(n))",
						By(SheafComplexDifferentialMap.Read(complex).AsFact().At(n)))
					d.Show(
						"the differential is a map of sheaves",
						By(arrow, section, SheafMapNatural.Read(diff).AsFact().At(g, u)))
				}))
			b.Show(
				"the linear term restrictions form the cochain map",
				By(
					homs,
					squares,
					cochain_complex.CochainMapDef.At(
						R, E.Apply(U), E.Apply(V), b.TermAs[Fun2[Nat, H, H]]("λj:num. r(j, g)"))))
		}),
})}

// SiteSheafComplexMapDef — `site_sheaf_complex_map(R, C, E, r, E', r', e)`:
// e is a map from the sheaf of cochain complexes E, with restrictions r, to
// E', with restrictions r'.
var SiteSheafComplexMapDef = siteSheafComplexMapDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteSheafComplexMapDef",
	Key:     "prop_a7abbb6cb35c1a5b",
	Const:   "site_sheaf_complex_map",
	Subject: "e",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → complex_ops(B, H)) → " +
		"(num → M → H → H) → " +
		"(A → complex_ops(B, N)) → " +
		"(num → M → N → N) → " +
		"(num → A → H → N) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀E':(A → complex_ops(B, N)). " +
			"∀r':(num → M → N → N). " +
			"∀e:(num → A → H → N). " +
			"    site_sheaf_complex_map(R, C, E, r, E', r', e) ⇔ " +
			"    (∀j:num. site_sheaf_map(R, C, «complexTerm»(j), r(j), «complexTerm'»(j), r'(j), e(j))) ∧ " +
			"    (∀W:A. W ∈ C.objects ⇒ cochain_map(R, E(W), E'(W), λj:num. e(j, W)))",
	},
	Deps: []registry.EntryLike{SiteSheafMapDef},
	Reading: "In each degree e(j) is a map of the degree-j sheaves, and over each " +
		"object the e(j, W) are a cochain map of the complexes of sections; each e(j, W) " +
		"is linear by either conjunct. Neither E nor E' is asked to be a sheaf of cochain " +
		"complexes, so it is the notion of a map for presheaves of complexes as well.",
})}

// SheafComplexMapTermMap — in each degree a map of sheaves of cochain
// complexes is a map of sheaves.
var SheafComplexMapTermMap = sheafComplexMapTermMapThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexMapTermMap",
	Key:  "prop_c87eb5fea38b6171",
	Build: SiteSheafComplexMapDef.Axiom(Statement{
		Binders:    "∀j:num.",
		Conclusion: "site_sheaf_map(R, C, «complexTerm»(j), r(j), «complexTerm'»(j), r'(j), e(j))",
	}),
})}

// SheafComplexMapCochainMap — over each object a map of sheaves of cochain
// complexes is a cochain map.
var SheafComplexMapCochainMap = sheafComplexMapCochainMapThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexMapCochainMap",
	Key:  "prop_dea3df0a6bd9f522",
	Build: SiteSheafComplexMapDef.Axiom(Statement{
		Binders:    "∀W:A.",
		Hypotheses: []string{"W ∈ C.objects"},
		Conclusion: "cochain_map(R, E(W), E'(W), λj:num. e(j, W))",
	}),
})}

// SheafComplexMapOfCochainMaps — maps e(j, W) from the complexes E(W) to the
// complexes E'(W) that are a cochain map over each object W and commute with
// the restrictions are a map of sheaves of cochain complexes. Neither E nor
// E' is asked to be a sheaf of complexes.
var SheafComplexMapOfCochainMaps = sheafComplexMapOfCochainMapsThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexMapOfCochainMaps",
	Key:  "prop_2380dabc6944c68c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀E':(A → complex_ops(B, N)). " +
			"∀r':(num → M → N → N). " +
			"∀e:(num → A → H → N).",
		Hypotheses: []string{
			"∀W:A. W ∈ C.objects ⇒ cochain_map(R, E(W), E'(W), λj:num. e(j, W))",
			"∀j:num. ∀f:M. ∀v:H. " +
				"    f ∈ C.morphisms ∧ v ∈ E(C.target(f)).terms(j) ⇒ " +
				"    e(j, C.source(f), r(j, f, v)) = r'(j, f, e(j, C.target(f), v))",
		},
		Conclusion: "site_sheaf_complex_map(R, C, E, r, E', r', e)",
	}, func(
		a *Argument,
		_ *Expr[RingOps[B]],
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[Fun[A, ComplexOps[B, H]]],
		_ *Expr[Fun3[Nat, M, H, H]],
		_ *Expr[Fun[A, ComplexOps[B, N]]],
		_ *Expr[Fun3[Nat, M, N, N]],
		_ *Expr[Fun3[Nat, A, H, N]],
		cochainMaps, natural Fact,
	) {
		a.Show(
			"e is a map of sheaves of cochain complexes",
			SiteSheafComplexMapDef.Intro(
				Case(
					"in each degree e(j) is a map of the degree-j sheaves",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Show(
							"e(j) is a map of sheaves",
							SiteSheafMapDef.Intro(
								Case(
									"over each object e(j, W) is linear, a cochain map being linear in each degree",
									By(cochainMaps, cochain_complex.CochainMapHom)),
								Case(
									"e(j) commutes with the restrictions, the degree-j sections over W being E(W).terms(j)",
									By(natural, chain_complex.ComplexModuleDef))))
					})),
				Case(
					"over each object the e(j, W) are a cochain map",
					By(cochainMaps))))
	}),
})}

// SiteResolutionDef — `site_resolution(R, C, J, F, res, E, r, ε)`: the sheaf
// of cochain complexes E, with restrictions r(j) in each degree and the
// augmentation ε, is a resolution of F.
var SiteResolutionDef = siteResolutionDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteResolutionDef",
	Key:     "prop_d5ab9e3a7b477c37",
	Const:   "site_resolution",
	Subject: "E",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"(A → complex_ops(B, H)) → " +
		"(num → M → H → H) → " +
		"(A → D → H) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"    site_resolution(R, C, J, F, res, E, r, ε) ⇔ " +
			"    site_sheaf_complex(R, C, J, E, r) ∧ " +
			"    site_sheaf_isomorphism(R, C, F, res, «resCycles»(0), r(0), ε) ∧ " +
			"    (∀j:num. ∀W:A. ∀s:H. " +
			"        W ∈ C.objects ∧ s ∈ cocycles(E(W), j + 1) ⇒ " +
			"        ∃S:set(M). " +
			"            S ∈ J(W) ∧ " +
			"            (∀f:M. " +
			"                f ∈ S ⇒ " +
			"                ∃v:H. v ∈ E(C.source(f)).terms(j) ∧ E(C.source(f)).d(j, v) = r(j + 1, f, s)))",
	},
	Deps: []registry.EntryLike{SiteSheafComplexDef, SiteSheafIsomorphismDef},
	Reading: "E with restrictions r and augmentation ε is a resolution of F: a sheaf of " +
		"cochain complexes, with ε an isomorphism of F onto the sheaf of 0-cocycles, which is " +
		"exactness in degree 0, and exact locally in positive degrees: a (j + 1)-cocycle over W is " +
		"a coboundary on the members of a covering family of W, which may depend on the cocycle. " +
		"That F is a sheaf is not part of it, nor even that it is a presheaf of modules: each F(U) " +
		"is a module only as the source of the linear map ε(U). No term is asked to be acyclic.",
})}

// ResolutionComplex — a resolution is a sheaf of cochain complexes.
var ResolutionComplex = resolutionComplexThm{family.Add(registry.ProofEntry{
	Name:  "ResolutionComplex",
	Key:   "prop_b227f98c5898e650",
	Build: SiteResolutionDef.Axiom("site_sheaf_complex(R, C, J, E, r)"),
})}

// ResolutionAugmentation — the augmentation is an isomorphism of the
// resolved sheaf onto the sheaf of 0-cocycles.
var ResolutionAugmentation = resolutionAugmentationThm{family.Add(registry.ProofEntry{
	Name:  "ResolutionAugmentation",
	Key:   "prop_40fa0d2bb2e9543a",
	Build: SiteResolutionDef.Axiom("site_sheaf_isomorphism(R, C, F, res, «resCycles»(0), r(0), ε)"),
})}

// ResolutionLocallyExact — a cocycle of positive degree over an object is a
// coboundary on the members of a covering family of it.
var ResolutionLocallyExact = resolutionLocallyExactThm{family.Add(registry.ProofEntry{
	Name: "ResolutionLocallyExact",
	Key:  "prop_21aa4e1ad7d28c98",
	Build: SiteResolutionDef.Axiom(Statement{
		Binders:    "∀j:num. ∀W:A. ∀s:H.",
		Hypotheses: []string{"W ∈ C.objects", "s ∈ cocycles(E(W), j + 1)"},
		Conclusion: "∃S:set(M). " +
			"    S ∈ J(W) ∧ " +
			"    (∀f:M. f ∈ S ⇒ ∃v:H. v ∈ E(C.source(f)).terms(j) ∧ E(C.source(f)).d(j, v) = r(j + 1, f, s))",
	}),
})}

// SiteLocallyExactDef — `site_locally_exact(C, J, E, r)`: the sheaf of cochain
// complexes E, with restrictions r, is exact locally in positive degrees.
var SiteLocallyExactDef = siteLocallyExactDefThm{family.Define(registry.DefEntry{
	Name:  "SiteLocallyExactDef",
	Key:   "prop_669f5010a9a3cb3d",
	Const: "site_locally_exact",
	Type: "category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → complex_ops(B, H)) → " +
		"(num → M → H → H) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀J:(A → set(set(M))). ∀E:(A → complex_ops(B, H)). ∀r:(num → M → H → H). " +
			"    site_locally_exact(C, J, E, r) ⇔ " +
			"    (∀j:num. ∀W:A. ∀s:H. " +
			"        W ∈ C.objects ∧ s ∈ cocycles(E(W), j + 1) ⇒ " +
			"        ∃S:set(M). " +
			"            S ∈ J(W) ∧ " +
			"            (∀f:M. " +
			"                f ∈ S ⇒ " +
			"                ∃v:H. v ∈ E(C.source(f)).terms(j) ∧ E(C.source(f)).d(j, v) = r(j + 1, f, s)))",
	},
	Reading: "Every cocycle of positive degree over an object W is a coboundary on the " +
		"members of a covering family of W, which may depend on the cocycle: the third clause of a " +
		"resolution. Nothing asks E to be a sheaf, nor the complexes to be exact over any one object.",
})}

// SiteResolutionLocallyExact — a resolution is a sheaf of cochain complexes,
// with the augmentation an isomorphism onto the 0-cocycles, that is exact
// locally in positive degrees: the third clause of the definition is
// site_locally_exact.
var SiteResolutionLocallyExact = siteResolutionLocallyExactThm{family.Add(registry.ProofEntry{
	Name: "SiteResolutionLocallyExact",
	Key:  "prop_b027874a2230b9f7",
	Build: family.Theorem("∀R:ring_ops(B). "+
		"∀C:category_ops(A, M). "+
		"∀J:(A → set(set(M))). "+
		"∀F:(A → module_ops(B, D)). "+
		"∀res:(M → D → D). "+
		"∀E:(A → complex_ops(B, H)). "+
		"∀r:(num → M → H → H). "+
		"∀ε:(A → D → H). "+
		"    site_resolution(R, C, J, F, res, E, r, ε) ⇔ "+
		"    site_sheaf_complex(R, C, J, E, r) ∧ "+
		"    site_sheaf_isomorphism(R, C, F, res, «resCycles»(0), r(0), ε) ∧ "+
		"    site_locally_exact(C, J, E, r)",
		func(a *Argument) {
			a.Show(
				"the third clause of a resolution is the unfolded predicate",
				Simp(Fwd(SiteResolutionDef), Fwd(SiteLocallyExactDef)),
				Basic())
		}),
})}
