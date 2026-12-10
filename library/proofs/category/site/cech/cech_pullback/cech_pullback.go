// cech_pullback.go — the Čech cochains of a presheaf of modules G on a
// second category D, on the image of a family S under a functor Θ,
// pulled back to cochains on S of the presheaf U ↦ G(Θ(U)): a map of
// Čech complexes.

package cech_pullback

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// imageTuple is the host type of the tuples of the second category.
type imageTuple = Prod[Nat, Fun[Nat, Prod[N, N]]]

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// cechPullbackAt — at a tuple of S the pullback of a cochain on the image
// family reads the cochain at the image tuple.
var cechPullbackAt = cechPullbackAtThm{family.Add(registry.ProofEntry{
	Name: "cechPullbackAt",
	Key:  "prop_640e55bd2586213f",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀S:set(M). " +
			"∀p:num. " +
			"∀β:(prod(num, num → prod(N, N)) → E). " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"t ∈ overlap_tuples(C, S, p)",
		},
		Conclusion: "site_cech_pullback(C, Θ, G, S, β, t) = β(overlap_image(Θ, t))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		S *Expr[Set[M]],
		p *Expr[Nat],
		β *Arrow[imageTuple, E],
		t *Expr[overlapTuple],
		tuple Fact,
	) {
		degree := a.Have(
			"the tuple records its degree",
			"fst(t) = p",
			BySets(tuple, cech_complex.OverlapTuplesDef.At(C, S, p)))
		a.Show(
			"at a tuple the pullback reads the cochain at the image tuple",
			Simp(Fwd(SiteCechPullbackDef), Fwd(degree), Fwd(tuple)),
			Basic())
	}),
})}

// cechPullbackTerms — the pullback along a functor Θ of a cochain of
// degree n on the image of S is a cochain of degree n on S of the
// pulled-back presheaf: at a tuple it is the value at the image tuple, a
// section over the image of the tuple's object (FunctorOverlapTuples);
// off the tuples of degree n it is the coordinate zero, the image of a
// tuple of another degree being a tuple of that degree; and it commutes
// with pulling a tuple back, Θ commuting with pulling back
// (OverlapImagePull).
var cechPullbackTerms = cechPullbackTermsThm{family.Add(registry.ProofEntry{
	Name: "cechPullbackTerms",
	Key:  "prop_9618f9c1c240d01f",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(N, N)) → E).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"S ⊆ C.morphisms",
			"α ∈ site_cech_terms(D, G, res, image(Θ.map, S), n)",
		},
		Conclusion: "«cech pullback»(α) ∈ «pulled terms»(n)",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		res *Arrow2[N, E, E],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α *Arrow[imageTuple, E],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"Θ is a functor",
			"S consists of morphisms",
			"α is a cochain of degree n on the image family")
		cochain := a.Conjuncts(
			a.Simplified(assumptions[2], Fwd(cech_complex.InSiteCechTerms)),
			"α takes a section over each image tuple",
			"α is the coordinate zero off them",
			"α commutes with pulling back")
		images := a.TermAs[Set[N]]("image(Θ.map, S)")
		imageTuples := a.Have(
			"the image of a tuple of S is a tuple of the image family over the image of its object",
			Statement{
				Binders:    "∀p:num. ∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ overlap_tuples(C, S, p)"},
				Conclusion: "overlap_image(Θ, t) ∈ overlap_tuples(D, image(Θ.map, S), p) ∧ " +
					"overlap_source(D, overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
			},
			By(assumptions[0], assumptions[1], At(cech_complex.FunctorOverlapTuples, C, D, Θ, S)))
		onTuple := a.Have(
			"at a tuple of degree n the pullback is a section over the image of its object",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "«cech pullback»(α, t) ∈ G(Θ.obj(overlap_source(C, t))).carrier",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				b.Show(
					"the image tuple is a tuple of degree n over the image of the tuple's object",
					By(
						b.Assume(),
						cechPullbackAt.At(C, Θ, G, S, n, α, t),
						imageTuples.At(n, t),
						cochain[0].At(b.TermAs[imageTuple]("overlap_image(Θ, t)"))))
			}))
		offTuple := a.Have(
			"off the tuples of degree n the pullback is the coordinate zero",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∉ overlap_tuples(C, S, n)",
				},
				Conclusion: "«cech pullback»(α, t) = G(Θ.obj(overlap_source(C, t))).zero",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				off := b.Assume()
				b.Cases(b.Term("t ∈ overlap_tuples(C, S, fst(t))"))
				b.When(
					"a tuple of another degree",
					func(c *Argument, active Fact) {
						p := c.TermAs[Nat]("fst(t)")
						image := c.TermAs[imageTuple]("overlap_image(Θ, t)")
						c.Show(
							"its image is a tuple of that other degree, where α is zero",
							By(
								off,
								active,
								cechPullbackAt.At(C, Θ, G, S, p, α, t),
								imageTuples.At(p, t),
								cech_complex.InOverlapTuples.At(D, images, n, image),
								cech_complex.InOverlapTuples.At(D, images, p, image),
								cochain[1].At(image)))
					})
				b.Otherwise(
					"not a tuple of its own degree",
					func(c *Argument, inactive Fact) {
						c.Show(
							"the pullback takes the zero over the image of the object",
							Simp(Fwd(SiteCechPullbackDef), Fwd(inactive)),
							Basic())
					})
			}))
		natural := a.Have(
			"the pullback commutes with pulling a tuple back",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"h ∈ C.morphisms",
					"C.target(h) = overlap_source(C, t)",
				},
				Conclusion: "«cech pullback»(α, overlap_pull(C, t, h)) = res(Θ.map(h), «cech pullback»(α, t))",
			},
			Derive(func(b *Argument) {
				t, h := b.FixAs[overlapTuple]("t"), b.FixAs[M]("h")
				pulled := b.TermAs[overlapTuple]("overlap_pull(C, t, h)")
				b.Show(
					"Θ carries the pulled tuple to the image tuple pulled back along Θ(h)",
					By(
						b.Assume(),
						assumptions[0],
						assumptions[1],
						category.FunctorSourceCategory.Read(assumptions[0]),
						category.FunctorMapEnds.Read(assumptions[0]).AsFact().At(h),
						cech_complex.OverlapPullTuple.At(C, S, n, t, h),
						cechPullbackAt.At(C, Θ, G, S, n, α, t),
						cechPullbackAt.At(C, Θ, G, S, n, α, pulled),
						cech_complex.OverlapImagePull.At(C, D, Θ, S, n, t, h),
						imageTuples.At(n, t),
						cochain[2].At(b.TermAs[imageTuple]("overlap_image(Θ, t)"), b.TermAs[N]("Θ.map(h)"))))
			}))
		a.Show(
			"the three laws of a cochain of degree n",
			By(
				onTuple,
				offTuple,
				natural,
				cech_complex.InSiteCechTerms.At(
					C,
					a.TermAs[Fun[A, ModuleOps[H, E]]]("«pulled presheaf»"),
					a.TermAs[Fun2[M, E, E]]("«pulled restriction»"),
					S,
					n,
					a.TermAs[Fun[overlapTuple, E]]("«cech pullback»(α)"))))
	}),
})}

// CechPullbackCochainMap — pulling Čech cochains back along a functor Θ
// from C to D is a map of complexes, from the Čech complex of a presheaf
// of modules G on D on the image of a family S to the Čech complex on S
// of G pulled back along Θ (site.ModulePresheafPullback). At a tuple the
// pullback reads the cochain at the image tuple, which lives over the
// image of the tuple's object (FunctorOverlapTuples); Θ commutes with
// pulling a tuple back (OverlapImagePull), so the pullback is a cochain,
// with each coordinate operation, so it is linear, and with deleting an
// entry (OverlapImageDelete), so it commutes with the alternating face
// sums.
var CechPullbackCochainMap = cechPullbackCochainMapThm{family.Add(registry.ProofEntry{
	Name: "CechPullbackCochainMap",
	Key:  "prop_eb2573ef868fb4a0",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(H). " +
			"∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"module_site_presheaf(R, D, G, res)",
			"S ⊆ C.morphisms",
		},
		Conclusion: "cochain_map(R, «image cech», «pulled cech», λn:num. «cech pullback»)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		linear := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(H). " +
				"∀C:category_ops(A, M). " +
				"∀D:category_ops(B, N). " +
				"∀Θ:functor_ops(A, M, B, N). " +
				"∀G:(B → module_ops(H, E)). " +
				"∀res:(N → E → E). " +
				"∀S:set(M). " +
				"∀n:num.",
			Hypotheses: []string{
				"functor(C, D, Θ)",
				"module_site_presheaf(R, D, G, res)",
				"S ⊆ C.morphisms",
				"image(Θ.map, S) ⊆ D.morphisms",
			},
			Conclusion: "module_homomorphism(R, " +
				"    complex_module(«image cech», n), " +
				"    complex_module(«pulled cech», n), " +
				"    «cech pullback»)",
		}, func(
			a *Argument,
			R *Expr[RingOps[H]],
			C *Expr[CategoryOps[A, M]],
			D *Expr[CategoryOps[B, N]],
			Θ *Expr[FunctorOps[A, M, B, N]],
			G *Arrow[B, ModuleOps[H, E]],
			res *Arrow2[N, E, E],
			S *Expr[Set[M]],
			n *Expr[Nat],
			given Fact,
		) {
			assumptions := a.Conjuncts(
				given,
				"Θ is a functor",
				"G is a presheaf of modules on D",
				"S consists of morphisms",
				"the image family consists of morphisms")
			images := a.TermAs[Set[N]]("image(Θ.map, S)")
			pulled := a.TermAs[Fun[A, ModuleOps[H, E]]]("«pulled presheaf»")
			pulledRes := a.TermAs[Fun2[M, E, E]]("«pulled restriction»")
			sourceOps := cech_complex.CechDegreeOperations.At(R, D, G, res, images, n)
			targetOps := cech_complex.CechDegreeOperations.At(R, C, pulled, pulledRes, S, n)
			source := a.Have(
				"the cochains of degree n on the image family form a module",
				"module_on(R, complex_module(«image cech», n))",
				By(assumptions[1], assumptions[3], cech_complex.CechDegreeModuleOn.At(R, D, G, res, images, n)))
			target := a.Have(
				"the cochains of degree n of the pulled-back presheaf form a module",
				"module_on(R, complex_module(«pulled cech», n))",
				By(
					assumptions[0],
					assumptions[1],
					assumptions[2],
					site.ModulePresheafPullback.At(R, C, D, Θ, G, res),
					cech_complex.CechDegreeModuleOn.At(R, C, pulled, pulledRes, S, n)))
			on := a.Have(
				"the pullback carries cochains of degree n to cochains of degree n",
				Statement{
					Binders: "∀α:(prod(num, num → prod(N, N)) → E).",
					Hypotheses: []string{
						"α ∈ complex_module(«image cech», n).carrier",
					},
					Conclusion: "«cech pullback»(α) ∈ complex_module(«pulled cech», n).carrier",
				},
				Derive(func(b *Argument) {
					α := b.FixAs[Fun[imageTuple, E]]("α")
					b.Show(
						"a cochain on the image family pulls back to a cochain on S",
						By(
							b.Assume(),
							assumptions[0],
							assumptions[2],
							sourceOps,
							targetOps,
							cechPullbackTerms.At(C, D, Θ, G, res, S, n, α)))
				}))
			a.Do(Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)), SplitConjAll(
				Case(
					"the cochains on the image family form a module",
					By(source)),
				Case(
					"the cochains of the pulled-back presheaf form a module",
					By(target)),
				Case(
					"cochains pull back to cochains",
					By(on)),
				Case(
					"the pullback preserves sums",
					Derive(func(b *Argument) {
						α, β := b.FixAs[Fun[imageTuple, E]]("α"), b.FixAs[Fun[imageTuple, E]]("β")
						in := b.Assume()
						αPulled := b.TermAs[Fun[overlapTuple, E]]("«cech pullback»(α)")
						βPulled := b.TermAs[Fun[overlapTuple, E]]("«cech pullback»(β)")
						sum := b.TermAs[Fun[imageTuple, E]]("complex_module(«image cech», n).add(α, β)")
						left := b.TermAs[Fun[overlapTuple, E]]("«cech pullback»(complex_module(«image cech», n).add(α, β))")
						right := b.TermAs[Fun[overlapTuple, E]](
							"complex_module(«pulled cech», n).add(«cech pullback»(α), «cech pullback»(β))")
						leftMember := b.Have(
							"the pullback of the sum is a cochain of degree n",
							"«cech pullback»(complex_module(«image cech», n).add(α, β)) ∈ «pulled terms»(n)",
							By(in, group.MulIn.Read(module.AddGroupOn.Read(source)).AsFact().At(α, β), on.At(sum), targetOps))
						rightMember := b.Have(
							"the sum of the pullbacks is a cochain of degree n",
							"complex_module(«pulled cech», n).add(«cech pullback»(α), «cech pullback»(β)) ∈ «pulled terms»(n)",
							By(
								in,
								on.At(α),
								on.At(β),
								group.MulIn.Read(module.AddGroupOn.Read(target)).AsFact().At(αPulled, βPulled),
								targetOps))
						b.Do(Funext(), Derive(func(c *Argument) {
							t := c.FixAs[overlapTuple]("t")
							c.Cases(c.Term("t ∈ overlap_tuples(C, S, n)"))
							c.When(
								"a tuple of degree n",
								func(d *Argument, valid Fact) {
									d.Show(
										"both sides add the values of α and β at the image tuple",
										By(
											valid,
											assumptions[0],
											assumptions[2],
											sourceOps,
											targetOps,
											cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, n, t),
											cechPullbackAt.At(C, Θ, G, S, n, sum, t),
											cechPullbackAt.At(C, Θ, G, S, n, α, t),
											cechPullbackAt.At(C, Θ, G, S, n, β, t)))
								})
							c.Otherwise(
								"off the tuples of degree n",
								func(d *Argument, off Fact) {
									d.Show(
										"both sides are the coordinate zero",
										By(
											off,
											leftMember,
											rightMember,
											cech_complex.InSiteCechTerms.At(C, pulled, pulledRes, S, n, left),
											cech_complex.InSiteCechTerms.At(C, pulled, pulledRes, S, n, right)))
								})
						}))
					})),
				Case(
					"the pullback preserves scalar multiples",
					Derive(func(b *Argument) {
						r, α := b.FixAs[H]("r"), b.FixAs[Fun[imageTuple, E]]("α")
						in := b.Assume()
						αPulled := b.TermAs[Fun[overlapTuple, E]]("«cech pullback»(α)")
						scaled := b.TermAs[Fun[imageTuple, E]]("complex_module(«image cech», n).smul(r, α)")
						left := b.TermAs[Fun[overlapTuple, E]](
							"«cech pullback»(complex_module(«image cech», n).smul(r, α))")
						right := b.TermAs[Fun[overlapTuple, E]](
							"complex_module(«pulled cech», n).smul(r, «cech pullback»(α))")
						leftMember := b.Have(
							"the pullback of the multiple is a cochain of degree n",
							"«cech pullback»(complex_module(«image cech», n).smul(r, α)) ∈ «pulled terms»(n)",
							By(in, module.SmulIn.Read(source).AsFact().At(r, α), on.At(scaled), targetOps))
						rightMember := b.Have(
							"the multiple of the pullback is a cochain of degree n",
							"complex_module(«pulled cech», n).smul(r, «cech pullback»(α)) ∈ «pulled terms»(n)",
							By(in, on.At(α), module.SmulIn.Read(target).AsFact().At(r, αPulled), targetOps))
						b.Do(Funext(), Derive(func(c *Argument) {
							t := c.FixAs[overlapTuple]("t")
							c.Cases(c.Term("t ∈ overlap_tuples(C, S, n)"))
							c.When(
								"a tuple of degree n",
								func(d *Argument, valid Fact) {
									d.Show(
										"both sides scale the value of α at the image tuple",
										By(
											valid,
											assumptions[0],
											assumptions[2],
											sourceOps,
											targetOps,
											cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, n, t),
											cechPullbackAt.At(C, Θ, G, S, n, scaled, t),
											cechPullbackAt.At(C, Θ, G, S, n, α, t)))
								})
							c.Otherwise(
								"off the tuples of degree n",
								func(d *Argument, off Fact) {
									d.Show(
										"both sides are the coordinate zero",
										By(
											off,
											leftMember,
											rightMember,
											cech_complex.InSiteCechTerms.At(C, pulled, pulledRes, S, n, left),
											cech_complex.InSiteCechTerms.At(C, pulled, pulledRes, S, n, right)))
								})
						}))
					}))))
		})
		differential := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(H). " +
				"∀C:category_ops(A, M). " +
				"∀D:category_ops(B, N). " +
				"∀Θ:functor_ops(A, M, B, N). " +
				"∀G:(B → module_ops(H, E)). " +
				"∀res:(N → E → E). " +
				"∀S:set(M). " +
				"∀n:num. " +
				"∀α:(prod(num, num → prod(N, N)) → E).",
			Hypotheses: []string{
				"functor(C, D, Θ)",
				"module_site_presheaf(R, D, G, res)",
				"S ⊆ C.morphisms",
				"image(Θ.map, S) ⊆ D.morphisms",
				"α ∈ site_cech_terms(D, G, res, image(Θ.map, S), n)",
			},
			Conclusion: "«cech pullback»(site_cech_differential(R, D, G, image(Θ.map, S), n, α)) = " +
				"site_cech_differential(R, C, «pulled presheaf», S, n, «cech pullback»(α))",
		}, func(
			a *Argument,
			R *Expr[RingOps[H]],
			C *Expr[CategoryOps[A, M]],
			D *Expr[CategoryOps[B, N]],
			Θ *Expr[FunctorOps[A, M, B, N]],
			G *Arrow[B, ModuleOps[H, E]],
			res *Arrow2[N, E, E],
			S *Expr[Set[M]],
			n *Expr[Nat],
			α *Arrow[imageTuple, E],
			given Fact,
		) {
			assumptions := a.Conjuncts(
				given,
				"Θ is a functor",
				"G is a presheaf of modules on D",
				"S consists of morphisms",
				"the image family consists of morphisms",
				"α is a cochain of degree n on the image family")
			images := a.TermAs[Set[N]]("image(Θ.map, S)")
			pulled := a.TermAs[Fun[A, ModuleOps[H, E]]]("«pulled presheaf»")
			pulledRes := a.TermAs[Fun2[M, E, E]]("«pulled restriction»")
			next := a.TermAs[Nat]("n + 1")
			dα := a.TermAs[Fun[imageTuple, E]]("site_cech_differential(R, D, G, image(Θ.map, S), n, α)")
			αPulled := a.TermAs[Fun[overlapTuple, E]]("«cech pullback»(α)")
			left := a.TermAs[Fun[overlapTuple, E]](
				"«cech pullback»(site_cech_differential(R, D, G, image(Θ.map, S), n, α))")
			right := a.TermAs[Fun[overlapTuple, E]](
				"site_cech_differential(R, C, «pulled presheaf», S, n, «cech pullback»(α))")
			pulledCochain := a.Have(
				"the pullback of α is a cochain of degree n",
				"«cech pullback»(α) ∈ «pulled terms»(n)",
				By(assumptions[0], assumptions[2], assumptions[4], cechPullbackTerms.At(C, D, Θ, G, res, S, n, α)))
			leftTerm := a.Have(
				"the pullback of the differential of α is a cochain of degree n + 1",
				"«cech pullback»(site_cech_differential(R, D, G, image(Θ.map, S), n, α)) ∈ «pulled terms»(n + 1)",
				By(
					assumptions[0],
					assumptions[1],
					assumptions[2],
					assumptions[3],
					assumptions[4],
					cech_complex.CechDifferentialCochain.At(R, D, G, res, images, n, α),
					cechPullbackTerms.At(C, D, Θ, G, res, S, next, dα)))
			rightTerm := a.Have(
				"the differential of the pullback of α is a cochain of degree n + 1",
				"site_cech_differential(R, C, «pulled presheaf», S, n, «cech pullback»(α)) ∈ «pulled terms»(n + 1)",
				By(
					assumptions[0],
					assumptions[1],
					assumptions[2],
					pulledCochain,
					site.ModulePresheafPullback.At(R, C, D, Θ, G, res),
					cech_complex.CechDifferentialCochain.At(R, C, pulled, pulledRes, S, n, αPulled)))
			a.Do(Funext(), Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S, n + 1)"))
				b.When(
					"a tuple of degree n + 1",
					func(c *Argument, valid Fact) {
						image := c.Conjuncts(
							GroupPremises(
								valid, assumptions[0], assumptions[2], cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, next, t)),
							"the image tuple is a tuple of degree n + 1 of the image family",
							"it lives over the image of the tuple's object")
						positive := c.Have(
							"the tuple has positive degree",
							"0 < fst(t)",
							ByArith(valid, cech_complex.InOverlapTuples.At(C, S, next, t)))
						faces := c.Have(
							"each face of the tuple pulls back to α at the same face of the image tuple",
							"∀i:num. «cech pullback»(α, overlap_delete(t, i)) = α(overlap_delete(overlap_image(Θ, t), i))",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								face := d.TermAs[overlapTuple]("overlap_delete(t, i)")
								d.Show(
									"a face is a tuple of degree n, and Θ commutes with deleting an entry",
									By(
										valid,
										positive,
										cech_complex.OverlapFaceTuple.At(C, S, n, i, t),
										cechPullbackAt.At(C, Θ, G, S, n, α, face),
										cech_complex.OverlapImageDelete.At(Θ, t, i)))
							}))
						c.Show(
							"both sides are the alternating sum of α over the faces of the image tuple",
							Simp(Fwd(cechPullbackAt)),
							Simp(
								Fwd(cech_complex.SiteCechDifferentialDef),
								Fwd(image[0]),
								Fwd(valid),
								Fwd(faces),
								Fwd(image[1])),
							Basic())
					})
				b.Otherwise(
					"off the tuples of degree n + 1",
					func(c *Argument, off Fact) {
						c.Show(
							"both sides are the coordinate zero",
							By(
								off,
								leftTerm,
								rightTerm,
								cech_complex.InSiteCechTerms.At(C, pulled, pulledRes, S, next, left),
								cech_complex.InSiteCechTerms.At(C, pulled, pulledRes, S, next, right)))
					})
			}))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[H]],
			C *Expr[CategoryOps[A, M]],
			D *Expr[CategoryOps[B, N]],
			Θ *Expr[FunctorOps[A, M, B, N]],
			G *Arrow[B, ModuleOps[H, E]],
			res *Arrow2[N, E, E],
			S *Expr[Set[M]],
			given Fact,
		) {
			assumptions := a.Conjuncts(
				given,
				"Θ is a functor",
				"G is a presheaf of modules on D",
				"S consists of morphisms")
			images := a.Have(
				"the image family consists of morphisms of D",
				"image(Θ.map, S) ⊆ D.morphisms",
				Simp(Fwd(set_image.ImageSubsetIff)),
				By(assumptions[2], set_basic.SubsetDef, category.FunctorMapEnds.Read(assumptions[0])))
			a.Do(Simp(Fwd(cochain_complex.CochainMapDef)), SplitConj(
				Case(
					"in each degree the pullback is linear",
					a.ForEach(func(n *Expr[Nat]) Action {
						return By(given, images, At(linear, R, C, D, Θ, G, res, S, n))
					})),
				Case(
					"the pullback commutes with the differentials",
					Derive(func(b *Argument) {
						n, α := b.FixAs[Nat]("n"), b.FixAs[Fun[imageTuple, E]]("α")
						b.Show(
							"pulling back commutes with the alternating face sums",
							By(b.Assume(), given, images, At(differential, R, C, D, Θ, G, res, S, n, α)))
					}))))
		})
	}),
})}
