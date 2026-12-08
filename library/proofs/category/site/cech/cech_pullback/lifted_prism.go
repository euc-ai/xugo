// lifted_prism.go — the prism of lifted tuples (cechLiftedPrism): along a
// faithful functor that lifts tuples, reading a cochain at lifts with members
// moved by a map Θ does not see is homotopic to the identity.

package cech_pullback

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// cechLiftedPrism — let Θ from C to D be a faithful functor that lifts
// tuples over U, S a family of morphisms into U, σ a map of S into S that Θ
// does not see (Θ(σ(f)) = Θ(f)), and e a map of the cochains of G pulled back
// to S into themselves that reads a cochain β, at a tuple t, as β at any tuple
// with the image of t and the members of t moved by σ. Then e is homotopic to
// the identity. The i-th face of the homotopy reads β at a lift of the image of
// t with its i-th entry doubled, with the members of t up to i and their
// σ-images after: these are the prism tuples of the identity refinement on the
// image and, for their members, of σ and the identity refinement on S. A face
// of a lifted prism tuple has the members and the image of a prism tuple of a
// face, so a cochain takes one value on the two (pulledCochainOneValue), and
// the faces satisfy the cosimplicial homotopy identities
// (cochain_complex.CofaceCochainHomotopy). The prism of two refinements
// (cechRefinementHomotopy) does not serve: without fullness the family need
// not refine the family of the moved members, so the prism is lifted tuple by
// tuple.
var cechLiftedPrism = cechLiftedPrismThm{family.Add(registry.ProofEntry{
	Name: "cechLiftedPrism",
	Key:  "prop_552ccb8105a0c561",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(H). " +
			"∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E). " +
			"∀S:set(M). " +
			"∀U:A. " +
			"∀σ:(M → M). " +
			"∀e:(num → (prod(num, num → prod(M, M)) → E) → prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"faithful_functor(C, D, Θ)",
			"«lifting»",
			"module_site_presheaf(R, D, G, res)",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"∀f:M. f ∈ S ⇒ σ(f) ∈ S ∧ Θ.map(σ(f)) = Θ.map(f)",
			"∀n:num. ∀β:(prod(num, num → prod(M, M)) → E). β ∈ «pulled terms»(n) ⇒ e(n, β) ∈ «pulled terms»(n)",
			"∀n:num. ∀β:(prod(num, num → prod(M, M)) → E). ∀t c:prod(num, num → prod(M, M)). " +
				"    β ∈ «pulled terms»(n) ∧ " +
				"    t ∈ overlap_tuples(C, S, n) ∧ " +
				"    c ∈ overlap_tuples(C, S, n) ∧ " +
				"    overlap_image(Θ, c) = overlap_image(Θ, t) ∧ " +
				"    (∀j:num. j ≤ n ⇒ fst(snd(c, j)) = σ(fst(snd(t, j)))) ⇒ " +
				"    e(n, β, t) = β(c)",
		},
		Conclusion: "∃l:(num → (prod(num, num → prod(M, M)) → E) → prod(num, num → prod(M, M)) → E). " +
			"    cochain_homotopy(R, " +
			"        «pulled cech», " +
			"        «pulled cech», " +
			"        e, " +
			"        λn:num. λβ:(prod(num, num → prod(M, M)) → E). β, " +
			"        l)",
		Abbrev: Abbrev{
			{Name: "moved by σ", Text: "λf:M. (σ(f), C.identity(C.source(f)))"},
			{Name: "mixed", Text: "λi:num. λt:prod(num, num → prod(M, M)). " +
				"    refinement_prism_tuple(C, «moved by σ», «identity refinement», i, t)"},
			{Name: "image prism", Text: "λi:num. λt:prod(num, num → prod(M, M)). " +
				"    refinement_prism_tuple(D, «image identity», «image identity», i, overlap_image(Θ, t))"},
			{Name: "pulled coface", Text: "λn:num. " +
				"λi:num. " +
				"λα:(prod(num, num → prod(M, M)) → E). " +
				"λt:prod(num, num → prod(M, M)). " +
				"    COND(t ∈ overlap_tuples(C, S, n + 1), " +
				"        α(overlap_delete(t, i)), " +
				"        G(Θ.obj(overlap_source(C, t))).zero)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[H]],
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		res *Arrow2[N, E, E],
		S *Expr[Set[M]],
		U *Expr[A],
		σ *Arrow[M, M],
		e *Arrow2[Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]],
		given Fact,
	) {
		assumptions := arg.Conjuncts(
			given,
			"Θ is a functor",
			"Θ is faithful",
			"Θ lifts tuples over U",
			"G is a presheaf of modules on D",
			"S is a family of morphisms into U",
			"σ maps S into S, unseen by Θ",
			"e maps cochains to cochains",
			"e reads a cochain at a tuple with the image of t and members moved by σ")
		images := arg.TermAs[Set[N]]("image(Θ.map, S)")
		pulled := arg.TermAs[Fun[A, ModuleOps[H, E]]]("«pulled presheaf»")
		pulledRes := arg.TermAs[Fun2[M, E, E]]("«pulled restriction»")
		identityD := arg.TermAs[Fun[N, Prod[N, N]]]("«image identity»")
		sets := site.ModulePresheafSets.Read(assumptions[3])
		sourceCategory := category.FunctorSourceCategory.Read(assumptions[0])
		targetCategory := category.FunctorTargetCategory.Read(assumptions[0])
		pulledPresheaf := arg.Have(
			"G pulled back is a presheaf of modules on C",
			"module_site_presheaf(R, C, «pulled presheaf», «pulled restriction»)",
			By(assumptions[0], assumptions[3], site.ModulePresheafPullback.At(R, C, D, Θ, G, res)))
		morphisms := arg.Have(
			"S consists of morphisms",
			"S ⊆ C.morphisms",
			By(assumptions[4], set_basic.SubsetDef))
		imageMorphisms := arg.Have(
			"the image family consists of morphisms of D",
			"image(Θ.map, S) ⊆ D.morphisms",
			Simp(Fwd(set_image.ImageSubsetIff)),
			By(morphisms, set_basic.SubsetDef, category.FunctorMapEnds.Read(assumptions[0])))
		imagesOf := arg.Have(
			"the image of a tuple of S is a tuple of the image "+
				"family of its degree, over the image of its object",
			Statement{
				Binders: "∀n:num. ∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "overlap_image(Θ, t) ∈ overlap_tuples(D, image(Θ.map, S), n) ∧ " +
					"overlap_source(D, overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
			},
			Derive(func(b *Argument) {
				n, t := b.FixAs[Nat]("n"), b.FixAs[overlapTuple]("t")
				b.Show(
					"a functor carries tuples to tuples",
					By(b.Assume(), assumptions[0], morphisms, cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, n, t)))
			}))
		degreesOf := arg.Have(
			"a tuple of S and its image have its degree",
			Statement{
				Binders: "∀n:num. ∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "fst(t) = n ∧ fst(overlap_image(Θ, t)) = n",
			},
			Derive(func(b *Argument) {
				n, t := b.FixAs[Nat]("n"), b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				b.Show(
					"read the degree off t and off its image",
					By(
						tuple,
						cech_complex.InOverlapTuples.At(C, S, n, t),
						GroupPremises(tuple, imagesOf.At(n, t)),
						cech_complex.InOverlapTuples.At(D, images, n, b.TermAs[imageTuple]("overlap_image(Θ, t)"))))
			}))
		identityRefines := arg.Conjuncts(
			GroupPremises(
				targetCategory, imageMorphisms, cech_refinement.CechIdentityRefinement.At(D, G, res, images)),
			"the identity refinement refines the image family by itself",
			"and pulls each cochain back to itself")
		liftsExist := arg.Have(
			"a tuple of the image family lifts with members prescribed by any tuple of members of S over it",
			Statement{
				Binders: "∀q:num. ∀x:prod(num, num → prod(M, M)). ∀y:prod(num, num → prod(N, N)).",
				Hypotheses: []string{
					"y ∈ overlap_tuples(D, image(Θ.map, S), q)",
					"∀j:num. j ≤ q ⇒ fst(snd(x, j)) ∈ S ∧ Θ.map(fst(snd(x, j))) = fst(snd(y, j))",
				},
				Conclusion: "∃d:prod(num, num → prod(M, M)). " +
					"    d ∈ overlap_tuples(C, S, q) ∧ " +
					"    overlap_image(Θ, d) = y ∧ " +
					"    (∀j:num. j ≤ q ⇒ fst(snd(d, j)) = fst(snd(x, j)))",
			},
			Derive(func(b *Argument) {
				q := b.FixAs[Nat]("q")
				b.FixAs[overlapTuple]("x")
				y := b.FixAs[imageTuple]("y")
				b.Show(
					"Θ lifts tuples over U",
					By(
						b.Assume(),
						assumptions[4],
						assumptions[2].At(S, q, y, b.TermAs[Fun[Nat, M]]("λj:num. fst(snd(x, j))"))))
			}))
		_, lifted := arg.ObtainAs[Fun3[Nat, overlapTuple, imageTuple, overlapTuple]](
			"choose such a lift for every tuple of the image family and tuple of members over it",
			"∃lift:(num → "+
				"        prod(num, num → prod(M, M)) → "+
				"        prod(num, num → prod(N, N)) → "+
				"        prod(num, num → prod(M, M))). "+
				"∀q:num. "+
				"∀x:prod(num, num → prod(M, M)). "+
				"∀y:prod(num, num → prod(N, N)). "+
				"    y ∈ overlap_tuples(D, image(Θ.map, S), q) ∧ "+
				"    (∀j:num. j ≤ q ⇒ fst(snd(x, j)) ∈ S ∧ Θ.map(fst(snd(x, j))) = fst(snd(y, j))) ⇒ "+
				"    lift(q, x, y) ∈ overlap_tuples(C, S, q) ∧ "+
				"    overlap_image(Θ, lift(q, x, y)) = y ∧ "+
				"    (∀j:num. j ≤ q ⇒ fst(snd(lift(q, x, y), j)) = fst(snd(x, j)))",
			By(liftsExist))
		oneValue := arg.Have(
			"a cochain takes one value on two tuples with the same members and the same image",
			Statement{
				Binders: "∀p:num. ∀β:(prod(num, num → prod(M, M)) → E). ∀c c':prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"β ∈ «pulled terms»(p)",
					"c ∈ overlap_tuples(C, S, p)",
					"c' ∈ overlap_tuples(C, S, p)",
					"∀j:num. j ≤ p ⇒ fst(snd(c', j)) = fst(snd(c, j))",
					"overlap_image(Θ, c') = overlap_image(Θ, c)",
				},
				Conclusion: "β(c') = β(c)",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Nat]("p")
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				c, cPrime := b.FixAs[overlapTuple]("c"), b.FixAs[overlapTuple]("c'")
				b.Show(
					"Θ is faithful and lifts tuples over U",
					By(
						b.Assume(),
						assumptions[0],
						assumptions[1],
						assumptions[2],
						sets,
						assumptions[4],
						pulledCochainOneValue.At(C, D, Θ, G, res, S, U, p, β, c, cPrime)))
			}))
		liftedTuple := arg.Have(
			"the lift of the i-th image prism tuple with the members "+
				"of the i-th mixed prism tuple is a tuple of degree n + 1",
			Statement{
				Binders: "∀n i:num. ∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"i ≤ n",
				},
				Conclusion: "lift(n + 1, «mixed»(i, t), «image prism»(i, t)) ∈ overlap_tuples(C, S, n + 1) ∧ " +
					"overlap_image(Θ, lift(n + 1, «mixed»(i, t), «image prism»(i, t))) = «image prism»(i, t) ∧ " +
					"(∀j:num. " +
					"    j ≤ n + 1 ⇒ " +
					"    fst(snd(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), j)) = " +
					"    fst(snd(«mixed»(i, t), j))) ∧ " +
					"overlap_source(D, «image prism»(i, t)) = Θ.obj(overlap_source(C, t))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				t := b.FixAs[overlapTuple]("t")
				hyps := b.Conjuncts(
					b.Assume(),
					"t is a tuple of degree n",
					"i is at most n")
				image := b.TermAs[imageTuple]("overlap_image(Θ, t)")
				imageOfT := b.Conjuncts(
					GroupPremises(hyps[0], imagesOf.At(n, t)),
					"the image of t is a tuple of the image family",
					"over the image of the object of t")
				prism := b.Conjuncts(
					GroupPremises(
						targetCategory,
						imageMorphisms,
						identityRefines[0],
						imageOfT[0],
						hyps[1],
						cech_refinement.RefinementPrismOverlap.At(D, images, images, identityD, identityD, n, i, image)),
					"the image prism tuple is a tuple of the image family of degree n + 1",
					"over the object of the image of t")
				degree := GroupPremises(hyps[0], degreesOf.At(n, t))
				ofT := b.Have(
					"the members of t lie in S, and Θ carries them to the members of the image of t",
					"∀k:num. k ≤ n ⇒ fst(snd(t, k)) ∈ S ∧ fst(snd(overlap_image(Θ, t), k)) = Θ.map(fst(snd(t, k)))",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						c.Show(
							"read the entry of t and of its image",
							By(
								c.Assume(),
								degree,
								hyps[0],
								cech_complex.InOverlapTuples.At(C, S, n, t),
								cech_complex.OverlapImageEntry.At(Θ, t, n, k),
								pairs.Fst))
					}))
				members := b.Have(
					"the members of the mixed prism tuple lie in S, "+
						"with the members of the image prism tuple as images",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ≤ n + 1",
						},
						Conclusion: "fst(snd(«mixed»(i, t), j)) ∈ S ∧ " +
							"Θ.map(fst(snd(«mixed»(i, t), j))) = fst(snd(«image prism»(i, t), j))",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						bound := c.Assume()
						mixedMember := c.Have(
							"the members of the mixed prism tuple",
							"fst(snd(«mixed»(i, t), j)) = "+
								"COND(j ≤ i, fst(«identity refinement»(fst(snd(t, j)))), fst(«moved by σ»(fst(snd(t, j - 1)))))",
							By(
								degree,
								hyps[1],
								bound,
								cech_refinement.RefinementPrismTupleMembers.At(C,
									c.TermAs[Fun[M, Prod[M, M]]]("«moved by σ»"),
									c.TermAs[Fun[M, Prod[M, M]]]("«identity refinement»"),
									i,
									j,
									t)))
						imageMember := c.Have(
							"the members of the image prism tuple",
							"fst(snd(«image prism»(i, t), j)) = "+
								"COND(j ≤ i, "+
								"    fst(«image identity»(fst(snd(overlap_image(Θ, t), j)))), "+
								"    fst(«image identity»(fst(snd(overlap_image(Θ, t), j - 1)))))",
							By(
								degree,
								hyps[1],
								bound,
								cech_refinement.RefinementPrismTupleMembers.At(D, identityD, identityD, i, j, image)))
						c.Cases(c.Term("j ≤ i"))
						c.When(
							"up to i, the member of t",
							func(d *Argument, low Fact) {
								inside := d.Have(
									"j is within the degree",
									"j ≤ n",
									ByArith(low, hyps[1]))
								d.Show(
									"a member of t, with its image",
									By(
										low,
										inside,
										mixedMember,
										imageMember,
										pairs.Fst.At(
											d.TermAs[N]("fst(snd(overlap_image(Θ, t), j))"),
											d.TermAs[N]("D.identity(D.source(fst(snd(overlap_image(Θ, t), j))))")),
										pairs.Fst.At(
											d.TermAs[M]("fst(snd(t, j))"),
											d.TermAs[M]("C.identity(C.source(fst(snd(t, j))))")),
										ofT.At(j)))
							})
						c.Otherwise(
							"after i, σ of the member of t before",
							func(d *Argument, high Fact) {
								before := d.TermAs[Nat]("j - 1")
								inside := d.Have(
									"j - 1 is within the degree",
									"j - 1 ≤ n",
									ByArith(bound))
								d.Show(
									"σ of a member of t, with the image of that member",
									By(
										high,
										inside,
										mixedMember,
										imageMember,
										pairs.Fst.At(
											d.TermAs[N]("fst(snd(overlap_image(Θ, t), j - 1))"),
											d.TermAs[N]("D.identity(D.source(fst(snd(overlap_image(Θ, t), j - 1))))")),
										pairs.Fst.At(
											d.TermAs[M]("σ(fst(snd(t, j - 1)))"),
											d.TermAs[M]("C.identity(C.source(fst(snd(t, j - 1))))")),
										ofT.At(before),
										assumptions[5].At(d.TermAs[M]("fst(snd(t, j - 1))"))))
							})
					}))
				b.Show(
					"lift it with those members",
					By(
						prism[0],
						prism[1],
						imageOfT[1],
						members,
						lifted.At(
							b.TermAs[Nat]("n + 1"),
							b.TermAs[overlapTuple]("«mixed»(i, t)"),
							b.TermAs[imageTuple]("«image prism»(i, t)"))))
			}))
		degreeOf := arg.Have(
			"the mixed prism tuple of a tuple of degree n has degree n + 1",
			"∀i:num. ∀t:prod(num, num → prod(M, M)). fst(«mixed»(i, t)) = fst(t) + 1",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[overlapTuple]("t")
				b.Show(
					"read the degree off the prism tuple",
					Simp(Fwd(cech_refinement.RefinementPrismTupleDef), Fwd(pairs.Fst)),
					Basic())
			}))
		deletedLift := arg.Have(
			"a face of the lift is a tuple with the face of the image prism "+
				"tuple as image and the members of the face of the mixed one",
			Statement{
				Binders: "∀n i j:num. ∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"i ≤ n",
				},
				Conclusion: "overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), j) ∈ " +
					"overlap_tuples(C, S, n) ∧ " +
					"overlap_image(Θ, overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), j)) = " +
					"overlap_delete(«image prism»(i, t), j) ∧ " +
					"(∀k:num. " +
					"    k ≤ n ⇒ " +
					"    fst(snd(overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), j), k)) = " +
					"    fst(snd(overlap_delete(«mixed»(i, t), j), k)))",
			},
			Derive(func(b *Argument) {
				n, i, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				t := b.FixAs[overlapTuple]("t")
				hyps := b.Conjuncts(
					b.Assume(),
					"t is a tuple of degree n",
					"i is at most n")
				liftOfT := b.TermAs[overlapTuple]("lift(n + 1, «mixed»(i, t), «image prism»(i, t))")
				lift := b.Conjuncts(
					GroupPremises(hyps[0], hyps[1], liftedTuple.At(n, i, t)),
					"the lift is a tuple of degree n + 1",
					"with the image prism tuple as image",
					"with the members of the mixed prism tuple",
					"the image prism tuple lives over the image of the object of t")
				degrees := b.Have(
					"the lift and the mixed prism tuple have degree n + 1",
					"fst(lift(n + 1, «mixed»(i, t), «image prism»(i, t))) = n + 1 ∧ fst(«mixed»(i, t)) = n + 1",
					By(
						lift[0],
						hyps[0],
						degreeOf.At(i, t),
						cech_complex.InOverlapTuples.At(C, S, b.TermAs[Nat]("n + 1"), liftOfT),
						cech_complex.InOverlapTuples.At(C, S, n, t)))
				b.Show(
					"delete the entry from the lift, its image and its members",
					By(
						lift[0],
						lift[1],
						degrees,
						cech_complex.OverlapFaceTuple.At(C, S, n, j, liftOfT),
						GroupPremises(
							b.Have(
								"the lift has positive degree",
								"0 < fst(lift(n + 1, «mixed»(i, t), «image prism»(i, t)))",
								ByArith(degrees)),
							cech_complex.OverlapImageDelete.At(Θ, liftOfT, j)),
						b.Have(
							"deleting the entry keeps the members of the lift those of the mixed prism tuple",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k ≤ n",
								},
								Conclusion: "fst(snd(overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), j), k)) = " +
									"fst(snd(overlap_delete(«mixed»(i, t), j), k))",
							},
							Derive(func(c *Argument) {
								k := c.FixAs[Nat]("k")
								c.Show(
									"the two tuples have degree n + 1 and the same members",
									By(
										c.Assume(),
										degrees,
										lift[2],
										cech_complex.OverlapDeleteMembers.At(liftOfT, c.TermAs[overlapTuple]("«mixed»(i, t)"), n, j, k)))
							}))))
			}))
		sameFace := arg.Have(
			"a cochain takes one value on the faces at i + 1 of the lifts "+
				"of the i-th and (i + 1)-th prism tuples whose faces agree",
			Statement{
				Binders: "∀n i:num. ∀t:prod(num, num → prod(M, M)). ∀β:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
					"i < n",
					"β ∈ «pulled terms»(n)",
					"overlap_delete(«mixed»(i + 1, t), i + 1) = overlap_delete(«mixed»(i, t), i + 1)",
					"overlap_delete(«image prism»(i + 1, t), i + 1) = overlap_delete(«image prism»(i, t), i + 1)",
				},
				Conclusion: "β(overlap_delete(lift(n + 1, «mixed»(i + 1, t), «image prism»(i + 1, t)), i + 1)) = " +
					"β(overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), i + 1))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				t := b.FixAs[overlapTuple]("t")
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				hyps := b.Conjuncts(
					b.Assume(),
					"t is a tuple",
					"i is below n",
					"β is a cochain of degree n",
					"the faces of the mixed prism tuples agree",
					"the faces of the image prism tuples agree")
				following := b.TermAs[Nat]("i + 1")
				bounds := b.Have(
					"both prism tuples are prism tuples of t",
					"i ≤ n ∧ i + 1 ≤ n",
					ByArith(hyps[1]))
				face := b.Conjuncts(
					GroupPremises(hyps[0], bounds, deletedLift.At(n, i, following, t)),
					"the face of the first lift is a tuple",
					"with the face of the first image prism tuple as image",
					"with the members of the face of the first mixed prism tuple")
				facePrime := b.Conjuncts(
					GroupPremises(hyps[0], bounds, deletedLift.At(n, following, following, t)),
					"the face of the second lift is a tuple",
					"with the face of the second image prism tuple as image",
					"with the members of the face of the second mixed prism tuple")
				b.Show(
					"the two faces have the same members and the same image",
					By(
						hyps[2],
						face[0],
						facePrime[0],
						b.Have(
							"the two faces have the same members",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k ≤ n",
								},
								Conclusion: "fst( " +
									"    snd(overlap_delete(lift(n + 1, «mixed»(i + 1, t), «image prism»(i + 1, t)), i + 1), k)) = " +
									"fst(snd(overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), i + 1), k))",
							},
							By(face[2], facePrime[2], hyps[3])),
						b.Have(
							"the two faces have the same image",
							"overlap_image(Θ, "+
								"    overlap_delete(lift(n + 1, «mixed»(i + 1, t), «image prism»(i + 1, t)), i + 1)) = "+
								"overlap_image(Θ, overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), i + 1))",
							By(face[1], facePrime[1], hyps[4])),
						oneValue.At(
							n,
							β,
							b.TermAs[overlapTuple]("overlap_delete(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), i + 1)"),
							b.TermAs[overlapTuple](
								"overlap_delete(lift(n + 1, «mixed»(i + 1, t), «image prism»(i + 1, t)), i + 1)"))))
			}))
		faceOfLift := arg.Have(
			"a cochain takes one value on a face of a lift and on the lift "+
				"of a face whose prism tuples are the faces of those of the lift",
			Statement{
				Binders: "∀n i i' j:num. " +
					"∀t t':prod(num, num → prod(M, M)). " +
					"∀β:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n + 1)",
					"t' ∈ overlap_tuples(C, S, n)",
					"i ≤ n + 1",
					"i' ≤ n",
					"β ∈ «pulled terms»(n + 1)",
					"«mixed»(i', t') = overlap_delete(«mixed»(i, t), j)",
					"«image prism»(i', t') = overlap_delete(«image prism»(i, t), j)",
				},
				Conclusion: "β(lift(n + 1, «mixed»(i', t'), «image prism»(i', t'))) = " +
					"β(overlap_delete(lift(n + 1 + 1, «mixed»(i, t), «image prism»(i, t)), j))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				i, iPrime, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("i'"), b.FixAs[Nat]("j")
				t, tPrime := b.FixAs[overlapTuple]("t"), b.FixAs[overlapTuple]("t'")
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				next := b.TermAs[Nat]("n + 1")
				hyps := b.Conjuncts(
					b.Assume(),
					"t is a tuple of degree n + 1",
					"t' is a tuple of degree n",
					"i is at most n + 1",
					"i' is at most n",
					"β is a cochain of degree n + 1",
					"the mixed prism tuple of t' is a face of that of t",
					"the image prism tuple of t' is a face of that of t")
				face := b.Conjuncts(
					GroupPremises(hyps[0], hyps[2], deletedLift.At(next, i, j, t)),
					"the face of the lift of t is a tuple",
					"with the face of the image prism tuple of t as image",
					"with the members of the face of the mixed prism tuple of t")
				lift := b.Conjuncts(
					GroupPremises(hyps[1], hyps[3], liftedTuple.At(n, iPrime, tPrime)),
					"the lift of t' is a tuple",
					"with the image prism tuple of t' as image",
					"with the members of the mixed prism tuple of t'",
					"its image prism tuple lives over the image of the object of t'")
				b.Show(
					"the two have the same members and the same image",
					By(
						hyps[4],
						face[0],
						lift[0],
						b.Have(
							"the two have the same members",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k ≤ n + 1",
								},
								Conclusion: "fst(snd(lift(n + 1, «mixed»(i', t'), «image prism»(i', t')), k)) = " +
									"fst(snd(overlap_delete(lift(n + 1 + 1, «mixed»(i, t), «image prism»(i, t)), j), k))",
							},
							By(face[2], lift[2], hyps[5])),
						b.Have(
							"the two have the same image",
							"overlap_image(Θ, lift(n + 1, «mixed»(i', t'), «image prism»(i', t'))) = "+
								"overlap_image(Θ, overlap_delete(lift(n + 1 + 1, «mixed»(i, t), «image prism»(i, t)), j))",
							By(face[1], lift[1], hyps[6])),
						oneValue.At(
							next,
							β,
							b.TermAs[overlapTuple]("overlap_delete(lift(n + 1 + 1, «mixed»(i, t), «image prism»(i, t)), j)"),
							b.TermAs[overlapTuple]("lift(n + 1, «mixed»(i', t'), «image prism»(i', t'))"))))
			}))
		_, HDef := arg.LetAs[Fun[Nat, Fun3[Nat, Fun[overlapTuple, E], overlapTuple, E]]](
			"H",
			"λn:num. λi:num. λβ:(prod(num, num → prod(M, M)) → E). λt:prod(num, num → prod(M, M)). "+
				"    COND(t ∈ overlap_tuples(C, S, n), "+
				"        β(lift(n + 1, «mixed»(i, t), «image prism»(i, t))), "+
				"        G(Θ.obj(overlap_source(C, t))).zero)")
		faceAt := arg.Have(
			"at a tuple of degree n the i-th face reads the cochain at the lift",
			Statement{
				Binders: "∀n i:num. ∀β:(prod(num, num → prod(M, M)) → E). ∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "H(n, i, β, t) = β(lift(n + 1, «mixed»(i, t), «image prism»(i, t)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				b.FixAs[Nat]("i")
				b.FixAs[Fun[overlapTuple, E]]("β")
				b.FixAs[overlapTuple]("t")
				b.Show(
					"the condition of H holds",
					Simp(Fwd(HDef), Fwd(b.Assume())),
					Basic())
			}))
		faceOff := arg.Have(
			"off the tuples of degree n each face is the coordinate zero",
			Statement{
				Binders: "∀n i:num. ∀β:(prod(num, num → prod(M, M)) → E). ∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∉ overlap_tuples(C, S, n)",
				},
				Conclusion: "H(n, i, β, t) = G(Θ.obj(overlap_source(C, t))).zero",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				b.FixAs[Nat]("i")
				b.FixAs[Fun[overlapTuple, E]]("β")
				b.FixAs[overlapTuple]("t")
				b.Show(
					"the condition of H fails",
					Simp(Fwd(HDef), Fwd(b.Assume())),
					Basic())
			}))
		terms := arg.Have(
			"the terms of the Čech complex are the cochains",
			"«pulled cech».terms = «pulled terms»",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		identityRefinement := arg.TermAs[Fun[M, Prod[M, M]]]("«identity refinement»")
		movedBy := arg.TermAs[Fun[M, Prod[M, M]]]("«moved by σ»")
		faceCochain := arg.Have(
			"each face carries cochains of degree n + 1 to cochains of degree n",
			Statement{
				Binders: "∀n i:num. ∀β:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"i ≤ n",
					"β ∈ «pulled terms»(n + 1)",
				},
				Conclusion: "H(n, i, β) ∈ «pulled terms»(n)",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				hyps := b.Conjuncts(
					b.Assume(),
					"i is at most n",
					"β is a cochain of degree n + 1")
				next := b.TermAs[Nat]("n + 1")
				natural := b.Have(
					"the face commutes with pulling a tuple back",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)). ∀k:M.",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
							"k ∈ C.morphisms",
							"C.target(k) = overlap_source(C, t)",
						},
						Conclusion: "H(n, i, β, overlap_pull(C, t, k)) = res(Θ.map(k), H(n, i, β, t))",
					},
					Derive(func(c *Argument) {
						t, k := c.FixAs[overlapTuple]("t"), c.FixAs[M]("k")
						arrow := c.Conjuncts(
							c.Assume(),
							"t is a tuple of degree n",
							"k is a morphism",
							"into the object of t")
						pulledT := c.TermAs[overlapTuple]("overlap_pull(C, t, k)")
						liftOfT := c.TermAs[overlapTuple]("lift(n + 1, «mixed»(i, t), «image prism»(i, t))")
						liftOfPulled := c.TermAs[overlapTuple](
							"lift(n + 1, «mixed»(i, overlap_pull(C, t, k)), «image prism»(i, overlap_pull(C, t, k)))")
						pullTuple := c.Conjuncts(
							GroupPremises(
								sourceCategory,
								morphisms,
								arrow[0],
								arrow[1],
								arrow[2],
								cech_complex.OverlapPullTuple.At(C, S, n, t, k)),
							"t pulled back along k is a tuple of degree n",
							"over the source of k")
						lift := c.Conjuncts(
							GroupPremises(arrow[0], hyps[0], liftedTuple.At(n, i, t)),
							"the lift of t is a tuple of degree n + 1",
							"with the image prism tuple of t as image",
							"with the members of the mixed prism tuple of t",
							"its image prism tuple lives over the image of the object of t")
						liftPrime := c.Conjuncts(
							GroupPremises(pullTuple[0], hyps[0], liftedTuple.At(n, i, pulledT)),
							"the lift of t pulled back is a tuple of degree n + 1",
							"with its image prism tuple as image",
							"with the members of its mixed prism tuple",
							"its image prism tuple lives over the image of its object")
						degrees := c.Have(
							"t and t pulled back have degree n",
							"fst(t) = n ∧ fst(overlap_pull(C, t, k)) = n",
							By(
								arrow[0],
								pullTuple[0],
								cech_complex.InOverlapTuples.At(C, S, n, t),
								cech_complex.InOverlapTuples.At(C, S, n, pulledT)))
						pullMembers := c.Have(
							"pulling back keeps the members",
							"∀j:num. j ≤ n ⇒ fst(snd(overlap_pull(C, t, k), j)) = fst(snd(t, j))",
							By(pullTuple[0], arrow[0], cech_complex.OverlapPullIff.At(C, S, n, pulledT, t, k)))
						sameMembers := c.Have(
							"the two lifts have the same members",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"j ≤ n + 1",
								},
								Conclusion: "fst(snd(lift(n + 1, " +
									"            «mixed»(i, overlap_pull(C, t, k)), " +
									"            «image prism»(i, overlap_pull(C, t, k))), " +
									"        j)) = " +
									"fst(snd(lift(n + 1, «mixed»(i, t), «image prism»(i, t)), j))",
							},
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								bound := d.Assume()
								memberT := d.Have(
									"the members of the mixed prism tuple of t",
									"fst(snd(«mixed»(i, t), j)) = "+
										"COND(j ≤ i, fst(«identity refinement»(fst(snd(t, j)))), fst(«moved by σ»(fst(snd(t, j - 1)))))",
									By(
										degrees,
										hyps[0],
										bound,
										cech_refinement.RefinementPrismTupleMembers.At(C, movedBy, identityRefinement, i, j, t)))
								memberP := d.Have(
									"the members of the mixed prism tuple of t pulled back",
									"fst(snd(«mixed»(i, overlap_pull(C, t, k)), j)) = "+
										"COND(j ≤ i, "+
										"    fst(«identity refinement»(fst(snd(overlap_pull(C, t, k), j)))), "+
										"    fst(«moved by σ»(fst(snd(overlap_pull(C, t, k), j - 1)))))",
									By(
										degrees,
										hyps[0],
										bound,
										cech_refinement.RefinementPrismTupleMembers.At(C, movedBy, identityRefinement, i, j, pulledT)))
								d.Cases(d.Term("j ≤ i"))
								d.When(
									"up to i, the members of t and of t pulled back",
									func(f *Argument, low Fact) {
										f.Show(
											"pulling back keeps the member j",
											By(
												low,
												memberT,
												memberP,
												lift[2].At(j),
												liftPrime[2].At(j),
												bound,
												pullMembers.At(j),
												f.Have(
													"j is within the degree",
													"j ≤ n",
													ByArith(low, hyps[0]))))
									})
								d.Otherwise(
									"after i, σ of the members of t and of t pulled back",
									func(f *Argument, high Fact) {
										f.Show(
											"pulling back keeps the member j - 1",
											By(
												high,
												memberT,
												memberP,
												lift[2].At(j),
												liftPrime[2].At(j),
												bound,
												pullMembers.At(f.TermAs[Nat]("j - 1")),
												f.Have(
													"j - 1 is within the degree",
													"j - 1 ≤ n",
													ByArith(bound))))
									})
							}))
						imageOfT := c.Conjuncts(
							GroupPremises(arrow[0], imagesOf.At(n, t)),
							"the image of t is a tuple of the image family",
							"over the image of the object of t")
						θk := c.TermAs[N]("Θ.map(k)")
						kEnds := c.Have(
							"Θ(k) is a morphism of D into the object of the image of t",
							"Θ.map(k) ∈ D.morphisms ∧ D.target(Θ.map(k)) = overlap_source(D, overlap_image(Θ, t))",
							By(arrow[1], arrow[2], imageOfT[1], category.FunctorMapEnds.Read(assumptions[0]).AsFact().At(k)))
						sameImage := c.Have(
							"the image of the second lift is the image of the first pulled back along Θ(k)",
							"overlap_image(Θ, "+
								"    lift(n + 1, «mixed»(i, overlap_pull(C, t, k)), «image prism»(i, overlap_pull(C, t, k)))) = "+
								"overlap_pull(D, overlap_image(Θ, lift(n + 1, «mixed»(i, t), «image prism»(i, t))), Θ.map(k))",
							By(
								lift[1],
								liftPrime[1],
								GroupPremises(
									assumptions[0],
									arrow[0],
									arrow[1],
									arrow[2],
									cech_complex.OverlapImagePull.At(C, D, Θ, S, n, t, k)),
								GroupPremises(
									targetCategory,
									identityRefines[0],
									imageOfT[0],
									kEnds,
									hyps[0],
									cech_refinement.RefinementPrismPull.At(
										D,
										images,
										images,
										identityD,
										identityD,
										n,
										i,
										c.TermAs[imageTuple]("overlap_image(Θ, t)"),
										θk))))
						restricts := c.Have(
							"β at the second lift is β at the first restricted along Θ(k)",
							"β(lift(n + 1, «mixed»(i, overlap_pull(C, t, k)), «image prism»(i, overlap_pull(C, t, k)))) = "+
								"res(Θ.map(k), β(lift(n + 1, «mixed»(i, t), «image prism»(i, t))))",
							By(
								GroupPremises(
									assumptions[0],
									assumptions[1],
									assumptions[2],
									sets,
									assumptions[4],
									hyps[1],
									lift[0],
									liftPrime[0],
									sameMembers,
									kEnds,
									c.Have(
										"Θ(k) ends at the image of the object of the first lift",
										"D.target(Θ.map(k)) = Θ.obj(overlap_source(C, lift(n + 1, «mixed»(i, t), «image prism»(i, t))))",
										By(kEnds, lift[1], lift[3], imageOfT[1], GroupPremises(lift[0], imagesOf.At(next, liftOfT)))),
									sameImage,
									pulledCochainRestricts.At(C, D, Θ, G, res, S, U, next, β, liftOfT, liftOfPulled, θk))))
						c.Show(
							"both faces read β at the lifts",
							By(arrow[0], pullTuple[0], restricts, faceAt.At(n, i, β, t), faceAt.At(n, i, β, pulledT)))
					}))
				laws := b.Conjuncts(
					b.Simplified(hyps[1], Fwd(cech_complex.InSiteCechTerms)),
					"β takes a section over each tuple",
					"β is the coordinate zero off them",
					"β commutes with pulling back")
				values := b.Have(
					"at a tuple of degree n the face takes a section over its object",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
						},
						Conclusion: "H(n, i, β, t) ∈ G(Θ.obj(overlap_source(C, t))).carrier",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						tuple := c.Assume()
						liftOfT := c.TermAs[overlapTuple]("lift(n + 1, «mixed»(i, t), «image prism»(i, t))")
						lift := c.Conjuncts(
							GroupPremises(tuple, hyps[0], liftedTuple.At(n, i, t)),
							"the lift is a tuple of degree n + 1",
							"with the image prism tuple as image",
							"with the members of the mixed prism tuple",
							"the image prism tuple lives over the image of the object of t")
						c.Show(
							"the lift lives over an object with the image of the object of t",
							By(
								tuple,
								lift[0],
								lift[1],
								lift[3],
								faceAt.At(n, i, β, t),
								laws[0].At(liftOfT),
								GroupPremises(lift[0], imagesOf.At(next, liftOfT))))
					}))
				b.Show(
					"the three laws of a cochain of degree n",
					By(
						values,
						faceOff,
						natural,
						cech_complex.InSiteCechTerms.At(
							C, pulled, pulledRes, S, n, b.TermAs[Fun[overlapTuple, E]]("H(n, i, β)"))))
			}))
		faceLinear := arg.Have(
			"each face is linear",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n",
				},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(«pulled cech», n + 1), " +
					"    complex_module(«pulled cech», n), " +
					"    H(n, i))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				index := b.Assume()
				next := b.TermAs[Nat]("n + 1")
				same := b.Have(
					"the lift lives over an object with the sections over t",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, S, n)",
						},
						Conclusion: "lift(n + 1, «mixed»(i, t), «image prism»(i, t)) ∈ overlap_tuples(C, S, n + 1) ∧ " +
							"G(Θ.obj(overlap_source(C, lift(n + 1, «mixed»(i, t), «image prism»(i, t))))) = " +
							"G(Θ.obj(overlap_source(C, t)))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						tuple := c.Assume()
						liftOfT := c.TermAs[overlapTuple]("lift(n + 1, «mixed»(i, t), «image prism»(i, t))")
						lift := c.Conjuncts(
							GroupPremises(tuple, index, liftedTuple.At(n, i, t)),
							"the lift is a tuple of degree n + 1",
							"with the image prism tuple as image",
							"with the members of the mixed prism tuple",
							"the image prism tuple lives over the image of the object of t")
						c.Show(
							"the image of the object of the lift is that of t",
							By(lift[0], lift[1], lift[3], GroupPremises(lift[0], imagesOf.At(next, liftOfT))))
					}))
				reading := b.Have(
					"reading a cochain of degree n + 1 at the lifts gives a cochain of degree n, the face",
					Statement{
						Binders: "∀α:(prod(num, num → prod(M, M)) → E).",
						Hypotheses: []string{
							"α ∈ «pulled terms»(n + 1)",
						},
						Conclusion: "(λt:prod(num, num → prod(M, M)). " +
							"    COND(t ∈ overlap_tuples(C, S, n), " +
							"        α(lift(n + 1, «mixed»(i, t), «image prism»(i, t))), " +
							"        G(Θ.obj(overlap_source(C, t))).zero)) ∈ " +
							"«pulled terms»(n)",
					},
					Derive(func(c *Argument) {
						α := c.FixAs[Fun[overlapTuple, E]]("α")
						member := c.Assume()
						c.Show(
							"the face at α is that reading",
							By(c.Simplified(GroupPremises(index, member, faceCochain.At(n, i, α)), Fwd(HDef))))
					}))
				b.Show(
					"a face reads cochains at the lifts",
					Simp(Fwd(HDef)),
					By(
						pulledPresheaf,
						morphisms,
						same,
						reading,
						cech_refinement.CechReadingLinear.At(R,
							C,
							pulled,
							pulledRes,
							S,
							S,
							next,
							n,
							b.TermAs[Fun[overlapTuple, overlapTuple]](
								"λt:prod(num, num → prod(M, M)). lift(n + 1, «mixed»(i, t), «image prism»(i, t))"))))
			}))
		endFaces := arg.Have(
			"the first face with its first entry deleted is e, "+
				"the last with its last entry deleted is the identity",
			Statement{
				Binders: "∀n:num. ∀u:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"u ∈ «pulled terms»(n)",
				},
				Conclusion: "H(n, 0, «pulled coface»(n, 0, u)) = e(n, u) ∧ " +
					"H(n, n, «pulled coface»(n, n + 1, u)) = u",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				u := b.FixAs[Fun[overlapTuple, E]]("u")
				cochain := b.Assume()
				zero, next := b.TermAs[Nat]("0"), b.TermAs[Nat]("n + 1")
				image := b.Have(
					"e(n, u) is a cochain of degree n",
					"e(n, u) ∈ «pulled terms»(n)",
					By(cochain, assumptions[6].At(n, u)))
				b.Do(SplitConj(
					Case(
						"the first face with its first entry deleted reads u at a lift with members moved by σ",
						Funext(),
						Derive(func(c *Argument) {
							t := c.FixAs[overlapTuple]("t")
							c.Cases(c.Term("t ∈ overlap_tuples(C, S, n)"))
							c.When(
								"at a tuple of degree n",
								func(d *Argument, tuple Fact) {
									bound := d.Have(
										"zero is at most n",
										"0 ≤ n",
										ByArith())
									imageOfT := d.TermAs[imageTuple]("overlap_image(Θ, t)")
									degrees := GroupPremises(tuple, degreesOf.At(n, t))
									face := d.Conjuncts(
										GroupPremises(tuple, bound, deletedLift.At(n, zero, zero, t)),
										"its first face is a tuple of degree n",
										"with the face of the image prism tuple as image",
										"with the members of the face of the mixed prism tuple")
									movedMembers := d.Have(
										"t read through σ has the members of t moved by σ",
										"∀k:num. k ≤ n ⇒ fst(snd(overlap_refine(C, «moved by σ», t), k)) = σ(fst(snd(t, k)))",
										Derive(func(f *Argument) {
											f.FixAs[Nat]("k")
											within := f.Assume()
											f.Show(
												"read the entry",
												Simp(Fwd(cech_refinement.OverlapRefineDef), Fwd(pairs.Snd), Fwd(pairs.Fst)),
												By(within, degrees, pairs.Fst))
										}))
									faceImage := d.Have(
										"the first face of the lift has the image of t",
										"overlap_image(Θ, overlap_delete(lift(n + 1, «mixed»(0, t), «image prism»(0, t)), 0)) = "+
											"overlap_image(Θ, t)",
										By(
											face[1],
											GroupPremises(
												degrees, cech_refinement.RefinementPrismEndFaces.At(D, identityD, identityD, n, imageOfT)),
											GroupPremises(
												targetCategory,
												GroupPremises(tuple, imagesOf.At(n, t)),
												cech_refinement.OverlapRefineIdentity.At(D, images, n, imageOfT))))
									faceMembers := d.Have(
										"its members are σ of the members of t",
										Statement{
											Binders: "∀k:num.",
											Hypotheses: []string{
												"k ≤ n",
											},
											Conclusion: "fst(snd(overlap_delete(lift(n + 1, «mixed»(0, t), «image prism»(0, t)), 0), k)) = " +
												"σ(fst(snd(t, k)))",
										},
										By(
											face[2],
											GroupPremises(
												degrees, cech_refinement.RefinementPrismEndFaces.At(C, movedBy, identityRefinement, n, t)),
											movedMembers))
									d.Show(
										"u at the first face of the lift, a tuple with the image of t and members σ of those of t",
										By(
											tuple,
											cochain,
											GroupPremises(tuple, bound, liftedTuple.At(n, zero, t)),
											faceAt.At(n, zero, d.TermAs[Fun[overlapTuple, E]]("«pulled coface»(n, 0, u)"), t),
											face[0],
											faceImage,
											faceMembers,
											assumptions[7].At(
												n,
												u,
												t,
												d.TermAs[overlapTuple]("overlap_delete(lift(n + 1, «mixed»(0, t), «image prism»(0, t)), 0)"))))
								})
							c.Otherwise(
								"off the tuples of degree n",
								func(d *Argument, outside Fact) {
									d.Show(
										"both are the coordinate zero",
										By(
											outside,
											image,
											faceOff.At(n, zero, c.TermAs[Fun[overlapTuple, E]]("«pulled coface»(n, 0, u)"), t),
											cech_complex.InSiteCechTerms.At(
												C, pulled, pulledRes, S, n, c.TermAs[Fun[overlapTuple, E]]("e(n, u)"))))
								})
						})),
					Case(
						"the last face with its last entry deleted reads u at a lift with the members and image of t",
						Funext(),
						Derive(func(c *Argument) {
							t := c.FixAs[overlapTuple]("t")
							c.Cases(c.Term("t ∈ overlap_tuples(C, S, n)"))
							c.When(
								"at a tuple of degree n",
								func(d *Argument, tuple Fact) {
									bound := d.Have(
										"n is at most n",
										"n ≤ n",
										ByArith())
									imageOfT := d.TermAs[imageTuple]("overlap_image(Θ, t)")
									degrees := GroupPremises(tuple, degreesOf.At(n, t))
									face := d.Conjuncts(
										GroupPremises(tuple, bound, deletedLift.At(n, n, next, t)),
										"its last face is a tuple of degree n",
										"with the face of the image prism tuple as image",
										"with the members of the face of the mixed prism tuple")
									faceImage := d.Have(
										"the last face of the lift has the image of t",
										"overlap_image(Θ, overlap_delete(lift(n + 1, «mixed»(n, t), «image prism»(n, t)), n + 1)) = "+
											"overlap_image(Θ, t)",
										By(
											face[1],
											GroupPremises(
												degrees, cech_refinement.RefinementPrismEndFaces.At(D, identityD, identityD, n, imageOfT)),
											GroupPremises(
												targetCategory,
												GroupPremises(tuple, imagesOf.At(n, t)),
												cech_refinement.OverlapRefineIdentity.At(D, images, n, imageOfT))))
									faceMembers := d.Have(
										"and the members of t",
										Statement{
											Binders: "∀k:num.",
											Hypotheses: []string{
												"k ≤ n",
											},
											Conclusion: "fst( " +
												"    snd(overlap_delete(lift(n + 1, «mixed»(n, t), «image prism»(n, t)), n + 1), k)) = " +
												"fst(snd(t, k))",
										},
										By(
											face[2],
											GroupPremises(
												degrees, cech_refinement.RefinementPrismEndFaces.At(C, movedBy, identityRefinement, n, t)),
											GroupPremises(sourceCategory, tuple, cech_refinement.OverlapRefineIdentity.At(C, S, n, t))))
									lastFace := d.TermAs[overlapTuple](
										"overlap_delete(lift(n + 1, «mixed»(n, t), «image prism»(n, t)), n + 1)")
									d.Show(
										"u at the last face of the lift, a tuple with the members and the image of t",
										By(
											tuple,
											cochain,
											GroupPremises(tuple, bound, liftedTuple.At(n, n, t)),
											faceAt.At(n, n, d.TermAs[Fun[overlapTuple, E]]("«pulled coface»(n, n + 1, u)"), t),
											face[0],
											faceImage,
											faceMembers,
											oneValue.At(n, u, t, lastFace)))
								})
							c.Otherwise(
								"off the tuples of degree n",
								func(d *Argument, outside Fact) {
									d.Show(
										"both are the coordinate zero",
										By(
											outside,
											cochain,
											faceOff.At(n, n, c.TermAs[Fun[overlapTuple, E]]("«pulled coface»(n, n + 1, u)"), t),
											cech_complex.InSiteCechTerms.At(C, pulled, pulledRes, S, n, u)))
								})
						}))))
			}))
		adjacent := arg.Have(
			"adjacent faces agree on the entry between them",
			Statement{
				Binders: "∀n i:num. ∀u:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"u ∈ «pulled terms»(n)",
					"i < n",
				},
				Conclusion: "H(n, i, «pulled coface»(n, i + 1, u)) = H(n, i + 1, «pulled coface»(n, i + 1, u))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				u := b.FixAs[Fun[overlapTuple, E]]("u")
				hyps := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n",
					"i is below n")
				following := b.TermAs[Nat]("i + 1")
				deleted := b.TermAs[Fun[overlapTuple, E]]("«pulled coface»(n, i + 1, u)")
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S, n)"))
				b.When(
					"at a tuple of degree n",
					func(c *Argument, tuple Fact) {
						bounds := c.Have(
							"both faces are faces of degree n",
							"i ≤ n ∧ i + 1 ≤ n",
							ByArith(hyps[1]))
						degrees := GroupPremises(tuple, degreesOf.At(n, t))
						c.Show(
							"the two faces of the lifts with the middle entry deleted take one value",
							By(
								tuple,
								bounds,
								hyps[0],
								faceAt.At(n, i, deleted, t),
								faceAt.At(n, following, deleted, t),
								GroupPremises(tuple, bounds, liftedTuple.At(n, i, t)),
								GroupPremises(tuple, bounds, liftedTuple.At(n, following, t)),
								GroupPremises(
									degrees,
									hyps[1],
									cech_refinement.RefinementPrismAdjacentFaces.At(C, movedBy, identityRefinement, n, i, t)),
								GroupPremises(
									degrees,
									hyps[1],
									cech_refinement.RefinementPrismAdjacentFaces.At(
										D, identityD, identityD, n, i, c.TermAs[imageTuple]("overlap_image(Θ, t)"))),
								sameFace.At(n, i, t, u)))
					})
				b.Otherwise(
					"off the tuples of degree n",
					func(c *Argument, outside Fact) {
						c.Show(
							"both faces are the coordinate zero",
							By(outside, faceOff.At(n, i, deleted, t), faceOff.At(n, following, deleted, t)))
					})
			}))
		lower := arg.Have(
			"deleting an entry before the doubled one is a coface of the previous face",
			Statement{
				Binders: "∀n i j:num. ∀u:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"u ∈ «pulled terms»(n + 1)",
					"j < i",
					"i ≤ n + 1",
				},
				Conclusion: "H(n + 1, i, «pulled coface»(n + 1, j, u)) = «pulled coface»(n, j, H(n, i - 1, u))",
			},
			Derive(func(b *Argument) {
				n, i, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				u := b.FixAs[Fun[overlapTuple, E]]("u")
				hyps := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n + 1",
					"j is below i",
					"i is a face of degree n + 1")
				next := b.TermAs[Nat]("n + 1")
				deleted := b.TermAs[Fun[overlapTuple, E]]("«pulled coface»(n + 1, j, u)")
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S, n + 1)"))
				b.When(
					"at a tuple of degree n + 1",
					func(c *Argument, tuple Fact) {
						degrees := GroupPremises(tuple, degreesOf.At(next, t))
						bounds := c.Have(
							"the indices are within the degrees, and t has positive degree",
							"i ≤ n + 1 ∧ j ≤ n + 1 + 1 ∧ 0 < fst(t) ∧ i - 1 ≤ n",
							ByArith(hyps[1], hyps[2], degrees))
						previous := c.TermAs[Nat]("i - 1")
						face := c.TermAs[overlapTuple]("overlap_delete(t, j)")
						faceTuple := c.Conjuncts(
							GroupPremises(tuple, cech_complex.OverlapFaceTuple.At(C, S, n, j, t)),
							"the face of t is a tuple of degree n",
							"over the object of t")
						mixedFace := c.Have(
							"the mixed prism tuple before i of the face of t is the face of the i-th of t",
							"«mixed»(i - 1, overlap_delete(t, j)) = overlap_delete(«mixed»(i, t), j)",
							By(
								hyps[1],
								GroupPremises(
									degrees,
									bounds,
									cech_refinement.RefinementPrismOuterFaces.At(C, movedBy, identityRefinement, n, i, j, t))))
						imageFace := c.Have(
							"and so for the image prism tuples, the image of the face of t being the face of its image",
							"«image prism»(i - 1, overlap_delete(t, j)) = overlap_delete(«image prism»(i, t), j)",
							By(
								hyps[1],
								GroupPremises(
									degrees,
									bounds,
									cech_refinement.RefinementPrismOuterFaces.At(
										D, identityD, identityD, n, i, j, c.TermAs[imageTuple]("overlap_image(Θ, t)"))),
								GroupPremises(bounds, cech_complex.OverlapImageDelete.At(Θ, t, j))))
						c.Show(
							"the face of the lift of t and the lift of the face of t take one value",
							By(
								tuple,
								faceTuple[0],
								hyps[0],
								hyps[2],
								bounds,
								faceAt.At(next, i, deleted, t),
								faceAt.At(n, previous, u, face),
								GroupPremises(tuple, hyps[2], liftedTuple.At(next, i, t)),
								mixedFace,
								imageFace,
								faceOfLift.At(n, i, previous, j, t, face, u)))
					})
				b.Otherwise(
					"off the tuples of degree n + 1",
					func(c *Argument, outside Fact) {
						c.Show(
							"both are the coordinate zero",
							By(outside, faceOff.At(next, i, deleted, t)))
					})
			}))
		upper := arg.Have(
			"deleting an entry after the doubled one is a coface of the same face",
			Statement{
				Binders: "∀n i j:num. ∀u:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"u ∈ «pulled terms»(n + 1)",
					"i + 1 < j",
					"j ≤ n + 2",
				},
				Conclusion: "H(n + 1, i, «pulled coface»(n + 1, j, u)) = «pulled coface»(n, j - 1, H(n, i, u))",
			},
			Derive(func(b *Argument) {
				n, i, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				u := b.FixAs[Fun[overlapTuple, E]]("u")
				hyps := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n + 1",
					"i + 1 is below j",
					"j is a coface of degree n + 1")
				next := b.TermAs[Nat]("n + 1")
				deleted := b.TermAs[Fun[overlapTuple, E]]("«pulled coface»(n + 1, j, u)")
				b.Do(Funext())
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S, n + 1)"))
				b.When(
					"at a tuple of degree n + 1",
					func(c *Argument, tuple Fact) {
						degrees := GroupPremises(tuple, degreesOf.At(next, t))
						bounds := c.Have(
							"the indices are within the degrees, and t has positive degree",
							"i ≤ n + 1 ∧ j ≤ n + 1 + 1 ∧ 0 < fst(t) ∧ i ≤ n",
							ByArith(hyps[1], hyps[2], degrees))
						before := c.TermAs[Nat]("j - 1")
						face := c.TermAs[overlapTuple]("overlap_delete(t, j - 1)")
						faceTuple := c.Conjuncts(
							GroupPremises(tuple, cech_complex.OverlapFaceTuple.At(C, S, n, before, t)),
							"the face of t is a tuple of degree n",
							"over the object of t")
						mixedFace := c.Have(
							"the i-th mixed prism tuple of the face of t is a face of that of t",
							"«mixed»(i, overlap_delete(t, j - 1)) = overlap_delete(«mixed»(i, t), j)",
							By(
								hyps[1],
								GroupPremises(
									degrees,
									bounds,
									cech_refinement.RefinementPrismOuterFaces.At(C, movedBy, identityRefinement, n, i, j, t))))
						imageFace := c.Have(
							"and so for the image prism tuples, the image of the face of t being the face of its image",
							"«image prism»(i, overlap_delete(t, j - 1)) = overlap_delete(«image prism»(i, t), j)",
							By(
								hyps[1],
								GroupPremises(
									degrees,
									bounds,
									cech_refinement.RefinementPrismOuterFaces.At(
										D, identityD, identityD, n, i, j, c.TermAs[imageTuple]("overlap_image(Θ, t)"))),
								GroupPremises(bounds, cech_complex.OverlapImageDelete.At(Θ, t, before))))
						c.Show(
							"the face of the lift of t and the lift of the face of t take one value",
							By(
								tuple,
								faceTuple[0],
								hyps[0],
								bounds,
								faceAt.At(next, i, deleted, t),
								faceAt.At(n, i, u, face),
								GroupPremises(tuple, bounds, liftedTuple.At(next, i, t)),
								mixedFace,
								imageFace,
								faceOfLift.At(n, i, i, j, t, face, u)))
					})
				b.Otherwise(
					"off the tuples of degree n + 1",
					func(c *Argument, outside Fact) {
						c.Show(
							"both are the coordinate zero",
							By(outside, faceOff.At(next, i, deleted, t)))
					})
			}))
		cofaces := arg.Have(
			"the cofaces are linear",
			Statement{
				Binders:    "∀n i:num.",
				Hypotheses: []string{"i ≤ n + 1"},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(«pulled cech», n), " +
					"    complex_module(«pulled cech», n + 1), " +
					"    «pulled coface»(n, i))",
			},
			By(pulledPresheaf, morphisms, cech_complex.CechCofaceLinear))
		alternating := arg.Have(
			"the differential is the alternating sum of the cofaces",
			Statement{
				Binders:    "∀n:num. ∀u:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{"u ∈ «pulled cech».terms(n)"},
				Conclusion: "«pulled cech».d(n, u) = " +
					"module_sum(«pulled cech».add, " +
					"    «pulled cech».zero, " +
					"    0 .. n + 1, " +
					"    λi:num. «pulled cech».smul(alternating_sign(R.one, R.neg, i), «pulled coface»(n, i, u)))",
			},
			By(pulledPresheaf, morphisms, cech_complex.CechDifferentialAlternating))
		cech := arg.TermAs[chain_complex.ComplexOps[H, Fun[overlapTuple, E]]]("«pulled cech»")
		coface := arg.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]]]("«pulled coface»")
		arg.Show(
			"the faces of the lifted prism satisfy the cosimplicial homotopy identities",
			By(
				terms,
				cofaces,
				faceLinear,
				endFaces,
				adjacent,
				lower,
				upper,
				alternating,
				cochain_complex.CofaceCochainHomotopy.At(
					R,
					cech,
					cech,
					coface,
					coface,
					e,
					arg.TermAs[Fun2[Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]]](
						"λn:num. λβ:(prod(num, num → prod(M, M)) → E). β"),
					arg.TermAs[Fun3[Nat, Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]]]("H"))))
	}),
})}
