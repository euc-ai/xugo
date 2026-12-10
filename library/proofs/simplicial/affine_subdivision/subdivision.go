// subdivision.go — barycentric subdivision on the chains of affine
// simplices. The cone from a point b puts b in front of each vertex list;
// on the chains it is the pushforward along that map, and its boundary is
// the chain less the cone on the chain's boundary, since the faces of b·x
// are x and the cones on the faces of x with the signs shifted. On a
// simplex in a convex set the subdivision and the homotopy are chains of
// the simplices there, the subdivision carried by the simplices of the
// subdivision; the homotopy is a chain homotopy between the identity and
// the subdivision, and the subdivision commutes with the boundary. Both
// commute with a linear map applied to the vertices: the map carries the
// boundary of a generator and the cone from a point to the boundary and
// the cone from its image.

package affine_subdivision

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// affineBoundaryHom — the boundary of affine_set(S) out of degree n + 1
// is linear from the (n + 1)-chains to the n-chains: it is
// simplicial_chain's boundary read at affine_set(S), whose faces delete a
// vertex and whose n-chains are the free module on the n-simplices.
var affineBoundaryHom = affineBoundaryHomThm{family.Add(registry.ProofEntry{
	Name: "affineBoundaryHom",
	Key:  "prop_f9eb01516a71c5e5",
	Build: family.Theorem(
		"∀R:comm_ring_on(A). ∀S:set(num → real). ∀n:num. "+
			"    module_homomorphism(R, "+
			"        free_module_record(R, affine_simplices(S, n + 1)), "+
			"        free_module_record(R, affine_simplices(S, n)), "+
			"        simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, λk:num. tuple_delete, n + 1))",
		func(a *Argument, R comm_ring.CommRingFact[on.R], S *Expr[Set[Fun[Nat, Real]]], n *Expr[Nat]) {
			simplicial := AffineSetSimplicial.At(S)
			a.Show(
				"the free modules on the simplices of affine_set(S) are its chains, where the boundary is linear",
				Simp(Fwd(free_module.FreeModuleRecordDef)),
				By(
					a.Simplified(
						simplicial_chain.BoundaryHom.Read(R).At(
							a.TermAs[simplicial_set.SimplicialOps[Fun[Nat, Fun[Nat, Real]]]]("affine_set(S)"), n),
						Fwd(simplicial_chain.SimplicialChainsDef)),
					simplicial))
		}),
})}

// coneFaceSum — the faces of b·x, with their signs: the first deletes b
// and gives x back, and deleting the vertex at i + 1 puts b in front of
// the face of x at i, with the sign of i + 1, the opposite of the sign of
// i.
var coneFaceSum = coneFaceSumThm{family.Add(registry.ProofEntry{
	Name: "coneFaceSum",
	Key:  "prop_248b89c1bd28df9",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀b:(num → real). ∀k:num. ∀x:(num → num → real).",
		Conclusion: "«faceSum»(k + 2, family_cons(b, x)) = " +
			"fun_add(delta_at(x), " +
			"    fun_neg(module_sum(fun_add, " +
			"            fun_zero, " +
			"            0 .. k + 1, " +
			"            λi:num. " +
			"                fun_smul(alternating_sign(i), delta_at(family_cons(b, tuple_delete(i, x)))))))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], b *Arrow[Nat, Real], k *Expr[Nat],
		x *Arrow[Nat, Fun[Nat, Real]]) {
		lists := a.TermAs[Set[Fun[Nat, Fun[Nat, Real]]]]("𝕌")
		chains := a.Simplified(free_module.FreeModuleOn.Read(R).At(lists))
		generators := a.Have(
			"every generator is a finitely supported chain",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ≤ k + 1 + 1",
				},
				Conclusion: "delta_at(tuple_delete(i, family_cons(b, x))) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			},
			By(free_module.DeltaAtIn.Read(R), set_basic.InUniv))
		split := a.Simplified(
			GroupPremises(
				generators,
				module.ModuleSumAlternatingFirst.Read(chains).At(
					a.TermAs[Nat]("k + 1"),
					a.TermAs[Fun[Nat, Fun[Fun[Nat, Fun[Nat, Real]], A]]](
						"λi:num. delta_at(tuple_delete(i, family_cons(b, x)))"))),
			Fwd(carrier.DeleteFirstOfPrepend),
			Fwd(carrier.DeleteAfterPrepend))
		a.Show(
			"the alternating sum over the faces of b·x splits off its first term, x",
			Unfold(simplicial_chain.FaceSumDef),
			ByArith(split))
	}),
})}

// AffineConeBoundary — the boundary of the cone from a point b of S on a
// (k + 1)-chain c is c less the cone on the boundary of c. Both sides are
// linear in c, so it is enough to compare them on a generator at a
// (k + 1)-simplex x: the faces of b·x are x and the cones on the faces of
// x, with the opposite signs.
var AffineConeBoundary = affineConeBoundaryThm{family.Add(registry.ProofEntry{
	Name: "AffineConeBoundary",
	Key:  "prop_e2a3d8adecaa7c28",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀S:set(num → real). " +
			"∀b:(num → real). " +
			"∀k:num. " +
			"∀c:((num → num → real) → A).",
		Hypotheses: []string{
			"b ∈ S",
			"c ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
		},
		Conclusion: "«boundary»(k + 2, «cone»(b, c)) = " +
			"fun_add(c, fun_neg(«cone»(b, «boundary»(k + 1, c))))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S *Expr[Set[Fun[Nat, Real]]],
		b *Arrow[Nat, Real],
		k *Expr[Nat],
		c *Arrow[Fun[Nat, Fun[Nat, Real]], A],
		bIn, cIn Fact,
	) {
		above := a.TermAs[Nat]("k + 1")
		simplicial := a.Have(
			"the affine simplices of S are a simplicial set",
			"simplicial_set(affine_set(S))",
			By(AffineSetSimplicial))
		affineSet := a.TermAs[simplicial_set.SimplicialOps[Fun[Nat, Fun[Nat, Real]]]]("affine_set(S)")
		twoSteps := a.Have(
			"k + 2 is two steps above k",
			"k + 1 + 1 = k + 2",
			ByArith())
		cones := a.Have(
			"the cone from b takes an n-simplex in S to an (n + 1)-simplex in S",
			Statement{
				Binders: "∀n:num. ∀x:(num → num → real).",
				Hypotheses: []string{
					"x ∈ affine_simplices(S, n)",
				},
				Conclusion: "family_cons(b, x) ∈ affine_simplices(S, n + 1)",
			},
			By(bIn, prependSimplex))
		coneMap := a.TermAs[Fun[vertexList, vertexList]]("family_cons(b)")
		coneFromK := a.Have(
			"so the cone carries the k-chains to the (k + 1)-chains linearly",
			"module_homomorphism(R, «chains»(S, k), «chains»(S, k + 1), «cone»(b))",
			By(
				cones.At(k),
				free_module.FreePushforwardHom.Read(R).At(
					a.TermAs[Set[vertexList]]("affine_simplices(S, k)"),
					a.TermAs[Set[vertexList]]("affine_simplices(S, k + 1)"),
					coneMap)))
		coneFromAbove := a.Have(
			"and the (k + 1)-chains to the (k + 2)-chains",
			"module_homomorphism(R, «chains»(S, k + 1), «chains»(S, k + 2), «cone»(b))",
			twoSteps.RwRev(),
			By(
				cones.At(above),
				free_module.FreePushforwardHom.Read(R).At(
					a.TermAs[Set[vertexList]]("affine_simplices(S, k + 1)"),
					a.TermAs[Set[vertexList]]("affine_simplices(S, k + 1 + 1)"),
					coneMap)))
		boundaryFromAbove := a.Have(
			"the boundary carries the (k + 1)-chains to the k-chains linearly",
			"module_homomorphism(R, «chains»(S, k + 1), «chains»(S, k), «boundary»(k + 1))",
			By(affineBoundaryHom.Read(R).At(S, k)))
		boundaryFromTop := a.Have(
			"and the (k + 2)-chains to the (k + 1)-chains",
			"module_homomorphism(R, «chains»(S, k + 2), «chains»(S, k + 1), «boundary»(k + 2))",
			twoSteps.RwRev(),
			By(affineBoundaryHom.Read(R).At(S, above)))
		coned := a.Have(
			"the cone takes the generator at a vertex list x to the generator at b·x",
			"∀x:(num → num → real). «cone»(b, delta_at(x)) = delta_at(family_cons(b, x))",
			By(free_module.FreePushforwardDelta.Read(R)))
		generators := a.Have(
			"on a generator, the boundary of the cone is the generator less the cone on its boundary",
			Statement{
				Binders: "∀x:(num → num → real).",
				Hypotheses: []string{
					"x ∈ affine_simplices(S, k + 1)",
				},
				Conclusion: "(«boundary»(k + 2) ∘ «cone»(b))(delta_at(x)) = " +
					"fun_add(R.add, delta_at(x), fun_neg(R.neg, («cone»(b) ∘ «boundary»(k + 1))(delta_at(x))))",
			},
			Derive(func(d *Argument) {
				x := d.FixAs[Fun[Nat, Fun[Nat, Real]]]("x")
				xIn := d.Assume()
				d.Do(Unfold(functions.ComposeApply))
				top := d.Have(
					"the boundary of the generator at b·x is the face sum of b·x",
					"«boundary»(k + 2, delta_at(family_cons(b, x))) = «faceSum»(k + 2, family_cons(b, x))",
					twoSteps.RwRev(),
					By(
						simplicial_chain.BoundaryDelta.Read(R).At(
							affineSet, above, d.TermAs[Fun[Nat, Fun[Nat, Real]]]("family_cons(b, x)")),
						simplicial,
						prependSimplex.At(S, b, above, x),
						bIn,
						xIn))
				bottom := d.Have(
					"the boundary of the generator at x is the face sum of x",
					"«boundary»(k + 1, delta_at(x)) = «faceSum»(k + 1, x)",
					By(simplicial_chain.BoundaryDelta.Read(R).At(affineSet, k, x), simplicial, xIn))
				signs := d.Have(
					"each sign is a scalar",
					"∀i:num. i ∈ 0 .. k + 1 ⇒ alternating_sign(i) ∈ R.carrier",
					By(comm_ring.AlternatingSignIn.Read(R)))
				faceGenerators := d.Have(
					"the generators at the faces of x are k-chains",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ 0 .. k + 1",
						},
						Conclusion: "delta_at(tuple_delete(i, x)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k))",
					},
					By(simplicial_set.FaceIn.Read(simplicial), xIn, free_module.DeltaAtIn.Read(R)))
				conedFaces := d.Have(
					"the cone carries the face sum of x to the sum, with the "+
						"same signs, of the generators at the cones on its faces",
					"«cone»(b, «faceSum»(k + 1, x)) = "+
						"module_sum(fun_add, "+
						"    fun_zero, "+
						"    0 .. k + 1, "+
						"    λi:num. fun_smul(alternating_sign(i), delta_at(family_cons(b, tuple_delete(i, x)))))",
					Simp(Fwd(simplicial_chain.FaceSumDef)),
					GroupPremises(
						num_segment.Finite.At(d.TermAs[Nat]("0"), above),
						faceGenerators,
						signs,
						module_homomorphism.HomCombination.Read(coneFromK).At(
							d.TermAs[Set[Nat]]("0 .. k + 1"),
							d.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(i)"),
							d.TermAs[Fun[Nat, Fun[Fun[Nat, Fun[Nat, Real]], A]]]("λi:num. delta_at(tuple_delete(i, x))"))).Rw(),
					Simp(Fwd(coned)),
					Basic())
				d.Show(
					"the faces of b·x are x and the cones on the faces of x, with the opposite signs",
					Simp(Fwd(coned), Fwd(top), Fwd(coneFaceSum.Read(R)), Fwd(bottom), Fwd(conedFaces)),
					Basic())
			}))
		target := a.Have(
			"the (k + 1)-chains are a module",
			"module_on(R, «chains»(S, k + 1))",
			By(free_module.FreeModuleOn.Read(R)))
		ring := a.TermAs[module_record.RingOps[A]]("R")
		chainsAbove := a.TermAs[module_record.ModuleOps[A, Fun[Fun[Nat, Fun[Nat, Real]], A]]](
			"«chains»(S, k + 1)")
		chainsHere := a.TermAs[module_record.ModuleOps[A, Fun[Fun[Nat, Fun[Nat, Real]], A]]](
			"«chains»(S, k)")
		boundaryMap := a.TermAs[Fun[Fun[Fun[Nat, Fun[Nat, Real]], A], Fun[Fun[Nat, Fun[Nat, Real]], A]]](
			"«boundary»(k + 1)")
		coneChains := a.TermAs[Fun[Fun[Fun[Nat, Fun[Nat, Real]], A], Fun[Fun[Nat, Fun[Nat, Real]], A]]](
			"«cone»(b)")
		boundaryOfCone := a.Have(
			"the boundary of the cone is linear on the (k + 1)-chains",
			"module_homomorphism(R, «chains»(S, k + 1), «chains»(S, k + 1), «boundary»(k + 2) ∘ «cone»(b))",
			By(coneFromAbove, boundaryFromTop, module_homomorphism.HomCompose))
		identity := a.Simplified(
			GroupPremises(target, module_homomorphism.HomIdentity.At(ring, chainsAbove)),
			Fwd(functions.IdentityApply))
		coneOfBoundary := a.Have(
			"so is the chain less the cone on its boundary",
			"module_homomorphism(R, "+
				"    «chains»(S, k + 1), "+
				"    «chains»(S, k + 1), "+
				"    λu:((num → num → real) → A). "+
				"        fun_add(R.add, u, fun_neg(R.neg, («cone»(b) ∘ «boundary»(k + 1))(u))))",
			By(
				identity,
				a.Simplified(GroupPremises(
					boundaryFromAbove,
					coneFromK,
					module_homomorphism.HomCompose.At(
						ring, chainsAbove, chainsHere, chainsAbove, boundaryMap, coneChains))),
				module_homomorphism.HomDiff.At(ring, chainsAbove, chainsAbove,
					a.TermAs[Fun[Fun[Fun[Nat, Fun[Nat, Real]], A], Fun[Fun[Nat, Fun[Nat, Real]], A]]](
						"λu:((num → num → real) → A). u"),
					a.TermAs[Fun[Fun[Fun[Nat, Fun[Nat, Real]], A], Fun[Fun[Nat, Fun[Nat, Real]], A]]](
						"«cone»(b) ∘ «boundary»(k + 1)"))))
		agree := a.Simplified(
			GroupPremises(
				boundaryOfCone,
				coneOfBoundary,
				generators,
				cIn,
				free_module.FreeLiftUnique.Read(target).At(
					a.TermAs[Set[Fun[Nat, Fun[Nat, Real]]]]("affine_simplices(S, k + 1)"),
					a.TermAs[Fun[Fun[Fun[Nat, Fun[Nat, Real]], A], Fun[Fun[Nat, Fun[Nat, Real]], A]]](
						"«boundary»(k + 2) ∘ «cone»(b)"),
					a.TermAs[Fun[Fun[Fun[Nat, Fun[Nat, Real]], A], Fun[Fun[Nat, Fun[Nat, Real]], A]]](
						"λu:((num → num → real) → A). "+
							"    fun_add(R.add, u, fun_neg(R.neg, («cone»(b) ∘ «boundary»(k + 1))(u)))"),
					c)),
			Fwd(functions.ComposeApply))
		a.Show(
			"two linear maps of the (k + 1)-chains that agree on the generators agree on c",
			By(agree))
	}),
})}

// AffineSubdivisionChains — on a k-simplex w in a convex set S, the
// subdivision is a k-chain of affine_set(S) carried by the simplices of
// the subdivision of w, and the homotopy is a (k + 1)-chain. By induction
// on k: the barycentre of w lies in S, the boundary of w is a chain on
// its faces, which the subdivisions one degree down carry to chains on
// the simplices of their subdivisions, and the cone from the barycentre
// puts it in front of each of them.
var AffineSubdivisionChains = affineSubdivisionChainsThm{family.Add(registry.ProofEntry{
	Name: "AffineSubdivisionChains",
	Key:  "prop_b0ad3983717c9e82",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"convex(S)",
			"w ∈ affine_simplices(S, k)",
		},
		Conclusion: "affine_subdivision(R, k, w) ∈ " +
			"finite_supp(R.zero, R.carrier, affine_simplices(S, k)) ∧ " +
			"affine_subdivision_homotopy(R, k, w) ∈ " +
			"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1)) ∧ " +
			"fun_support(R.zero, affine_subdivision(R, k, w)) ⊆ affine_subdivision_simplices(k, w)",
		Abbrev: Abbrev{
			{Name: "faces", Text: "{u:(num → num → real) | ∃i:num. i ≤ k + 1 ∧ u = tuple_delete(i, w)}"},
			{Name: "pieces", Text: "{v:(num → num → real) | " +
				"    ∃i:num. i ≤ k + 1 ∧ v ∈ affine_subdivision_simplices(k, tuple_delete(i, w))}"},
		},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], S *Expr[Set[Fun[Nat, Real]]]) {
		simplicial := a.Have(
			"the affine simplices of S are a simplicial set",
			"simplicial_set(affine_set(S))",
			By(AffineSetSimplicial))
		a.Induct("k")
		a.Base(
			"in degree 0 the subdivision of a vertex is its generator and the homotopy is zero",
			func(b *Argument) {
				w := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a vertex in S")
				vertex := b.Have(
					"the generator at w is a chain on the vertex alone",
					"delta_at(w) ∈ finite_supp(R.zero, R.carrier, {w})",
					By(free_module.DeltaAtIn.Read(R), set_basic.InSing.At(w, w)))
				edges := b.Have(
					"the 1-chains are a module",
					"module_on(R, free_module_record(R, affine_simplices(S, 1)))",
					By(free_module.FreeModuleOn.Read(R)))
				b.Show(
					"the generator at w is a 0-chain on {w}, and the zero chain is a 1-chain",
					Simp(
						Fwd(AffineSubdivisionDef),
						Fwd(AffineSubdivisionHomotopyDef),
						Fwd(AffineSubdivisionSimplicesDef)),
					By(
						free_module.DeltaAtIn.Read(R),
						given[1],
						vertex,
						function_module.FiniteSuppMember,
						group.OneIn.Read(module.AddGroupOn.Read(edges))))
			})
		a.Step(
			"in degree k + 1 both are cones from the barycentre, on chains of degree k and k + 1",
			func(b *Argument, ih Fact) {
				w := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a (k + 1)-simplex in S")
				convexS := given[0]
				k := b.TermAs[Nat]("k")
				above := b.TermAs[Nat]("k + 1")
				simplex := b.Have(
					"w is a (k + 1)-simplex in S",
					"w ∈ affine_simplices(S, k + 1)",
					ByArith(given[1]))
				barycentre := b.Have(
					"the barycentre of w lies in S",
					"affine_barycenter(k + 1, w) ∈ S",
					By(AffineBarycenterIn.At(S, above, w), convexS, b.Unfolded(simplex, AffineSimplicesDef)))
				subdivisions := b.Have(
					"one degree down, the subdivision of a k-simplex is a k-chain",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, k)",
						},
						Conclusion: "affine_subdivision(R, k, v) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k))",
					},
					By(ih, convexS))
				homotopies := b.Have(
					"the homotopy of a k-simplex is a (k + 1)-chain",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, k)",
						},
						Conclusion: "affine_subdivision_homotopy(R, k, v) ∈ " +
							"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					},
					By(ih, convexS))
				supports := b.Have(
					"and the subdivision of a k-simplex is carried by the simplices of its subdivision",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, k)",
						},
						Conclusion: "fun_support(R.zero, affine_subdivision(R, k, v)) ⊆ affine_subdivision_simplices(k, v)",
					},
					By(ih, convexS))
				generator := b.Have(
					"the generator at w is a (k + 1)-chain",
					"delta_at(w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					By(free_module.DeltaAtIn.Read(R), simplex))
				linear := b.Have(
					"the boundary out of degree k + 1 is linear",
					"module_homomorphism(R, "+
						"    free_module_record(R, affine_simplices(S, k + 1)), "+
						"    free_module_record(R, affine_simplices(S, k)), "+
						"    «boundary»(k + 1))",
					By(affineBoundaryHom.Read(R).At(S, k)))
				boundary := b.Have(
					"so the boundary of the generator at w is a k-chain",
					"«boundary»(k + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k))",
					By(module_homomorphism.HomIn.Read(linear), generator))
				subdivided := b.Have(
					"so the subdivision of its boundary is a k-chain",
					"«lift»(λv:(num → num → real). affine_subdivision(R, k, v), «boundary»(k + 1, delta_at(w))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k))",
					By(boundary, subdivisions, free_module.FreeLiftIn.Read(R)))
				homotopic := b.Have(
					"and its homotopy a (k + 1)-chain",
					"«lift»(λv:(num → num → real). affine_subdivision_homotopy(R, k, v), "+
						"    «boundary»(k + 1, delta_at(w))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					By(boundary, homotopies, free_module.FreeLiftIn.Read(R)))
				cones := b.Have(
					"the barycentre in front of a simplex of degree n is a simplex of degree n + 1",
					Statement{
						Binders: "∀n:num. ∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, n)",
						},
						Conclusion: "family_cons(affine_barycenter(k + 1, w), v) ∈ affine_simplices(S, n + 1)",
					},
					By(barycentre, prependSimplex))
				upperChains := b.Have(
					"the (k + 1)-chains are a module",
					"module_on(R, free_module_record(R, affine_simplices(S, k + 1)))",
					By(free_module.FreeModuleOn.Read(R)))
				difference := b.Have(
					"the generator less the homotopy of its boundary is a (k + 1)-chain",
					"fun_add(R.add, "+
						"    delta_at(w), "+
						"    fun_neg(R.neg, "+
						"        «lift»(λv:(num → num → real). affine_subdivision_homotopy(R, k, v), "+
						"            «boundary»(k + 1, delta_at(w))))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					ByChase(Depth(0), upperChains, generator, homotopic))
				faceSum := b.Have(
					"the boundary of the generator at w is the face sum of w",
					"«boundary»(k + 1, delta_at(w)) = "+
						"face_sum(R.add, R.zero, R.one, R.neg, R.mul, λn:num. tuple_delete, k + 1, w)",
					By(
						simplicial_chain.BoundaryDelta.Read(R).At(
							b.TermAs[simplicial_set.SimplicialOps[Fun[Nat, Fun[Nat, Real]]]]("affine_set(S)"), k, w),
						simplicial,
						simplex))
				onFaces := b.Have(
					"the boundary of the generator at w is a chain on its faces",
					"«boundary»(k + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, «faces»)",
					faceSum.Rw(),
					By(simplicial_chain.FaceSumWithin.Read(R)))
				onPieces := b.Have(
					"the subdivision of a face of w is a chain on the simplices of the subdivisions of the faces",
					Statement{
						Binders: "∀u:(num → num → real).",
						Hypotheses: []string{
							"u ∈ «faces»",
						},
						Conclusion: "affine_subdivision(R, k, u) ∈ finite_supp(R.zero, R.carrier, «pieces»)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Fun[Nat, Real]]]("u")
						i, faceAt := c.UnpackAs[Nat](c.Assume(), "i")
						atFace := c.Conjuncts(
							faceAt,
							"i indexes a face of w",
							"u is the face at i")
						face := c.Have(
							"u is a k-simplex in S",
							"u ∈ affine_simplices(S, k)",
							ByArith(simplicial_set.FaceIn.Read(simplicial).At(k, i, w), simplex, atFace[0], atFace[1]))
						within := c.Have(
							"its subdivision is carried by the simplices of its own subdivision, which are among them",
							"fun_support(R.zero, affine_subdivision(R, k, u)) ⊆ «pieces»",
							BySets(supports.At(c.TermAs[Fun[Nat, Fun[Nat, Real]]]("u")), face, atFace[0], atFace[1]))
						c.Show(
							"so it is a chain on them",
							By(function_module.FiniteSuppMember, subdivisions, face, within))
					}))
				onSimplices := b.Have(
					"the barycentre in front of a simplex of the subdivision "+
						"of a face is a simplex of the subdivision of w",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ «pieces»",
						},
						Conclusion: "family_cons(affine_barycenter(k + 1, w), v) ∈ affine_subdivision_simplices(suc(k), w)",
					},
					Simp(Fwd(AffineSubdivisionSimplicesDef)),
					BySets())
				carried := b.Have(
					"so the cone on the subdivided boundary is a chain on the simplices of the subdivision of w",
					"free_pushforward(R, "+
						"    family_cons(affine_barycenter(k + 1, w)), "+
						"    «lift»(λv:(num → num → real). affine_subdivision(R, k, v), "+
						"        «boundary»(k + 1, delta_at(w)))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_subdivision_simplices(suc(k), w))",
					By(
						onSimplices,
						free_module.FreePushforwardIn.Read(R),
						onFaces,
						onPieces,
						free_module.FreeLiftIn.Read(R)))
				subdivision := b.Have(
					"the subdivision of w, the cone on the subdivided boundary, is a (k + 1)-chain",
					"free_pushforward(R, "+
						"    family_cons(affine_barycenter(k + 1, w)), "+
						"    «lift»(λv:(num → num → real). affine_subdivision(R, k, v), "+
						"        «boundary»(k + 1, delta_at(w)))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					By(subdivided, cones, free_module.FreePushforwardIn.Read(R)))
				homotopy := b.Have(
					"and the homotopy of w, the cone on the generator "+
						"less the homotopy of its boundary, a (k + 2)-chain",
					"free_pushforward(R, "+
						"    family_cons(affine_barycenter(k + 1, w)), "+
						"    fun_add(R.add, "+
						"        delta_at(w), "+
						"        fun_neg(R.neg, "+
						"            «lift»(λv:(num → num → real). affine_subdivision_homotopy(R, k, v), "+
						"                «boundary»(k + 1, delta_at(w)))))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
					By(difference, cones, free_module.FreePushforwardIn.Read(R)))
				support := b.Have(
					"the subdivision of w is carried by the simplices of its subdivision",
					"fun_support(R.zero, "+
						"    free_pushforward(R, "+
						"        family_cons(affine_barycenter(k + 1, w)), "+
						"        «lift»(λv:(num → num → real). affine_subdivision(R, k, v), "+
						"            «boundary»(k + 1, delta_at(w))))) ⊆ "+
						"affine_subdivision_simplices(suc(k), w)",
					By(carried, function_module.FiniteSuppMember))
				b.Show(
					"these are the three clauses at k + 1, the subdivision "+
						"and the homotopy being cones from the barycentre",
					Simp(Fwd(AffineSubdivisionDef), Fwd(AffineSubdivisionHomotopyDef)),
					ByArith(subdivision, homotopy, support))
			})
	}),
})}

// subdivisionRecursion — the recursions of the subdivision, the homotopy
// and the subdivision's simplices read at k + 1: in degree k + 1 each is
// the cone from the barycentre on what degree k gives on the faces.
var subdivisionRecursion = subdivisionRecursionThm{family.Add(registry.ProofEntry{
	Name: "subdivisionRecursion",
	Key:  "prop_92070acfd17c5972",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀k:num. ∀w:(num → num → real).",
		Conclusion: "affine_subdivision(R, k + 1, w) = " +
			"«cone»(affine_barycenter(k + 1, w), " +
			"    «lift»(λv:(num → num → real). affine_subdivision(R, k, v), " +
			"        «boundary»(k + 1, delta_at(R.zero, R.one, w)))) ∧ " +
			"affine_subdivision_homotopy(R, k + 1, w) = " +
			"«cone»(affine_barycenter(k + 1, w), " +
			"    fun_add(R.add, " +
			"        delta_at(R.zero, R.one, w), " +
			"        fun_neg(R.neg, " +
			"            «lift»(λv:(num → num → real). affine_subdivision_homotopy(R, k, v), " +
			"                «boundary»(k + 1, delta_at(R.zero, R.one, w)))))) ∧ " +
			"affine_subdivision_simplices(k + 1, w) = " +
			"{family_cons(affine_barycenter(k + 1, w), v) | " +
			"    i:num, " +
			"    v:(num → num → real) | " +
			"    i ≤ k + 1 ∧ v ∈ affine_subdivision_simplices(k, tuple_delete(i, w))}",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		k *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
	) {
		a.Show(
			"k + 1 is the successor of k, where each definition recurses",
			Simp(
				Rev(nat_arith.Add1),
				Fwd(AffineSubdivisionDef),
				Fwd(AffineSubdivisionHomotopyDef),
				Fwd(AffineSubdivisionSimplicesDef)),
			Basic())
	}),
})}

// extendHomotopy — the homotopy identity on the (k + 1)-simplices of a
// convex set extends to its (k + 1)-chains: both sides are linear in the
// chain, the homotopy and the subdivision being extended linearly from
// the simplices, so they agree on every chain once they agree on the
// generators.
var extendHomotopy = extendHomotopyThm{family.Add(registry.ProofEntry{
	Name: "extendHomotopy",
	Key:  "prop_25cc1b504ff9f97e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(num → real). ∀k:num. ∀c:((num → num → real) → A).",
		Hypotheses: []string{
			"convex(S)",
			"∀v:(num → num → real). " +
				"    v ∈ affine_simplices(S, k + 1) ⇒ " +
				"    fun_add(«boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, v)), " +
				"        «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(v)))) = " +
				"    fun_add(delta_at(v), fun_neg(affine_subdivision(R, k + 1, v)))",
			"c ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
		},
		Conclusion: "fun_add(«boundary»(k + 2, «lift»(«homotopy»(k + 1), c)), " +
			"    «lift»(«homotopy»(k), «boundary»(k + 1, c))) = " +
			"fun_add(c, fun_neg(«lift»(«subdivision»(k + 1), c)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S *Expr[Set[Fun[Nat, Real]]],
		k *Expr[Nat],
		c *Arrow[vertexList, A],
		convexS, generators, cIn Fact,
	) {
		above := a.TermAs[Nat]("k + 1")
		ring := a.TermAs[module_record.RingOps[A]]("R")
		chainsK := a.TermAs[module_record.ModuleOps[A, chain]]("«chains»(S, k)")
		chainsAbove := a.TermAs[module_record.ModuleOps[A, chain]]("«chains»(S, k + 1)")
		chainsTwoAbove := a.TermAs[module_record.ModuleOps[A, chain]]("«chains»(S, k + 2)")
		boundaryUp := a.TermAs[chainMap]("«boundary»(k + 2)")
		boundaryFromAbove := a.TermAs[chainMap]("«boundary»(k + 1)")
		homotopyUp := a.TermAs[chainMap]("«lift»(«homotopy»(k + 1))")
		homotopyDown := a.TermAs[chainMap]("«lift»(«homotopy»(k))")
		subdivisionHere := a.TermAs[chainMap]("«lift»(«subdivision»(k + 1))")
		chainsHere := a.Have(
			"the (k + 1)-chains are a module",
			"module_on(R, «chains»(S, k + 1))",
			By(free_module.FreeModuleOn.Read(R)))
		chainsUp := a.Have(
			"so are the (k + 2)-chains",
			"module_on(R, «chains»(S, k + 2))",
			By(free_module.FreeModuleOn.Read(R)))
		homotopiesDown := a.Have(
			"the homotopy of a k-simplex is a (k + 1)-chain",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k)",
				},
				Conclusion: "affine_subdivision_homotopy(R, k, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			},
			By(convexS, AffineSubdivisionChains.Read(R)))
		subdivisions := a.Have(
			"the subdivision of a (k + 1)-simplex is a (k + 1)-chain",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k + 1)",
				},
				Conclusion: "affine_subdivision(R, k + 1, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			},
			By(convexS, AffineSubdivisionChains.Read(R)))
		homotopies := a.Have(
			"and its homotopy a (k + 2)-chain",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k + 1)",
				},
				Conclusion: "affine_subdivision_homotopy(R, k + 1, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 2))",
			},
			ByArith(convexS, AffineSubdivisionChains.Read(R)))
		homotopyUpLinear := a.Have(
			"the homotopy is linear from the (k + 1)-chains to the (k + 2)-chains",
			"module_homomorphism(R, «chains»(S, k + 1), «chains»(S, k + 2), «lift»(«homotopy»(k + 1)))",
			By(homotopies, free_module.FreeLiftHom.Read(chainsUp)))
		homotopyDownLinear := a.Have(
			"and from the k-chains to the (k + 1)-chains",
			"module_homomorphism(R, «chains»(S, k), «chains»(S, k + 1), «lift»(«homotopy»(k)))",
			By(homotopiesDown, free_module.FreeLiftHom.Read(chainsHere)))
		subdivisionLinear := a.Have(
			"the subdivision is linear on the (k + 1)-chains",
			"module_homomorphism(R, «chains»(S, k + 1), «chains»(S, k + 1), «lift»(«subdivision»(k + 1)))",
			By(subdivisions, free_module.FreeLiftHom.Read(chainsHere)))
		boundaryUpLinear := a.Have(
			"the boundary is linear from the (k + 2)-chains",
			"module_homomorphism(R, «chains»(S, k + 2), «chains»(S, k + 1), «boundary»(k + 2))",
			ByArith(affineBoundaryHom.Read(R).At(S, above)))
		boundaryDownLinear := a.Have(
			"and from the (k + 1)-chains",
			"module_homomorphism(R, «chains»(S, k + 1), «chains»(S, k), «boundary»(k + 1))",
			By(affineBoundaryHom.Read(R).At(S, k)))
		left := a.Simplified(
			GroupPremises(
				a.Simplified(
					GroupPremises(homotopyUpLinear, boundaryUpLinear,
						module_homomorphism.HomCompose.At(
							ring, chainsAbove, chainsTwoAbove, chainsAbove, homotopyUp, boundaryUp)),
					Fwd(functions.ComposeApply)),
				a.Simplified(
					GroupPremises(boundaryDownLinear, homotopyDownLinear,
						module_homomorphism.HomCompose.At(
							ring, chainsAbove, chainsK, chainsAbove, boundaryFromAbove, homotopyDown)),
					Fwd(functions.ComposeApply)),
				module_homomorphism.HomPointwiseSum.At(ring, chainsAbove, chainsAbove,
					a.TermAs[chainMap]("λu:((num → num → real) → A). «boundary»(k + 2, «lift»(«homotopy»(k + 1), u))"),
					a.TermAs[chainMap]("λu:((num → num → real) → A). «lift»(«homotopy»(k), «boundary»(k + 1, u))"))))
		right := a.Simplified(GroupPremises(
			a.Simplified(
				GroupPremises(chainsHere, module_homomorphism.HomIdentity.At(ring, chainsAbove)),
				Fwd(functions.IdentityApply)),
			subdivisionLinear,
			module_homomorphism.HomDiff.At(
				ring,
				chainsAbove,
				chainsAbove,
				a.TermAs[chainMap]("λu:((num → num → real) → A). u"),
				subdivisionHere)))
		onGenerators := a.Have(
			"on a generator the two sides are the homotopy identity at its simplex",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k + 1)",
				},
				Conclusion: "fun_add(«boundary»(k + 2, «lift»(«homotopy»(k + 1), delta_at(v))), " +
					"    «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(v)))) = " +
					"fun_add(delta_at(v), fun_neg(«lift»(«subdivision»(k + 1), delta_at(v))))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[vertexList]("v")
				vIn := b.Assume()
				homotopyAt := b.Have(
					"the homotopy extended linearly takes the generator at v to the homotopy of v",
					"«lift»(«homotopy»(k + 1), delta_at(v)) = affine_subdivision_homotopy(R, k + 1, v)",
					By(
						vIn,
						homotopies,
						free_module.FreeLiftDelta.Read(chainsUp).At(
							b.TermAs[Set[vertexList]]("affine_simplices(S, k + 1)"),
							b.TermAs[Fun[vertexList, chain]]("«homotopy»(k + 1)"),
							v)))
				subdivisionAt := b.Have(
					"and the subdivision extended linearly takes it to the subdivision of v",
					"«lift»(«subdivision»(k + 1), delta_at(v)) = affine_subdivision(R, k + 1, v)",
					By(
						vIn,
						subdivisions,
						free_module.FreeLiftDelta.Read(chainsHere).At(
							b.TermAs[Set[vertexList]]("affine_simplices(S, k + 1)"),
							b.TermAs[Fun[vertexList, chain]]("«subdivision»(k + 1)"),
							v)))
				b.Show(
					"so the two sides are the homotopy identity at v",
					homotopyAt.Rw(),
					subdivisionAt.Rw(),
					By(generators.At(v), vIn))
			}))
		a.Show(
			"two linear maps of the (k + 1)-chains that agree on the generators agree on c",
			By(
				a.Simplified(GroupPremises(
					left,
					right,
					onGenerators,
					cIn,
					free_module.FreeLiftUnique.Read(chainsHere).At(
						a.TermAs[Set[vertexList]]("affine_simplices(S, k + 1)"),
						a.TermAs[chainMap]("λu:((num → num → real) → A). "+
							"    fun_add(R.add, "+
							"        «boundary»(k + 2, «lift»(«homotopy»(k + 1), u)), "+
							"        «lift»(«homotopy»(k), «boundary»(k + 1, u)))"),
						a.TermAs[chainMap](
							"λu:((num → num → real) → A). fun_add(R.add, u, fun_neg(R.neg, «lift»(«subdivision»(k + 1), u)))"),
						c)))))
	}),
})}

// subdivisionDegreeZero — on the chains of vertex lists, the homotopy in
// degree 0 extended linearly is zero and the subdivision in degree 0
// extended linearly is the identity: the homotopy of a vertex is the zero
// chain and its subdivision its generator.
var subdivisionDegreeZero = subdivisionDegreeZeroThm{family.Add(registry.ProofEntry{
	Name: "subdivisionDegreeZero",
	Key:  "prop_944f7389fb5fd420",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀P:set(num → num → real). ∀c:((num → num → real) → A).",
		Hypotheses: []string{
			"c ∈ finite_supp(R.zero, R.carrier, P)",
		},
		Conclusion: "«lift»(«homotopy»(0), c) = fun_zero(R.zero) ∧ «lift»(«subdivision»(0), c) = c",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		P *Expr[Set[vertexList]],
		c *Arrow[vertexList, A],
		cIn Fact,
	) {
		chains := a.Have(
			"the chains on P are a module",
			"module_on(R, free_module_record(R, P))",
			By(free_module.FreeModuleOn.Read(R)))
		zeroChain := a.Have(
			"the zero chain is a chain on P",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ P",
				},
				Conclusion: "fun_zero(R.zero) ∈ finite_supp(R.zero, R.carrier, P) ∧ " +
					"fun_zero(R.zero) ∈ finite_supp(R.zero, R.carrier, P)",
			},
			By(group.OneIn.Read(module.AddGroupOn.Read(chains))))
		extendedByZero := a.Conjuncts(
			GroupPremises(
				cIn,
				zeroChain,
				free_module.FreeLiftMapLinear.Read(chains).At(
					P,
					c,
					a.TermAs[Fun[vertexList, chain]]("λv:(num → num → real). fun_zero(R.zero)"),
					a.TermAs[Fun[vertexList, chain]]("λv:(num → num → real). fun_zero(R.zero)"))),
			"the extension of a sum is the sum of the extensions",
			"the extension of a multiple is the multiple of the extension",
			"the extension of the zero map is zero")
		noHomotopy := a.Have(
			"the homotopy is zero in degree 0, so its extension is zero",
			"«lift»(«homotopy»(0), c) = fun_zero(R.zero)",
			Simp(Fwd(AffineSubdivisionHomotopyDef)),
			By(extendedByZero[2]))
		identity := a.Have(
			"the subdivision is the generator in degree 0, so its extension is the identity",
			"«lift»(«subdivision»(0), c) = c",
			Simp(Fwd(AffineSubdivisionDef)),
			Unfold(free_module.FreeLiftDef),
			By(free_module.FreeModuleExpand.Read(R).At(P, c), cIn))
		a.Show(
			"the two",
			By(noHomotopy, identity))
	}),
})}

// homotopyOnCycles — where the homotopy identity holds on the
// (k + 1)-simplices of a convex set, it holds on every (k + 1)-cycle z
// with no term for the boundary: ∂K(z) = z − A(z). It holds on every
// (k + 1)-chain with the homotopy of the boundary added, and the
// boundary of a cycle is zero, which the homotopy keeps.
var homotopyOnCycles = homotopyOnCyclesThm{family.Add(registry.ProofEntry{
	Name: "homotopyOnCycles",
	Key:  "prop_1d0470807564d9e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(num → real). ∀k:num. ∀z:((num → num → real) → A).",
		Hypotheses: []string{
			"convex(S)",
			"∀v:(num → num → real). " +
				"    v ∈ affine_simplices(S, k + 1) ⇒ " +
				"    fun_add(«boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, v)), " +
				"        «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(v)))) = " +
				"    fun_add(delta_at(v), fun_neg(affine_subdivision(R, k + 1, v)))",
			"z ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			"«boundary»(k + 1, z) = fun_zero(R.zero)",
		},
		Conclusion: "«boundary»(k + 2, «lift»(«homotopy»(k + 1), z)) = " +
			"fun_add(z, fun_neg(«lift»(«subdivision»(k + 1), z)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S *Expr[Set[Fun[Nat, Real]]],
		k *Expr[Nat],
		z *Arrow[vertexList, A],
		convexS, generators, zIn, cycle Fact,
	) {
		middle := a.Have(
			"the (k + 1)-chains are a module",
			"module_on(R, «chains»(S, k + 1))",
			By(free_module.FreeModuleOn.Read(R)))
		upper := a.Have(
			"and so are the (k + 2)-chains",
			"module_on(R, «chains»(S, k + 2))",
			By(free_module.FreeModuleOn.Read(R)))
		homotopiesDown := a.Have(
			"the homotopy of a k-simplex is a (k + 1)-chain",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k)",
				},
				Conclusion: "affine_subdivision_homotopy(R, k, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			},
			By(convexS, AffineSubdivisionChains.Read(R)))
		homotopies := a.Have(
			"and that of a (k + 1)-simplex a (k + 2)-chain",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k + 1)",
				},
				Conclusion: "affine_subdivision_homotopy(R, k + 1, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 2))",
			},
			ByArith(convexS, AffineSubdivisionChains.Read(R)))
		subdivisions := a.Have(
			"the subdivision of a (k + 1)-simplex is a (k + 1)-chain",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k + 1)",
				},
				Conclusion: "affine_subdivision(R, k + 1, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			},
			By(convexS, AffineSubdivisionChains.Read(R)))
		homotopyDownLinear := a.Have(
			"so the homotopy is linear from the k-chains to the (k + 1)-chains",
			"module_homomorphism(R, «chains»(S, k), «chains»(S, k + 1), «lift»(«homotopy»(k)))",
			By(homotopiesDown, free_module.FreeLiftHom.Read(middle)))
		boundaryUpLinear := a.Have(
			"the boundary is linear from the (k + 2)-chains",
			"module_homomorphism(R, «chains»(S, k + 2), «chains»(S, k + 1), «boundary»(k + 2))",
			ByArith(affineBoundaryHom.Read(R).At(S, a.TermAs[Nat]("k + 1"))))
		homotopyOfZ := a.Have(
			"the homotopy of z is a (k + 2)-chain",
			"«lift»(«homotopy»(k + 1), z) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 2))",
			By(zIn, homotopies, free_module.FreeLiftIn.Read(R)))
		a.Show(
			"the identity extended to z, whose boundary is zero and is kept zero by the homotopy",
			ByChase(
				Depth(0),
				middle,
				upper,
				a.Simplified(
					GroupPremises(convexS, generators, zIn, extendHomotopy.Read(R).At(S, k, z)),
					Fwd(cycle),
					Fwd(module_homomorphism.HomZero.Read(homotopyDownLinear))),
				zIn,
				homotopyOfZ,
				boundaryUpLinear,
				free_module.FreeLiftIn.Read(R).At(
					a.TermAs[Set[vertexList]]("affine_simplices(S, k + 1)"),
					a.TermAs[Set[vertexList]]("affine_simplices(S, k + 1)"),
					a.TermAs[Fun[vertexList, chain]]("«subdivision»(k + 1)"),
					z),
				subdivisions))
	}),
})}

// AffineSubdivisionHomotopy — the homotopy K is a chain homotopy between
// the identity and barycentric subdivision A: on a (k + 1)-simplex w in a
// convex set, ∂K(w) + K(∂w) = w − A(w), where K and A act on ∂w through
// their linear extensions. By induction on k: K(w) is the cone from the
// barycentre on z = w − K(∂w), whose boundary is z less the cone on ∂z;
// the identity one degree down, extended to the chain ∂w, whose boundary
// is zero, makes ∂z the subdivision of ∂w, and the cone on that is A(w).
var AffineSubdivisionHomotopy = affineSubdivisionHomotopyThm{family.Add(registry.ProofEntry{
	Name: "AffineSubdivisionHomotopy",
	Key:  "prop_b8318349bf0ac951",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"convex(S)",
			"w ∈ affine_simplices(S, k + 1)",
		},
		Conclusion: "fun_add(«boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, w)), " +
			"    «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))) = " +
			"fun_add(delta_at(w), fun_neg(affine_subdivision(R, k + 1, w)))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], S *Expr[Set[Fun[Nat, Real]]]) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		a.Induct("k")
		a.Base(
			"on a 1-simplex the homotopy is the cone on the simplex, "+
				"whose boundary is the simplex less the subdivision",
			func(b *Argument) {
				w := b.FixAs[vertexList]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a 1-simplex in S")
				convexS, wIn := given[0], given[1]
				zero := b.TermAs[Nat]("0")
				recursion := b.Conjuncts(
					subdivisionRecursion.At(ring, zero, w),
					"the subdivision of w is the cone on its subdivided boundary",
					"the homotopy of w is the cone on w less the homotopy of its boundary",
					"the simplices of its subdivision are the cones on those of its faces")
				barycentre := b.Have(
					"the barycentre of w lies in S",
					"affine_barycenter(0 + 1, w) ∈ S",
					By(
						AffineBarycenterIn.At(S, b.TermAs[Nat]("0 + 1"), w),
						convexS,
						b.Unfolded(wIn, AffineSimplicesDef)))
				generator := b.Have(
					"the generator at w is a 1-chain",
					"delta_at(w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, 0 + 1))",
					By(free_module.DeltaAtIn.Read(R), wIn))
				linear := b.Have(
					"the boundary out of degree 1 is linear",
					"module_homomorphism(R, «chains»(S, 0 + 1), «chains»(S, 0), «boundary»(0 + 1))",
					By(affineBoundaryHom.Read(R).At(S, zero)))
				boundary := b.Have(
					"so the boundary of the generator at w is a 0-chain",
					"«boundary»(0 + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, 0))",
					By(module_homomorphism.HomIn.Read(linear), generator))
				edges := b.Have(
					"the 1-chains are a module",
					"module_on(R, «chains»(S, 0 + 1))",
					By(free_module.FreeModuleOn.Read(R)))
				degreeZero := b.Conjuncts(
					GroupPremises(
						boundary,
						subdivisionDegreeZero.Read(R).At(
							b.TermAs[Set[vertexList]]("affine_simplices(S, 0)"),
							b.TermAs[chain]("«boundary»(0 + 1, delta_at(w))"))),
					"the homotopy is zero in degree 0, so its extension to the boundary of w is zero",
					"the subdivision is the generator in degree 0, so "+
						"its extension to the boundary of w is that boundary")
				noHomotopy, identity := degreeZero[0], degreeZero[1]
				coned := b.Have(
					"so the homotopy of w is the cone on its generator",
					"affine_subdivision_homotopy(R, 0 + 1, w) = «cone»(affine_barycenter(0 + 1, w), delta_at(w))",
					recursion[1].Rw(),
					noHomotopy.Rw(),
					b.Have(
						"w less the zero chain is w",
						"fun_add(R.add, delta_at(w), fun_neg(R.neg, fun_zero(R.zero))) = delta_at(w)",
						ByChase(Depth(0), edges, generator)).Rw(),
					Basic())
				subdivided := b.Have(
					"and the subdivision of w is the cone on its boundary",
					"affine_subdivision(R, 0 + 1, w) = "+
						"«cone»(affine_barycenter(0 + 1, w), «boundary»(0 + 1, delta_at(w)))",
					recursion[0].Rw(),
					identity.Rw(),
					Basic())
				conedEdge := b.Have(
					"the cone on the boundary of w is a 1-chain",
					"«cone»(affine_barycenter(0 + 1, w), «boundary»(0 + 1, delta_at(w))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, 0 + 1))",
					By(boundary, barycentre, prependSimplex, free_module.FreePushforwardIn.Read(R)))
				b.Show(
					"the boundary of the cone on w is w less the cone on its boundary, the subdivision of w",
					coned.Rw(),
					subdivided.Rw(),
					noHomotopy.Rw(),
					ByChase(
						Depth(0),
						edges,
						generator,
						conedEdge,
						AffineConeBoundary.Read(R).At(
							S, b.TermAs[Fun[Nat, Real]]("affine_barycenter(0 + 1, w)"), zero, b.TermAs[chain]("delta_at(w)")),
						barycentre))
			})
		a.Step(
			"on a (k + 2)-simplex w, the boundary of the cone on w less the "+
				"homotopy of its boundary is that chain less the subdivision of w",
			func(b *Argument, ih Fact) {
				b.Do(Simp(Fwd(nat_arith.Add1)))
				w := b.FixAs[vertexList]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a (k + 2)-simplex in S")
				convexS, wIn := given[0], given[1]
				k := b.TermAs[Nat]("k")
				next := b.TermAs[Nat]("k + 1")
				simplicial := b.Have(
					"the affine simplices of S are a simplicial set",
					"simplicial_set(affine_set(S))",
					By(AffineSetSimplicial))
				recursion := b.Conjuncts(
					subdivisionRecursion.At(ring, next, w),
					"the subdivision of w is the cone on its subdivided boundary",
					"the homotopy of w is the cone on w less the homotopy of its boundary",
					"the simplices of its subdivision are the cones on those of its faces")
				centre := b.TermAs[Fun[Nat, Real]]("affine_barycenter(k + 1 + 1, w)")
				barycentre := b.Have(
					"the barycentre of w lies in S",
					"affine_barycenter(k + 1 + 1, w) ∈ S",
					By(
						AffineBarycenterIn.At(S, b.TermAs[Nat]("k + 1 + 1"), w),
						convexS,
						b.Unfolded(wIn, AffineSimplicesDef)))
				generator := b.Have(
					"the generator at w is a (k + 2)-chain",
					"delta_at(w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
					By(free_module.DeltaAtIn.Read(R), wIn))
				linear := b.Have(
					"the boundary out of degree k + 2 is linear",
					"module_homomorphism(R, «chains»(S, k + 1 + 1), «chains»(S, k + 1), «boundary»(k + 1 + 1))",
					By(affineBoundaryHom.Read(R).At(S, next)))
				boundary := b.Have(
					"so the boundary of the generator at w is a (k + 1)-chain",
					"«boundary»(k + 1 + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					By(module_homomorphism.HomIn.Read(linear), generator))
				homotopies := b.Have(
					"the homotopy of a (k + 1)-simplex is a (k + 2)-chain",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, k + 1)",
						},
						Conclusion: "affine_subdivision_homotopy(R, k + 1, v) ∈ " +
							"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
					},
					By(convexS, AffineSubdivisionChains.Read(R)))
				homotopyOfBoundary := b.Have(
					"the homotopy of the boundary of w is a (k + 2)-chain",
					"«lift»(«homotopy»(k + 1), «boundary»(k + 1 + 1, delta_at(w))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
					By(boundary, homotopies, free_module.FreeLiftIn.Read(R)))
				twoSteps := b.Have(
					"k + 2 is two steps above k",
					"k + 1 + 1 = k + 2",
					ByArith())
				simplicialChain := b.Have(
					"the generator at w is a (k + 2)-chain of affine_set(S)",
					"delta_at(w) ∈ simplicial_chains(R.zero, affine_set(S), R.carrier, k + 2)",
					Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
					twoSteps.RwRev(),
					By(generator))
				cycle := b.Have(
					"the boundary of w is a cycle",
					"«boundary»(k + 1, «boundary»(k + 1 + 1, delta_at(w))) = fun_zero(R.zero)",
					twoSteps.Rw(),
					By(
						simplicial_chain.BoundaryTwice.Read(R).At(
							b.TermAs[simplicial_set.SimplicialOps[vertexList]]("affine_set(S)"),
							k,
							b.TermAs[chain]("delta_at(w)")),
						simplicial,
						simplicialChain))
				onGenerators := b.Have(
					"one degree down the identity holds on every (k + 1)-simplex",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, k + 1)",
						},
						Conclusion: "fun_add(«boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, v)), " +
							"    «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(v)))) = " +
							"fun_add(delta_at(v), fun_neg(affine_subdivision(R, k + 1, v)))",
					},
					By(ih, convexS))
				onBoundary := b.Have(
					"so it holds on the boundary of w, a cycle, with no term for the boundary's boundary",
					"«boundary»(k + 2, «lift»(«homotopy»(k + 1), «boundary»(k + 1 + 1, delta_at(w)))) = "+
						"fun_add(«boundary»(k + 1 + 1, delta_at(w)), "+
						"    fun_neg(«lift»(«subdivision»(k + 1), «boundary»(k + 1 + 1, delta_at(w)))))",
					By(
						homotopyOnCycles.Read(R).At(S, k, b.TermAs[chain]("«boundary»(k + 1 + 1, delta_at(w))")),
						convexS,
						onGenerators,
						boundary,
						cycle))
				subdivisions := b.Have(
					"the subdivision of a (k + 1)-simplex is a (k + 1)-chain",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, k + 1)",
						},
						Conclusion: "affine_subdivision(R, k + 1, v) ∈ " +
							"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					},
					By(convexS, AffineSubdivisionChains.Read(R)))
				subdividedBoundary := b.Have(
					"so the subdivision of the boundary of w is a (k + 1)-chain",
					"«lift»(«subdivision»(k + 1), «boundary»(k + 1 + 1, delta_at(w))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					By(boundary, subdivisions, free_module.FreeLiftIn.Read(R)))
				reduced := b.Have(
					"the boundary of w less the homotopy of its boundary is the subdivision of the boundary of w",
					"«boundary»(k + 1 + 1, "+
						"    fun_add(R.add, "+
						"        delta_at(w), "+
						"        fun_neg(R.neg, «lift»(«homotopy»(k + 1), «boundary»(k + 1 + 1, delta_at(w)))))) = "+
						"«lift»(«subdivision»(k + 1), «boundary»(k + 1 + 1, delta_at(w)))",
					ByChase(Depth(0), linear, onBoundary, generator, homotopyOfBoundary, subdividedBoundary))
				remainder := b.Have(
					"w less the homotopy of its boundary is a (k + 2)-chain",
					"fun_add(R.add, "+
						"    delta_at(w), "+
						"    fun_neg(R.neg, «lift»(«homotopy»(k + 1), «boundary»(k + 1 + 1, delta_at(w))))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
					ByChase(Depth(0), linear, generator, homotopyOfBoundary))
				coneBoundary := b.Simplified(
					GroupPremises(
						barycentre,
						remainder,
						AffineConeBoundary.Read(R).At(S, centre, next,
							b.TermAs[chain]("fun_add(R.add, "+
								"    delta_at(w), "+
								"    fun_neg(R.neg, «lift»(«homotopy»(k + 1), «boundary»(k + 1 + 1, delta_at(w)))))"))),
					Fwd(reduced))
				upper := b.Have(
					"the (k + 2)-chains are a module",
					"module_on(R, «chains»(S, k + 1 + 1))",
					By(free_module.FreeModuleOn.Read(R)))
				subdivisionCone := b.Have(
					"the cone on the subdivision of the boundary of w is a (k + 2)-chain",
					"free_pushforward(R, "+
						"    family_cons(affine_barycenter(k + 1 + 1, w)), "+
						"    «lift»(affine_subdivision(R, k + 1), «boundary»(k + 1 + 1, delta_at(w)))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
					By(subdividedBoundary, barycentre, prependSimplex, free_module.FreePushforwardIn.Read(R)))
				b.Show(
					"the boundary of the homotopy of w is w less the "+
						"homotopy of its boundary, less the subdivision of w",
					recursion[1].Rw(),
					coneBoundary.Rw(),
					recursion[0].Rw(),
					ByChase(
						Depth(0),
						upper,
						generator,
						b.Have(
							"the homotopy of the boundary of w, a (k + 2)-chain",
							"«lift»(affine_subdivision_homotopy(R, k + 1), «boundary»(k + 1 + 1, delta_at(w))) ∈ "+
								"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
							By(homotopyOfBoundary)),
						subdivisionCone))
			})
	}),
})}

// homotopyOnBoundary — on the boundary of a (k + 1)-simplex w in a convex
// set the homotopy one degree down leaves the boundary less its subdivision:
// ∂K(∂w) = ∂w − A(∂w). By cases on k: in degree 0 the homotopy is zero and
// the subdivision the identity; above it the boundary of w is a cycle, where
// the homotopy identity one degree down holds with no term for its
// boundary.
var homotopyOnBoundary = homotopyOnBoundaryThm{family.Add(registry.ProofEntry{
	Name: "homotopyOnBoundary",
	Key:  "prop_2aabf856d187c555",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"convex(S)",
			"w ∈ affine_simplices(S, k + 1)",
		},
		Conclusion: "«boundary»(k + 1, «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))) = " +
			"fun_add(«boundary»(k + 1, delta_at(w)), " +
			"    fun_neg(«lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w)))))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], S *Expr[Set[Fun[Nat, Real]]]) {
		simplicial := a.Have(
			"the affine simplices of S are a simplicial set",
			"simplicial_set(affine_set(S))",
			By(AffineSetSimplicial))
		a.Induct("k")
		a.Base(
			"in degree 0 the homotopy is zero and the subdivision is the identity",
			func(b *Argument) {
				b.FixAs[vertexList]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a 1-simplex in S")
				generator := b.Have(
					"the generator at w is a 1-chain",
					"delta_at(w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, 0 + 1))",
					By(free_module.DeltaAtIn.Read(R), given[1]))
				linear := b.Have(
					"the boundary out of degree 1 is linear",
					"module_homomorphism(R, «chains»(S, 0 + 1), «chains»(S, 0), «boundary»(0 + 1))",
					By(affineBoundaryHom.Read(R).At(S, b.TermAs[Nat]("0"))))
				boundary := b.Have(
					"so the boundary of the generator at w is a 0-chain",
					"«boundary»(0 + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, 0))",
					By(module_homomorphism.HomIn.Read(linear), generator))
				degreeZero := b.Conjuncts(
					GroupPremises(
						boundary,
						subdivisionDegreeZero.Read(R).At(
							b.TermAs[Set[vertexList]]("affine_simplices(S, 0)"),
							b.TermAs[chain]("«boundary»(0 + 1, delta_at(w))"))),
					"the homotopy extended to the boundary of w is zero",
					"and the subdivision extended to it is that boundary")
				b.Show(
					"so the boundary of the zero chain, zero, is the boundary of w less itself",
					degreeZero[0].Rw(),
					degreeZero[1].Rw(),
					ByChase(Depth(0), linear, boundary))
			})
		a.Step(
			"above degree 0 the boundary of w is a cycle, where the homotopy identity one degree down holds",
			func(b *Argument, _ Fact) {
				b.Do(Simp(Fwd(nat_arith.Add1)))
				b.FixAs[vertexList]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a (k + 2)-simplex in S")
				convexS, wIn := given[0], given[1]
				k := b.TermAs[Nat]("k")
				generator := b.Have(
					"the generator at w is a (k + 2)-chain",
					"delta_at(w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1 + 1))",
					By(free_module.DeltaAtIn.Read(R), wIn))
				linear := b.Have(
					"the boundary out of degree k + 2 is linear",
					"module_homomorphism(R, «chains»(S, k + 1 + 1), «chains»(S, k + 1), «boundary»(k + 1 + 1))",
					By(affineBoundaryHom.Read(R).At(S, b.TermAs[Nat]("k + 1"))))
				boundary := b.Have(
					"so the boundary of the generator at w is a (k + 1)-chain",
					"«boundary»(k + 1 + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
					By(module_homomorphism.HomIn.Read(linear), generator))
				twoSteps := b.Have(
					"k + 2 is two steps above k",
					"k + 1 + 1 = k + 2",
					ByArith())
				simplicialChain := b.Have(
					"the generator at w is a (k + 2)-chain of affine_set(S)",
					"delta_at(w) ∈ simplicial_chains(R.zero, affine_set(S), R.carrier, k + 2)",
					Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
					twoSteps.RwRev(),
					By(generator))
				cycle := b.Have(
					"the boundary of w is a cycle",
					"«boundary»(k + 1, «boundary»(k + 1 + 1, delta_at(w))) = fun_zero(R.zero)",
					twoSteps.Rw(),
					By(
						simplicial_chain.BoundaryTwice.Read(R).At(
							b.TermAs[simplicial_set.SimplicialOps[vertexList]]("affine_set(S)"),
							k,
							b.TermAs[chain]("delta_at(w)")),
						simplicial,
						simplicialChain))
				onGenerators := b.Have(
					"one degree down the homotopy identity holds on every (k + 1)-simplex",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(S, k + 1)",
						},
						Conclusion: "fun_add(«boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, v)), " +
							"    «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(v)))) = " +
							"fun_add(delta_at(v), fun_neg(affine_subdivision(R, k + 1, v)))",
					},
					By(convexS, AffineSubdivisionHomotopy.Read(R)))
				onCycle := b.Simplified(
					GroupPremises(
						convexS,
						onGenerators,
						boundary,
						cycle,
						homotopyOnCycles.Read(R).At(S, k, b.TermAs[chain]("«boundary»(k + 1 + 1, delta_at(w))"))),
					Rev(twoSteps))
				b.Show(
					"where the homotopy identity one degree down holds, with no term for the boundary's boundary",
					By(onCycle))
			})
	}),
})}

// AffineSubdivisionChainMap — barycentric subdivision commutes with the
// boundary: on a (k + 1)-simplex w in a convex set, the boundary of the
// subdivision of w is the subdivision of the boundary of w. It is the
// boundary of the homotopy identity ∂K(w) + K(∂w) = w − A(w): the boundary
// kills ∂K(w), and the homotopy one degree down leaves ∂w − A(∂w) on the
// boundary of w.
var AffineSubdivisionChainMap = affineSubdivisionChainMapThm{family.Add(registry.ProofEntry{
	Name: "AffineSubdivisionChainMap",
	Key:  "prop_bf72a5c3df92af77",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"convex(S)",
			"w ∈ affine_simplices(S, k + 1)",
		},
		Conclusion: "«boundary»(k + 1, affine_subdivision(R, k + 1, w)) = " +
			"«lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S *Expr[Set[Fun[Nat, Real]]],
		k *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
		convexS, wIn Fact,
	) {
		simplicial := a.Have(
			"the affine simplices of S are a simplicial set",
			"simplicial_set(affine_set(S))",
			By(AffineSetSimplicial))
		generator := a.Have(
			"the generator at w is a (k + 1)-chain",
			"delta_at(w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			By(free_module.DeltaAtIn.Read(R), wIn))
		linear := a.Have(
			"the boundary out of degree k + 1 is linear",
			"module_homomorphism(R, «chains»(S, k + 1), «chains»(S, k), «boundary»(k + 1))",
			By(affineBoundaryHom.Read(R).At(S, k)))
		boundary := a.Have(
			"so the boundary of the generator at w is a k-chain",
			"«boundary»(k + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k))",
			By(module_homomorphism.HomIn.Read(linear), generator))
		onW := a.Have(
			"the homotopy of w and its subdivision are chains of degree k + 2 and k + 1",
			"affine_subdivision_homotopy(R, k + 1, w) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 2)) ∧ "+
				"affine_subdivision(R, k + 1, w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			ByArith(convexS, wIn, AffineSubdivisionChains.Read(R)))
		homotopy := a.Simplified(GroupPremises(convexS, wIn, AffineSubdivisionHomotopy.Read(R).At(S, k, w)))
		homotopyChain := a.Have(
			"the homotopy of w is a (k + 2)-chain of affine_set(S)",
			"affine_subdivision_homotopy(R, k + 1, w) ∈ "+
				"simplicial_chains(R.zero, affine_set(S), R.carrier, k + 2)",
			Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
			By(onW))
		twice := a.Have(
			"the boundary of the boundary of the homotopy of w is zero",
			"«boundary»(k + 1, «boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, w))) = fun_zero(R.zero)",
			By(
				simplicial_chain.BoundaryTwice.Read(R).At(
					a.TermAs[simplicial_set.SimplicialOps[vertexList]]("affine_set(S)"),
					k,
					a.TermAs[chain]("affine_subdivision_homotopy(R, k + 1, w)")),
				simplicial,
				homotopyChain))
		boundaryOfHomotopy := a.Have(
			"the boundary of the homotopy of w is a (k + 1)-chain",
			"«boundary»(k + 2, affine_subdivision_homotopy(R, k + 1, w)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			ByArith(
				module_homomorphism.HomIn.Read(a.Have(
					"the boundary out of degree k + 2 is linear",
					"module_homomorphism(R, «chains»(S, k + 2), «chains»(S, k + 1), «boundary»(k + 2))",
					ByArith(affineBoundaryHom.Read(R).At(S, a.TermAs[Nat]("k + 1"))))),
				onW))
		belowChains := a.Have(
			"one degree down the homotopy of a k-simplex is a (k + 1)-chain and its subdivision a k-chain",
			Statement{
				Binders: "∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(S, k)",
				},
				Conclusion: "affine_subdivision_homotopy(R, k, v) ∈ " +
					"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1)) ∧ " +
					"affine_subdivision(R, k, v) ∈ finite_supp(R.zero, R.carrier, affine_simplices(S, k))",
			},
			By(convexS, AffineSubdivisionChains.Read(R)))
		homotopyOfBoundary := a.Have(
			"so the homotopy of the boundary of w is a (k + 1)-chain",
			"«lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w))) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(S, k + 1))",
			By(boundary, belowChains, free_module.FreeLiftIn.Read(R)))
		subdividedBoundary := a.Have(
			"and its subdivision a k-chain",
			"«lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w))) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(S, k))",
			By(boundary, belowChains, free_module.FreeLiftIn.Read(R)))
		onBoundary := a.Have(
			"the homotopy one degree down leaves the boundary of w less its subdivision",
			"«boundary»(k + 1, «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))) = "+
				"fun_add(«boundary»(k + 1, delta_at(w)), "+
				"    fun_neg(«lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w)))))",
			By(convexS, wIn, homotopyOnBoundary.Read(R).At(S, k, w)))
		a.Show(
			"the boundary of the homotopy identity at w, the boundary of a boundary being zero",
			ByChase(
				Depth(0),
				linear,
				homotopy,
				twice,
				onBoundary,
				generator,
				onW,
				homotopyOfBoundary,
				subdividedBoundary,
				boundaryOfHomotopy))
	}),
})}

// boundaryNatural — applying a map that fixes the zero sequence to the
// vertices commutes with the boundary of a generator: the faces of L∘v are
// L∘ the faces of v, and the pushforward along v ↦ L∘v is linear, so it
// carries the alternating sum of the generators at the faces of v to that
// at the faces of L∘v.
var boundaryNatural = boundaryNaturalThm{family.Add(registry.ProofEntry{
	Name: "boundaryNatural",
	Key:  "prop_3ff2d4eb1ffd339",
	Reading: "The zero sequence is spelled vec_zero(&0): the statement binds the " +
		"coefficient ring R, which shadows the family's real ring, the one a bare vec_zero reads.",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L:((num → real) → num → real). ∀n:num. ∀v:(num → num → real).",
		Hypotheses: []string{
			"L(vec_zero(&0)) = vec_zero(&0)",
			"v ∈ affine_simplices(𝕌, n + 1)",
		},
		Conclusion: "«boundary»(n + 1, delta_at(«map»(v))) = " +
			"free_pushforward(R, «map», «boundary»(n + 1, delta_at(v)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		n *Expr[Nat],
		v *Arrow[Nat, Fun[Nat, Real]],
		zero, vIn Fact,
	) {
		above := a.TermAs[Nat]("n + 1")
		simplicial := a.Have(
			"the affine simplices of 𝕌 are a simplicial set",
			"simplicial_set(affine_set(𝕌))",
			By(AffineSetSimplicial))
		affineSet := a.TermAs[simplicial_set.SimplicialOps[vertexList]]("affine_set(𝕌)")
		keeps := a.Have(
			"v ↦ L∘v keeps the simplices of every degree",
			"∀m:num. ∀u:(num → num → real). u ∈ affine_simplices(𝕌, m) ⇒ «map»(u) ∈ affine_simplices(𝕌, m)",
			By(zero, set_basic.InUniv, mappedSimplex))
		pushforward := a.Simplified(GroupPremises(
			keeps.At(n),
			free_module.FreePushforwardHom.Read(R).At(
				a.TermAs[Set[vertexList]]("affine_simplices(𝕌, n)"),
				a.TermAs[Set[vertexList]]("affine_simplices(𝕌, n)"),
				a.TermAs[Fun[vertexList, vertexList]]("«map»"))))
		generators := a.Have(
			"the pushforward takes the generator at u to the generator at L∘u",
			"∀u:(num → num → real). free_pushforward(R, «map», delta_at(u)) = delta_at(«map»(u))",
			By(free_module.FreePushforwardDelta.Read(R)))
		mappedIn := a.Have(
			"L∘v is an (n + 1)-simplex",
			"«map»(v) ∈ affine_simplices(𝕌, n + 1)",
			By(vIn, keeps.At(above, v)))
		signs := a.Have(
			"each sign is a scalar",
			"∀i:num. i ∈ 0 .. n + 1 ⇒ alternating_sign(i) ∈ R.carrier",
			By(comm_ring.AlternatingSignIn.Read(R)))
		faces := a.Have(
			"the generators at the faces of v are n-chains",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ∈ 0 .. n + 1",
				},
				Conclusion: "delta_at(tuple_delete(i, v)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(𝕌, n))",
			},
			By(vIn, simplicial_set.FaceIn.Read(simplicial), free_module.DeltaAtIn.Read(R)))
		a.Show(
			"both are the alternating sum of the generators at the faces of L∘v",
			GroupPremises(
				simplicial,
				mappedIn,
				simplicial_chain.BoundaryDelta.Read(R).At(affineSet, n, a.TermAs[vertexList]("«map»(v)"))).Rw(),
			GroupPremises(simplicial, vIn, simplicial_chain.BoundaryDelta.Read(R).At(affineSet, n, v)).Rw(),
			Simp(Fwd(simplicial_chain.FaceSumDef)),
			GroupPremises(
				num_segment.Finite.At(a.TermAs[Nat]("0"), above),
				faces,
				signs,
				module_homomorphism.HomCombination.Read(pushforward).At(
					a.TermAs[Set[Nat]]("0 .. n + 1"),
					a.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(i)"),
					a.TermAs[Fun[Nat, chain]]("λi:num. delta_at(tuple_delete(i, v))"))).Rw(),
			Simp(Fwd(generators), Fwd(carrier.TupleDeleteDef)),
			Refl())
	}),
})}

// coneNatural — the pushforward along v ↦ L∘v carries the cone from b on a
// chain to the cone from L(b) on its pushforward: putting b in front and
// then applying L is applying L and then putting L(b) in front, and two
// pushforwards are the pushforward along the composite.
var coneNatural = coneNaturalThm{family.Add(registry.ProofEntry{
	Name: "coneNatural",
	Key:  "prop_7f69e062e552decc",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀L:((num → real) → num → real). " +
			"∀b:(num → real). " +
			"∀P:set(num → num → real). " +
			"∀c:((num → num → real) → A).",
		Hypotheses: []string{
			"c ∈ finite_supp(R.zero, R.carrier, P)",
		},
		Conclusion: "free_pushforward(R, «map», «cone»(b, c)) = " +
			"«cone»(L(b), free_pushforward(R, «map», c))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		b *Arrow[Nat, Real],
		P *Expr[Set[vertexList]],
		c *Arrow[vertexList, A],
		cIn Fact,
	) {
		mapping := a.TermAs[Fun[vertexList, vertexList]]("«map»")
		cone := a.TermAs[Fun[vertexList, vertexList]]("family_cons(b)")
		mappedCone := a.TermAs[Fun[vertexList, vertexList]]("family_cons(L(b))")
		composite := a.TermAs[Fun[vertexList, vertexList]]("«map» ∘ family_cons(b)")
		same := a.Have(
			"putting b in front and then applying L is applying L and then putting L(b) in front",
			"«map» ∘ family_cons(b) = family_cons(L(b)) ∘ «map»",
			Funext(),
			Simp(Fwd(functions.ComposeApply)),
			By(carrier.EntrywisePrepend))
		a.Show(
			"both are the pushforward along that one composite",
			CalcEq(
				Leg(
					a.TermAs[chain]("free_pushforward(R, «map» ∘ family_cons(b), c)"),
					"two pushforwards are the pushforward along the composite",
					By(
						cIn,
						free_module.FreePushforwardCompose.Read(R).At(P, cone, mapping, composite, c),
						functions.ComposeApply)),
				FinalLeg(
					"which, the composite being the same map, is the "+
						"pushforward along v ↦ L∘v and then the cone from L(b)",
					By(
						cIn,
						same,
						free_module.FreePushforwardCompose.Read(R).At(P, mapping, mappedCone, composite, c),
						functions.ComposeApply)),
			))
	}),
})}

// AffineSubdivisionNatural — barycentric subdivision and its homotopy
// commute with a linear map L applied to the vertices: on the simplex L∘w
// they are the pushforwards, along v ↦ L∘v, of the subdivision and the
// homotopy of w. L carries the barycentre of a simplex to the barycentre
// of its image and deletes the same vertices, so v ↦ L∘v commutes with
// the boundary of a generator and carries the cone from a point b to the
// cone from L(b). By induction on k: one degree down the subdivision and
// the homotopy commute with v ↦ L∘v on every simplex, so their linear
// extensions do, and in degree k + 1 each is a cone on such an extension.
var AffineSubdivisionNatural = affineSubdivisionNaturalThm{family.Add(registry.ProofEntry{
	Name: "AffineSubdivisionNatural",
	Key:  "prop_230c0ff858e740a",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L:((num → real) → num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"vec_linear(real_add, real_mul, L)",
			"w ∈ affine_simplices(𝕌, k)",
		},
		Conclusion: "affine_subdivision(R, k, «map»(w)) = " +
			"free_pushforward(R, «map», affine_subdivision(R, k, w)) ∧ " +
			"affine_subdivision_homotopy(R, k, «map»(w)) = " +
			"free_pushforward(R, «map», affine_subdivision_homotopy(R, k, w))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		linear Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		points := a.TermAs[Set[Fun[Nat, Real]]]("𝕌")
		zero := a.Have(
			"L fixes the zero sequence",
			"L(vec_zero(&0)) = vec_zero(&0)",
			By(linear, vec_space.LinearVecZero.Read(real_ring.CommRing)))
		keeps := a.Have(
			"so v ↦ L∘v keeps the n-simplices: past n the vertices of L∘v are L of the zero sequence",
			"∀n:num. ∀v:(num → num → real). v ∈ affine_simplices(𝕌, n) ⇒ «map»(v) ∈ affine_simplices(𝕌, n)",
			By(zero, set_basic.InUniv, mappedSimplex))
		pushforward := a.Have(
			"the pushforward along v ↦ L∘v is linear on the n-chains",
			"∀n:num. module_homomorphism(R, «chains»(𝕌, n), «chains»(𝕌, n), free_pushforward(R, «map»))",
			By(R, keeps, free_module.FreePushforwardHom))
		generators := a.Have(
			"it takes the generator at v to the generator at L∘v",
			"∀v:(num → num → real). free_pushforward(R, «map», delta_at(v)) = delta_at(«map»(v))",
			By(R, free_module.FreePushforwardDelta))
		boundaries := a.Have(
			"v ↦ L∘v commutes with the boundary of a generator: the faces of L∘v are L∘ the faces of v",
			Statement{
				Binders: "∀n:num. ∀v:(num → num → real).",
				Hypotheses: []string{
					"v ∈ affine_simplices(𝕌, n + 1)",
				},
				Conclusion: "«boundary»(n + 1, delta_at(«map»(v))) = " +
					"free_pushforward(R, «map», «boundary»(n + 1, delta_at(v)))",
			},
			By(R, zero, boundaryNatural))
		cones := a.Have(
			"v ↦ L∘v carries the cone from b on a chain to the cone from L(b) on its pushforward",
			Statement{
				Binders: "∀b:(num → real). ∀n:num. ∀c:((num → num → real) → A).",
				Hypotheses: []string{
					"c ∈ finite_supp(R.zero, R.carrier, affine_simplices(𝕌, n))",
				},
				Conclusion: "free_pushforward(R, «map», «cone»(b, c)) = " +
					"«cone»(L(b), free_pushforward(R, «map», c))",
			},
			By(R, coneNatural))
		a.Induct("k")
		a.Base(
			"in degree 0 the subdivision of w is the generator at w and the homotopy is zero",
			func(b *Argument) {
				vertices := b.Simplified(pushforward.At(b.TermAs[Nat]("0")))
				b.Show(
					"the pushforward takes the generator at w to the generator at L∘w, and keeps zero",
					Simp(Fwd(AffineSubdivisionDef), Fwd(AffineSubdivisionHomotopyDef)),
					By(generators, module_homomorphism.HomZero.Read(vertices)))
			})
		a.Step(
			"in degree k + 1 both are cones from the barycentre on what degree k gives on the boundary",
			func(b *Argument, ih Fact) {
				b.Do(Simp(Fwd(nat_arith.Add1)))
				w := b.FixAs[vertexList]("w")
				wIn := b.Assume()
				k := b.TermAs[Nat]("k")
				next := b.TermAs[Nat]("k + 1")
				centre := b.TermAs[Fun[Nat, Real]]("affine_barycenter(k + 1, w)")
				mapping := b.TermAs[Fun[vertexList, vertexList]]("«map»")
				faces := b.TermAs[chain]("«boundary»(k + 1, delta_at(w))")
				simplices := b.TermAs[Set[vertexList]]("affine_simplices(𝕌, k)")
				chains := b.Have(
					"one degree down the subdivision of a simplex is a k-chain and its homotopy a (k + 1)-chain",
					Statement{
						Binders: "∀v:(num → num → real).",
						Hypotheses: []string{
							"v ∈ affine_simplices(𝕌, k)",
						},
						Conclusion: "affine_subdivision(R, k, v) ∈ " +
							"finite_supp(R.zero, R.carrier, affine_simplices(𝕌, k)) ∧ " +
							"affine_subdivision_homotopy(R, k, v) ∈ finite_supp(R.zero, R.carrier, affine_simplices(𝕌, k + 1))",
					},
					By(R, convex.Univ, AffineSubdivisionChains))
				boundary := b.Have(
					"the boundary of the generator at w is a k-chain",
					"«boundary»(k + 1, delta_at(w)) ∈ finite_supp(R.zero, R.carrier, affine_simplices(𝕌, k))",
					By(
						wIn,
						free_module.DeltaAtIn.Read(R),
						module_homomorphism.HomIn.Read(b.Simplified(affineBoundaryHom.Read(R).At(points, k)))))
				subdivided := b.Have(
					"so the subdivision and the homotopy extended to it are chains of degree k and k + 1",
					"«lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(𝕌, k)) ∧ "+
						"«lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(𝕌, k + 1))",
					By(chains, boundary, free_module.FreeLiftIn.Read(R)))
				subdivision := b.Have(
					"the subdivision of L∘w is the pushforward of the subdivision of w",
					"affine_subdivision(R, k + 1, «map»(w)) = "+
						"free_pushforward(R, «map», affine_subdivision(R, k + 1, w))",
					CalcEq(
						Leg(
							b.TermAs[chain]("free_pushforward(R, "+
								"    family_cons(affine_barycenter(k + 1, «map»(w))), "+
								"    «lift»(«subdivision»(k), «boundary»(k + 1, delta_at(«map»(w)))))"),
							"the subdivision of L∘w is the cone from its barycentre on its subdivided boundary",
							By(subdivisionRecursion.At(ring, k, b.TermAs[vertexList]("«map»(w)")))),
						Leg(
							b.TermAs[chain]("free_pushforward(R, "+
								"    family_cons(L(affine_barycenter(k + 1, w))), "+
								"    «lift»(«subdivision»(k), free_pushforward(R, «map», «boundary»(k + 1, delta_at(w)))))"),
							"its barycentre is L of the barycentre of w, and its boundary the pushforward of the boundary of w",
							Simp(Fwd(barycenterNatural)),
							GroupPremises(wIn, boundaries.At(k, w)).Rw()),
						Leg(
							b.TermAs[chain]("free_pushforward(R, "+
								"    family_cons(L(affine_barycenter(k + 1, w))), "+
								"    free_pushforward(R, «map», «lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w)))))"),
							"the subdivision commutes with v ↦ L∘v on each k-simplex, so its linear extension does",
							By(
								ih,
								chains,
								keeps,
								boundary,
								free_module.FreePushforwardLift.Read(R).At(
									simplices,
									simplices,
									simplices,
									simplices,
									mapping,
									mapping,
									b.TermAs[Fun[vertexList, chain]]("«subdivision»(k)"),
									b.TermAs[Fun[vertexList, chain]]("«subdivision»(k)"),
									faces))),
						Leg(
							b.TermAs[chain](
								"free_pushforward(R, "+
									"    «map», "+
									"    free_pushforward(R, "+
									"        family_cons(affine_barycenter(k + 1, w)), "+
									"        «lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w)))))"),
							"the cone from L(b) on the pushforward is the pushforward of the cone from b",
							By(
								subdivided,
								cones.At(centre, k, b.TermAs[chain]("«lift»(«subdivision»(k), «boundary»(k + 1, delta_at(w)))")))),
						FinalLeg(
							"which is the pushforward of the subdivision of w",
							By(subdivisionRecursion.At(ring, k, w))),
					))
				generator := b.Have(
					"the generator at w is a (k + 1)-chain",
					"delta_at(w) ∈ finite_supp(R.zero, R.carrier, affine_simplices(𝕌, k + 1))",
					By(wIn, free_module.DeltaAtIn.Read(R)))
				upper := b.Have(
					"the (k + 1)-chains are a module",
					"module_on(R, «chains»(𝕌, k + 1))",
					By(free_module.FreeModuleOn.Read(R)))
				remainder := b.Have(
					"the generator at w less the homotopy of its boundary is a (k + 1)-chain",
					"fun_add(R.add, "+
						"    delta_at(w), "+
						"    fun_neg(R.neg, «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w))))) ∈ "+
						"finite_supp(R.zero, R.carrier, affine_simplices(𝕌, k + 1))",
					ByChase(Depth(0), upper, generator, subdivided))
				homotopy := b.Have(
					"the homotopy of L∘w is the pushforward of the homotopy of w",
					"affine_subdivision_homotopy(R, k + 1, «map»(w)) = "+
						"free_pushforward(R, «map», affine_subdivision_homotopy(R, k + 1, w))",
					CalcEq(
						Leg(
							b.TermAs[chain]("free_pushforward(R, "+
								"    family_cons(affine_barycenter(k + 1, «map»(w))), "+
								"    fun_add(R.add, "+
								"        delta_at(«map»(w)), "+
								"        fun_neg(R.neg, «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(«map»(w)))))))"),
							"the homotopy of L∘w is the cone from its barycentre on L∘w less the homotopy of its boundary",
							By(subdivisionRecursion.At(ring, k, b.TermAs[vertexList]("«map»(w)")))),
						Leg(
							b.TermAs[chain]("free_pushforward(R, "+
								"    family_cons(L(affine_barycenter(k + 1, w))), "+
								"    fun_add(R.add, "+
								"        delta_at(«map»(w)), "+
								"        fun_neg(R.neg, "+
								"            «lift»(«homotopy»(k), free_pushforward(R, «map», «boundary»(k + 1, delta_at(w)))))))"),
							"its barycentre is L of the barycentre of w, and its boundary the pushforward of the boundary of w",
							Simp(Fwd(barycenterNatural)),
							GroupPremises(wIn, boundaries.At(k, w)).Rw()),
						Leg(
							b.TermAs[chain]("free_pushforward(R, "+
								"    family_cons(L(affine_barycenter(k + 1, w))), "+
								"    fun_add(R.add, "+
								"        delta_at(«map»(w)), "+
								"        fun_neg(R.neg, "+
								"            free_pushforward(R, «map», «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))))))"),
							"the homotopy commutes with v ↦ L∘v on each k-simplex, so its linear extension does",
							By(
								ih,
								chains,
								keeps,
								boundary,
								free_module.FreePushforwardLift.Read(R).At(
									simplices,
									b.TermAs[Set[vertexList]]("affine_simplices(𝕌, k + 1)"),
									simplices,
									b.TermAs[Set[vertexList]]("affine_simplices(𝕌, k + 1)"),
									mapping,
									mapping,
									b.TermAs[Fun[vertexList, chain]]("«homotopy»(k)"),
									b.TermAs[Fun[vertexList, chain]]("«homotopy»(k)"),
									faces))),
						Leg(
							b.TermAs[chain]("free_pushforward(R, "+
								"    family_cons(L(affine_barycenter(k + 1, w))), "+
								"    free_pushforward(R, "+
								"        «map», "+
								"        fun_add(R.add, "+
								"            delta_at(w), "+
								"            fun_neg(R.neg, «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))))))"),
							"the pushforward is linear and takes the generator at w to the generator at L∘w",
							By(
								generators,
								generator,
								subdivided,
								module_homomorphism.HomSub.At(
									ring,
									b.TermAs[module_record.ModuleOps[A, chain]]("«chains»(𝕌, k + 1)"),
									b.TermAs[module_record.ModuleOps[A, chain]]("«chains»(𝕌, k + 1)"),
									b.TermAs[chainMap]("free_pushforward(R, «map»)"),
									b.TermAs[chain]("delta_at(w)"),
									b.TermAs[chain]("«lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))")),
								pushforward.At(next))),
						Leg(
							b.TermAs[chain](
								"free_pushforward(R, "+
									"    «map», "+
									"    free_pushforward(R, "+
									"        family_cons(affine_barycenter(k + 1, w)), "+
									"        fun_add(R.add, "+
									"            delta_at(w), "+
									"            fun_neg(R.neg, «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))))))"),
							"the cone from L(b) on the pushforward is the pushforward of the cone from b",
							By(
								remainder,
								cones.At(centre, next, b.TermAs[chain](
									"fun_add(R.add, "+
										"    delta_at(w), "+
										"    fun_neg(R.neg, «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(w)))))")))),
						FinalLeg(
							"which is the pushforward of the homotopy of w",
							By(subdivisionRecursion.At(ring, k, w))),
					))
				b.Show(
					"the two halves",
					By(subdivision, homotopy))
			})
	}),
})}
