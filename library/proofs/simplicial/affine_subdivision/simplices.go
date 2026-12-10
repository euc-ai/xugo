// simplices.go — the combinatorics of vertex lists. The affine simplices
// of a set of sequences are a simplicial set: a face reads the list
// through the coface, which skips an index, and a degeneracy through the
// codegeneracy, which repeats one, so the simplicial identities are the
// cosimplicial identities of the index maps and hold of every list. A
// point of S put in front of an n-simplex in S is an (n + 1)-simplex in S;
// a map applied to every vertex commutes with putting a point in front
// and with deleting a vertex. The simplices of the subdivision and of its
// iterates of a k-simplex in a convex set are k-simplices there, they are
// carried along a linear map applied to the vertices, and a simplex of an
// iterate of a face is a face of a simplex of the same iterate.

package affine_subdivision

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// AffineSetSimplicial — the affine simplices of any set of sequences,
// their faces deleting a vertex and their degeneracies repeating one,
// form a simplicial set. A face of an (n + 1)-simplex reads its vertex
// list at j below i and at j + 1 from i on, and a degeneracy of an
// n-simplex at j up to i and at j − 1 past it: up to the new dimension
// each reads vertices of the simplex, and past it each reads the simplex
// past its own dimension, where it is the zero sequence. The identities
// hold of every vertex list: with the deletion read through its
// definition, each equates two index maps, which arithmetic decides.
var AffineSetSimplicial = affineSetSimplicialThm{family.Add(registry.ProofEntry{
	Name: "AffineSetSimplicial",
	Key:  "prop_72b7acf442deee12",
	Build: family.Instance(simplicial_set.SimplicialSet, "∀S:set(num → real). "+
		"    simplicial_set(affine_set(S))",
		Case(
			"a face of an (n + 1)-simplex is an n-simplex",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("n")
				a.FixAs[Nat]("i")
				a.FixAs[Fun[Nat, Fun[Nat, Real]]]("x")
				parts := a.Conjuncts(
					a.Assume(),
					"x is an (n + 1)-simplex in S",
					"and i indexes one of its n + 2 faces")
				xIn, iUpTo := parts[0], parts[1]
				clauses := a.Conjuncts(
					a.Unfolded(xIn, AffineSimplicesDef),
					"the vertices of x up to n + 1 lie in S",
					"and past n + 1 it is the zero sequence")
				inS, zeroPast := clauses[0], clauses[1]
				vertices := a.Have(
					"the face reads x at j below i and at j + 1 from i on: up to n, vertices of x",
					"∀j:num. j ≤ n ⇒ tuple_delete(i, x, j) ∈ S",
					Unfold(carrier.TupleDeleteDef),
					ByArith(inS))
				padded := a.Have(
					"an index past n is at least i, where the face reads x one step ahead, past n + 1",
					"∀j:num. n < j ⇒ tuple_delete(i, x, j) = vec_zero",
					Unfold(carrier.TupleDeleteDef),
					ByArith(iUpTo, zeroPast))
				a.Show(
					"these are the two clauses of an n-simplex in S",
					Unfold(AffineSimplicesDef),
					By(vertices, padded))
			})),
		Case(
			"a degeneracy of an n-simplex is an (n + 1)-simplex",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("n")
				a.FixAs[Nat]("i")
				a.FixAs[Fun[Nat, Fun[Nat, Real]]]("x")
				parts := a.Conjuncts(
					a.Assume(),
					"x is an n-simplex in S",
					"and i indexes one of its n + 1 degeneracies")
				xIn, iUpTo := parts[0], parts[1]
				clauses := a.Conjuncts(
					a.Unfolded(xIn, AffineSimplicesDef),
					"the vertices of x up to n lie in S",
					"and past n it is the zero sequence")
				inS, zeroPast := clauses[0], clauses[1]
				vertices := a.Have(
					"the degeneracy reads x at j up to i ≤ n and at j − 1 past i: up to n + 1, vertices of x",
					"∀j:num. j ≤ n + 1 ⇒ x(COND(j ≤ i, j, j - 1)) ∈ S",
					ByArith(iUpTo, inS))
				padded := a.Have(
					"an index past n + 1 is past i, where the degeneracy reads x one step behind, past n",
					"∀j:num. n + 1 < j ⇒ x(COND(j ≤ i, j, j - 1)) = vec_zero",
					ByArith(iUpTo, zeroPast))
				a.Show(
					"these are the two clauses of an (n + 1)-simplex in S",
					Unfold(AffineSimplicesDef),
					By(vertices, padded))
			})),
		Case(
			"d_i d_j = d_{j−1} d_i for i < j",
			Unfold(carrier.TupleDeleteDef),
			ByArith()),
		Case(
			"s_i s_j = s_{j+1} s_i for i ≤ j",
			ByArith()),
		Case(
			"d_i s_j = s_{j−1} d_i for i < j",
			Unfold(carrier.TupleDeleteDef),
			ByArith()),
		Case(
			"d_i s_i is the identity",
			Unfold(carrier.TupleDeleteDef),
			Funext(),
			ByArith()),
		Case(
			"so is d_{i+1} s_i",
			Unfold(carrier.TupleDeleteDef),
			Funext(),
			ByArith()),
		Case(
			"d_i s_j = s_j d_{i−1} for i > j + 1",
			Unfold(carrier.TupleDeleteDef),
			ByArith()),
	),
})}

// prependSimplex — a point of S put in front of an n-simplex in S gives
// an (n + 1)-simplex in S: the new list reads the point at 0 and the old
// list one place back after it.
var prependSimplex = prependSimplexThm{family.Add(registry.ProofEntry{
	Name: "prependSimplex",
	Key:  "prop_a486ab7bf8868169",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀b:(num → real). ∀n:num. ∀x:(num → num → real).",
		Hypotheses: []string{
			"b ∈ S",
			"x ∈ affine_simplices(S, n)",
		},
		Conclusion: "family_cons(b, x) ∈ affine_simplices(S, n + 1)",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], b *Arrow[Nat, Real], n *Expr[Nat],
		x *Arrow[Nat, Fun[Nat, Real]], bIn, xIn Fact) {
		clauses := a.Conjuncts(
			a.Unfolded(xIn, AffineSimplicesDef),
			"the vertices of x up to n lie in S",
			"and past n it is the zero sequence")
		inS, zeroPast := clauses[0], clauses[1]
		vertices := a.Have(
			"the new list reads b at 0 and x(j − 1) after it: up to n + 1, points of S",
			"∀j:num. j ≤ n + 1 ⇒ family_cons(b, x, j) ∈ S",
			Simp(Fwd(carrier.PrependEntries)),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"at j = 0 it is b, and past 0 the vertex x(j − 1) with j − 1 ≤ n",
					CondRewrite(),
					ByArith(inS.At(c.TermAs[Nat]("j - 1")), bIn))
			}))
		padded := a.Have(
			"past n + 1 the new list reads x past n, the zero sequence",
			"∀j:num. n + 1 < j ⇒ family_cons(b, x, j) = vec_zero",
			Simp(Fwd(carrier.PrependEntries)),
			ByArith(zeroPast))
		a.Show(
			"these are the two clauses of an (n + 1)-simplex in S",
			Unfold(AffineSimplicesDef),
			By(vertices, padded))
	}),
})}

// mappedSimplex — a map that fixes the zero sequence and carries S into T,
// applied to each vertex of an n-simplex in S, gives an n-simplex in T: up
// to n the vertices are images of points of S, and past n images of the
// zero sequence.
var mappedSimplex = mappedSimplexThm{family.Add(registry.ProofEntry{
	Name: "mappedSimplex",
	Key:  "prop_93b852274abec1bd",
	Build: family.Theorem(Statement{
		Binders: "∀L:((num → real) → num → real). ∀S T:set(num → real). ∀n:num. ∀v:(num → num → real).",
		Hypotheses: []string{
			"L(vec_zero) = vec_zero",
			"∀x:(num → real). x ∈ S ⇒ L(x) ∈ T",
			"v ∈ affine_simplices(S, n)",
		},
		Conclusion: "(λj:num. L(v(j))) ∈ affine_simplices(T, n)",
	}, func(
		a *Argument,
		L *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		S, T *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		v *Arrow[Nat, Fun[Nat, Real]],
		zero, image, vIn Fact,
	) {
		padded := a.Conjuncts(
			a.Unfolded(vIn, AffineSimplicesDef),
			"the vertices of v up to n lie in S",
			"and past n it is the zero sequence")
		a.Show(
			"so up to n the vertices of L∘v lie in T, and past n they are L of the zero sequence",
			Unfold(AffineSimplicesDef),
			By(zero, image, padded[0], padded[1]))
	}),
})}

// AffineSubdivisionSimplicesIn — the simplices of the subdivision of a
// k-simplex in a convex set S are k-simplices in S. By induction on k: a
// simplex of the subdivision of a (k + 1)-simplex w puts the barycentre of
// w, a point of S, in front of a simplex of the subdivision of a face of
// w, which is a k-simplex in S.
var AffineSubdivisionSimplicesIn = affineSubdivisionSimplicesInThm{family.Add(registry.ProofEntry{
	Name: "AffineSubdivisionSimplicesIn",
	Key:  "prop_ece545043c772875",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"convex(S)",
			"w ∈ affine_simplices(S, k)",
		},
		Conclusion: "affine_subdivision_simplices(k, w) ⊆ affine_simplices(S, k)",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]]) {
		simplicial := a.Have(
			"the affine simplices of S are a simplicial set",
			"simplicial_set(affine_set(S))",
			By(AffineSetSimplicial))
		a.Induct("k")
		a.Base(
			"a vertex in S is the one simplex of its subdivision",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a vertex in S")
				b.Show(
					"the subdivision of a vertex is the vertex alone",
					Simp(Fwd(AffineSubdivisionSimplicesDef)),
					BySets(given[1]))
			})
		a.Step(
			"each simplex of the subdivision of w puts the barycentre "+
				"in front of a simplex of the subdivision of a face",
			func(b *Argument, ih Fact) {
				w := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				given := b.Conjuncts(
					b.Assume(),
					"S is convex",
					"w is a (k + 1)-simplex in S")
				convexS, wIn := given[0], given[1]
				k := b.TermAs[Nat]("k")
				barycentre := b.Have(
					"the barycentre of w lies in S",
					"affine_barycenter(k + 1, w) ∈ S",
					ByArith(
						AffineBarycenterIn.At(S, b.TermAs[Nat]("k + 1"), w),
						convexS,
						b.Unfolded(wIn, AffineSimplicesDef)))
				cones := b.Have(
					"the barycentre in front of a simplex of the subdivision of a face is a (k + 1)-simplex in S",
					Statement{
						Binders: "∀i:num. ∀v:(num → num → real).",
						Hypotheses: []string{
							"i ≤ k + 1",
							"v ∈ affine_subdivision_simplices(k, tuple_delete(i, w))",
						},
						Conclusion: "family_cons(affine_barycenter(k + 1, w), v) ∈ affine_simplices(S, suc(k))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						v := c.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
						onFace := c.Conjuncts(
							c.Assume(),
							"i indexes a face of w",
							"v is a simplex of the subdivision of that face")
						face := c.Have(
							"the face of w at i is a k-simplex in S",
							"tuple_delete(i, w) ∈ affine_simplices(S, k)",
							ByArith(simplicial_set.FaceIn.Read(simplicial).At(k, i, w), wIn, onFace[0]))
						inS := c.Have(
							"so the simplices of its subdivision are k-simplices in S",
							"v ∈ affine_simplices(S, k)",
							BySets(ih.At(c.TermAs[Fun[Nat, Fun[Nat, Real]]]("tuple_delete(i, w)")), convexS, face, onFace[1]))
						c.Show(
							"and the barycentre, a point of S, in front of it is a (k + 1)-simplex in S",
							ByArith(
								prependSimplex.At(S, c.TermAs[Fun[Nat, Real]]("affine_barycenter(k + 1, w)"), k, v),
								barycentre,
								inS))
					}))
				b.Show(
					"so every simplex of the subdivision of w is a (k + 1)-simplex in S",
					Simp(Fwd(AffineSubdivisionSimplicesDef)),
					BySets(cones))
			})
	}),
})}

// AffineSubdivisionSimplicesNatural — the simplices of the barycentric
// subdivision of L∘w are the images under v ↦ L∘v of the simplices of the
// subdivision of w, for a linear map L. By induction on k: a simplex of
// the subdivision of L∘w puts the barycentre of L∘w, which is L of the
// barycentre of w, in front of a simplex of the subdivision of a face of
// L∘w, which is L∘ a face of w; and putting L(b) in front of L∘u is
// applying L to b put in front of u.
var AffineSubdivisionSimplicesNatural = affineSubdivisionSimplicesNaturalThm{family.Add(registry.ProofEntry{
	Name: "AffineSubdivisionSimplicesNatural",
	Key:  "prop_d078582c8d10c767",
	Build: family.Theorem(Statement{
		Binders: "∀L:((num → real) → num → real). ∀k:num. ∀w:(num → num → real).",
		Hypotheses: []string{
			"vec_linear(L)",
		},
		Conclusion: "affine_subdivision_simplices(k, «map»(w)) = " +
			"image(«map», affine_subdivision_simplices(k, w))",
	}, func(a *Argument, L *Arrow[Fun[Nat, Real], Fun[Nat, Real]], linear Fact) {
		barycentres := a.Have(
			"L carries the barycentre of a list to the barycentre of the images of its vertices",
			"∀n:num. ∀v:(num → num → real). affine_barycenter(n, «map»(v)) = L(affine_barycenter(n, v))",
			By(linear, barycenterNatural))
		prepend := a.Have(
			"putting L(b) in front of L∘v is applying L to b put in front of v",
			"∀b:(num → real). ∀v:(num → num → real). «map»(family_cons(b, v)) = family_cons(L(b), «map»(v))",
			By(carrier.EntrywisePrepend))
		a.Induct("k")
		a.Base(
			"in degree 0 the subdivision of w is {w}, and that of L∘w is {L∘w}, the image of {w}",
			Simp(Fwd(AffineSubdivisionSimplicesDef)),
			BySets())
		a.Step(
			"each simplex of the subdivision of L∘w puts L of the barycentre "+
				"of w in front of L∘ a simplex of the subdivision of a face of w",
			func(b *Argument, ih Fact) {
				b.FixAs[vertexList]("w")
				faces := b.Have(
					"the faces of L∘w are L∘ the faces of w, so the simplices of their subdivisions are the images",
					"∀i:num. "+
						"    affine_subdivision_simplices(k, tuple_delete(i, «map»(w))) = "+
						"    image(«map», affine_subdivision_simplices(k, tuple_delete(i, w)))",
					Unfold(carrier.TupleDeleteDef),
					By(ih))
				b.Show(
					"the subdivision of L∘w is L∘ the subdivision of w",
					Simp(Fwd(nat_arith.Add1)),
					CalcEq(
						Leg(
							b.TermAs[Set[vertexList]]("{family_cons(L(affine_barycenter(k + 1, w)), v) | "+
								"    i:num, "+
								"    v:(num → num → real) | "+
								"    i ≤ k + 1 ∧ v ∈ image(«map», affine_subdivision_simplices(k, tuple_delete(i, w)))}"),
							"its barycentre is L of the barycentre of w, and its faces' simplices the images of those of w",
							Simp(Fwd(subdivisionRecursion)),
							Simp(Fwd(barycentres)),
							Simp(Fwd(faces)),
							Basic()),
						Leg(
							b.TermAs[Set[vertexList]]("{family_cons(L(affine_barycenter(k + 1, w)), «map»(u)) | "+
								"    i:num, "+
								"    u:(num → num → real) | "+
								"    i ≤ k + 1 ∧ u ∈ affine_subdivision_simplices(k, tuple_delete(i, w))}"),
							"a member of an image is L∘ a member of the set imaged",
							BySets()),
						Leg(
							b.TermAs[Set[vertexList]]("{«map»(family_cons(affine_barycenter(k + 1, w), u)) | "+
								"    i:num, "+
								"    u:(num → num → real) | "+
								"    i ≤ k + 1 ∧ u ∈ affine_subdivision_simplices(k, tuple_delete(i, w))}"),
							"putting L(b) in front of L∘u is applying L to b put in front of u",
							Simp(Fwd(prepend)),
							Basic()),
						FinalLeg(
							"which is the image of the simplices of the subdivision of w",
							Simp(Fwd(subdivisionRecursion)),
							BySets()),
					))
			})
	}),
})}

// IterateSimplicesIn — the simplices of every iterated barycentric
// subdivision of a k-simplex in a convex set S are k-simplices in S. By
// induction on the number m of subdivisions: a simplex of the (m + 1)-th
// iterate lies in the subdivision of a simplex of the m-th, a k-simplex in
// S, and subdivision keeps the k-simplices of S in S.
var IterateSimplicesIn = iterateSimplicesInThm{family.Add(registry.ProofEntry{
	Name: "IterateSimplicesIn",
	Key:  "prop_c5bdabcb66229486",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀k:num. ∀w:(num → num → real). ∀m:num.",
		Hypotheses: []string{
			"convex(S)",
			"w ∈ affine_simplices(S, k)",
		},
		Conclusion: "affine_subdivision_iterate_simplices(m, k, w) ⊆ affine_simplices(S, k)",
	}, func(
		a *Argument,
		S *Expr[Set[Fun[Nat, Real]]],
		k *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
		convexS, wIn Fact,
	) {
		a.Induct("m")
		a.Base(
			"no subdivision leaves w alone, a k-simplex in S",
			Simp(Fwd(AffineSubdivisionIterateSimplicesDef), Fwd(set_order.SingSubset)),
			By(wIn))
		a.Step(
			"a simplex of the (m + 1)-th iterate is a simplex of the subdivision of a simplex of the m-th",
			func(b *Argument, ih Fact) {
				b.Show(
					"which is a k-simplex in S by induction, and subdivision keeps the k-simplices of S in S",
					Simp(Fwd(AffineSubdivisionIterateSimplicesDef)),
					BySets(convexS, ih, AffineSubdivisionSimplicesIn))
			})
	}),
})}

// IterateSimplicesNatural — a linear map applied to the vertices carries the iterated
// subdivisions of w into those of its image. By induction on m: a simplex v of
// the (m + 1)-th iterate lies in the subdivision of a simplex x of the m-th,
// the image of x lies in the m-th iterate of the image of w by induction, and
// the subdivision of the image of x is the image of the subdivision of x.
var IterateSimplicesNatural = iterateSimplicesNaturalThm{family.Add(registry.ProofEntry{
	Name: "IterateSimplicesNatural",
	Key:  "prop_2b555d621cc63a3f",
	Build: family.Theorem(Statement{
		Binders: "∀L:((num → real) → num → real). " +
			"∀k:num. " +
			"∀w:(num → num → real). " +
			"∀m:num. " +
			"∀v:(num → num → real).",
		Hypotheses: []string{
			"vec_linear(L)",
			"v ∈ affine_subdivision_iterate_simplices(m, k, w)",
		},
		Conclusion: "«map»(v) ∈ affine_subdivision_iterate_simplices(m, k, «map»(w))",
	}, func(
		a *Argument,
		L *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		linear Fact,
		k *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
	) {
		type vertices = Fun2[Nat, Nat, Real]
		a.Induct("m")
		a.Base(
			"the 0-th iterate of w is w alone, and that of its image is its image alone",
			func(b *Argument) {
				b.FixAs[vertices]("v")
				itself := b.Simplified(b.Assume(), Fwd(AffineSubdivisionIterateSimplicesDef), Fwd(set_basic.InSing))
				b.Show(
					"v being w, its image is the image of w",
					Simp(Fwd(AffineSubdivisionIterateSimplicesDef), Fwd(set_basic.InSing)),
					By(Normalized, itself))
			})
		a.Step(
			"a simplex v of the (m + 1)-th iterate is a simplex of the subdivision of a simplex x of the m-th",
			func(b *Argument, ih Fact) {
				b.FixAs[vertices]("v")
				x, from := b.UnpackAs[vertices](
					b.Simplified(b.Assume(), Fwd(AffineSubdivisionIterateSimplicesDef)),
					"x")
				parent := b.Conjuncts(
					from,
					"x is a simplex of the m-th iterate of w",
					"v is a simplex of the subdivision of x")
				image := b.TermAs[Fun[vertices, vertices]]("«map»")
				child := b.Have(
					"the image of v is a simplex of the subdivision of the "+
						"image of x, which is the image of the subdivision of x",
					"«map»(v) ∈ affine_subdivision_simplices(k, «map»(x))",
					By(
						parent[1],
						linear,
						AffineSubdivisionSimplicesNatural.At(L, k, x),
						set_basic.InImage.At(
							image,
							b.TermAs[Set[vertices]]("affine_subdivision_simplices(k, x)"),
							b.TermAs[vertices]("«map»(v)"))))
				b.Show(
					"the image of x lies in the m-th iterate of the image "+
						"of w by induction, so that of v lies in the next",
					Simp(Fwd(AffineSubdivisionIterateSimplicesDef)),
					By(parent[0], linear, ih.At(x), child))
			})
	}),
})}

// SubdivisionFaceSimplex — a simplex v of the subdivision of the i-th
// face of a (k + 1)-simplex w is the first face of a simplex of the
// subdivision of w: the barycentre of w put in front of v is one, by the
// recursion that defines the subdivision, and deleting its first vertex
// gives v back.
var SubdivisionFaceSimplex = subdivisionFaceSimplexThm{family.Add(registry.ProofEntry{
	Name: "SubdivisionFaceSimplex",
	Key:  "prop_889d72fa49e318db",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀w:(num → num → real). ∀i:num. ∀v:(num → num → real).",
		Hypotheses: []string{
			"i ≤ k + 1",
			"v ∈ affine_subdivision_simplices(k, tuple_delete(i, w))",
		},
		Conclusion: "∃u:(num → num → real). " +
			"    u ∈ affine_subdivision_simplices(k + 1, w) ∧ v = tuple_delete(0, u)",
	}, func(
		a *Argument,
		k *Expr[Nat],
		w *Arrow[Nat, Fun[Nat, Real]],
		i *Expr[Nat],
		v *Arrow[Nat, Fun[Nat, Real]],
		iBound, vIn Fact,
	) {
		a.Take(a.TermAs[Fun[Nat, Fun[Nat, Real]]]("family_cons(affine_barycenter(k + 1, w), v)"))
		a.Show(
			"the barycentre of w in front of v is a simplex of the "+
				"subdivision of w, and deleting its first vertex gives v back",
			Simp(Rev(nat_arith.Add1), Fwd(AffineSubdivisionSimplicesDef), Fwd(carrier.DeleteFirstOfPrepend)),
			By(iBound, vIn, nat_arith.Add1.At(k)))
	}),
})}

// IteratedFaceSimplex — a simplex v of the m-th iterated subdivision of
// the i-th face of a (k + 1)-simplex w is a face of a simplex of the m-th
// iterated subdivision of w. By induction on m: at m = 0, v is the i-th
// face of w itself. A simplex v of the (m + 1)-th iterate lies in the
// subdivision of a simplex x of the m-th, which is the j-th face of a
// simplex y of the m-th iterate of w by induction; so v is the first face
// of a simplex u of the subdivision of y, a simplex of the (m + 1)-th
// iterate of w.
var IteratedFaceSimplex = iteratedFaceSimplexThm{family.Add(registry.ProofEntry{
	Name: "IteratedFaceSimplex",
	Key:  "prop_db9ee37df6d64b16",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀w:(num → num → real). ∀i m:num. ∀v:(num → num → real).",
		Hypotheses: []string{
			"i ≤ k + 1",
			"v ∈ affine_subdivision_iterate_simplices(m, k, tuple_delete(i, w))",
		},
		Conclusion: "∃u:(num → num → real). ∃j:num. " +
			"    u ∈ affine_subdivision_iterate_simplices(m, k + 1, w) ∧ j ≤ k + 1 ∧ v = tuple_delete(j, u)",
	}, func(a *Argument, k *Expr[Nat], w *Arrow[Nat, Fun[Nat, Real]], i *Expr[Nat], iBound Fact) {
		a.Induct("m")
		a.Base(
			"the 0-th iterate of the face is the face alone",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				itself := b.Simplified(b.Assume(), Fwd(AffineSubdivisionIterateSimplicesDef), Fwd(set_basic.InSing))
				b.Take(w)
				b.Take(i)
				b.Show(
					"w is the one simplex of the 0-th iterate of w, and v is its i-th face",
					Simp(Fwd(AffineSubdivisionIterateSimplicesDef), Fwd(set_basic.InSing)),
					By(iBound, itself))
			})
		a.Step(
			"a simplex v of the (m + 1)-th iterate of the face is "+
				"a simplex of the subdivision of a simplex x of the m-th",
			func(b *Argument, ih Fact) {
				v := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("v")
				x, from := b.UnpackAs[Fun[Nat, Fun[Nat, Real]]](
					b.Simplified(b.Assume(), Fwd(AffineSubdivisionIterateSimplicesDef)),
					"x")
				parts := b.Conjuncts(
					from,
					"x is a simplex of the m-th iterate of the face",
					"v is a simplex of the subdivision of x")
				y, j, coface := b.Unpack2As[Fun[Nat, Fun[Nat, Real]], Nat](
					GroupPremises(parts[0], ih.At(x)),
					"y",
					"j")
				face := b.Conjuncts(
					coface,
					"y is a simplex of the m-th iterate of w",
					"j indexes a face of y",
					"x is the j-th face of y")
				u, cone := b.ObtainAs[Fun[Nat, Fun[Nat, Real]]](
					"v lies in the subdivision of the j-th face of y, so it "+
						"is the first face of a simplex u of the subdivision of y",
					"∃u:(num → num → real). u ∈ affine_subdivision_simplices(k + 1, y) ∧ v = tuple_delete(0, u)",
					By(face[1], face[2], parts[1], SubdivisionFaceSimplex.At(k, y, j, v)))
				b.Take(u)
				b.Take(b.TermAs[Nat]("0"))
				b.Show(
					"u lies in the (m + 1)-th iterate of w, being a "+
						"simplex of the subdivision of y, and v is its 0-th face",
					Simp(Fwd(AffineSubdivisionIterateSimplicesDef)),
					By(cone, face[0], nat_order.ZeroLessEq.At(b.TermAs[Nat]("k + 1"))))
			})
	}),
})}
