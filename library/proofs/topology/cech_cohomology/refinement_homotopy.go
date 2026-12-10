// refinement_homotopy.go — the prism between two refinements r and s of a
// cover U by a cover V. Its i-th tuple over a tuple t of degree n has
// degree n + 1: the entries of t up to i read through s, then the entries
// of t from i on read through r. Deleting an entry of a prism tuple gives t
// refined by r or s at the two ends, agrees for adjacent prisms in the
// middle, and otherwise is a prism tuple of a face of t; reading cochains
// at the prism tuples, these are the cosimplicial homotopy identities, so
// the alternating sum of the faces is a homotopy between the two
// refinement maps.

package cech_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
)

// cechPrismTupleDef — the i-th prism tuple of t: degree fst(t) + 1, the
// entries 0 .. i of t read through s, then the entries i .. fst(t) of t
// read through r, one place on.
var cechPrismTupleDef = cechPrismTupleDefThm{family.Define(registry.DefEntry{
	Name:  "cechPrismTupleDef",
	Key:   "prop_3418aaf48144b2ca",
	Const: "cech_prism_tuple",
	Type:  "(num → num) → (num → num) → num → prod(num, num → num) → prod(num, num → num)",
	Equations: []string{
		"∀r s:(num → num). ∀i:num. ∀t:prod(num, num → num). " +
			"    cech_prism_tuple(r, s, i, t) = " +
			"    (fst(t) + 1, λj:num. COND(j ≤ fst(t) + 1, COND(j ≤ i, s(snd(t, j)), r(snd(t, j - 1))), 0))",
	},
	Reading: "The entry i of t appears twice, through s at place i " +
		"and through r at place i + 1; past the degree the tuple is zero.",
})}

// cechRefineTupleIndices — refining a tuple of degree n keeps its degree
// and its zero tail.
var cechRefineTupleIndices = cechRefineTupleIndicesThm{family.Add(registry.ProofEntry{
	Name: "cechRefineTupleIndices",
	Key:  "prop_b65f143da54b016b",
	Build: family.Theorem(Statement{
		Binders:    "∀r:(num → num). ∀n:num. ∀t:prod(num, num → num).",
		Hypotheses: []string{"t ∈ cech_indices(n)"},
		Conclusion: "cech_refine_tuple(r, t) ∈ cech_indices(n)",
	}, func(a *Argument, r *Arrow[Nat, Nat], n *Expr[Nat], t *Expr[cechTuple], tuple Fact) {
		shape := a.Have(
			"t has degree n and is zero past it",
			"fst(t) = n ∧ (∀k:num. n < k ⇒ snd(t, k) = 0)",
			BySets(tuple, cechIndicesDef.At(n)))
		degree := a.Have(
			"the refined tuple has degree n",
			"fst(cech_refine_tuple(r, t)) = n",
			Simp(Fwd(cechRefineTupleDef), Fwd(pairs.Fst)),
			ByArith(shape))
		tail := a.Have(
			"and is zero past it",
			"∀k:num. n < k ⇒ snd(cech_refine_tuple(r, t), k) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				above := b.Assume()
				b.Show(
					"past the degree the refinement pads with zero",
					Simp(Fwd(cechRefineTupleDef), Fwd(pairs.Snd)),
					ByArith(above, shape))
			}))
		a.Show(
			"so it is a tuple of degree n",
			BySets(degree, tail, cechIndicesDef.At(n)))
	}),
})}

// cechPrismFace — a prism tuple of a tuple of degree n on V is a tuple of
// degree n + 1 on U, and when V refines U through both r and s its
// intersection on U contains that of t on V: each of its sets is the set of
// r or of s at an entry of t, which contains the set of V there.
var cechPrismFace = cechPrismFaceThm{family.Add(registry.ProofEntry{
	Name: "cechPrismFace",
	Key:  "prop_3f716ca2ea5f5dd",
	Build: family.Theorem(Statement{
		Binders: "∀U V:(num → set(A)). ∀r s:(num → num). ∀n i:num. ∀t:prod(num, num → num).",
		Hypotheses: []string{
			"∀j:num. V(j) ⊆ U(r(j)) ∧ V(j) ⊆ U(s(j))",
			"i ≤ n",
			"t ∈ cech_indices(n)",
		},
		Conclusion: "cech_prism_tuple(r, s, i, t) ∈ cech_indices(n + 1) ∧ " +
			"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, i, t))",
	}, func(
		a *Argument,
		U, V *Arrow[Nat, Set[A]],
		r, s *Arrow[Nat, Nat],
		n, i *Expr[Nat],
		t *Expr[cechTuple],
		refines, index, tuple Fact,
	) {
		prism := a.TermAs[cechTuple]("cech_prism_tuple(r, s, i, t)")
		shape := a.Have(
			"t has degree n and is zero past it",
			"fst(t) = n ∧ (∀k:num. n < k ⇒ snd(t, k) = 0)",
			BySets(tuple, cechIndicesDef.At(n)))
		degree := a.Have(
			"the prism tuple has degree n + 1",
			"fst(cech_prism_tuple(r, s, i, t)) = n + 1",
			Simp(Fwd(cechPrismTupleDef), Fwd(pairs.Fst)),
			ByArith(shape))
		tail := a.Have(
			"and is zero past it",
			"∀k:num. n + 1 < k ⇒ snd(cech_prism_tuple(r, s, i, t), k) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				above := b.Assume()
				b.Show(
					"past its degree the prism tuple is zero",
					Simp(Fwd(cechPrismTupleDef), Fwd(pairs.Snd)),
					ByArith(above, shape))
			}))
		inDegree := a.Have(
			"so it is a tuple of degree n + 1",
			"cech_prism_tuple(r, s, i, t) ∈ cech_indices(n + 1)",
			BySets(degree, tail, cechIndicesDef.At(a.TermAs[Nat]("n + 1"))))
		covers := a.Have(
			"every set of the prism tuple on U contains a set of t on V",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"k ≤ fst(cech_prism_tuple(r, s, i, t))",
				},
				Conclusion: "∃j:num. j ≤ fst(t) ∧ V(snd(t, j)) ⊆ U(snd(cech_prism_tuple(r, s, i, t), k))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				within := b.Assume()
				b.Cases(b.Term("k ≤ i"))
				b.When(
					"an entry up to i is the entry k of t read through s",
					func(c *Argument, prefix Fact) {
						c.Take(k)
						entry := c.Have(
							"the entry k of the prism tuple is s at the entry k of t",
							"snd(cech_prism_tuple(r, s, i, t), k) = s(snd(t, k))",
							Simp(Fwd(cechPrismTupleDef), Fwd(pairs.Snd)),
							ByArith(prefix, within, degree, index, shape))
						c.Show(
							"V at the entry k of t lies in U at its s-image",
							By(
								Normalized,
								c.Have(
									"k is an entry of t",
									"k ≤ fst(t)",
									ByArith(prefix, index, shape)),
								entry,
								refines.At(c.TermAs[Nat]("snd(t, k)"))))
					})
				b.Otherwise(
					"an entry past i is the entry k − 1 of t read through r",
					func(c *Argument, suffix Fact) {
						c.Take(c.TermAs[Nat]("k - 1"))
						entry := c.Have(
							"the entry k of the prism tuple is r at the entry k − 1 of t",
							"snd(cech_prism_tuple(r, s, i, t), k) = r(snd(t, k - 1))",
							Simp(Fwd(cechPrismTupleDef), Fwd(pairs.Snd)),
							ByArith(suffix, within, degree, shape))
						c.Show(
							"V at the entry k − 1 of t lies in U at its r-image",
							By(
								Normalized,
								c.Have(
									"k − 1 is an entry of t",
									"k - 1 ≤ fst(t)",
									ByArith(within, degree, shape)),
								entry,
								refines.At(c.TermAs[Nat]("snd(t, k - 1)"))))
					})
			}))
		a.Show(
			"a tuple of degree n + 1 whose intersection on U contains that of t on V",
			By(inDegree, covers, cechMeetMono.At(U, V, t, prism)))
	}),
})}

// cechPrismEndFaces — deleting the first entry of the first prism tuple
// leaves t refined by r, and deleting the last entry of the last leaves t
// refined by s.
var cechPrismEndFaces = cechPrismEndFacesThm{family.Add(registry.ProofEntry{
	Name: "cechPrismEndFaces",
	Key:  "prop_fb8a689bd2b52a6a",
	Build: family.Theorem(Statement{
		Binders:    "∀r s:(num → num). ∀n:num. ∀t:prod(num, num → num).",
		Hypotheses: []string{"fst(t) = n"},
		Conclusion: "cech_delete(cech_prism_tuple(r, s, 0, t), 0) = cech_refine_tuple(r, t) ∧ " +
			"cech_delete(cech_prism_tuple(r, s, n, t), n + 1) = cech_refine_tuple(s, t)",
	}, func(a *Argument, r, s *Arrow[Nat, Nat], n *Expr[Nat], t *Expr[cechTuple], degree Fact) {
		a.Do(Simp(
			Fwd(cechDeleteDef),
			Fwd(cechPrismTupleDef),
			Fwd(cechRefineTupleDef),
			Fwd(pairs.PairEq),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd)))
		a.Do(Funext())
		a.Show(
			"both ends read every entry of t through one refinement",
			ByArith(degree))
	}),
})}

// cechPrismAdjacentFaces — the i-th and (i + 1)-th prism tuples agree once
// their entry i + 1 is deleted: what is left is t read through s up to i
// and through r from i + 1 on.
var cechPrismAdjacentFaces = cechPrismAdjacentFacesThm{family.Add(registry.ProofEntry{
	Name: "cechPrismAdjacentFaces",
	Key:  "prop_a483a21bc7ed38da",
	Build: family.Theorem(Statement{
		Binders:    "∀r s:(num → num). ∀n i:num. ∀t:prod(num, num → num).",
		Hypotheses: []string{"fst(t) = n", "i < n"},
		Conclusion: "cech_delete(cech_prism_tuple(r, s, i, t), i + 1) = " +
			"cech_delete(cech_prism_tuple(r, s, i + 1, t), i + 1)",
	}, func(
		a *Argument,
		r, s *Arrow[Nat, Nat],
		n, i *Expr[Nat],
		t *Expr[cechTuple],
		degree, inner Fact,
	) {
		a.Do(Simp(
			Fwd(cechDeleteDef),
			Fwd(cechPrismTupleDef),
			Fwd(pairs.PairEq),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd)))
		a.Do(Funext())
		a.Show(
			"before the deleted entry both read through s, after it both read through r",
			ByArith(degree, inner))
	}),
})}

// cechPrismOuterFaces — deleting the entry j of the i-th prism tuple of a
// tuple of degree n + 1 gives the (i − 1)-th prism tuple of the face j of t
// when j < i, and the i-th prism tuple of the face j − 1 of t when
// i + 1 < j.
var cechPrismOuterFaces = cechPrismOuterFacesThm{family.Add(registry.ProofEntry{
	Name: "cechPrismOuterFaces",
	Key:  "prop_fa705b924e65b83",
	Build: family.Theorem(Statement{
		Binders:    "∀r s:(num → num). ∀n i j:num. ∀t:prod(num, num → num).",
		Hypotheses: []string{"fst(t) = n + 1", "i ≤ n + 1", "j ≤ n + 2"},
		Conclusion: "(j < i ⇒ " +
			"    cech_delete(cech_prism_tuple(r, s, i, t), j) = " +
			"    cech_prism_tuple(r, s, i - 1, cech_delete(t, j))) ∧ " +
			"(i + 1 < j ⇒ " +
			"    cech_delete(cech_prism_tuple(r, s, i, t), j) = " +
			"    cech_prism_tuple(r, s, i, cech_delete(t, j - 1)))",
	}, func(
		a *Argument,
		r, s *Arrow[Nat, Nat],
		n, i, j *Expr[Nat],
		t *Expr[cechTuple],
		degree, prismIndex, deletedIndex Fact,
	) {
		unfold := Simp(
			Fwd(cechDeleteDef),
			Fwd(cechPrismTupleDef),
			Fwd(pairs.PairEq),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd))
		entries := func(b *Argument, order Fact) {
			b.FixAs[Nat]("q")
			b.Cases(b.Term("q < j"))
			b.When(
				"an entry before the deletion",
				func(c *Argument, early Fact) {
					c.Show(
						"both read the entry q of t",
						ByArith(early, order, degree, prismIndex, deletedIndex))
				})
			b.Otherwise(
				"an entry after the deletion",
				func(c *Argument, late Fact) {
					c.Cases(c.Term("q < i"))
					c.When(
						"still before the doubled entry, both read t through s",
						func(d *Argument, prefix Fact) {
							d.Show(
								"both read the next entry of t through s",
								ByArith(late, prefix, order, degree, prismIndex, deletedIndex))
						})
					c.Otherwise(
						"from the doubled entry on",
						func(d *Argument, suffix Fact) {
							d.Cases(d.Term("q ≤ n + 1"))
							d.When(
								"an active entry, read through r",
								func(e *Argument, active Fact) {
									e.Show(
										"both read the entry q of t through r",
										ByArith(late, suffix, active, order, degree, prismIndex, deletedIndex))
								})
							d.Otherwise(
								"past the degree",
								func(e *Argument, padded Fact) {
									e.Show(
										"both tuples are zero there",
										ByArith(late, suffix, padded, order, degree, prismIndex, deletedIndex))
								})
						})
				})
		}
		a.Do(SplitConj(
			Case(
				"deleting before the doubled entry",
				Derive(func(b *Argument) {
					order := b.Assume()
					b.Do(unfold)
					b.Do(SplitConj(
						Case(
							"the degrees agree",
							ByArith(order, degree, prismIndex, deletedIndex)),
						Case(
							"the entries agree",
							Funext(),
							Derive(func(c *Argument) { entries(c, order) }))))
				})),
			Case(
				"deleting after the doubled entry",
				Derive(func(b *Argument) {
					order := b.Assume()
					b.Do(unfold)
					b.Do(SplitConj(
						Case(
							"the degrees agree",
							ByArith(order, degree, prismIndex, deletedIndex)),
						Case(
							"the entries agree",
							Funext(),
							Derive(func(c *Argument) { entries(c, order) }))))
				}))))
	}),
})}

// CechPrismHomotopy — for a presheaf of modules on a space and two open
// covers U and V of it, the refinement maps of any two index maps r and s
// with V(i) inside U(r(i)) and U(s(i)) are cochain homotopic, through the
// alternating sum of the faces of the prism. The i-th face in degree n
// reads a cochain at the i-th prism tuple of each tuple of degree n and
// restricts it to the tuple's intersection on V. Every composite of a
// prism face with a coface is one reading, at a tuple obtained by deleting
// an entry of a prism tuple; so the cosimplicial homotopy identities are
// those of the tuples, and cochain_complex.CofaceCochainHomotopy applies.
var CechPrismHomotopy = cechPrismHomotopyThm{family.Add(registry.ProofEntry{
	Name: "CechPrismHomotopy",
	Key:  "prop_bc9a816ff664e462",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U V:(num → set(A)). " +
			"∀r s:(num → num).",
		Hypotheses: []string{
			"module_presheaf(R, T, F, res)",
			"∀i:num. U(i) ∈ T",
			"∀i:num. V(i) ∈ T",
			"∀i:num. V(i) ⊆ U(r(i)) ∧ V(i) ⊆ U(s(i))",
		},
		Conclusion: "cochain_homotopy(R, " +
			"    «complex», " +
			"    «complex'», " +
			"    cech_refinement_map(F, res, U, V, r), " +
			"    cech_refinement_map(F, res, U, V, s), " +
			"    «homotopy»)",
		Abbrev: Abbrev{
			{Name: "complex", Text: "cech_complex(R, F, res, U)"},
			{Name: "complex'", Text: "cech_complex(R, F, res, V)"},
			{Name: "prism", Text: "λp:num. λk:num. λv:(prod(num, num → num) → C). λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(p), " +
				"        res(cech_meet(U, cech_prism_tuple(r, s, k, t)), " +
				"            cech_meet(V, t), " +
				"            v(cech_prism_tuple(r, s, k, t))), " +
				"        cech_zero(F, V, t))"},
			{Name: "homotopy", Text: "λm:num. λu:(prod(num, num → num) → C). " +
				"    module_sum(«complex'».add, " +
				"        «complex'».zero, " +
				"        {i:num | i < m}, " +
				"        λi:num. «complex'».smul(alternating_sign(R.one, R.neg, i), «prism»(m - 1, i, u)))"},
			{Name: "coface", Text: "λp:num. λk:num. λv:(prod(num, num → num) → C). λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(p + 1), " +
				"        res(cech_meet(U, cech_delete(t, k)), cech_meet(U, t), v(cech_delete(t, k))), " +
				"        cech_zero(F, U, t))"},
			{Name: "coface'", Text: "λp:num. λk:num. λv:(prod(num, num → num) → C). λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(p + 1), " +
				"        res(cech_meet(V, cech_delete(t, k)), cech_meet(V, t), v(cech_delete(t, k))), " +
				"        cech_zero(F, V, t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		T *Expr[Set[Set[A]]],
		F *Arrow[Set[A], ModuleOps[B, C]],
		res *Expr[Fun3[Set[A], Set[A], C, C]],
		U, V *Arrow[Nat, Set[A]],
		r, s *Arrow[Nat, Nat],
		datum, openU, openV, refines Fact,
	) {
		zero := a.TermAs[Nat]("0")
		cofaces := a.Have(
			"the cofaces on U are linear",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n + 1",
				},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(«complex», n), " +
					"    complex_module(«complex», n + 1), " +
					"    «coface»(n, i))",
			},
			By(datum, openU, cechCofaceLinear))
		cofaces2 := a.Have(
			"so are the cofaces on V",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n + 1",
				},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(«complex'», n), " +
					"    complex_module(«complex'», n + 1), " +
					"    «coface'»(n, i))",
			},
			By(datum, openV, cechCofaceLinear))
		faces := a.Have(
			"every face of the prism is linear",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n",
				},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(«complex», n + 1), " +
					"    complex_module(«complex'», n), " +
					"    «prism»(n, i))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				index := b.Assume()
				tuples := b.Have(
					"the i-th prism tuple of a tuple of degree n has degree n "+
						"+ 1 and an intersection on U containing the tuple's on V",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n)",
						},
						Conclusion: "cech_prism_tuple(r, s, i, t) ∈ cech_indices(n + 1) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, i, t))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						c.Show(
							"the prism tuple is a face of the right shape",
							By(refines, index, c.Assume(), cechPrismFace.At(U, V, r, s, n, i, t)))
					}))
				b.Show(
					"the face reads a cochain at the prism tuples",
					By(
						datum,
						openU,
						openV,
						tuples,
						cechReadingLinear.At(R, T, F, res, U, V,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, i, t)"),
							b.TermAs[Nat]("n + 1"),
							n)))
			}))
		ends := a.Have(
			"deleting the first entry of the first face gives the refinement "+
				"by r, and the last entry of the last gives the refinement by s",
			Statement{
				Binders: "∀n:num. ∀u:(prod(num, num → num) → C).",
				Hypotheses: []string{
					"u ∈ «complex».terms(n)",
				},
				Conclusion: "«prism»(n, 0, «coface»(n, 0, u)) = cech_refinement_map(F, res, U, V, r, n, u) ∧ " +
					"«prism»(n, n, «coface»(n, n + 1, u)) = cech_refinement_map(F, res, U, V, s, n, u)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				u := b.FixAs[Fun[cechTuple, C]]("u")
				cochain := b.Assume()
				next := b.TermAs[Nat]("n + 1")
				first := b.Have(
					"the first face of the first prism tuple of t is t "+
						"refined by r, and the intersections shrink along them",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n)",
						},
						Conclusion: "cech_prism_tuple(r, s, 0, t) ∈ cech_indices(n + 1) ∧ " +
							"cech_refine_tuple(r, t) ∈ cech_indices(n) ∧ " +
							"cech_delete(cech_prism_tuple(r, s, 0, t), 0) = cech_refine_tuple(r, t) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, 0, t)) ∧ " +
							"cech_meet(U, cech_prism_tuple(r, s, 0, t)) ⊆ cech_meet(U, cech_refine_tuple(r, t))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the first prism tuple",
							By(
								Normalized,
								refines,
								tuple,
								c.Have(
									"t has degree n",
									"fst(t) = n",
									BySets(tuple, cechIndicesDef.At(n))),
								c.Have(
									"0 is a prism index",
									"0 ≤ n",
									ByArith()),
								cechPrismFace.At(U, V, r, s, n, zero, t),
								cechRefineTupleIndices.At(r, n, t),
								cechPrismEndFaces.At(r, s, n, t),
								cechDeleteFace.At(U, n, zero, c.TermAs[cechTuple]("cech_prism_tuple(r, s, 0, t)"))))
					}))
				last := b.Have(
					"the last face of the last prism tuple of t is t "+
						"refined by s, and the intersections shrink along them",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n)",
						},
						Conclusion: "cech_prism_tuple(r, s, n, t) ∈ cech_indices(n + 1) ∧ " +
							"cech_refine_tuple(s, t) ∈ cech_indices(n) ∧ " +
							"cech_delete(cech_prism_tuple(r, s, n, t), n + 1) = cech_refine_tuple(s, t) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, n, t)) ∧ " +
							"cech_meet(U, cech_prism_tuple(r, s, n, t)) ⊆ cech_meet(U, cech_refine_tuple(s, t))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the last prism tuple",
							By(
								refines,
								tuple,
								c.Have(
									"t has degree n",
									"fst(t) = n",
									BySets(tuple, cechIndicesDef.At(n))),
								c.Have(
									"n is a prism index",
									"n ≤ n",
									ByArith()),
								cechPrismFace.At(U, V, r, s, n, n, t),
								cechRefineTupleIndices.At(s, n, t),
								cechPrismEndFaces.At(r, s, n, t),
								cechDeleteFace.At(U, n, next, c.TermAs[cechTuple]("cech_prism_tuple(r, s, n, t)"))))
					}))
				b.Show(
					"each is one reading of u, at the refined tuples",
					By(
						datum,
						openU,
						openV,
						first,
						last,
						cochain,
						cechReadingCompose.At(R, T, F, res, U, U, V,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, 0)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, 0, t)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_refine_tuple(r, t)"),
							next, n, n, u),
						cechReadingCompose.At(R, T, F, res, U, U, V,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, n + 1)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, n, t)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_refine_tuple(s, t)"),
							next, n, n, u),
						cechRefinementMapDef))
			}))
		adjacent := a.Have(
			"adjacent faces agree on the entry between them",
			Statement{
				Binders: "∀n i:num. ∀u:(prod(num, num → num) → C).",
				Hypotheses: []string{
					"u ∈ «complex».terms(n)",
					"i < n",
				},
				Conclusion: "«prism»(n, i, «coface»(n, i + 1, u)) = «prism»(n, i + 1, «coface»(n, i + 1, u))",
			},
			Derive(func(b *Argument) {
				n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
				u := b.FixAs[Fun[cechTuple, C]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n",
					"i is below n")
				next := b.TermAs[Nat]("n + 1")
				inner := b.TermAs[Nat]("i + 1")
				left := b.Have(
					"the i-th prism tuple of t has its entry i + 1 deleted inside it",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n)",
						},
						Conclusion: "cech_prism_tuple(r, s, i, t) ∈ cech_indices(n + 1) ∧ " +
							"cech_delete(cech_prism_tuple(r, s, i, t), i + 1) ∈ cech_indices(n) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, i, t)) ∧ " +
							"cech_meet(U, cech_prism_tuple(r, s, i, t)) ⊆ " +
							"cech_meet(U, cech_delete(cech_prism_tuple(r, s, i, t), i + 1))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the i-th prism tuple",
							By(
								refines,
								tuple,
								c.Have(
									"i is a prism index",
									"i ≤ n",
									ByArith(given[1])),
								cechPrismFace.At(U, V, r, s, n, i, t),
								cechDeleteFace.At(U, n, inner, c.TermAs[cechTuple]("cech_prism_tuple(r, s, i, t)"))))
					}))
				right := b.Have(
					"and so does the (i + 1)-th, with the same face",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n)",
						},
						Conclusion: "cech_prism_tuple(r, s, i + 1, t) ∈ cech_indices(n + 1) ∧ " +
							"cech_delete(cech_prism_tuple(r, s, i, t), i + 1) ∈ cech_indices(n) ∧ " +
							"cech_delete(cech_prism_tuple(r, s, i + 1, t), i + 1) = " +
							"cech_delete(cech_prism_tuple(r, s, i, t), i + 1) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, i + 1, t)) ∧ " +
							"cech_meet(U, cech_prism_tuple(r, s, i + 1, t)) ⊆ " +
							"cech_meet(U, cech_delete(cech_prism_tuple(r, s, i, t), i + 1))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the two prism tuples",
							By(
								refines,
								tuple,
								given[1],
								c.Have(
									"t has degree n",
									"fst(t) = n",
									BySets(tuple, cechIndicesDef.At(n))),
								c.Have(
									"i and i + 1 are prism indices",
									"i ≤ n ∧ i + 1 ≤ n",
									ByArith(given[1])),
								cechPrismFace.At(U, V, r, s, n, i, t),
								cechPrismFace.At(U, V, r, s, n, inner, t),
								cechDeleteFace.At(U, n, inner, c.TermAs[cechTuple]("cech_prism_tuple(r, s, i, t)")),
								cechDeleteFace.At(U, n, inner, c.TermAs[cechTuple]("cech_prism_tuple(r, s, i + 1, t)")),
								cechPrismAdjacentFaces.At(r, s, n, i, t)))
					}))
				χ := b.TermAs[Fun[cechTuple, cechTuple]](
					"λt:prod(num, num → num). cech_delete(cech_prism_tuple(r, s, i, t), i + 1)")
				deleted := b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, i + 1)")
				b.Show(
					"both are the reading of u at the common face",
					By(
						datum,
						openU,
						openV,
						left,
						right,
						given[0],
						cechReadingCompose.At(R, T, F, res, U, U, V,
							deleted,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, i, t)"),
							χ,
							next, n, n, u),
						cechReadingCompose.At(R, T, F, res, U, U, V,
							deleted,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, i + 1, t)"),
							χ,
							next, n, n, u)))
			}))
		lower := a.Have(
			"deleting an entry before the doubled one is a coface of the previous face",
			Statement{
				Binders: "∀n i j:num. ∀u:(prod(num, num → num) → C).",
				Hypotheses: []string{
					"u ∈ «complex».terms(n + 1)",
					"j < i",
					"i ≤ n + 1",
				},
				Conclusion: "«prism»(n + 1, i, «coface»(n + 1, j, u)) = «coface'»(n, j, «prism»(n, i - 1, u))",
			},
			Derive(func(b *Argument) {
				n, i, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				u := b.FixAs[Fun[cechTuple, C]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n + 1",
					"j is below i",
					"i is a prism index in degree n + 1")
				next := b.TermAs[Nat]("n + 1")
				previous := b.TermAs[Nat]("i - 1")
				left := b.Have(
					"deleting the entry j of the i-th prism tuple of t gives the (i − 1)-th prism tuple of its face j",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n + 1)",
						},
						Conclusion: "cech_prism_tuple(r, s, i, t) ∈ cech_indices(n + 1 + 1) ∧ " +
							"cech_prism_tuple(r, s, i - 1, cech_delete(t, j)) ∈ cech_indices(n + 1) ∧ " +
							"cech_delete(cech_prism_tuple(r, s, i, t), j) = " +
							"cech_prism_tuple(r, s, i - 1, cech_delete(t, j)) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, i, t)) ∧ " +
							"cech_meet(U, cech_prism_tuple(r, s, i, t)) ⊆ " +
							"cech_meet(U, cech_prism_tuple(r, s, i - 1, cech_delete(t, j)))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the i-th prism tuple and of the face j of t",
							By(
								refines,
								tuple,
								given[1],
								given[2],
								c.Have(
									"t has degree n + 1",
									"fst(t) = n + 1",
									BySets(tuple, cechIndicesDef.At(next))),
								c.Have(
									"the bounds of the deletion",
									"i - 1 ≤ n ∧ j ≤ n + 2",
									ByArith(given[1], given[2])),
								cechDeleteFace.At(V, n, j, t),
								cechPrismFace.At(U, V, r, s, next, i, t),
								cechPrismFace.At(U, V, r, s, n, previous, c.TermAs[cechTuple]("cech_delete(t, j)")),
								cechPrismOuterFaces.At(r, s, n, i, j, t),
								cechDeleteFace.At(U, next, j, c.TermAs[cechTuple]("cech_prism_tuple(r, s, i, t)"))))
					}))
				right := b.Have(
					"the face j of t has degree n, and the (i − 1)-th prism tuple over it shrinks its intersection",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n + 1)",
						},
						Conclusion: "cech_delete(t, j) ∈ cech_indices(n) ∧ " +
							"cech_prism_tuple(r, s, i - 1, cech_delete(t, j)) ∈ cech_indices(n + 1) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(V, cech_delete(t, j)) ∧ " +
							"cech_meet(V, cech_delete(t, j)) ⊆ cech_meet(U, cech_prism_tuple(r, s, i - 1, cech_delete(t, j)))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the face j of t",
							By(
								refines,
								tuple,
								c.Have(
									"i − 1 is a prism index in degree n",
									"i - 1 ≤ n",
									ByArith(given[2])),
								cechDeleteFace.At(V, n, j, t),
								cechPrismFace.At(U, V, r, s, n, previous, c.TermAs[cechTuple]("cech_delete(t, j)"))))
					}))
				χ := b.TermAs[Fun[cechTuple, cechTuple]](
					"λt:prod(num, num → num). cech_prism_tuple(r, s, i - 1, cech_delete(t, j))")
				b.Show(
					"both are the reading of u at the (i − 1)-th prism tuple of the face j",
					By(
						datum,
						openU,
						openV,
						left,
						right,
						given[0],
						cechReadingCompose.At(R, T, F, res, U, U, V,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, j)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, i, t)"),
							χ,
							b.TermAs[Nat]("n + 1 + 1"), next, next, u),
						cechReadingCompose.At(R, T, F, res, U, V, V,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, i - 1, t)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, j)"),
							χ,
							n, next, next, u)))
			}))
		upper := a.Have(
			"deleting an entry after the doubled one is a coface of the same face",
			Statement{
				Binders: "∀n i j:num. ∀u:(prod(num, num → num) → C).",
				Hypotheses: []string{
					"u ∈ «complex».terms(n + 1)",
					"i + 1 < j",
					"j ≤ n + 2",
				},
				Conclusion: "«prism»(n + 1, i, «coface»(n + 1, j, u)) = «coface'»(n, j - 1, «prism»(n, i, u))",
			},
			Derive(func(b *Argument) {
				n, i, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				u := b.FixAs[Fun[cechTuple, C]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"u is a cochain of degree n + 1",
					"i + 1 is below j",
					"j is a coface of degree n + 1")
				next := b.TermAs[Nat]("n + 1")
				earlier := b.TermAs[Nat]("j - 1")
				left := b.Have(
					"deleting the entry j of the i-th prism tuple of t gives the i-th prism tuple of its face j − 1",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n + 1)",
						},
						Conclusion: "cech_prism_tuple(r, s, i, t) ∈ cech_indices(n + 1 + 1) ∧ " +
							"cech_prism_tuple(r, s, i, cech_delete(t, j - 1)) ∈ cech_indices(n + 1) ∧ " +
							"cech_delete(cech_prism_tuple(r, s, i, t), j) = " +
							"cech_prism_tuple(r, s, i, cech_delete(t, j - 1)) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(U, cech_prism_tuple(r, s, i, t)) ∧ " +
							"cech_meet(U, cech_prism_tuple(r, s, i, t)) ⊆ " +
							"cech_meet(U, cech_prism_tuple(r, s, i, cech_delete(t, j - 1)))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the i-th prism tuple and of the face j − 1 of t",
							By(
								refines,
								tuple,
								given[1],
								given[2],
								c.Have(
									"t has degree n + 1",
									"fst(t) = n + 1",
									BySets(tuple, cechIndicesDef.At(next))),
								c.Have(
									"the bounds of the face and the deletion",
									"i ≤ n ∧ i ≤ n + 1",
									ByArith(given[1], given[2])),
								cechDeleteFace.At(V, n, earlier, t),
								cechPrismFace.At(U, V, r, s, next, i, t),
								cechPrismFace.At(U, V, r, s, n, i, c.TermAs[cechTuple]("cech_delete(t, j - 1)")),
								cechPrismOuterFaces.At(r, s, n, i, j, t),
								cechDeleteFace.At(U, next, j, c.TermAs[cechTuple]("cech_prism_tuple(r, s, i, t)"))))
					}))
				right := b.Have(
					"the face j − 1 of t has degree n, and the i-th prism tuple over it shrinks its intersection",
					Statement{
						Binders: "∀t:prod(num, num → num).",
						Hypotheses: []string{
							"t ∈ cech_indices(n + 1)",
						},
						Conclusion: "cech_delete(t, j - 1) ∈ cech_indices(n) ∧ " +
							"cech_prism_tuple(r, s, i, cech_delete(t, j - 1)) ∈ cech_indices(n + 1) ∧ " +
							"cech_meet(V, t) ⊆ cech_meet(V, cech_delete(t, j - 1)) ∧ " +
							"cech_meet(V, cech_delete(t, j - 1)) ⊆ " +
							"cech_meet(U, cech_prism_tuple(r, s, i, cech_delete(t, j - 1)))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						tuple := c.Assume()
						c.Show(
							"the faces of the face j − 1 of t",
							By(
								refines,
								tuple,
								c.Have(
									"i is a prism index in degree n",
									"i ≤ n",
									ByArith(given[1], given[2])),
								cechDeleteFace.At(V, n, earlier, t),
								cechPrismFace.At(U, V, r, s, n, i, c.TermAs[cechTuple]("cech_delete(t, j - 1)"))))
					}))
				χ := b.TermAs[Fun[cechTuple, cechTuple]](
					"λt:prod(num, num → num). cech_prism_tuple(r, s, i, cech_delete(t, j - 1))")
				b.Show(
					"both are the reading of u at the i-th prism tuple of the face j − 1",
					By(
						datum,
						openU,
						openV,
						left,
						right,
						given[0],
						cechReadingCompose.At(R, T, F, res, U, U, V,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, j)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, i, t)"),
							χ,
							b.TermAs[Nat]("n + 1 + 1"), next, next, u),
						cechReadingCompose.At(R, T, F, res, U, V, V,
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_prism_tuple(r, s, i, t)"),
							b.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, j - 1)"),
							χ,
							n, next, next, u)))
			}))
		differential := a.Have(
			"the differential on U is the alternating sum of its cofaces",
			Statement{
				Binders: "∀n:num. ∀u:(prod(num, num → num) → C).",
				Hypotheses: []string{
					"u ∈ «complex».terms(n)",
				},
				Conclusion: "«complex».d(n, u) = " +
					"module_sum(«complex».add, " +
					"    «complex».zero, " +
					"    0 .. n + 1, " +
					"    λi:num. «complex».smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, u)))",
			},
			By(datum, openU, cechDifferentialCofaces))
		differential2 := a.Have(
			"so is the differential on V",
			Statement{
				Binders: "∀n:num. ∀v:(prod(num, num → num) → C).",
				Hypotheses: []string{
					"v ∈ «complex'».terms(n)",
				},
				Conclusion: "«complex'».d(n, v) = " +
					"module_sum(«complex'».add, " +
					"    «complex'».zero, " +
					"    0 .. n + 1, " +
					"    λi:num. «complex'».smul(alternating_sign(R.one, R.neg, i), «coface'»(n, i, v)))",
			},
			By(datum, openV, cechDifferentialCofaces))
		complexes := a.TermAs[chain_complex.ComplexOps[B, Fun[cechTuple, C]]]
		operators := a.TermAs[Fun3[Nat, Nat, Fun[cechTuple, C], Fun[cechTuple, C]]]
		refinements := a.TermAs[Fun2[Nat, Fun[cechTuple, C], Fun[cechTuple, C]]]
		a.Show(
			"the faces of the prism satisfy the cosimplicial homotopy identities with the cofaces",
			By(
				cofaces,
				cofaces2,
				faces,
				ends,
				adjacent,
				lower,
				upper,
				differential,
				differential2,
				cochain_complex.CofaceCochainHomotopy.At(R,
					complexes("«complex»"),
					complexes("«complex'»"),
					operators("«coface»"),
					operators("«coface'»"),
					refinements("cech_refinement_map(F, res, U, V, r)"),
					refinements("cech_refinement_map(F, res, U, V, s)"),
					operators("«prism»"))))
	}),
})}

// CechRefinementHomotopy — refining a Čech datum on U by one on V through
// either of two index maps r and s gives cochain homotopic refinement maps:
// a datum is a presheaf of modules on an open cover, which is all the prism
// homotopy of CechPrismHomotopy asks for.
var CechRefinementHomotopy = cechRefinementHomotopyThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementHomotopy",
	Key:  "prop_1db65e763e4b9fdd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U V:(num → set(A)). " +
			"∀r s:(num → num).",
		Hypotheses: []string{
			"cech_datum(R, T, F, res, U)",
			"cech_datum(R, T, F, res, V)",
			"∀i:num. V(i) ⊆ U(r(i)) ∧ V(i) ⊆ U(s(i))",
		},
		Conclusion: "∃h:(num → (prod(num, num → num) → C) → prod(num, num → num) → C). " +
			"    cochain_homotopy(R, " +
			"        cech_complex(R, F, res, U), " +
			"        cech_complex(R, F, res, V), " +
			"        cech_refinement_map(F, res, U, V, r), " +
			"        cech_refinement_map(F, res, U, V, s), " +
			"        h)",
		Abbrev: Abbrev{
			{Name: "prism", Text: "λp:num. λk:num. λv:(prod(num, num → num) → C). λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(p), " +
				"        res(cech_meet(U, cech_prism_tuple(r, s, k, t)), " +
				"            cech_meet(V, t), " +
				"            v(cech_prism_tuple(r, s, k, t))), " +
				"        cech_zero(F, V, t))"},
			{Name: "homotopy", Text: "λm:num. λu:(prod(num, num → num) → C). " +
				"    module_sum(cech_complex(R, F, res, V).add, " +
				"        cech_complex(R, F, res, V).zero, " +
				"        {i:num | i < m}, " +
				"        λi:num. " +
				"            cech_complex(R, F, res, V).smul(alternating_sign(R.one, R.neg, i), " +
				"                «prism»(m - 1, i, u)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		T *Expr[Set[Set[A]]],
		F *Arrow[Set[A], ModuleOps[B, C]],
		res *Expr[Fun3[Set[A], Set[A], C, C]],
		U, V *Arrow[Nat, Set[A]],
		r, s *Arrow[Nat, Nat],
		datumU, datumV, refines Fact,
	) {
		cover := a.Conjuncts(
			a.Unfolded(datumU, cechDatumDef),
			"the sections form a presheaf of modules",
			"the sets of U are open",
			"U covers the space",
			"the sections over the intersections of U are countable")
		refining := a.Conjuncts(
			a.Unfolded(datumV, cechDatumDef),
			"the sections form a presheaf of modules",
			"the sets of V are open",
			"V covers the space",
			"the sections over the intersections of V are countable")
		a.Take(a.Term("«homotopy»"))
		a.Show(
			"the prism homotopy",
			By(cover[0], cover[1], refining[1], refines, CechPrismHomotopy.At(R, T, F, res, U, V, r, s)))
	}),
	Reading: "Tuple deletion is used in positive degree at valid positions. Refinement " +
		"choices need only yield algebraic homotopies to induce identical maps on cohomology.",
})}
