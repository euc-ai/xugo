// simplicial_chains.go — the free chains on a simplicial set as a
// simplicial module: the chains over a commutative ring on a set, with
// the pushforwards of the faces and degeneracies, form a simplicial
// module whose face complex is the alternating face map complex of
// simplicial_chain; so a simplicial homotopy gives a chain homotopy of
// the chains, a simplicial homotopy equivalence a chain homotopy
// equivalence, and the chains on a constant simplicial set have their
// homology in degree 0.
//
// The chains over the ring R are `simplicial_chain_complex(R, X)`, the
// free complex on the simplices; a map F of simplices acts on them by its
// pushforward `free_pushforward(R, F(n))`.

package simplicial_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/resolution"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_homotopy"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The free chains as a simplicial module
// ---------------------------------------------------------------------------

// FreeChainsSimplicialModule — the degreewise free modules on the
// simplices of X form a simplicial module under the pushforwards of the
// faces and degeneracies of X.
var FreeChainsSimplicialModule = freeChainsSimplicialModuleThm{family.Add(registry.ProofEntry{
	Name: "FreeChainsSimplicialModule",
	Key:  "prop_f3d43bfecd7bb7e3",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(A). ∀X:simplicial_ops(D).",
		Hypotheses: []string{"comm_ring_on(R)", "simplicial_set(X)"},
		Conclusion: "simplicial_module(R, free_module_record(R, 𝕌), free_simplicial_module(R, X))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		agree := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀S:set(D). ∀k l p q:(D → D). ∀u:(D → A).",
			Hypotheses: []string{
				"u ∈ finite_supp(R.zero, R.carrier, S)",
				"∀x:D. x ∈ S ⇒ l(k(x)) = q(p(x))",
			},
			Conclusion: "free_pushforward(R, l, free_pushforward(R, k, u)) = " +
				"free_pushforward(R, q, free_pushforward(R, p, u))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[Set[D]],
			k, l, p, q *Arrow[D, D],
			u *Arrow[D, A],
			h Fact,
		) {
			composite := a.TermAs[Fun[D, D]]("λx:D. q(p(x))")
			a.Show(
				"composites that agree on the support give the same pushforward",
				CalcEq(
					Leg(
						a.TermAs[Fun[D, A]]("free_pushforward(R, λx:D. q(p(x)), u)"),
						"the first composite acts as q after p on S",
						By(h, free_module.FreePushforwardCompose.Read(R).At(S, k, l, composite, u))),
					FinalLeg(
						"the pushforward of q after p is the composition of their pushforwards",
						By(h, free_module.FreePushforwardCompose.Read(R).At(S, p, q, composite, u)))))
		})

		fixes := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀S:set(D). ∀k l:(D → D). ∀u:(D → A).",
			Hypotheses: []string{
				"u ∈ finite_supp(R.zero, R.carrier, S)",
				"∀x:D. x ∈ S ⇒ l(k(x)) = x",
			},
			Conclusion: "free_pushforward(R, l, free_pushforward(R, k, u)) = u",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[Set[D]],
			k, l *Arrow[D, D],
			u *Arrow[D, A],
			h Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			composite := a.TermAs[Fun[D, D]]("λx:D. l(k(x))")
			a.Show(
				"a composite fixing every point of S fixes the chain",
				CalcEq(
					Leg(
						a.TermAs[Fun[D, A]]("free_pushforward(R, λx:D. l(k(x)), u)"),
						"pushforward along k followed by pushforward along l",
						By(h, free_module.FreePushforwardCompose.Read(R).At(S, k, l, composite, u))),
					FinalLeg(
						"the composite fixes every point of S",
						By(
							R,
							h,
							free_module.FreeModuleOn.At(ring, S),
							free_module.FreePushforwardIdentity.At(ring, S, composite, u)))))
		})

		restrictFree := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀S:set(D).",
			Conclusion: "restrict_module(free_module_record(R, 𝕌), finite_supp(R.zero, R.carrier, S)) = " +
				"free_module_record(R, S)",
		}, func(a *Argument, _ *Expr[RingOps[A]], _ *Expr[Set[D]]) {
			a.Show(
				"restriction keeps the operations and uses the carrier of the free module on S",
				Simp(Fwd(module_record.RestrictModuleDef), Fwd(free_module.FreeModuleRecordDef)),
				Refl())
		})

		degreeSubmodule := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀S:set(D).",
			Hypotheses: []string{"comm_ring_on(R)"},
			Conclusion: "submodule(R, free_module_record(R, 𝕌), finite_supp(R.zero, R.carrier, S))",
		}, func(a *Argument, R *Expr[RingOps[A]], S *Expr[Set[D]], ring comm_ring.CommRingFact[on.R]) {
			universe := a.TermAs[Set[D]]("𝕌")
			ambient := a.TermAs[ModuleOps[A, Fun[D, A]]]("free_module_record(R, 𝕌)")
			carrier := a.TermAs[Set[Fun[D, A]]]("finite_supp(R.zero, R.carrier, S)")
			small := a.Have(
				"the chains supported in S form a module",
				"module_on(R, free_module_record(R, S))",
				By(ring, free_module.FreeModuleOn.At(R, S)))
			large := a.Have(
				"the chains supported anywhere form the ambient module",
				"module_on(R, free_module_record(R, 𝕌⟨A:D⟩))",
				By(ring, free_module.FreeModuleOn.At(R, universe)))
			within := a.Have(
				"a chain supported in S is also a chain on the whole type",
				"finite_supp(R.zero, R.carrier, S) ⊆ finite_supp(R.zero, R.carrier, 𝕌)",
				Unfold(set_basic.SubsetDef),
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[D, A]]("u")
					supported := b.Assume()
					b.Show(
						"enlarging the index set preserves finite support",
						By(
							supported,
							set_order.SubsetUniv.At(S),
							function_module.FiniteSuppMono.At(
								b.TermAs[A]("R.zero"), b.TermAs[Set[A]]("R.carrier"), S, universe, u)))
				}))
			additive := module.AddMonoidOn.Read(small)
			zero := a.Have(
				"the zero function is supported in S",
				"fun_zero(R.zero) ∈ finite_supp(R.zero, R.carrier, S)",
				By(comm_monoid.IdentityIn.Read(additive)))
			sums := a.Have(
				"the sum of chains supported in S is supported in S",
				Statement{
					Binders: "∀u v:(D → A).",
					Hypotheses: []string{
						"u ∈ finite_supp(R.zero, R.carrier, S)",
						"v ∈ finite_supp(R.zero, R.carrier, S)",
					},
					Conclusion: "fun_add(R.add, u, v) ∈ finite_supp(R.zero, R.carrier, S)",
				},
				Derive(func(b *Argument) {
					u, v := b.FixAs[Fun[D, A]]("u"), b.FixAs[Fun[D, A]]("v")
					both := b.Assume()
					b.Show(
						"the free module on S is closed under addition",
						By(both, At(comm_monoid.OpIn.Read(additive), u, v)))
				}))
			scales := a.Have(
				"scalar multiplication preserves support in S",
				Statement{
					Binders: "∀c:A. ∀u:(D → A).",
					Hypotheses: []string{
						"c ∈ R.carrier",
						"u ∈ finite_supp(R.zero, R.carrier, S)",
					},
					Conclusion: "fun_smul(R.mul, c, u) ∈ finite_supp(R.zero, R.carrier, S)",
				},
				Derive(func(b *Argument) {
					c, u := b.FixAs[A]("c"), b.FixAs[Fun[D, A]]("u")
					given := b.Assume()
					b.Show(
						"the free module on S is closed under scaling",
						By(given, module.SmulIn.Read(small).AsFact().At(c, u)))
				}))
			a.Show(
				"the finite chains on S satisfy the submodule criterion",
				By(large, within, zero, sums, scales, submodule.SubmoduleCriterion.At(R, ambient, carrier)))
		})

		chainsSimplicial := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀X:simplicial_ops(D).",
			Hypotheses: []string{"comm_ring_on(R)", "simplicial_set(X)"},
			Conclusion: "simplicial_set(free_simplicial_module(R, X))",
		}, func(a *Argument, R *Expr[RingOps[A]], X *Expr[SimplicialOps[D]], given Fact) {
			facts := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"X is a simplicial set")
			ring, simplicial := facts[0], facts[1]
			a.Show(
				"pushforwards preserve the chain carriers and all simplicial identities",
				Simp(Fwd(simplicial_set.SimplicialSet)),
				SplitConjAll(
					Case(
						"faces carry chains to the preceding degree",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")

							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"the index lies in range")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"faces carry chains to the preceding degree",
								Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
								By(
									supported,
									parts[1],
									At(simplicial_set.FaceIn.Read(simplicial), n, i),
									free_module.FreePushforwardIn.Read(ring).At(
										b.TermAs[Set[D]]("X.simplices(n + 1)"), b.TermAs[Set[D]]("X.simplices(n)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, i)"), u)))
						})),
					Case(
						"degeneracies carry chains to the next degree",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")

							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"the index lies in range")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"degeneracies carry chains to the next degree",
								Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
								By(
									supported,
									parts[1],
									At(simplicial_set.DegeneracyIn.Read(simplicial), n, i),
									free_module.FreePushforwardIn.Read(ring).At(
										b.TermAs[Set[D]]("X.simplices(n)"), b.TermAs[Set[D]]("X.simplices(n + 1)"),
										b.TermAs[Fun[D, D]]("X.s(n, i)"), u)))
						})),
					Case(
						"the two orders of taking faces agree on chains",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"i is strictly below j",
								"j is at most n + 2")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"the two orders of taking faces agree on chains",

								By(
									ring,
									supported,
									parts[1],
									parts[2],
									At(simplicial_set.FaceFace.Read(simplicial), n, i, j),
									At(agree, R, b.TermAs[Set[D]]("X.simplices(n + 2)"),
										b.TermAs[Fun[D, D]]("X.d(n + 2, j)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, i)"),
										b.TermAs[Fun[D, D]]("X.d(n + 2, i)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, j - 1)"), u)))
						})),
					Case(
						"the two orders of taking degeneracies agree on chains",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"i is at most j",
								"j is at most n")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"the two orders of taking degeneracies agree on chains",

								By(
									ring,
									supported,
									parts[1],
									parts[2],
									At(simplicial_set.DegeneracyDegeneracy.Read(simplicial), n, i, j),
									At(agree, R, b.TermAs[Set[D]]("X.simplices(n)"),
										b.TermAs[Fun[D, D]]("X.s(n, j)"),
										b.TermAs[Fun[D, D]]("X.s(n + 1, i)"),
										b.TermAs[Fun[D, D]]("X.s(n, i)"),
										b.TermAs[Fun[D, D]]("X.s(n + 1, j + 1)"), u)))
						})),
					Case(
						"a face below the degeneracy index commutes past the degeneracy",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"i is strictly below j",
								"j is at most n + 1")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"a face below the degeneracy index commutes past the degeneracy",

								By(
									ring,
									supported,
									parts[1],
									parts[2],
									At(simplicial_set.FaceDegeneracyBelow.Read(simplicial), n, i, j),
									At(agree, R, b.TermAs[Set[D]]("X.simplices(n + 1)"),
										b.TermAs[Fun[D, D]]("X.s(n + 1, j)"),
										b.TermAs[Fun[D, D]]("X.d(n + 2, i)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, i)"),
										b.TermAs[Fun[D, D]]("X.s(n, j - 1)"), u)))
						})),
					Case(
						"the face at the degeneracy index fixes the original chain",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")

							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"the index lies in range")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"the face at the degeneracy index fixes the original chain",

								By(
									ring,
									supported,
									parts[1],
									At(simplicial_set.FaceDegeneracyEqual.Read(simplicial), n, i),
									At(fixes, R, b.TermAs[Set[D]]("X.simplices(n)"),
										b.TermAs[Fun[D, D]]("X.s(n, i)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, i)"), u)))
						})),
					Case(
						"the next face also fixes the original chain",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")

							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"the index lies in range")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"the next face also fixes the original chain",

								By(
									ring,
									supported,
									parts[1],
									At(simplicial_set.FaceDegeneracyNext.Read(simplicial), n, i),
									At(fixes, R, b.TermAs[Set[D]]("X.simplices(n)"),
										b.TermAs[Fun[D, D]]("X.s(n, i)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, i + 1)"), u)))
						})),
					Case(
						"a face past j + 1 commutes past the degeneracy",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							u := b.FixAs[Fun[D, A]]("u")
							parts := b.Conjuncts(
								b.Assume(),
								"u is a chain in the source degree",
								"j + 1 is strictly below i",
								"i is at most n + 2")
							supported := b.Unfolded(parts[0], simplicial_chain.SimplicialChainsDef)
							b.Show(
								"a face past j + 1 commutes past the degeneracy",

								By(
									ring,
									supported,
									parts[1],
									parts[2],
									At(simplicial_set.FaceDegeneracyAbove.Read(simplicial), n, i, j),
									At(agree, R, b.TermAs[Set[D]]("X.simplices(n + 1)"),
										b.TermAs[Fun[D, D]]("X.s(n + 1, j)"),
										b.TermAs[Fun[D, D]]("X.d(n + 2, i)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, i - 1)"),
										b.TermAs[Fun[D, D]]("X.s(n, j)"), u)))
						})),
				))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			X *Expr[SimplicialOps[D]],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"X is a simplicial set")
			ring, simplicial := facts[0], facts[1]
			a.Show(
				"the free chains form a simplicial set of submodules with linear structure maps",
				Unfold(SimplicialModule),
				SplitConjAll(
					Case(
						"the free module on the whole type is the ambient module",
						By(ring, free_module.FreeModuleOn.At(R, a.TermAs[Set[D]]("𝕌")))),
					Case(
						"each degree is a submodule of the ambient free module",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("n")
							b.Show(
								"the chains in degree n are supported on the n-simplices",
								Unfold(simplicial_chain.SimplicialChainsDef),
								By(ring, At(degreeSubmodule, R, b.TermAs[Set[D]]("X.simplices(n)"))))
						})),
					Case(
						"the pushforwards satisfy the axioms of a simplicial set",
						Cite(chainsSimplicial)),
					Case(
						"faces are linear from degree n + 1 to degree n",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
							bound := b.Assume()
							b.Show(
								"faces are linear from degree n + 1 to degree n",
								Unfold(simplicial_chain.SimplicialChainsDef),
								Simp(Fwd(restrictFree)),
								By(
									bound,
									At(simplicial_set.FaceIn.Read(simplicial), n, i),
									free_module.FreePushforwardHom.Read(ring).At(
										b.TermAs[Set[D]]("X.simplices(n + 1)"), b.TermAs[Set[D]]("X.simplices(n)"),
										b.TermAs[Fun[D, D]]("X.d(n + 1, i)"))))
						})),
					Case(
						"degeneracies are linear from degree n to degree n + 1",
						Derive(func(b *Argument) {
							n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
							bound := b.Assume()
							b.Show(
								"degeneracies are linear from degree n to degree n + 1",
								Unfold(simplicial_chain.SimplicialChainsDef),
								Simp(Fwd(restrictFree)),
								By(
									bound,
									At(simplicial_set.DegeneracyIn.Read(simplicial), n, i),
									free_module.FreePushforwardHom.Read(ring).At(
										b.TermAs[Set[D]]("X.simplices(n)"), b.TermAs[Set[D]]("X.simplices(n + 1)"),
										b.TermAs[Fun[D, D]]("X.s(n, i)"))))
						})),
				))
		})
	}),
})}

// SimplicialChainsFaceComplex — the two boundaries are linear on the free
// module on all points and take each generator to the alternating sum of
// its faces, so they agree on every chain.
var SimplicialChainsFaceComplex = simplicialChainsFaceComplexThm{family.Add(registry.ProofEntry{
	Name: "SimplicialChainsFaceComplex",
	Key:  "prop_ee53a548fe4668ad",
	Reading: "The boundary agreement holds for arbitrary face maps. " +
		"The two complexes use the same module operations and chain groups.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀X:simplicial_ops(D). ∀n:num. ∀u:(D → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"u ∈ simplicial_chains(R.zero, X, R.carrier, n)",
		},
		Conclusion: "«chain boundary»(u) = «module boundary»(u)",
		Abbrev: Abbrev{
			{Name: "chain boundary", Text: "simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, X.d, n)"},
			{Name: "face pushforwards", Text: "λm i:num. free_pushforward(R, X.d(m, i))"},
			{Name: "module boundary", Text: "face_boundary(R, " +
				"    free_module_record(R, 𝕌), " +
				"    «face pushforwards», " +
				"    n)"},
			{Name: "face sum", Text: "face_sum(R.add, R.zero, R.one, R.neg, R.mul, X.d, n)"},
			{Name: "pushforward terms", Text: "λv:D. λj:num. " +
				"    fun_smul(R.mul, " +
				"        alternating_sign(R.one, R.neg, j), " +
				"        free_pushforward(R, X.d(n, j), delta_at(R.zero, R.one, v)))"},
			{Name: "face terms", Text: "λv:D. λj:num. " +
				"    fun_smul(R.mul, alternating_sign(R.one, R.neg, j), delta_at(R.zero, R.one, X.d(n, j, v)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		_ *Expr[SimplicialOps[D]],
		n *Expr[Nat],
		u *Arrow[D, A],
		given Fact,
	) {
		premises := a.Conjuncts(
			given,
			"R is a commutative ring",
			"u is an n-chain")
		ring, chain := premises[0], premises[1]
		allPoints := a.TermAs[Set[D]]("𝕌")
		simplices := a.TermAs[Set[D]]("X.simplices(n)")
		faces := a.TermAs[Fun3[Nat, Nat, D, D]]("X.d")
		free := a.TermAs[ModuleOps[A, Fun[D, A]]]("free_module_record(R, 𝕌)")
		faceIndices := a.TermAs[Set[Nat]]("0 .. n")
		ambient := a.Have(
			"the free module on all points is an R-module",
			"module_on(R, free_module_record(R, 𝕌⟨A:D⟩))",
			By(ring, free_module.FreeModuleOn.At(R, allPoints)))
		supported := a.Have(
			"the support of u lies in the universe because it lies in the n-simplices",
			"u ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			chain.Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
			By(
				chain,
				set_order.SubsetUniv.At(simplices),
				function_module.FiniteSuppMono.At(
					a.TermAs[A]("R.zero"), a.TermAs[Set[A]]("R.carrier"), simplices, allPoints, u)))
		chainLinear := a.Have(
			"the linear extension of the generator face sums is a homomorphism",
			"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «chain boundary»)",
			By(simplicial_chain.BoundaryLinear.Read(ring).At(faces, n)))
		finiteFaces := a.Have(
			"there are finitely many face indices",
			"finite(0 .. n)",
			By(num_segment.Finite))
		signedMaps := a.Have(
			"the alternating signs are scalars and the pushforwards of the faces are linear",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ 0 .. n"},
				Conclusion: "alternating_sign(R.one, R.neg, i) ∈ R.carrier ∧ " +
					"module_homomorphism(R, " +
					"    free_module_record(R, 𝕌), " +
					"    free_module_record(R, 𝕌), " +
					"    «face pushforwards»(n, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				b.Do(SplitConj(
					Case(
						"the sign of each face belongs to the ring",
						By(comm_ring.AlternatingSignIn.Read(ring))),
					Case(
						"each face maps the universe into itself",
						By(
							set_basic.InUniv,
							free_module.FreePushforwardHom.Read(ring).At(allPoints, allPoints,
								b.TermAs[Fun[D, D]]("X.d(n, i)"))))))
			}))
		moduleLinear := a.Have(
			"the signed finite sum of the pushforwards is a homomorphism",
			"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «module boundary»)",
			Simp(Fwd(FaceBoundaryDef)),
			By(
				ambient,
				finiteFaces,
				signedMaps,
				module_homomorphism.HomFiniteCombination.At(
					R, free, free, faceIndices,
					a.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(R.one, R.neg, i)"),
					a.TermAs[Fun3[Nat, Fun[D, A], D, A]]("«face pushforwards»(n)"))))
		faceSumsIn := a.Have(
			"the face sum of a point is a chain on the whole type",
			"∀x:D. x ∈ 𝕌 ⇒ «face sum»(x) ∈ free_module_record(R, 𝕌).carrier",
			Derive(func(b *Argument) {
				x := b.FixAs[D]("x")
				b.Assume()
				b.Show(
					"all the faces of x lie in the universe",
					Simp(Fwd(free_module.FreeModuleRecordDef), Fwd(module_record.ModCarrierDef)),
					By(set_basic.InUniv, simplicial_chain.FaceSumWithin.Read(ring).At(faces, allPoints, n, x)))
			}))
		onGenerators := a.Have(
			"both boundaries take each generator to the alternating sum of its faces",
			Statement{
				Binders:    "∀x:D.",
				Hypotheses: []string{"x ∈ 𝕌"},
				Conclusion: "«chain boundary»(delta_at(R.zero, R.one, x)) = " +
					"«module boundary»(delta_at(R.zero, R.one, x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[D]("x")
				point := b.Assume()
				chainValue := b.Have(
					"the linear extension takes the value of the face sum at the generator",
					"«chain boundary»(delta_at(R.zero, R.one, x)) = «face sum»(x)",
					Simp(Fwd(simplicial_chain.SimplicialBoundaryDef)),
					By(
						faceSumsIn,
						point,
						free_module.FreeLiftDelta.Read(ambient).At(
							allPoints, b.TermAs[Fun2[D, D, A]]("«face sum»"), x)))
				termsAgree := b.Have(
					"pushing forward the generator at x gives the generator at its face",
					"∀i:num. «pushforward terms»(x, i) = «face terms»(x, i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Show(
							"the pushed generator and the face generator have the same signed term",
							By(free_module.FreePushforwardDelta.Read(ring).At(c.TermAs[Fun[D, D]]("X.d(n, i)"), x)))
					}))
				moduleValue := b.Have(
					"the alternating sum of the pushforwards has the same terms as the face sum",
					"«module boundary»(delta_at(R.zero, R.one, x)) = «face sum»(x)",
					Simp(Fwd(simplicial_chain.FaceSumDef), Fwd(FaceBoundaryDef), Fwd(free_module.FreeModuleRecordDef)),
					By(
						termsAgree,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[Fun[D, A]]]("fun_add⟨D:D⟩(R.add)"),
							b.TermAs[Fun[D, A]]("fun_zero⟨D:D⟩(R.zero)"),
							faceIndices,
							b.TermAs[Fun2[Nat, D, A]]("«pushforward terms»(x)"),
							b.TermAs[Fun2[Nat, D, A]]("«face terms»(x)"))))
				b.Show(
					"the generator values agree",
					By(chainValue, moduleValue))
			}))
		a.Show(
			"linearity extends agreement from the generators to the chain u",
			By(
				ambient,
				supported,
				onGenerators,
				chainLinear,
				moduleLinear,
				free_module.FreeLiftUnique.At(
					R, free, allPoints,
					a.TermAs[Fun2[Fun[D, A], D, A]]("«chain boundary»"),
					a.TermAs[Fun2[Fun[D, A], D, A]]("«module boundary»"),
					u)))
	}),
})}

// SimplicialHomologyFaceComplex — the simplicial homology over R is the
// homology of the face complex of the free simplicial module.
var SimplicialHomologyFaceComplex = simplicialHomologyFaceComplexThm{family.Add(registry.ProofEntry{
	Name: "SimplicialHomologyFaceComplex",
	Key:  "prop_2408ed4b9e7fc49e",
	Deps: []registry.EntryLike{
		SimplicialChainsFaceComplex,
		FaceComplexDef,
		simplicial_chain.SimplicialHomologyDef,
		free_module.FreeModuleRecordDef,
		chain_complex.HomologyDef,
		chain_complex.CyclesDef,
		chain_complex.BoundariesDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀X:simplicial_ops(D). ∀n:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
		},
		Conclusion: "simplicial_homology(R.add, R.zero, R.one, R.neg, R.mul, X, R.carrier, n) = " +
			"homology(face_complex(R, free_module_record(R, 𝕌), free_simplicial_module(R, X)), n)",
	},
		"the two complexes have the same operations (FreeModuleRecordDef) and the same terms, and "+
			"their boundaries agree on the terms (SimplicialChainsFaceComplex); cycles, boundaries "+
			"and homology read the boundary on the terms only (CyclesDef, BoundariesDef, HomologyDef)"),
})}

// ---------------------------------------------------------------------------
// Homotopy invariance of the chains
// ---------------------------------------------------------------------------

// SimplicialHomotopyChainHomotopy takes the alternating sum of the free
// pushforwards of a simplicial homotopy to obtain a chain homotopy.
var SimplicialHomotopyChainHomotopy = simplicialHomotopyChainHomotopyThm{family.Add(registry.ProofEntry{
	Name: "SimplicialHomotopyChainHomotopy",
	Key:  "prop_e77ade215bcf38a1",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:simplicial_ops(D). " +
			"∀Y:simplicial_ops(E). " +
			"∀F G:(num → D → E). " +
			"∀H:(num → num → D → E).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"simplicial_homotopy(X, Y, F, G, H)",
		},
		Conclusion: "chain_homotopy(R, " +
			"    simplicial_chain_complex(R, X), " +
			"    simplicial_chain_complex(R, Y), " +
			"    λn:num. free_pushforward(R, F(n)), " +
			"    λn:num. free_pushforward(R, G(n)), " +
			"    λn:num. λu:(D → A). " +
			"        module_sum(fun_add, " +
			"            fun_zero, " +
			"            0 .. n, " +
			"            λj:num. fun_smul(alternating_sign(j), free_pushforward(R, H(n, j), u))))",
		Abbrev: Abbrev{
			{Name: "first pushforwards", Text: "λm:num. free_pushforward(R, F(m))"},
			{Name: "last pushforwards", Text: "λm:num. free_pushforward(R, G(m))"},
			{Name: "homotopy pushforwards", Text: "λm i:num. free_pushforward(R, H(m, i))"},
			{Name: "source face complex", Text: "face_complex(R, " +
				"    free_module_record(R, 𝕌⟨A:D⟩), " +
				"    free_simplicial_module(R, X))"},
			{Name: "target face complex", Text: "face_complex(R, " +
				"    free_module_record(R, 𝕌⟨A:E⟩), " +
				"    free_simplicial_module(R, Y))"},
			{Name: "prism", Text: "λn:num. λu:(D → A). " +
				"    module_sum(fun_add(R.add), " +
				"        fun_zero(R.zero), " +
				"        0 .. n, " +
				"        λj:num. " +
				"            fun_smul(R.mul, " +
				"                alternating_sign(R.one, R.neg, j), " +
				"                «homotopy pushforwards»(n, j, u)))"},
			{Name: "module prism", Text: "λn:num. λu:(D → A). " +
				"    module_sum(free_module_record(R, 𝕌⟨A:E⟩).add, " +
				"        free_module_record(R, 𝕌⟨A:E⟩).zero, " +
				"        0 .. n, " +
				"        λj:num. " +
				"            free_module_record(R, 𝕌⟨A:E⟩).smul(alternating_sign(R.one, R.neg, j), " +
				"                «homotopy pushforwards»(n, j, u)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		compositesAgree := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀S:set(D). " +
				"∀k:(D → B). " +
				"∀l:(B → E). " +
				"∀p:(D → C). " +
				"∀q:(C → E). " +
				"∀u:(D → A).",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"u ∈ finite_supp(R.zero, R.carrier, S)",
				"∀x:D. x ∈ S ⇒ l(k(x)) = q(p(x))",
			},
			Conclusion: "free_pushforward(R, l, free_pushforward(R, k, u)) = " +
				"free_pushforward(R, q, free_pushforward(R, p, u))",
		}, func(
			a *Argument,
			_ *Expr[RingOps[A]],
			S *Expr[Set[D]],
			k *Arrow[D, B],
			l *Arrow[B, E],
			p *Arrow[D, C],
			q *Arrow[C, E],
			u *Arrow[D, A],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"u is supported in S",
				"the composites coincide on S")
			ring, support, agreement := premises[0], premises[1], premises[2]
			composite := a.TermAs[Fun[D, E]]("λx:D. q(p(x))")
			a.Show(
				"both compositions push the chain forward by the same map on its support",
				By(
					Normalized,
					support,
					agreement,
					free_module.FreePushforwardCompose.Read(ring).At(S, k, l, composite, u),
					free_module.FreePushforwardCompose.Read(ring).At(S, p, q, composite, u)))
		})

		pushforwardLinear := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀S:set(D). ∀T:set(E). ∀k:(D → E).",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"∀x:D. x ∈ S ⇒ k(x) ∈ T",
			},
			Conclusion: "module_homomorphism(R, " +
				"    restrict_module(free_module_record(R, 𝕌⟨A:D⟩), finite_supp(R.zero, R.carrier, S)), " +
				"    restrict_module(free_module_record(R, 𝕌⟨A:E⟩), finite_supp(R.zero, R.carrier, T)), " +
				"    free_pushforward(R, k))",
		}, func(
			a *Argument,
			_ *Expr[RingOps[A]],
			S *Expr[Set[D]],
			T *Expr[Set[E]],
			k *Arrow[D, E],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"k maps S into T")
			a.Show(
				"restriction gives the free module on the designated support at each end",
				Simp(
					Fwd(module_record.RestrictModuleDef),
					Fwd(free_module.FreeModuleRecordDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef)),
				Simp(Rev(free_module.FreeModuleRecordDef)),
				By(premises[1], free_module.FreePushforwardHom.Read(premises[0]).At(S, T, k)))
		})

		liftMap := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀X:simplicial_ops(D). ∀Y:simplicial_ops(E). ∀F:(num → D → E).",
			Hypotheses: []string{"comm_ring_on(R)", "simplicial_map(X, Y, F)"},
			Conclusion: "simplicial_module_map(R, " +
				"    free_module_record(R, 𝕌⟨A:D⟩), " +
				"    free_simplicial_module(R, X), " +
				"    free_module_record(R, 𝕌⟨A:E⟩), " +
				"    free_simplicial_module(R, Y), " +
				"    «first pushforwards»)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			X *Expr[SimplicialOps[D]],
			Y *Expr[SimplicialOps[E]],
			_ *Arrow2[Nat, D, E],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"F is a simplicial map")
			ring := premises[0]
			mapLaws := a.Conjuncts(
				a.Unfolded(premises[1], simplicial_set.SimplicialMap),
				"X is a simplicial set",
				"Y is a simplicial set",
				"F preserves degree",
				"F commutes with faces",
				"F commutes with degeneracies")
			source := a.Have(
				"the free chains of X form a simplicial module",
				"simplicial_module(R, free_module_record(R, 𝕌⟨A:D⟩), free_simplicial_module(R, X))",
				By(ring, mapLaws[0], FreeChainsSimplicialModule.At(R, X)))
			target := a.Have(
				"the free chains of Y form a simplicial module",
				"simplicial_module(R, free_module_record(R, 𝕌⟨A:E⟩), free_simplicial_module(R, Y))",
				By(ring, mapLaws[1], FreeChainsSimplicialModule.At(R, Y)))
			afterSource := ctx.AtTypeVars(compositesAgree,
				TypeBinder.BindA[A](), TypeBinder.BindB[D](), TypeBinder.BindC[E](),
				TypeBinder.BindD[D](), TypeBinder.BindE[E]())
			a.Show(
				"the degreewise pushforwards form a linear simplicial map",
				Simp(Fwd(SimplicialModuleMap)),
				SplitConjAll(
					Case(
						"the source is a simplicial module",
						By(source)),
					Case(
						"the target is a simplicial module",
						By(target)),
					Case(
						"the pushforwards preserve the simplicial structure",
						Unfold(simplicial_set.SimplicialMap),
						SplitConjAll(
							Case(
								"the source chains form a simplicial set",
								By(
									source,
									SimplicialModule.At(R, a.TermAs[ModuleOps[A, Fun[D, A]]]("free_module_record(R, 𝕌)"),
										a.TermAs[SimplicialOps[Fun[D, A]]]("free_simplicial_module(R, X)")))),
							Case(
								"the target chains form a simplicial set",
								By(
									target,
									SimplicialModule.At(R, a.TermAs[ModuleOps[A, Fun[E, A]]]("free_module_record(R, 𝕌)"),
										a.TermAs[SimplicialOps[Fun[E, A]]]("free_simplicial_module(R, Y)")))),
							Case(
								"each pushforward preserves degree",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									u := b.FixAs[Fun[D, A]]("u")
									support := b.Unfolded(b.Assume(), simplicial_chain.SimplicialChainsDef)
									b.Show(
										"the image is supported on the simplices in the target degree",
										Unfold(simplicial_chain.SimplicialChainsDef),
										By(
											support,
											At(mapLaws[2], n),
											free_module.FreePushforwardIn.Read(ring).At(
												b.TermAs[Set[D]]("X.simplices(n)"), b.TermAs[Set[E]]("Y.simplices(n)"),
												b.TermAs[Fun[D, E]]("F(n)"), u)))
								})),
							Case(
								"the pushforwards commute with faces",
								Derive(func(b *Argument) {
									n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain in degree n + 1",
										"the face index lies in range")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"the face square commutes on the support of u",
										By(
											ring,
											support,
											guards[1],
											At(mapLaws[3], n, i),
											At(afterSource, R, b.TermAs[Set[D]]("X.simplices(n + 1)"),
												b.TermAs[Fun[D, D]]("X.d(n + 1, i)"), b.TermAs[Fun[D, E]]("F(n)"),
												b.TermAs[Fun[D, E]]("F(n + 1)"), b.TermAs[Fun[E, E]]("Y.d(n + 1, i)"), u)))
								})),
							Case(
								"the pushforwards commute with degeneracies",
								Derive(func(b *Argument) {
									n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain in degree n",
										"the degeneracy index lies in range")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"the degeneracy square commutes on the support of u",
										By(
											ring,
											support,
											guards[1],
											At(mapLaws[4], n, i),
											At(afterSource, R, b.TermAs[Set[D]]("X.simplices(n)"),
												b.TermAs[Fun[D, D]]("X.s(n, i)"), b.TermAs[Fun[D, E]]("F(n + 1)"),
												b.TermAs[Fun[D, E]]("F(n)"), b.TermAs[Fun[E, E]]("Y.s(n, i)"), u)))
								})),
						)),
					Case(
						"each degree component is linear",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"linearity follows from the map of the supporting sets",
								Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
								By(
									ring,
									At(mapLaws[2], n),
									At(
										pushforwardLinear,
										R,
										b.TermAs[Set[D]]("X.simplices(n)"),
										b.TermAs[Set[E]]("Y.simplices(n)"),
										b.TermAs[Fun[D, E]]("F(n)"))))
						})),
				))
		})

		liftHomotopy := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀X:simplicial_ops(D). " +
				"∀Y:simplicial_ops(E). " +
				"∀F G:(num → D → E). " +
				"∀H:(num → num → D → E).",
			Hypotheses: []string{"comm_ring_on(R)", "simplicial_homotopy(X, Y, F, G, H)"},
			Conclusion: "simplicial_module_homotopy(R, " +
				"    free_module_record(R, 𝕌⟨A:D⟩), " +
				"    free_simplicial_module(R, X), " +
				"    free_module_record(R, 𝕌⟨A:E⟩), " +
				"    free_simplicial_module(R, Y), " +
				"    «first pushforwards», " +
				"    «last pushforwards», " +
				"    «homotopy pushforwards»)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			X *Expr[SimplicialOps[D]],
			Y *Expr[SimplicialOps[E]],
			F, G *Arrow2[Nat, D, E],
			_ *Expr[Fun3[Nat, Nat, D, E]],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"H is a simplicial homotopy")
			ring := premises[0]
			homotopyLaws := a.Conjuncts(
				a.Unfolded(premises[1], simplicial_homotopy.SimplicialHomotopy),
				"F is a simplicial map",
				"G is a simplicial map",
				"the homotopy raises degree by one",
				"the first face gives F",
				"the last face gives G",
				"faces before the prism index pass through the homotopy",
				"adjacent prism components share a face",
				"faces after the prism index pass through the homotopy",
				"degeneracies at or before the prism index increase that index",
				"degeneracies after the prism index leave it unchanged")
			source := a.TermAs[ModuleOps[A, Fun[D, A]]]("free_module_record(R, 𝕌)")
			target := a.TermAs[ModuleOps[A, Fun[E, A]]]("free_module_record(R, 𝕌)")
			sourceChains := a.TermAs[SimplicialOps[Fun[D, A]]]("free_simplicial_module(R, X)")
			targetChains := a.TermAs[SimplicialOps[Fun[E, A]]]("free_simplicial_module(R, Y)")
			first := a.TermAs[Fun2[Nat, Fun[D, A], Fun[E, A]]]("«first pushforwards»")
			last := a.TermAs[Fun2[Nat, Fun[D, A], Fun[E, A]]]("«last pushforwards»")
			firstMap := a.Have(
				"the pushforwards of F form a linear simplicial map",
				"simplicial_module_map(R, "+
					"    free_module_record(R, 𝕌⟨A:D⟩), "+
					"    free_simplicial_module(R, X), "+
					"    free_module_record(R, 𝕌⟨A:E⟩), "+
					"    free_simplicial_module(R, Y), "+
					"    «first pushforwards»)",
				By(ring, homotopyLaws[0], At(liftMap, R, X, Y, F)))
			lastMap := a.Have(
				"the pushforwards of G form a linear simplicial map",
				"simplicial_module_map(R, "+
					"    free_module_record(R, 𝕌⟨A:D⟩), "+
					"    free_simplicial_module(R, X), "+
					"    free_module_record(R, 𝕌⟨A:E⟩), "+
					"    free_simplicial_module(R, Y), "+
					"    «last pushforwards»)",
				By(ring, homotopyLaws[1], At(liftMap, R, X, Y, G)))
			throughSource := ctx.AtTypeVars(compositesAgree,
				TypeBinder.BindA[A](), TypeBinder.BindB[E](), TypeBinder.BindC[D](),
				TypeBinder.BindD[D](), TypeBinder.BindE[E]())
			throughTarget := ctx.AtTypeVars(compositesAgree,
				TypeBinder.BindA[A](), TypeBinder.BindB[E](), TypeBinder.BindC[E](),
				TypeBinder.BindD[D](), TypeBinder.BindE[E]())
			a.Show(
				"the component pushforwards form a linear simplicial homotopy",
				Unfold(SimplicialModuleHomotopy),
				SplitConjAll(
					Case(
						"the first endpoint is a linear simplicial map",
						By(firstMap)),
					Case(
						"the last endpoint is a linear simplicial map",
						By(lastMap)),
					Case(
						"the homotopy identities hold on chains",
						Unfold(simplicial_homotopy.SimplicialHomotopy),
						SplitConjAll(
							Case(
								"the first endpoint is simplicial",
								By(firstMap, SimplicialModuleMap.At(R, source, sourceChains, target, targetChains, first))),
							Case(
								"the last endpoint is simplicial",
								By(lastMap, SimplicialModuleMap.At(R, source, sourceChains, target, targetChains, last))),
							Case(
								"each component raises degree by one",
								Derive(func(b *Argument) {
									n, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("j")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain of degree n",
										"the prism index lies in range")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"the image is supported on the simplices in degree n + 1",
										Unfold(simplicial_chain.SimplicialChainsDef),
										By(
											support,
											guards[1],
											At(homotopyLaws[2], n, j),
											free_module.FreePushforwardIn.Read(ring).At(
												b.TermAs[Set[D]]("X.simplices(n)"), b.TermAs[Set[E]]("Y.simplices(n + 1)"),
												b.TermAs[Fun[D, E]]("H(n, j)"), u)))
								})),
							Case(
								"the first face of the initial prism component gives the first endpoint",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									u := b.FixAs[Fun[D, A]]("u")
									support := b.Unfolded(b.Assume(), simplicial_chain.SimplicialChainsDef)
									b.Show(
										"the first endpoint identity holds on the support of u",
										By(
											support,
											At(homotopyLaws[3], n),
											free_module.FreePushforwardCompose.Read(ring).At(
												b.TermAs[Set[D]]("X.simplices(n)"), b.TermAs[Fun[D, E]]("H(n, 0)"),
												b.TermAs[Fun[E, E]]("Y.d(n + 1, 0)"), b.TermAs[Fun[D, E]]("F(n)"), u)))
								})),
							Case(
								"the last face of the final prism component gives the last endpoint",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									u := b.FixAs[Fun[D, A]]("u")
									support := b.Unfolded(b.Assume(), simplicial_chain.SimplicialChainsDef)
									b.Show(
										"the last endpoint identity holds on the support of u",
										By(
											support,
											At(homotopyLaws[4], n),
											free_module.FreePushforwardCompose.Read(ring).At(
												b.TermAs[Set[D]]("X.simplices(n)"), b.TermAs[Fun[D, E]]("H(n, n)"),
												b.TermAs[Fun[E, E]]("Y.d(n + 1, n + 1)"), b.TermAs[Fun[D, E]]("G(n)"), u)))
								})),
							Case(
								"faces before the prism index commute through the prism",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									i := b.FixAs[Nat]("i")
									j := b.FixAs[Nat]("j")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain of degree n + 1",
										"the face index precedes the prism index",
										"the prism index lies in range")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"transfer the face identity before the prism index",
										By(
											ring,
											support,
											guards[1],
											guards[2],
											At(homotopyLaws[5], n, i, j),
											At(throughSource, R, b.TermAs[Set[D]]("X.simplices(n + 1)"),
												b.TermAs[Fun[D, E]]("H(n + 1, j)"), b.TermAs[Fun[E, E]]("Y.d(n + 2, i)"),
												b.TermAs[Fun[D, D]]("X.d(n + 1, i)"), b.TermAs[Fun[D, E]]("H(n, j - 1)"), u)))
								})),
							Case(
								"adjacent prism components share the same face",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									j := b.FixAs[Nat]("j")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain of degree n",
										"the prism component has a successor")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"transfer the common-face identity",
										By(
											ring,
											support,
											guards[1],
											At(homotopyLaws[6], n, j),
											At(throughTarget, R, b.TermAs[Set[D]]("X.simplices(n)"),
												b.TermAs[Fun[D, E]]("H(n, j + 1)"), b.TermAs[Fun[E, E]]("Y.d(n + 1, j + 1)"),
												b.TermAs[Fun[D, E]]("H(n, j)"), b.TermAs[Fun[E, E]]("Y.d(n + 1, j + 1)"), u)))
								})),
							Case(
								"faces after the prism index commute through the prism",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									i := b.FixAs[Nat]("i")
									j := b.FixAs[Nat]("j")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain of degree n + 1",
										"the face index exceeds the prism index by at least two",
										"the face index lies in range")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"transfer the face identity after the prism index",
										By(
											ring,
											support,
											guards[1],
											guards[2],
											At(homotopyLaws[7], n, i, j),
											At(throughSource, R, b.TermAs[Set[D]]("X.simplices(n + 1)"),
												b.TermAs[Fun[D, E]]("H(n + 1, j)"), b.TermAs[Fun[E, E]]("Y.d(n + 2, i)"),
												b.TermAs[Fun[D, D]]("X.d(n + 1, i - 1)"), b.TermAs[Fun[D, E]]("H(n, j)"), u)))
								})),
							Case(
								"degeneracies at or before the prism index increase that index",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									i := b.FixAs[Nat]("i")
									j := b.FixAs[Nat]("j")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain of degree n",
										"the degeneracy index is at most the prism index",
										"the prism index lies in range")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"transfer the first degeneracy identity",
										By(
											ring,
											support,
											guards[1],
											guards[2],
											At(homotopyLaws[8], n, i, j),
											At(throughSource, R, b.TermAs[Set[D]]("X.simplices(n)"),
												b.TermAs[Fun[D, E]]("H(n, j)"), b.TermAs[Fun[E, E]]("Y.s(n + 1, i)"),
												b.TermAs[Fun[D, D]]("X.s(n, i)"), b.TermAs[Fun[D, E]]("H(n + 1, j + 1)"), u)))
								})),
							Case(
								"degeneracies after the prism index preserve that index",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]("n")
									i := b.FixAs[Nat]("i")
									j := b.FixAs[Nat]("j")
									u := b.FixAs[Fun[D, A]]("u")
									guards := b.Conjuncts(
										b.Assume(),
										"u is a chain of degree n",
										"the degeneracy index follows the prism index",
										"the degeneracy index lies in range")
									support := b.Unfolded(guards[0], simplicial_chain.SimplicialChainsDef)
									b.Show(
										"transfer the second degeneracy identity",
										By(
											ring,
											support,
											guards[1],
											guards[2],
											At(homotopyLaws[9], n, i, j),
											At(throughSource, R, b.TermAs[Set[D]]("X.simplices(n)"),
												b.TermAs[Fun[D, E]]("H(n, j)"), b.TermAs[Fun[E, E]]("Y.s(n + 1, i)"),
												b.TermAs[Fun[D, D]]("X.s(n, i - 1)"), b.TermAs[Fun[D, E]]("H(n + 1, j)"), u)))
								})),
						)),
					Case(
						"each homotopy component is linear",
						Derive(func(b *Argument) {
							n, j := b.FixAs[Nat]("n"), b.FixAs[Nat]("j")
							inRange := b.Assume()
							b.Show(
								"linearity follows from the component map on simplices",
								Simp(Fwd(simplicial_chain.SimplicialChainsDef)),
								By(
									ring,
									inRange,
									At(homotopyLaws[2], n, j),
									At(pushforwardLinear, R,
										b.TermAs[Set[D]]("X.simplices(n)"), b.TermAs[Set[E]]("Y.simplices(n + 1)"),
										b.TermAs[Fun[D, E]]("H(n, j)"))))
						})),
				))
		})

		gradedStructure := ctx.Lemma(
			"∀R:ring_ops(A). ∀X:simplicial_ops(D). "+
				"    (∀n:num. "+
				"        complex_module(simplicial_chain_complex(R, X), n) = "+
				"        complex_module(«source face complex», n)) ∧ "+
				"    simplicial_chain_complex(R, X).terms = «source face complex».terms ∧ "+
				"    simplicial_chain_complex(R, X).add = «source face complex».add ∧ "+
				"    simplicial_chain_complex(R, X).neg = «source face complex».neg",
			func(a *Argument, _ *Expr[RingOps[A]], _ *Expr[SimplicialOps[D]]) {
				a.Show(
					"the two complexes share the same graded modules and operations",
					SplitConjAll(
						Case(
							"the modules agree in every degree",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("n")
								b.Show(
									"both degree modules are the free module on the n-simplices",
									Simp(
										Fwd(simplicial_chain.SimplicialChainComplexDef),
										Fwd(FreeSimplicialModuleDef),
										Fwd(FaceComplexDef),
										Fwd(free_module.FreeModuleRecordDef),
										Fwd(resolution.FreeComplexOf),
										Fwd(simplicial_chain.SimplicialChainsDef),
										Fwd(chain_complex.ComplexModuleDef),
										Fwd(module_record.ModAddDef),
										Fwd(module_record.ModZeroDef),
										Fwd(module_record.ModNegDef),
										Fwd(module_record.ModSmulDef)),
									Refl())
							})),
						Case(
							"the degree carriers are the finite chains",
							Simp(
								Fwd(simplicial_chain.SimplicialChainComplexDef),
								Fwd(FreeSimplicialModuleDef),
								Fwd(FaceComplexDef),
								Fwd(free_module.FreeModuleRecordDef),
								Fwd(resolution.FreeComplexOf),
								Fwd(simplicial_chain.SimplicialChainsDef),
								Fwd(chain_complex.ComplexTermsDef)),
							Refl()),
						Case(
							"both additions are pointwise",
							Simp(
								Fwd(simplicial_chain.SimplicialChainComplexDef),
								Fwd(FreeSimplicialModuleDef),
								Fwd(FaceComplexDef),
								Fwd(free_module.FreeModuleRecordDef),
								Fwd(resolution.FreeComplexOf),
								Fwd(chain_complex.ComplexAddDef)),
							Refl()),
						Case(
							"both negations are pointwise",
							Simp(
								Fwd(simplicial_chain.SimplicialChainComplexDef),
								Fwd(FreeSimplicialModuleDef),
								Fwd(FaceComplexDef),
								Fwd(free_module.FreeModuleRecordDef),
								Fwd(resolution.FreeComplexOf),
								Fwd(chain_complex.ComplexNegDef)),
							Refl())))
			})

		boundariesAgree := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀X:simplicial_ops(D). ∀n:num. ∀u:(D → A).",
			Hypotheses: []string{"comm_ring_on(R)", "u ∈ simplicial_chain_complex(R, X).terms(n)"},
			Conclusion: "simplicial_chain_complex(R, X).d(n, u) = «source face complex».d(n, u)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			X *Expr[SimplicialOps[D]],
			n *Expr[Nat],
			u *Arrow[D, A],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"u belongs to the degree n carrier")
			chain := a.Simplified(
				premises[1],
				Fwd(simplicial_chain.SimplicialChainComplexDef),
				Fwd(resolution.FreeComplexOf),
				Fwd(chain_complex.ComplexTermsDef),
				Rev(simplicial_chain.SimplicialChainsDef))
			a.Show(
				"the boundaries agree at each chain in their common carrier",
				Simp(
					Fwd(simplicial_chain.SimplicialChainComplexDef),
					Fwd(resolution.FreeComplexOf),
					Fwd(FaceComplexDef),
					Fwd(FreeSimplicialModuleDef),
					Fwd(chain_complex.ComplexDifferentialDef)),
				By(premises[0], chain, SimplicialChainsFaceComplex.At(R, X, n, u)))
		})

		imageInDegree := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀U:complex_ops(A, B). ∀V:complex_ops(A, C). ∀k:(B → C). ∀n:num. ∀u:B.",
			Hypotheses: []string{
				"module_homomorphism(R, complex_module(U, n), complex_module(V, n + 1), k)",
				"u ∈ U.terms(n)",
			},
			Conclusion: "k(u) ∈ V.terms(n + 1)",
		}, func(
			a *Argument,
			_ *Expr[RingOps[A]],
			_ *Expr[chain_complex.ComplexOps[A, B]],
			_ *Expr[chain_complex.ComplexOps[A, C]],
			_ *Arrow[B, C],
			_ *Expr[Nat],
			u *Expr[B],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"k is linear between the two degree modules",
				"u belongs to the source degree")
			input := a.Have(
				"u belongs to the source module carrier",
				"u ∈ complex_module(U, n).carrier",
				Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
				By(premises[1]))
			output := a.Have(
				"linearity puts the value in the target module carrier",
				"k(u) ∈ complex_module(V, n + 1).carrier",
				By(input, At(module_homomorphism.HomIn.Read(premises[0]), u)))
			degree := a.Simplified(
				output,
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModCarrierDef))
			a.Show(
				"the target module carrier is the next degree",
				By(degree))
		})

		transport := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀P U:complex_ops(A, B). ∀Q V:complex_ops(A, C). ∀f g h:(num → B → C).",
			Hypotheses: []string{
				"chain_homotopy(R, U, V, f, g, h)",
				"∀n:num. complex_module(P, n) = complex_module(U, n)",
				"∀n:num. complex_module(Q, n) = complex_module(V, n)",
				"P.terms = U.terms",
				"Q.terms = V.terms",
				"Q.add = V.add",
				"Q.neg = V.neg",
				"∀n:num. ∀u:B. u ∈ P.terms(n) ⇒ P.d(n, u) = U.d(n, u)",
				"∀n:num. ∀v:C. v ∈ Q.terms(n) ⇒ Q.d(n, v) = V.d(n, v)",
			},
			Conclusion: "chain_homotopy(R, P, Q, f, g, h)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			_ *Expr[chain_complex.ComplexOps[A, B]],
			U *Expr[chain_complex.ComplexOps[A, B]],
			_ *Expr[chain_complex.ComplexOps[A, C]],
			V *Expr[chain_complex.ComplexOps[A, C]],
			_, _, _ *Arrow2[Nat, B, C],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"h is a homotopy on U and V",
				"the source degree modules coincide",
				"the target degree modules coincide",
				"the source degree carriers coincide",
				"the target degree carriers coincide",
				"the target additions coincide",
				"the target negations coincide",
				"the source differentials agree on chains",
				"the target differentials agree on chains")
			sourceModules, targetModules := premises[1], premises[2]
			sourceTerms, targetTerms := premises[3], premises[4]
			add, neg := premises[5], premises[6]
			sourceDifferential, targetDifferential := premises[7], premises[8]
			laws := a.Conjuncts(
				a.Unfolded(premises[0], chain_complex.ChainHomotopyDef),
				"h is linear from each degree to the next",
				"the homotopy identity holds in positive degree",
				"the homotopy identity holds in degree zero")
			linear := laws[0]
			a.Show(
				"the same homotopy acts on the complexes with the same degree modules and boundaries on chains",
				Unfold(chain_complex.ChainHomotopyDef),
				SplitConjAll(
					Case(
						"linearity uses only the degree modules",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"the source and target modules can be substituted",
								By(At(sourceModules, n), At(targetModules, b.TermAs[Nat]("n + 1")), At(linear, n)))
						})),
					Case(
						"the positive-degree formula uses boundaries only at chains",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							u := b.FixAs[B]("u")
							input := b.Assume()
							degree := b.TermAs[Nat]("n + 1")
							next := b.TermAs[Nat]("n + 2")
							inputInFace := b.Have(
								"the input also belongs to U",
								"u ∈ U.terms(n + 1)",
								By(Normalized, input, sourceTerms))
							output := b.Have(
								"the linear homotopy sends u to the next target degree",
								"h(n + 1, u) ∈ Q.terms(n + 1 + 1)",
								By(
									Normalized,
									inputInFace,
									At(linear, degree),
									targetTerms,
									At(imageInDegree,
										R, U, V, b.TermAs[Fun[B, C]]("h(n + 1)"), degree, u)))
							successor := b.Have(
								"the next target degree is n + 2",
								"n + 1 + 1 = n + 2",
								ByArith())
							outputInDegree := b.Have(
								"the outer boundary is applied to a chain in Q",
								"h(n + 1, u) ∈ Q.terms(n + 2)",
								By(Normalized, output, successor))
							b.Show(
								"the source differential acts at the input and the target differential at its homotopy image",
								add.Rw(),
								neg.Rw(),
								By(
									inputInFace,
									At(laws[1], n, u),
									outputInDegree,
									At(targetDifferential, next, b.TermAs[C]("h(n + 1, u)")),
									input,
									At(sourceDifferential, degree, u)))
						})),
					Case(
						"the degree-zero formula uses the boundary of the homotopy image",
						Derive(func(b *Argument) {
							u := b.FixAs[B]("u")
							input := b.Assume()
							zero, one := b.TermAs[Nat]("0"), b.TermAs[Nat]("1")
							inputInFace := b.Have(
								"the input also belongs to U",
								"u ∈ U.terms(0)",
								By(Normalized, input, sourceTerms))
							output := b.Have(
								"the linear homotopy sends u to the next target degree",
								"h(0, u) ∈ Q.terms(0 + 1)",
								By(
									Normalized,
									inputInFace,
									At(linear, zero),
									targetTerms,
									At(imageInDegree,
										R, U, V, b.TermAs[Fun[B, C]]("h(0)"), zero, u)))
							successor := b.Have(
								"the next target degree is one",
								"0 + 1 = 1",
								ByArith())
							outputInDegree := b.Have(
								"the homotopy image is a chain in Q",
								"h(0, u) ∈ Q.terms(1)",
								By(output, successor))
							b.Show(
								"the target differentials agree on the image of u",
								add.Rw(),
								neg.Rw(),
								By(
									inputInFace,
									At(laws[2], u),
									outputInDegree,
									At(targetDifferential, one, b.TermAs[C]("h(0, u)"))))
						})),
				))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			X *Expr[SimplicialOps[D]],
			Y *Expr[SimplicialOps[E]],
			F, G *Arrow2[Nat, D, E],
			H *Expr[Fun3[Nat, Nat, D, E]],
			given Fact,
		) {
			premises := a.Conjuncts(
				given,
				"the coefficients form a commutative ring",
				"H is a simplicial homotopy")
			ring, homotopy := premises[0], premises[1]
			sourceModule := a.TermAs[ModuleOps[A, Fun[D, A]]]("free_module_record(R, 𝕌)")
			targetModule := a.TermAs[ModuleOps[A, Fun[E, A]]]("free_module_record(R, 𝕌)")
			sourceChains := a.TermAs[SimplicialOps[Fun[D, A]]]("free_simplicial_module(R, X)")
			targetChains := a.TermAs[SimplicialOps[Fun[E, A]]]("free_simplicial_module(R, Y)")
			first := a.TermAs[Fun2[Nat, Fun[D, A], Fun[E, A]]]("«first pushforwards»")
			last := a.TermAs[Fun2[Nat, Fun[D, A], Fun[E, A]]]("«last pushforwards»")
			components := a.TermAs[Fun3[Nat, Nat, Fun[D, A], Fun[E, A]]]("«homotopy pushforwards»")
			modulePrism := a.Have(
				"the linear prism theorem gives the homotopy on the face complexes",
				"chain_homotopy(R, "+
					"    «source face complex», "+
					"    «target face complex», "+
					"    «first pushforwards», "+
					"    «last pushforwards», "+
					"    «module prism»)",
				By(
					ring,
					homotopy,
					At(liftHomotopy, R, X, Y, F, G, H),
					SimplicialModuleHomotopyChainHomotopy.At(
						R, sourceModule, sourceChains, targetModule, targetChains, first, last, components)))
			prism := a.Have(
				"the free-module prism uses pointwise operations on functions",
				"chain_homotopy(R, "+
					"    «source face complex», "+
					"    «target face complex», "+
					"    «first pushforwards», "+
					"    «last pushforwards», "+
					"    «prism»)",
				Derive(func(b *Argument) {
					pointwise := b.Simplified(
						modulePrism,
						Fwd(free_module.FreeModuleRecordDef),
						Fwd(module_record.ModAddDef),
						Fwd(module_record.ModZeroDef),
						Fwd(module_record.ModSmulDef))
					b.Show(
						"the prism sum has the free-module operations",
						Simp(Fwd(free_module.FreeModuleRecordDef)),
						By(pointwise))
				}))
			sourceGraded := a.Have(
				"both source complexes have the same graded structure",
				"(∀n:num. "+
					"    complex_module(simplicial_chain_complex(R, X), n) = "+
					"    complex_module(«source face complex», n)) ∧ "+
					"simplicial_chain_complex(R, X).terms = «source face complex».terms",
				By(At(ctx.AtTypeVars(gradedStructure, TypeBinder.BindA[A](), TypeBinder.BindD[D]()), R, X)))
			targetGraded := a.Have(
				"both target complexes have the same graded structure",
				"(∀n:num. "+
					"    complex_module(simplicial_chain_complex(R, Y), n) = "+
					"    complex_module(«target face complex», n)) ∧ "+
					"simplicial_chain_complex(R, Y).terms = «target face complex».terms ∧ "+
					"simplicial_chain_complex(R, Y).add = «target face complex».add ∧ "+
					"simplicial_chain_complex(R, Y).neg = «target face complex».neg",
				By(At(ctx.AtTypeVars(gradedStructure, TypeBinder.BindA[A](), TypeBinder.BindD[E]()), R, Y)))
			sourceBoundary := a.Have(
				"the source boundaries agree on chains",
				Statement{
					Binders:    "∀n:num. ∀u:(D → A).",
					Hypotheses: []string{"u ∈ simplicial_chain_complex(R, X).terms(n)"},
					Conclusion: "simplicial_chain_complex(R, X).d(n, u) = «source face complex».d(n, u)",
				},
				Derive(func(b *Argument) {
					n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[D, A]]("u")
					chain := b.Assume()
					b.Show(
						"the source differentials agree on u",
						By(
							ring,
							chain,
							At(ctx.AtTypeVars(boundariesAgree, TypeBinder.BindA[A](), TypeBinder.BindD[D]()), R, X, n, u)))
				}))
			targetBoundary := a.Have(
				"the target boundaries agree on chains",
				Statement{
					Binders:    "∀n:num. ∀u:(E → A).",
					Hypotheses: []string{"u ∈ simplicial_chain_complex(R, Y).terms(n)"},
					Conclusion: "simplicial_chain_complex(R, Y).d(n, u) = «target face complex».d(n, u)",
				},
				Derive(func(b *Argument) {
					n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[E, A]]("u")
					chain := b.Assume()
					b.Show(
						"the target differentials agree on u",
						By(
							ring,
							chain,
							At(ctx.AtTypeVars(boundariesAgree, TypeBinder.BindA[A](), TypeBinder.BindD[E]()), R, Y, n, u)))
				}))
			a.Show(
				"the prism is a chain homotopy for the simplicial chain boundaries",
				By(
					prism,
					sourceGraded,
					targetGraded,
					sourceBoundary,
					targetBoundary,
					At(
						ctx.AtTypeVars(
							transport, TypeBinder.BindA[A](), TypeBinder.BindB[Fun[D, A]](), TypeBinder.BindC[Fun[E, A]]()),
						R,
						a.TermAs[chain_complex.ComplexOps[A, Fun[D, A]]]("simplicial_chain_complex(R, X)"),
						a.TermAs[chain_complex.ComplexOps[A, Fun[D, A]]]("«source face complex»"),
						a.TermAs[chain_complex.ComplexOps[A, Fun[E, A]]]("simplicial_chain_complex(R, Y)"),
						a.TermAs[chain_complex.ComplexOps[A, Fun[E, A]]]("«target face complex»"),
						first,
						last,
						a.TermAs[Fun2[Nat, Fun[D, A], Fun[E, A]]]("«prism»"))))
		})
	}),
})}

// SimplicialMapsHomotopicChainHomotopic — homotopic simplicial maps have
// chain homotopic pushforwards.
var SimplicialMapsHomotopicChainHomotopic = simplicialMapsHomotopicChainHomotopicThm{family.Add(registry.ProofEntry{
	Name: "SimplicialMapsHomotopicChainHomotopic",
	Key:  "prop_51220a73f8df145f",
	Deps: []registry.EntryLike{
		simplicial_homotopy.SimplicialMapsHomotopicDef,
		SimplicialHomotopyChainHomotopy,
		chain_complex.ChainHomotopyDef,
		free_module.FreePushforwardHom,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀X:simplicial_ops(D). ∀Y:simplicial_ops(E). ∀F G:(num → D → E).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"simplicial_maps_homotopic(X, Y, F, G)",
		},
		Conclusion: "∃h:(num → (D → A) → E → A). " +
			"    chain_homotopy(R, " +
			"        simplicial_chain_complex(R, X), " +
			"        simplicial_chain_complex(R, Y), " +
			"        λn:num. free_pushforward(R, F(n)), " +
			"        λn:num. free_pushforward(R, G(n)), " +
			"        h)",
	},
		"induction along the zigzag: a zigzag of length 0 has F = G and the zero homotopy; "+
			"each step is a chain homotopy by SimplicialHomotopyChainHomotopy, a step taken "+
			"backwards its negative, and the chain homotopies of two consecutive steps add"),
})}

// HomotopyEquivalenceChainHomotopyEquivalence — a simplicial homotopy
// equivalence F gives a chain homotopy equivalence of the chains: the
// pushforward of F, with the pushforward of an inverse of F as its
// inverse.
var HomotopyEquivalenceChainHomotopyEquivalence = homotopyEquivalenceChainHomotopyEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "HomotopyEquivalenceChainHomotopyEquivalence",
	Key:  "prop_c141fd6937c89d8d",
	Deps: []registry.EntryLike{
		chain_complex.ChainHomotopyEquivalenceDef,
		simplicial_homotopy.SimplicialHomotopyEquivalenceDef,
		SimplicialMapsHomotopicChainHomotopic,
		simplicial_chain.ChainMapOfSimplicialMap,
		simplicial_chain.SimplicialChainMapDef,
		free_module.FreePushforwardDef,
		free_module.FreePushforwardCompose,
		free_module.FreePushforwardIdentity,
		simplicial_chain.ChainComplex,
		chain_complex.ChainHomotopyDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀X:simplicial_ops(D). ∀Y:simplicial_ops(E). ∀F:(num → D → E).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"simplicial_homotopy_equivalence(X, Y, F)",
		},
		Conclusion: "∃G:(num → E → D). " +
			"    chain_homotopy_equivalence(R, " +
			"        simplicial_chain_complex(R, X), " +
			"        simplicial_chain_complex(R, Y), " +
			"        λn:num. free_pushforward(R, F(n)), " +
			"        λn:num. free_pushforward(R, G(n)))",
	},
		"G is the inverse of the definition. The pushforward of a simplicial map is its induced "+
			"chain map (ChainMapOfSimplicialMap, SimplicialChainMapDef and FreePushforwardDef "+
			"unfold to one term); on chains the pushforward of G ∘ F is the composite of the "+
			"pushforwards and that of the identity the identity (FreePushforwardCompose, "+
			"FreePushforwardIdentity), and SimplicialMapsHomotopicChainHomotopic turns the two "+
			"zigzags of the definition into the two chain homotopies of ChainHomotopyEquivalenceDef"),
})}

// ConstantSimplicialChainsHomology — the chains on the constant
// simplicial set on S have no boundaries in degree 0 and are exact above
// it: their homology is the free module on S in degree 0 and zero in
// every positive degree.
var ConstantSimplicialChainsHomology = constantSimplicialChainsHomologyThm{family.Add(registry.ProofEntry{
	Name: "ConstantSimplicialChainsHomology",
	Key:  "prop_779e9a4f12e4ce9d",
	Reading: "Every face being the identity, the boundary out of degree m ≥ 1 " +
		"is the identity on the chains for m even and zero for m odd. The cycles in " +
		"degree 0 are all the chains on S, so the first conjunct says H_0 is the " +
		"free module on S. S may be empty: the chains are then {0} in every degree.",
	Deps: []registry.EntryLike{
		simplicial_chain.SimplicialBoundaryDef,
		simplicial_chain.FaceSumDef,
		group.AlternatingSignDef,
		simplicial_chain.BoundaryDelta,
		simplicial_set.ConstantSimplicialSetDef,
		simplicial_set.ConstantSimplicialSet,
		simplicial_chain.SimplicialChainComplexDef,
		resolution.FreeComplexOf,
		chain_complex.CyclesDef,
		chain_complex.BoundariesDef,
		free_module.FreeLiftDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀S:set(D).",
		Hypotheses: []string{
			"comm_ring_on(R)",
		},
		Conclusion: "boundaries(«constant chains», 0) = {fun_zero} ∧ " +
			"(∀n:num. cycles(«constant chains», n + 1) = boundaries(«constant chains», n + 1))",
		Abbrev: Abbrev{
			{Name: "constant chains", Text: "simplicial_chain_complex(R, constant_simplicial_set(S))"},
		},
	},
		"every face is the identity, so the boundary of the generator at x out of dimension m is (Σ_{i "+
			"≤ m} (−1)^i) δ(x): δ(x) for m even, zero for m odd (AlternatingSignDef, BoundaryDelta); by "+
			"linearity the boundary out of m is the identity or zero on the chains, so the boundaries in "+
			"degree 0 are {0}, and above it the cycles and the boundaries are both all chains or both {0}"),
})}
