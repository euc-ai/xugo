package hilbert_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// OrthogonalComplementSubmodule — the vectors orthogonal to a subset of the carrier form a
// submodule. Additivity and homogeneity in the first argument carry zero pairings to sums and
// multiples, and the zero vector pairs to zero with everything.
var OrthogonalComplementSubmodule = orthogonalComplementSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "OrthogonalComplementSubmodule",
	Key:  "prop_69aa5121a31f2e4b",
	Build: family.Theorem(
		SemiInnerDef.Statement(Statement{
			Binders:    "∀S:set(A).",
			Hypotheses: []string{"S ⊆ M.carrier"},
			Conclusion: "submodule(complex_ring, M, hilbert_complement(M, p, S))",
		}),
		func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			S *Expr[Set[A]],
			h Fact,
		) {
			given := a.Conjuncts(
				h,
				"p is a semidefinite inner product on M",
				"S lies in the carrier of M")
			laws := readSemiInner(a, given[0])
			within := a.Unfolded(given[1], set_basic.SubsetDef)
			groupOn := module.AddGroupOn.Read(laws.moduleOn)
			scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			complement := a.TermAs[Set[A]]("hilbert_complement(M, p, S)")
			orthogonal := a.Have(
				"the complement consists of vectors of M pairing to zero with every vector of S",
				"∀u:A. u ∈ hilbert_complement(M, p, S) ⇔ u ∈ M.carrier ∧ (∀y:A. y ∈ S ⇒ p(u, y) = &0)",
				Simp(Fwd(OrthogonalComplementDef)),
				BySets())
			contained := a.Have(
				"the complement lies in the carrier of M",
				"hilbert_complement(M, p, S) ⊆ M.carrier",
				Simp(Fwd(set_basic.SubsetDef)),
				By(orthogonal))

			zero := a.TermAs[A]("M.zero")
			zeroIn := a.Have(
				"zero is a vector of M",
				"M.zero ∈ M.carrier",
				By(group.OneIn.Read(groupOn)))
			zeroSum := a.Have(
				"zero is unchanged by adding itself",
				"M.zero + M.zero = M.zero",
				By(zeroIn, group.LeftIdentityOn.Read(groupOn).AsFact().At(zero)))
			zeroPairs := a.Have(
				"additivity makes the pairing with zero vanish",
				"∀y:A. y ∈ S ⇒ p(M.zero, y) = &0",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					yS := b.Assume()
					yM := b.Have(
						"y is a vector of M",
						"y ∈ M.carrier",
						By(yS, within.At(y)))
					b.Show(
						"the pairing with zero equals twice itself",
						ByArith(zeroIn, yM, zeroSum, laws.add.At(zero, zero, y)))
				}))
			zeroOrthogonal := a.Have(
				"the zero vector lies in the complement",
				"M.zero ∈ hilbert_complement(M, p, S)",
				By(zeroIn, zeroPairs, orthogonal.At(zero)))

			sums := a.Have(
				"the complement is closed under addition",
				Statement{
					Binders: "∀u v:A.",
					Hypotheses: []string{
						"u ∈ hilbert_complement(M, p, S)",
						"v ∈ hilbert_complement(M, p, S)",
					},
					Conclusion: "u + v ∈ hilbert_complement(M, p, S)",
				},
				Derive(func(b *Argument) {
					u, v := b.FixAs[A]("u"), b.FixAs[A]("v")
					points := b.Conjuncts(
						b.Assume(),
						"u is in the complement",
						"v is in the complement")
					uM := b.Have(
						"u is a vector of M",
						"u ∈ M.carrier",
						By(points[0], orthogonal.At(u)))
					vM := b.Have(
						"v is a vector of M",
						"v ∈ M.carrier",
						By(points[1], orthogonal.At(v)))
					sumIn := b.Have(
						"the sum is a vector of M",
						"u + v ∈ M.carrier",
						By(uM, vM, group.MulIn.Read(groupOn).AsFact().At(u, v)))
					sumPairs := b.Have(
						"the sum pairs to zero with every vector of S",
						"∀y:A. y ∈ S ⇒ p(u + v, y) = &0",
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							yS := c.Assume()
							yM := c.Have(
								"y is a vector of M",
								"y ∈ M.carrier",
								By(yS, within.At(y)))
							uy := c.Have(
								"u is orthogonal to y",
								"p(u, y) = &0",
								By(points[0], yS, orthogonal.At(u)))
							vy := c.Have(
								"v is orthogonal to y",
								"p(v, y) = &0",
								By(points[1], yS, orthogonal.At(v)))
							c.Show(
								"add the two zero pairings",
								ByArith(uM, vM, yM, uy, vy, laws.add.At(u, v, y)))
						}))
					b.Show(
						"the sum lies in the complement",
						By(sumIn, sumPairs, orthogonal.At(b.TermAs[A]("u + v"))))
				}))
			scaled := a.Have(
				"the complement is closed under scalar multiplication",
				Statement{
					Binders: "∀c:complex. ∀u:A.",
					Hypotheses: []string{
						"c ∈ complex_ring.carrier",
						"u ∈ hilbert_complement(M, p, S)",
					},
					Conclusion: "c • u ∈ hilbert_complement(M, p, S)",
				},
				Derive(func(b *Argument) {
					c, u := b.FixAs[Complex]("c"), b.FixAs[A]("u")
					point := b.Conjuncts(
						b.Assume(),
						"c is a scalar",
						"u is in the complement")
					uM := b.Have(
						"u is a vector of M",
						"u ∈ M.carrier",
						By(point[1], orthogonal.At(u)))
					scaledIn := b.Have(
						"the multiple is a vector of M",
						"c • u ∈ M.carrier",
						By(laws.moduleOn, point[0], uM, module.SmulIn.At(scalars, M, c, u)))
					scaledPairs := b.Have(
						"the multiple pairs to zero with every vector of S",
						"∀y:A. y ∈ S ⇒ p(c • u, y) = &0",
						Derive(func(d *Argument) {
							y := d.FixAs[A]("y")
							yS := d.Assume()
							yM := d.Have(
								"y is a vector of M",
								"y ∈ M.carrier",
								By(yS, within.At(y)))
							uy := d.Have(
								"u is orthogonal to y",
								"p(u, y) = &0",
								By(point[1], yS, orthogonal.At(u)))
							d.Show(
								"scale the zero pairing",
								ByArith(uM, yM, uy, laws.scale.At(c, u, y)))
						}))
					b.Show(
						"the multiple lies in the complement",
						By(scaledIn, scaledPairs, orthogonal.At(b.TermAs[A]("c • u"))))
				}))
			a.Show(
				"the complement contains zero and is closed under sums and scaling",
				By(
					laws.moduleOn,
					contained,
					zeroOrthogonal,
					sums,
					scaled,
					submodule.SubmoduleCriterion.At(scalars, M, complement)))
		}),
})}

// OrthogonalComplementClosed — the vectors orthogonal to S form a
// closed submodule. The submodule laws need only the semidefinite laws,
// and orthogonality to each vector of S passes to limits.
var OrthogonalComplementClosed = orthogonalComplementClosedThm{family.Add(registry.ProofEntry{
	Name: "OrthogonalComplementClosed",
	Key:  "prop_fb91589fe95c713a",
	Build: family.Theorem(
		InnerProductSpace.Statement(Statement{
			Binders:    "∀S:set(A).",
			Hypotheses: []string{"S ⊆ M.carrier"},
			Conclusion: "submodule(complex_ring, M, hilbert_complement(M, p, S)) ∧ " +
				"closed_in(norm_topology(M, hilbert_norm(p)), hilbert_complement(M, p, S))",
			Abbrev: Abbrev{
				{Name: "d", Text: "norm_distance(M, hilbert_norm(p))"},
			},
		}),
		func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			p *Arrow2[A, A, Complex],
			S *Expr[Set[A]],
			h Fact,
		) {
			given := a.Conjuncts(
				h,
				"p is an inner product on M",
				"S lies in the carrier of M")
			inner, within := given[0], a.Unfolded(given[1], set_basic.SubsetDef)
			semi := a.Have(
				"the inner product satisfies the semidefinite laws",
				"complex_semi_inner(M, p)",
				By(inner, InnerSpaceSemiInner.At(M, p)))
			carrier, distance := a.TermAs[Set[A]]("M.carrier"), a.TermAs[Fun2[A, A, Real]]("«d»")
			complement := a.TermAs[Set[A]]("hilbert_complement(M, p, S)")
			orthogonal := a.Have(
				"the complement consists of vectors of M pairing to zero with every vector of S",
				"∀u:A. u ∈ hilbert_complement(M, p, S) ⇔ u ∈ M.carrier ∧ (∀y:A. y ∈ S ⇒ p(u, y) = &0)",
				Simp(Fwd(OrthogonalComplementDef)),
				BySets())
			contained := a.Have(
				"the complement lies in the carrier of M",
				"hilbert_complement(M, p, S) ⊆ M.carrier",
				Simp(Fwd(set_basic.SubsetDef)),
				By(orthogonal))
			metric := a.Have(
				"the norm distance of the inner product is a metric on M",
				"metric_space(M.carrier, «d»)",
				By(inner, InnerProductNorm.At(M, p), NormMetric.At(M, a.TermAs[Fun[A, Real]]("hilbert_norm(p)"))))
			keepsLimits := a.Have(
				"the complement contains limits of its convergent sequences",
				Statement{
					Binders: "∀f:(num → A). ∀l:A.",
					Hypotheses: []string{
						"∀n:num. f(n) ∈ hilbert_complement(M, p, S)",
						"metric_converges_to(M.carrier, «d», f, l)",
					},
					Conclusion: "l ∈ hilbert_complement(M, p, S)",
				},
				Derive(func(b *Argument) {
					f, l := b.FixAs[Fun[Nat, A]]("f"), b.FixAs[A]("l")
					sequence := b.Conjuncts(
						b.Assume(),
						"each term is in the complement",
						"the sequence converges to l")
					limitIn := b.Have(
						"the limit is a vector of M",
						"l ∈ M.carrier",
						By(sequence[1], complete_metric.MetricConvergesToDef.At(carrier, distance, f, l)))
					limitPairs := b.Have(
						"the limit pairs to zero with every vector of S",
						"∀y:A. y ∈ S ⇒ p(l, y) = &0",
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							yS := c.Assume()
							termsPair := c.Have(
								"every term pairs to zero with y",
								"∀n:num. p(f(n), y) = &0",
								Derive(func(d *Argument) {
									n := d.FixAs[Nat]("n")
									d.Show(
										"the nth term is in the complement",
										By(yS, sequence[0].At(n), orthogonal.At(d.TermAs[A]("f(n)"))))
								}))
							c.Show(
								"orthogonality to y passes to the limit",
								By(semi, sequence[1], yS, within.At(y), termsPair, SemiInnerOrthogonalLimit.At(M, p, f, l, y)))
						}))
					b.Show(
						"the limit lies in the complement",
						By(limitIn, limitPairs, orthogonal.At(l)))
				}))
			a.Show(
				"the complement is a submodule and is closed in the norm topology",
				SplitConj(
					Case(
						"the submodule laws hold",
						By(semi, given[1], OrthogonalComplementSubmodule.At(M, p, S))),
					Case(
						"the sequential criterion gives closedness in the norm topology",
						Simp(Fwd(NormTopologyDef)),
						By(
							metric,
							contained,
							keepsLimits,
							complete_metric.ClosedIffSequential.At(carrier, distance, complement)))))
		}),
})}
