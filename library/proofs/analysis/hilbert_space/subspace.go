package hilbert_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// ClosedSubspace — a closed complex submodule is Hilbert under the
// inherited inner product. Its norm distance is the ambient one.
var ClosedSubspace = closedSubspaceThm{family.Add(registry.ProofEntry{
	Name: "ClosedSubspace",
	Key:  "prop_85c79e073ae2325a",
	Build: family.Theorem(
		HilbertSpace.Statement(Statement{
			Binders: "∀S:set(A).",
			Hypotheses: []string{
				"submodule(complex_ring, M, S)",
				"closed_in(norm_topology(M, hilbert_norm(p)), S)",
			},
			Conclusion: "complex_hilbert_space(restrict_module(M, S), p)",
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
			premises := a.Conjuncts(
				h,
				"M is a Hilbert space",
				"S is a submodule of M",
				"S is closed in the norm topology")
			hilbert, subspace, closed := premises[0], premises[1], premises[2]
			ambient := a.Conjuncts(
				a.Unfolded(hilbert, HilbertSpace),
				"p is an inner product on M",
				"M is complete in the norm distance")
			inner, complete := ambient[0], ambient[1]
			norm := a.Have(
				"the inner product induces a norm on M",
				"complex_normed_space(M, hilbert_norm(p))",
				By(inner, InnerProductNorm.At(M, p)))
			metric := a.Have(
				"the norm distance is a metric on M",
				"metric_space(M.carrier, «d»)",
				By(norm, NormMetric.At(M, a.TermAs[Fun[A, Real]]("hilbert_norm(p)"))))
			closedMetric := a.Unfolded(closed, NormTopologyDef)
			subspaceComplete := a.Have(
				"a closed subset of M is complete in the ambient distance",
				"metric_complete(S, «d»)",
				By(
					metric,
					complete,
					closedMetric,
					complete_metric.ClosedComplete.At(
						a.TermAs[Set[A]]("M.carrier"), a.TermAs[Fun2[A, A, Real]]("«d»"), S)))

			scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			within := a.Have(
				"every vector of S lies in the carrier of M",
				"S ⊆ M.carrier",
				By(subspace, submodule.SubmoduleSubset.At(scalars, M, S)))
			inclusion := a.Unfolded(within, set_basic.SubsetDef)
			laws := readInnerProduct(a, inner)

			a.Show(
				"the inherited inner product makes S a Hilbert space",
				Simp(Fwd(HilbertSpace)),
				SplitConj(
					Case(
						"the module operations and inner product satisfy the laws on S",
						Simp(Fwd(InnerProductSpace)),
						SplitConjAll(
							Case(
								"a submodule has its own complex module structure",
								By(laws.moduleOn, subspace, submodule.SubmoduleModuleOn.At(scalars, M, S))),
							Case(
								"conjugate symmetry holds for vectors of S",
								By(inclusion, laws.symmetric)),
							Case(
								"the inherited addition preserves additivity",
								By(inclusion, laws.add)),
							Case(
								"the inherited scalar multiplication preserves homogeneity",
								By(inclusion, laws.scale)),
							Case(
								"the diagonal stays nonnegative on S",
								By(inclusion, laws.definite)),
							Case(
								"the inner product detects the same zero vector",
								By(inclusion, laws.definite)))),
					Case(
						"S is complete in the inherited distance",
						Simp(Fwd(NormDistanceRestrict)),
						By(subspaceComplete))))
		}),
})}
