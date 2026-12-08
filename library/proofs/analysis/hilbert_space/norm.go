package hilbert_space

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/registry"
)

type normedLaws struct {
	moduleOn, definite, triangle, homogeneous Fact
}

// readNormed splits a complex normed space into its four clauses.
func readNormed(a *Argument, norm NormedSpaceFact[on.M]) normedLaws {
	laws := a.Conjuncts(
		a.Unfolded(norm, NormedSpace),
		"the underlying complex module",
		"nonnegativity and definiteness",
		"the norm triangle inequality",
		"absolute homogeneity")
	return normedLaws{
		moduleOn:    laws[0],
		definite:    laws[1],
		triangle:    laws[2],
		homogeneous: laws[3],
	}
}

// NormMetric — taking the norm of a difference gives a metric on the
// carrier of a complex normed space.
var NormMetric = normMetricThm{family.Add(registry.ProofEntry{
	Name: "NormMetric",
	Key:  "prop_51b6092f115783d5",
	Build: family.Theorem(
		NormedSpace.Statement("metric_space(M.carrier, norm_distance(M, v))"),
		func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], norm NormedSpaceFact[on.M]) {
			laws := readNormed(a, norm)
			moduleOn, definite, triangle, homogeneous :=
				laws.moduleOn, laws.definite, laws.triangle, laws.homogeneous
			additive := module.AddGroupOn.Read(moduleOn)
			inverseIn := group.InvIn.Read(additive)

			differenceIn := a.Have(
				"the carrier contains the difference of any two of its vectors",
				"∀x y:A. x ∈ M.carrier ∧ y ∈ M.carrier ⇒ x + -y ∈ M.carrier",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					in := b.Conjuncts(
						b.Assume(),
						"x belongs to the carrier",
						"y belongs to the carrier")
					b.Show(
						"add x to the inverse of y",
						By(in[0], in[1], At(inverseIn, y), At(group.MulIn.Read(additive), x, b.TermAs[A]("-y"))))
				}))

			a.Do(
				Unfold(metric_space.MetricSpace),
				Unfold(NormDistanceDef),
				SplitConjAll(
					Case(
						"distance vanishes precisely for equal vectors",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							in := b.Conjuncts(
								b.Assume(),
								"x belongs to the carrier",
								"y belongs to the carrier")
							xy := b.TermAs[A]("x + -y")
							zeroDifference := b.Have(
								"the difference is zero exactly when x equals y",
								"x + -y = M.zero ⇔ x = y",
								By(
									in[0],
									in[1],
									At(inverseIn, y),
									At(group.InvUniqueOn.Read(additive), x, b.TermAs[A]("-y")),
									At(group.InvInvOn.Read(additive), y)))
							b.Show(
								"the norm detects the zero vector",
								By(in[0], in[1], At(differenceIn, x, y), At(definite, xy), zeroDifference))
						})),
					Case(
						"reversing the difference preserves its norm",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							in := b.Conjuncts(
								b.Assume(),
								"x belongs to the carrier",
								"y belongs to the carrier")
							xy := b.TermAs[A]("x + -y")
							unitModulus := b.Have(
								"minus one has unit modulus",
								"|-complex_ring.one| = &1",
								ByArith())
							negationPreservesNorm := b.Have(
								"multiplying the difference by minus one preserves its norm",
								"v(-(x + -y)) = v(x + -y)",
								By(
									in[0],
									in[1],
									At(differenceIn, x, y),
									unitModulus,
									At(homogeneous, b.TermAs[Complex]("-complex_ring.one"), xy),
									At(module.NegOneSmul.Read(moduleOn), xy),
									At(real_construction.MulLeftId, b.TermAs[Real]("v(x + -y)"))))
							reversed := b.Have(
								"the inverse of the difference interchanges the two vectors",
								"-(x + -y) = y + -x",
								By(
									in[0],
									in[1],
									At(inverseIn, y),
									At(group.InvMulOn.Read(additive), x, b.TermAs[A]("-y")),
									At(group.InvInvOn.Read(additive), y)))
							b.Show(
								"apply the norm to the reversed difference",
								By(reversed, negationPreservesNorm))
						})),
					Case(
						"the distance satisfies the triangle inequality",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							z := b.FixAs[A]("z")
							in := b.Conjuncts(
								b.Assume(),
								"x belongs to the carrier",
								"y belongs to the carrier",
								"z belongs to the carrier")
							xy := b.TermAs[A]("x + -y")
							yz := b.TermAs[A]("y + -z")
							joined := b.Have(
								"adding the two successive differences cancels the middle vector",
								"(x + -y) + (y + -z) = x + -z",
								By(
									in[0],
									in[1],
									in[2],
									At(differenceIn, x, y),
									At(inverseIn, z),
									At(group.AssocOn.Read(additive), xy, y, b.TermAs[A]("-z")),
									At(group.InvMulCancelRightOn.Read(additive), y, x)))
							b.Show(
								"bound the norm of the sum by the sum of the norms",
								By(
									in[0],
									in[1],
									in[2],
									At(differenceIn, x, y),
									At(differenceIn, y, z),
									At(triangle, xy, yz),
									joined))
						})),
				))
		}),
})}

// NormDistanceZero — in a complex module the norm distance from a vector to
// zero is the norm of the vector: subtracting zero leaves the vector itself.
var NormDistanceZero = normDistanceZeroThm{family.Add(registry.ProofEntry{
	Name: "NormDistanceZero",
	Key:  "prop_7fe63de26192c12d",
	Build: family.Theorem(
		Statement{
			Binders:    "∀M:module_ops(complex, A). ∀v:(A → real). ∀x:A.",
			Hypotheses: []string{"module_on(complex_ring, M)", "x ∈ M.carrier"},
			Conclusion: "norm_distance(M, v, x, M.zero) = v(x)",
		},
		func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			v *Arrow[A, Real],
			x *Expr[A],
			moduleOn, in Fact,
		) {
			additive := module.AddGroupOn.Read(moduleOn)
			a.Show(
				"subtracting zero leaves the vector itself",
				By(
					Normalized,
					in,
					group.InvOneOn.Read(additive),
					group.RightIdentityOn.Read(additive).AsFact().At(x),
					NormDistanceDef.At(M, v, x, a.TermAs[A]("M.zero"))))
		}),
})}

// NormDistanceRestrict — restricting a complex module to a set keeps its
// norm distance: the restriction keeps the addition and the negation, so
// two vectors have the same difference and the norm sees the same vector.
var NormDistanceRestrict = normDistanceRestrictThm{family.Add(registry.ProofEntry{
	Name: "NormDistanceRestrict",
	Key:  "prop_52e82a3906fb42c2",
	Build: family.Theorem(
		"∀M:module_ops(complex, A). ∀v:(A → real). ∀S:set(A). "+
			"    norm_distance(restrict_module(M, S), v) = norm_distance(M, v)",
		func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], S *Expr[Set[A]]) {
			a.Show(
				"the restriction keeps M's addition and negation, "+
					"so both distances take the norm of one difference",
				Funext(),
				Simp(Fwd(NormDistanceDef), Fwd(module_record.RestrictModuleFields)),
				Basic())
		}),
})}
