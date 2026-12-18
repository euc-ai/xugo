package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// UltralimitNeighborhood — a real ultralimit is approached within every e > 0 on a set of
// the ultrafilter: the open ball of radius e about the limit is a neighbourhood of it.
var UltralimitNeighborhood = ultralimitNeighborhoodThm{family.Add(registry.ProofEntry{
	Name: "UltralimitNeighborhood",
	Key:  "prop_79e3f1b3832a9b28",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀f:(I → real). ∀x e:real.",
		Hypotheses: []string{
			"ultra_limit(U, real_topology, f, x)",
			"&0 < e",
		},
		Conclusion: "{k:I | |x - f(k)| < e} ∈ U",
	}, func(a *Argument, U, f Term, x, e *Expr[Real], limit, positive Fact) {
		ball := a.Have(
			"the ball of radius e about x is open",
			"ball(𝕌, dist, x, e) ∈ real_topology",
			By(
				At(metric_space.BallOpen.Read(real_topology.RealMetric), x, e),
				At(set_basic.InUniv.Inst[Real](), x),
				real_topology.RealTopologyMetric),
		)
		centre := a.Have(
			"and contains x",
			"x ∈ ball(𝕌, dist, x, e)",
			ByArith(positive, At(real_topology.RealBall, x, e, x)),
		)
		inBall := a.Have(
			"so f lies in the ball on a set of U",
			"{k:I | f(k) ∈ ball(𝕌, dist, x, e)} ∈ U",
			By(
				ball,
				centre,
				limit,
				At(
					a.Ctx().AtTypes(a.Ctx().Dep(ultrafilter.UltraLimitDef), MakeVarType("I"), MakeType("real")),
					U,
					a.TermAs[Set[Set[Real]]]("real_topology"),
					f,
					x)),
		)
		sameSet := a.Have(
			"that set is the set where f(k) is within e of x",
			"{k:I | |x - f(k)| < e} = {k:I | f(k) ∈ ball(𝕌, dist, x, e)}",
			BySets(At(real_topology.RealBall, x, e), At(real_sgn_abs.AbsSubComm, x)),
		)
		a.Show(
			"the set where f(k) is within e of x belongs to U",
			By(sameSet, inBall),
		)
	}),
})}

// RealUltralimitInInterval — a family of reals in a closed interval has an ultralimit
// there: the interval is a compact Hausdorff space, and the limit taken in its subspace
// topology is carried into the real line by the continuous inclusion.
var RealUltralimitInInterval = realUltralimitInIntervalThm{family.Add(registry.ProofEntry{
	Name: "RealUltralimitInInterval",
	Key:  "prop_dc286a7c1d80d048",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀f:(I → real). ∀a b:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"∀i:I. f(i) ∈ ⟦a, b⟧",
		},
		Conclusion: "∃x:real. x ∈ ⟦a, b⟧ ∧ ultra_limit(U, real_topology, f, x)",
	}, func(arg *Argument, U, f Term, a, b *Expr[Real], ultra, bounded Fact) {
		interval := arg.TermAs[Set[Real]]("⟦a, b⟧")
		line := arg.TermAs[Set[Set[Real]]]("real_topology")
		space := arg.Have(
			"the interval is the space of its subspace topology",
			"⋃subtopology(real_topology, ⟦a, b⟧) = ⟦a, b⟧",
			By(
				Normalized,
				real_topology.RealSpace,
				At(set_order.SubsetUniv.Inst[Real](), interval),
				At(topological_space.SubtopologySpaceOfSubset.Inst[Real](), line, interval)),
		)
		hausdorff := arg.Have(
			"the subspace topology is Hausdorff",
			"hausdorff(subtopology(real_topology, ⟦a, b⟧))",
			By(
				At(topological_space.HausdorffSubtopology.Inst[Real](), line, interval),
				real_topology.RealHausdorff),
		)
		compactSpace := arg.Have(
			"and compact",
			"compact_in(subtopology(real_topology, ⟦a, b⟧), ⋃subtopology(real_topology, ⟦a, b⟧))",
			By(
				Normalized,
				space,
				At(real_topology.ClosedIntervalCompact, a, b),
				At(compact.CompactInOwnSubtopology.Inst[Real](), line, interval),
			),
		)
		inSpace := arg.Have(
			"every f(i) is a point of that space",
			"∀i:I. f(i) ∈ ⋃subtopology(real_topology, ⟦a, b⟧)",
			By(Normalized, bounded, space),
		)
		x, limit := arg.ObtainAs[Real](
			"so f has an ultralimit x in the interval's topology, carried along by continuous maps",
			"∃x:real. "+
				"    ultra_limit(U, subtopology(real_topology, ⟦a, b⟧), f, x) ∧ "+
				"    (∀g:(real → real). ∀V:set(set(real)). "+
				"        continuous_map(subtopology(real_topology, ⟦a, b⟧), V, g) ⇒ "+
				"        ultra_limit(U, V, λi:I. g(f(i)), g(x)))",
			By(
				hausdorff,
				ultra,
				inSpace,
				compactSpace,
				At(
					arg.Ctx().AtTypes(
						arg.Ctx().Dep(ultrafilter.CompactLimit),
						MakeVarType("I"),
						MakeType("real"),
						MakeVarType("I"),
						MakeType("real")),
					U,
					arg.TermAs[Set[Set[Real]]]("subtopology(real_topology, ⟦a, b⟧)"),
					f)),
		)
		limits := arg.Conjuncts(
			limit,
			"f has the ultralimit x in the interval",
			"continuous maps carry that ultralimit along")
		identity := arg.Have(
			"the identity of the real line is continuous",
			"continuous_map(real_topology, real_topology, identity_map)",
			By(At(continuous.Identity.Inst[Real](), line)),
		)
		inclusion := arg.Have(
			"so is its restriction to the interval",
			"continuous_map(subtopology(real_topology, ⟦a, b⟧), real_topology, identity_map)",
			By(At(continuous.FromSubtopology.Read(identity), interval)),
		)
		member := arg.Have(
			"the limit is a point of the interval",
			"x ∈ ⟦a, b⟧",
			By(
				Normalized,
				space,
				limits[0],
				At(
					arg.Ctx().AtTypes(arg.Ctx().Dep(ultrafilter.UltraLimitDef), MakeVarType("I"), MakeType("real")),
					U,
					arg.TermAs[Set[Set[Real]]]("subtopology(real_topology, ⟦a, b⟧)"),
					f,
					x)),
		)
		onLine := arg.Have(
			"the inclusion carries the limit to the real line",
			"ultra_limit(U, real_topology, f, x)",
			By(
				limits[1].At(arg.TermAs[Fun[Real, Real]]("identity_map"), line),
				inclusion,
				functions.IdentityApply,
			),
		)
		arg.Take(x)
		arg.Show(
			"x is the ultralimit sought",
			By(member, onLine),
		)
	}),
})}

// RealUltralimitUnique — a real ultralimit is the only value approached along the
// ultrafilter: were the limit a and an approached value b apart, the sets where f is within
// |a − b|/2 of each would meet, at a point within |a − b|/2 of both.
var RealUltralimitUnique = realUltralimitUniqueThm{family.Add(registry.ProofEntry{
	Name: "RealUltralimitUnique",
	Key:  "prop_48ea1ba26df061a1",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀f:(I → real). ∀a b:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_limit(U, real_topology, f, a)",
			"∀e:real. &0 < e ⇒ {i:I | |f(i) - b| < e} ∈ U",
		},
		Conclusion: "a = b",
	}, func(
		arg *Argument,
		U *Expr[Set[Set[I]]],
		f *Arrow[I, Real],
		a, b *Expr[Real],
		ultra, limit, approach Fact,
	) {
		apart := arg.SupposeNot()
		e, eDef := arg.LetAs[Real]("e", "|a - b| / &2")
		positive := arg.Have(
			"half the gap is positive, a and b being apart",
			"&0 < e",
			ByArith(apart, eDef),
		)
		_, nearADef := arg.LetAs[Set[I]]("P", "{i:I | |a - f(i)| < e}")
		_, nearBDef := arg.LetAs[Set[I]]("Q", "{i:I | |f(i) - b| < e}")
		limitSet := arg.Have(
			"f is within e of its limit a on a set P of U",
			"P ∈ U",
			By(nearADef, positive, limit, UltralimitNeighborhood.At(U, f, a, e)),
		)
		approachSet := arg.Have(
			"and within e of b on a set Q of U",
			"Q ∈ U",
			By(nearBDef, positive, approach.At(e)),
		)
		meet := arg.Have(
			"P and Q meet in a set of U, which is not empty",
			"P ∩ Q ∈ U ∧ ∅⟨A:I⟩ ∉ U",
			By(limitSet, approachSet, ultra, At(ultrafilter.UltraOnDef.Inst[I](), U)),
		)
		_, common := arg.ObtainAs[I](
			"take a point i of both",
			"∃i:I. i ∈ P ∩ Q",
			By(Normalized, meet, At(set_basic.MemberNotEmpty.Inst[I](), arg.TermAs[Set[I]]("P ∩ Q"))),
		)
		near := arg.Have(
			"f(i) is within e of a and of b",
			"|a - f(i)| < e ∧ |f(i) - b| < e",
			BySets(nearADef, nearBDef, common),
		)
		arg.Show(
			"so a and b are less than 2e = |a − b| apart",
			ByArith(
				eDef,
				near,
				real_sgn_abs.AbsTriangle.At(arg.TermAs[Real]("a - f(i)"), arg.TermAs[Real]("f(i) - b"))),
		)
	}),
})}

// UltralimitProportion — when f is t·g up to every e > 0 on sets of the ultrafilter, the
// ultralimits keep the proportion: were a and t·b apart, three sets of U would meet at a
// point where f is near a, g near b and f near t·g, and the triangle inequality, with
// t ≤ 1, would put a within |a − t·b| of t·b.
var UltralimitProportion = ultralimitProportionThm{family.Add(registry.ProofEntry{
	Name: "UltralimitProportion",
	Key:  "prop_7356b080848b1363",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀f g:(I → real). ∀a b t:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_limit(U, real_topology, f, a)",
			"ultra_limit(U, real_topology, g, b)",
			"&0 ≤ t",
			"t ≤ &1",
			"∀ε:real. &0 < ε ⇒ {i:I | |f(i) - t * g(i)| < ε} ∈ U",
		},
		Conclusion: "a = t * b",
	}, func(
		arg *Argument,
		U *Expr[Set[Set[I]]],
		f, g *Arrow[I, Real],
		a, b, t *Expr[Real],
		ultra, limitF, limitG, tNonneg, tAtMostOne, proportional Fact,
	) {
		apart := arg.SupposeNot()
		q, qDef := arg.LetAs[Real]("q", "|a - t * b| / &3")
		positive := arg.Have(
			"a third of the gap is positive, a and t·b being apart",
			"&0 < q",
			ByArith(apart, qDef),
		)
		_, nearADef := arg.LetAs[Set[I]]("P", "{i:I | |a - f(i)| < q}")
		_, nearBDef := arg.LetAs[Set[I]]("Q", "{i:I | |b - g(i)| < q}")
		_, closeDef := arg.LetAs[Set[I]]("R", "{i:I | |f(i) - t * g(i)| < q}")
		nearA := arg.Have(
			"f is within q of its limit a on a set P of U",
			"P ∈ U",
			By(nearADef, positive, limitF, UltralimitNeighborhood.At(U, f, a, q)),
		)
		nearB := arg.Have(
			"g is within q of its limit b on a set Q of U",
			"Q ∈ U",
			By(nearBDef, positive, limitG, UltralimitNeighborhood.At(U, g, b, q)),
		)
		proportionalSet := arg.Have(
			"f is within q of t·g on a set R of U",
			"R ∈ U",
			By(proportional.At(q), closeDef, positive),
		)
		meet := arg.Have(
			"P, Q and R meet in a set of U, which is not empty",
			"P ∩ Q ∩ R ∈ U ∧ ∅⟨A:I⟩ ∉ U",
			By(ultra, nearA, nearB, proportionalSet, At(ultrafilter.UltraOnDef.Inst[I](), U)),
		)
		_, common := arg.ObtainAs[I](
			"take a point i of all three",
			"∃i:I. i ∈ P ∩ Q ∩ R",
			By(meet, At(set_basic.MemberNotEmpty.Inst[I](), arg.TermAs[Set[I]]("P ∩ Q ∩ R"))),
		)
		near := arg.Have(
			"at i, f is near a, g near b and f near t·g",
			"|a - f(i)| < q ∧ |b - g(i)| < q ∧ |f(i) - t * g(i)| < q",
			BySets(nearADef, nearBDef, closeDef, common),
		)
		viaF := arg.Have(
			"a is within |a − f(i)| + |f(i) − t·b| of t·b",
			"|a - t * b| ≤ |a - f(i)| + |f(i) - t * b|",
			ByArith(
				real_sgn_abs.AbsTriangle.At(arg.TermAs[Real]("a - f(i)"), arg.TermAs[Real]("f(i) - t * b"))),
		)
		viaG := arg.Have(
			"and f(i) within |f(i) − t·g(i)| + |t·(g(i) − b)| of t·b",
			"|f(i) - t * b| ≤ |f(i) - t * g(i)| + |t * (g(i) - b)|",
			ByArith(
				real_sgn_abs.AbsTriangle.At(
					arg.TermAs[Real]("f(i) - t * g(i)"), arg.TermAs[Real]("t * (g(i) - b)"))),
		)
		scaled := arg.Have(
			"t ≥ 0 comes out of the last term",
			"|t * (g(i) - b)| = t * |b - g(i)|",
			ByArith(tNonneg, real_sgn_abs.AbsMul.At(t, arg.TermAs[Real]("g(i) - b"))),
		)
		arg.Show(
			"so |a − t·b| < q + q + t·q ≤ 3q = |a − t·b|",
			ByArith(qDef, scaled, tAtMostOne, viaF, viaG, tNonneg, near),
		)
	}),
})}
