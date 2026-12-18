package cone_eigenvector

// The common eigenvector of the monoid translations, assembled from the
// stages: the translations of the monoid as commuting maps of A keeping
// the cone, the subcone retaining the thresholds of the input along the
// powers of x, one normalized function of it comparable with every
// translation at every threshold, and the multiplicativity that
// comparability forces.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/registry"
)

// CommutingConeEigenvector — a closed cone C of nonnegative functions on
// A with coordinate bounds, holding p with p(u) = 1 and the cut-off
// translates of its functions by a commutative monoid M, holds a function
// q with q(u) = 1 that is multiplicative on M and has q(x) ≥ r for every
// threshold r > 0 with rⁿ ≤ p(xⁿ) infinitely often. The translations of M,
// extended by the identity off M, keep C and commute; C has a closed
// invariant subcone on which each such r is a lower comparison for the
// translation by x; that subcone holds a normalized q comparable with
// every translation at every threshold; such a q is multiplicative, and
// reading the lower comparison at u gives r ≤ q(x).
var CommutingConeEigenvector = commutingConeEigenvectorThm{family.Add(registry.ProofEntry{
	Name: "CommutingConeEigenvector",
	Key:  "prop_8b08824a829a7f2a",
	Reading: "For a closed cone of nonnegative functions with coordinate bounds, the " +
		"monoid translations have a common normalized eigenvector that retains every " +
		"positive target power threshold attained infinitely often by the given input.",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(A). ∀op:(A → A → A). ∀u x:A. ∀C:set(A → real). ∀p:(A → real).",
		Hypotheses: []string{
			"comm_monoid_on(M, op, u)",
			"x ∈ M",
			"p ∈ C",
			"(λa:A. real_of_num(0)) ∈ C",
			"p(u) = &1",
			"closed_in(indexed_product_topology(𝕌, λx:A. real_of_num(0), λx:A. real_topology), C)",
			"∀a:A. ∃k:real. ∀f:(A → real). f ∈ C ⇒ &0 ≤ f(a) ∧ f(a) ≤ k * f(u) ∧ (a ∉ M ⇒ f(a) = &0)",
			"∀a:A. ∀f:(A → real). a ∈ M ∧ f ∈ C ⇒ (λy:A. COND(y ∈ M, f(op(a, y)), &0)) ∈ C",
			"∀f g:(A → real). ∀t:real. f ∈ C ∧ g ∈ C ∧ &0 ≤ t ⇒ (λa:A. t * f(a) + g(a)) ∈ C",
		},
		Conclusion: "∃q:(A → real). " +
			"    q ∈ C ∧ " +
			"    q(u) = &1 ∧ " +
			"    (∀a b:A. a ∈ M ∧ b ∈ M ⇒ q(op(a, b)) = q(a) * q(b)) ∧ " +
			"    (∀r:real. &0 < r ∧ (∀N:num. ∃n:num. N < n ∧ r ^ n ≤ p(monoid_pow(op, u, x, n))) ⇒ r ≤ q(x))",
		Abbrev: Abbrev{
			{Name: "invariantCone", Text: "λσ:(A → A → A). λD:set(A → real). " +
				"    closed_in(indexed_product_topology(𝕌, λx:A. &0, λx:A. real_topology), D) ∧ " +
				"    (λy:A. &0) ∈ D ∧ " +
				"    (∀f g:(A → real). ∀t:real. f ∈ D ∧ g ∈ D ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ D) ∧ " +
				"    (∀e:A. ∀f:(A → real). e ∈ M ∧ f ∈ D ⇒ (λy:A. f(σ(e, y))) ∈ D)"},
		},
	}, func(
		a *Argument,
		M *Expr[Set[A]],
		op *Arrow2[A, A, A],
		u, x *Expr[A],
		C *Expr[Set[Fun[A, Real]]],
		p *Arrow[A, Real],
		monoid, xInM, pInC, zeroInC, pUnit, cClosed, boundsExist, cutOffTranslates, combined Fact,
	) {
		k, kBounds := a.ObtainAs[Fun[A, Real]](
			"choose the coordinate bounds as one function k",
			"∃k:(A → real). ∀y:A. ∀f:(A → real). f ∈ C ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u) ∧ (y ∉ M ⇒ f(y) = &0)",
			Named("k"),
			By(boundsExist))
		bounded := a.Have(
			"every function of C lies between 0 and k·f(u)",
			"∀f:(A → real). ∀y:A. f ∈ C ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			Derive(func(g *Argument) {
				f := g.FixAs[Fun[A, Real]]("f")
				y := g.FixAs[A]("y")
				inC := g.Assume()
				g.Show(
					"the bound at y",
					By(kBounds.At(y, f), inC))
			}))
		vanishOff := a.Have(
			"and vanishes off M",
			"∀f:(A → real). ∀a:A. f ∈ C ∧ a ∉ M ⇒ f(a) = &0",
			Derive(func(g *Argument) {
				f := g.FixAs[Fun[A, Real]]("f")
				y := g.FixAs[A]("y")
				given := g.Assume()
				g.Show(
					"the bound at y off M",
					By(kBounds.At(y, f), given))
			}))
		τ, τFacts := a.ObtainAs[Op[A]](
			"extend the translations of M by the identity off M",
			"∃τ:(A → A → A). "+
				"    (∀a y:A. y ∈ M ⇒ τ(a, y) = op(a, y)) ∧ "+
				"    (∀a:A. ∀f:(A → real). a ∈ M ∧ f ∈ C ⇒ (λy:A. f(τ(a, y))) ∈ C) ∧ "+
				"    (∀a d y:A. a ∈ M ∧ d ∈ M ⇒ τ(a, τ(d, y)) = τ(d, τ(a, y))) ∧ "+
				"    monoid_pow(op, u, x, 0) = u ∧ "+
				"    (∀n:num. τ(x, monoid_pow(op, u, x, n)) = monoid_pow(op, u, x, suc(n)))",
			Named("τ"),
			By(monoid, xInM, vanishOff, cutOffTranslates, MonoidTranslations.At(M, op, u, x, C)))
		translations := a.Conjuncts(
			τFacts,
			"τ agrees with op on M",
			"translating by a member of M keeps C",
			"translations by members of M commute",
			"the zeroth power of x is u",
			"τ(x, ·) steps the powers of x")
		agree, keep, commute := translations[0], translations[1], translations[2]
		powerZero, powerStep := translations[3], translations[4]
		R, rDef := a.LetAs[Set[Real]](
			"R",
			"{r:real | &0 < r ∧ (∀N:num. ∃n:num. N < n ∧ r ^ n ≤ p(monoid_pow(op, u, x, n)))}")
		inR := a.Have(
			"R holds the positive thresholds p reaches infinitely often along the powers of x",
			"∀r:real. r ∈ R ⇔ (&0 < r ∧ (∀N:num. ∃n:num. N < n ∧ r ^ n ≤ p(monoid_pow(op, u, x, n))))",
			Derive(func(g *Argument) {
				g.FixAs[Real]("r")
				g.Do(rDef.Rw())
				g.Show(
					"read the set-builder",
					BySets())
			}))
		cCone := a.Have(
			"C is a closed cone invariant under the translations by M",
			"«invariantCone»(τ, C)",
			By(keep, combined, cClosed, zeroInC))
		_, dFacts := a.Obtain(
			"a closed invariant subcone of C on which every threshold of R is a lower comparison for τ(x, ·)",
			"∃D:set(A → real). "+
				"    D ⊆ C ∧ "+
				"    «invariantCone»(τ, D) ∧ "+
				"    (∃q:(A → real). q ∈ D ∧ q(u) = &1) ∧ "+
				"    (∀r:real. ∀f:(A → real). r ∈ R ∧ f ∈ D ⇒ ∀y:A. r * f(y) ≤ f(τ(x, y)))",
			Named("D"),
			By(
				commute,
				bounded,
				powerStep,
				inR,
				powerZero,
				pUnit,
				xInM,
				pInC,
				cCone,
				At(
					RetainOrbitBounds,
					a.TermAs[Fun[A, Real]]("λy:A. &0"),
					k,
					p,
					u,
					x,
					M,
					τ,
					C,
					a.TermAs[Fun[Nat, A]]("λn:num. monoid_pow(op, u, x, n)"),
					R)))
		subcone := a.Conjuncts(
			dFacts,
			"D lies in C",
			"D is closed",
			"D holds zero",
			"D is closed under nonnegative combinations",
			"D is invariant under the translations by M",
			"D holds a function of value 1 at u",
			"every threshold of R is a lower comparison for τ(x, ·) on D")
		dBounded := a.Have(
			"D inherits the bounds k",
			"∀f:(A → real). ∀y:A. f ∈ D ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			Derive(func(g *Argument) {
				f := g.FixAs[Fun[A, Real]]("f")
				y := g.FixAs[A]("y")
				inD := g.Assume()
				inC := g.Have(
					"f lies in C",
					"f ∈ C",
					BySets(inD, subcone[0]))
				g.Show(
					"so it has C's bounds",
					By(bounded.At(f, y), inC))
			}))
		q, qFacts := a.ObtainAs[Fun[A, Real]](
			"D holds one normalized function comparable with every translation at every threshold",
			"∃q:(A → real). "+
				"    q ∈ D ∧ "+
				"    q(u) = &1 ∧ "+
				"    (∀s:A. ∀b:real. "+
				"        s ∈ M ∧ &0 < b ⇒ (∀y:A. b * q(y) ≤ q(τ(s, y))) ∨ (∀y:A. q(τ(s, y)) ≤ b * q(y)))",
			Named("q"),
			By(
				commute,
				dBounded,
				subcone[1],
				subcone[2],
				subcone[3],
				subcone[4],
				subcone[5],
				CommonComparability.At(
					a.TermAs[Fun[A, Real]]("λy:A. &0"), k, u, M, τ, a.TermAs[Set[Fun[A, Real]]]("D"))))
		chosen := a.Conjuncts(
			qFacts,
			"q lies in D",
			"q(u) = 1",
			"q is comparable with every translation at every threshold")
		qInC := a.Have(
			"q lies in C",
			"q ∈ C",
			BySets(chosen[0], subcone[0]))
		multiplicative := a.Have(
			"q is multiplicative on M",
			"∀a b:A. a ∈ M ∧ b ∈ M ⇒ q(op(a, b)) = q(a) * q(b)",
			Derive(func(g *Argument) {
				nonnegative := g.Have(
					"q is nonnegative on M",
					"∀a:A. a ∈ M ⇒ &0 ≤ q(a)",
					Derive(func(h *Argument) {
						c := h.FixAs[A]("c")
						_ = h.Assume()
						h.Show(
							"by the bounds of C",
							By(bounded.At(q, c), qInC))
					}))
				onM := g.Have(
					"on M the translations are op(c, ·), so q is comparable with those",
					Statement{
						Binders: "∀a:A. ∀t:real.",
						Hypotheses: []string{
							"a ∈ M",
							"&0 < t",
						},
						Conclusion: "(∀y:A. y ∈ M ⇒ t * q(y) ≤ q(op(a, y))) ∨ (∀y:A. y ∈ M ⇒ q(op(a, y)) ≤ t * q(y))",
					},
					Derive(func(h *Argument) {
						c := h.FixAs[A]("c")
						t := h.FixAs[Real]("t")
						given := h.Assume()
						comparison := h.Have(
							"the comparison of τ(c, ·) with t",
							"(∀y:A. t * q(y) ≤ q(τ(c, y))) ∨ (∀y:A. q(τ(c, y)) ≤ t * q(y))",
							By(chosen[2].At(c, t), given))
						h.Show(
							"restricted to M",
							comparison.SplitDisj(
								LeftHolds(
									"the lower comparison",
									Given(func(m *Argument, lower Fact) {
										m.Do(Left())
										y := m.FixAs[A]("y")
										inM := m.Assume()
										m.Show(
											"τ(c, y) = op(c, y) for y in M",
											By(Normalized, lower.At(y), agree.At(c, y), inM))
									}),
								),
								RightHolds(
									"the upper comparison",
									Given(func(m *Argument, upper Fact) {
										m.Do(Right())
										y := m.FixAs[A]("y")
										inM := m.Assume()
										m.Show(
											"τ(c, y) = op(c, y) for y in M",
											By(Normalized, upper.At(y), agree.At(c, y), inM))
									}),
								),
							))
					}))
				g.Show(
					"a function comparable with every translation of M is multiplicative",
					By(monoid, chosen[1], nonnegative, onM, ComparableMultiplicative.Inst[A]().At(M, op, u, q)))
			}))
		uInM := a.Have(
			"u lies in M",
			"u ∈ M",
			By(comm_monoid.IdentityIn.Read(monoid)))
		translatedUnit := a.Have(
			"translating u by x gives x",
			"τ(x, u) = x",
			By(Normalized, agree.At(x, u), uInM, xInM, At(comm_monoid.RightIdentityOn.Read(monoid), x)))
		retained := a.Have(
			"q(x) is at least every threshold p reaches infinitely often along the powers of x",
			"∀r:real. &0 < r ∧ (∀N:num. ∃n:num. N < n ∧ r ^ n ≤ p(monoid_pow(op, u, x, n))) ⇒ r ≤ q(x)",
			Derive(func(g *Argument) {
				r := g.FixAs[Real]("r")
				reached := g.Assume()
				rInR := g.Have(
					"r is in R",
					"r ∈ R",
					By(inR.At(r), reached))
				atU := g.Have(
					"the lower comparison at r, read at u",
					"r * q(u) ≤ q(τ(x, u))",
					By(subcone[6].At(r, q, u), rInR, chosen[0]))
				g.Show(
					"with q(u) = 1 and τ(x, u) = x",
					ByArith(chosen[1], translatedUnit, atU))
			}))
		a.Take(q)
		a.Show(
			"q is the common eigenvector",
			By(qInC, chosen[1], multiplicative, retained))
	}),
})}
