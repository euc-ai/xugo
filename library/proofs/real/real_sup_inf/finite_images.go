// finite_images.go — the extrema of a real function on a finite inhabited
// set: they are attained and bound the function, so it takes a least value;
// a pointwise bound passes to them, and on pairs of two such sets the
// extrema of a sum are the sums of the extrema. A value bounding all others
// is the supremum or infimum.

package real_sup_inf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteImageExtrema — a real function on a finite inhabited set attains
// its supremum and its infimum there, and lies between them: its values
// are finitely many and at least one, so they hold their supremum and
// infimum.
var FiniteImageExtrema = finiteImageExtremaThm{family.Add(registry.ProofEntry{
	Name: "FiniteImageExtrema",
	Key:  "prop_55255a7c0d2a4da8",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀F:(A → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅⟨A:A⟩",
		},
		Conclusion: "(∃a:A. a ∈ S ∧ F(a) = sup(image(F, S))) ∧ " +
			"(∀a:A. a ∈ S ⇒ F(a) ≤ sup(image(F, S))) ∧ " +
			"(∃a:A. a ∈ S ∧ F(a) = inf(image(F, S))) ∧ " +
			"(∀a:A. a ∈ S ⇒ inf(image(F, S)) ≤ F(a))",
	}, func(a *Argument, S *Expr[Set[A]], F *Arrow[A, Real], source Fact) {
		values := a.TermAs[Set[Real]]("image(F, S)")
		image := a.Have(
			"the values of F on S are finitely many and at least one",
			"finite(image(F, S)) ∧ image(F, S) ≠ ∅",
			By(source, At(finite_set.FiniteImageNonempty, S, F)))
		greatest := a.Have(
			"so they contain their supremum and lie below it",
			"sup(image(F, S)) ∈ image(F, S) ∧ (∀t:real. t ∈ image(F, S) ⇒ t ≤ sup(image(F, S)))",
			By(image, SupFiniteAttained.At(values)))
		least := a.Have(
			"and contain their infimum and lie above it",
			"inf(image(F, S)) ∈ image(F, S) ∧ (∀t:real. t ∈ image(F, S) ⇒ inf(image(F, S)) ≤ t)",
			By(image, InfFiniteAttained.At(values)))
		a.Show(
			"so both extrema are values of F, and they bound F on S",
			SplitConjAll(
				Case(
					"the supremum is a value of F",
					By(greatest, set_basic.InImage.At(F, S, a.TermAs[Real]("sup(image(F, S))")))),
				Case(
					"F lies below its supremum on S",
					Derive(func(b *Argument) {
						b.FixAs[A]("p")
						inS := b.Assume()
						value := b.Have(
							"F(p) is one of the values",
							"F(p) ∈ image(F, S)",
							BySets(inS))
						b.Show(
							"so it is at most their supremum",
							By(value, greatest))
					})),
				Case(
					"the infimum is a value of F",
					By(least, set_basic.InImage.At(F, S, a.TermAs[Real]("inf(image(F, S))")))),
				Case(
					"F lies above its infimum on S",
					Derive(func(b *Argument) {
						b.FixAs[A]("p")
						inS := b.Assume()
						value := b.Have(
							"F(p) is one of the values",
							"F(p) ∈ image(F, S)",
							BySets(inS))
						b.Show(
							"so it is at least their infimum",
							By(value, least))
					}))))
	}),
})}

// FiniteLeastValue — a real function on a finite inhabited set takes a least
// value there: at a point where it attains its infimum.
var FiniteLeastValue = finiteLeastValueThm{family.Add(registry.ProofEntry{
	Name: "FiniteLeastValue",
	Key:  "prop_abec47612e4de886",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀F:(A → real).",
		Hypotheses: []string{"finite(S)", "S ≠ ∅⟨A:A⟩"},
		Conclusion: "∃m:A. m ∈ S ∧ (∀i:A. i ∈ S ⇒ F(m) ≤ F(i))",
	}, func(a *Argument, S *Expr[Set[A]], F *Arrow[A, Real], finite, nonempty Fact) {
		extrema := FiniteImageExtrema.At(S, F)
		m, attains := a.ObtainAs[A](
			"let F attain its infimum at m",
			"∃m:A. m ∈ S ∧ F(m) = inf(image(F, S))",
			By(finite, nonempty, extrema))
		a.Take(m)
		a.Show(
			"m lies in S, and the infimum lies below F on S",
			By(Normalized, attains, finite, nonempty, extrema))
	}),
})}

// SupImageAttained — a value of F on S that bounds every value from above
// is the supremum of the values.
var SupImageAttained = supImageAttainedThm{family.Add(registry.ProofEntry{
	Name: "SupImageAttained",
	Key:  "prop_e05b6d9a8a81bd05",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀F:(A → real). ∀b:real.",
		Hypotheses: []string{
			"∃u:A. u ∈ S ∧ F(u) = b",
			"∀u:A. u ∈ S ⇒ F(u) ≤ b",
		},
		Conclusion: "sup(image(F, S)) = b",
	}, func(a *Argument, S *Expr[Set[A]], F *Arrow[A, Real], b *Expr[Real], attained, bounds Fact) {
		value := a.Have(
			"b is a value of F on S",
			"b ∈ image(F, S)",
			BySets(attained))
		above := a.Have(
			"and every value is at most b",
			"∀c:real. c ∈ image(F, S) ⇒ c ≤ b",
			BySets(bounds))
		a.Show(
			"so b is the supremum of the values",
			By(value, above, SupUniqueAttained.At(a.TermAs[Set[Real]]("image(F, S)"), b)))
	}),
})}

// InfImageAttained — a value of F on S that bounds every value from below
// is the infimum of the values.
var InfImageAttained = infImageAttainedThm{family.Add(registry.ProofEntry{
	Name: "InfImageAttained",
	Key:  "prop_808bab660f3de1bc",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀F:(A → real). ∀b:real.",
		Hypotheses: []string{
			"∃u:A. u ∈ S ∧ F(u) = b",
			"∀u:A. u ∈ S ⇒ b ≤ F(u)",
		},
		Conclusion: "inf(image(F, S)) = b",
	}, func(a *Argument, S *Expr[Set[A]], F *Arrow[A, Real], b *Expr[Real], attained, bounds Fact) {
		value := a.Have(
			"b is a value of F on S",
			"b ∈ image(F, S)",
			BySets(attained))
		below := a.Have(
			"and every value is at least b",
			"∀c:real. c ∈ image(F, S) ⇒ b ≤ c",
			BySets(bounds))
		a.Show(
			"so b is the infimum of the values",
			By(value, below, InfUniqueAttained.At(a.TermAs[Set[Real]]("image(F, S)"), b)))
	}),
})}

// FiniteImageExtremaBound — on a finite inhabited set, F ≤ G + d pointwise
// bounds the supremum and the infimum of F by those of G plus d: compare
// at a point where F attains its maximum, and at one where G attains its
// minimum.
var FiniteImageExtremaBound = finiteImageExtremaBoundThm{family.Add(registry.ProofEntry{
	Name: "FiniteImageExtremaBound",
	Key:  "prop_33bad23c924aae10",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀F G:(A → real). ∀d:real.",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅⟨A:A⟩",
			"∀u:A. u ∈ S ⇒ F(u) ≤ G(u) + d",
		},
		Conclusion: "sup(image(F, S)) ≤ sup(image(G, S)) + d ∧ inf(image(F, S)) ≤ inf(image(G, S)) + d",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		source Fact,
		F, G *Arrow[A, Real],
		d *Expr[Real],
		bound Fact,
	) {
		onF, onG := At(FiniteImageExtrema, S, F), At(FiniteImageExtrema, S, G)
		a.Show(
			"the bound passes to the maxima and to the minima",
			SplitConj(
				Case(
					"compare the maxima at a point where F attains its maximum",
					Derive(func(b *Argument) {
						p, attains := b.ObtainAs[A](
							"let F attain its maximum at p",
							"∃p:A. p ∈ S ∧ F(p) = sup(image(F, S))",
							By(source, onF))
						other := b.Have(
							"G(p) is at most the maximum of G",
							"G(p) ≤ sup(image(G, S))",
							By(source, attains, onG))
						b.Show(
							"F(p) ≤ G(p) + d",
							ByArith(attains, other, bound.At(p)))
					})),
				Case(
					"compare the minima at a point where G attains its minimum",
					Derive(func(b *Argument) {
						p, attains := b.ObtainAs[A](
							"let G attain its minimum at p",
							"∃p:A. p ∈ S ∧ G(p) = inf(image(G, S))",
							By(source, onG))
						other := b.Have(
							"F(p) is at least the minimum of F",
							"inf(image(F, S)) ≤ F(p)",
							By(source, attains, onF))
						b.Show(
							"F(p) ≤ G(p) + d",
							ByArith(attains, other, bound.At(p)))
					}))))
	}),
})}

// FinitePairImageExtrema — when H(K(i, j)) = F(i) + G(j) on the pairs of
// two finite inhabited sets, the supremum and the infimum of H on the pair
// values are the sums of those of F and G: both are attained at the pair
// of points where F and G attain theirs.
var FinitePairImageExtrema = finitePairImageExtremaThm{family.Add(registry.ProofEntry{
	Name: "FinitePairImageExtrema",
	Key:  "prop_87845ed481662ab8",
	Build: family.Theorem(Statement{
		Binders: "∀P:set(A). " +
			"∀Q:set(B). " +
			"∀R:set(D). " +
			"∀K:(A → B → D). " +
			"∀F:(A → real). " +
			"∀G:(B → real). " +
			"∀H:(D → real).",
		Hypotheses: []string{
			"finite(P)",
			"P ≠ ∅⟨A:A⟩",
			"finite(Q)",
			"Q ≠ ∅⟨A:B⟩",
			"R = {K(i, j):D | i:A, j:B | i ∈ P ∧ j ∈ Q}",
			"∀i:A. ∀j:B. i ∈ P ∧ j ∈ Q ⇒ H(K(i, j)) = F(i) + G(j)",
		},
		Conclusion: "sup(image(H, R)) = sup(image(F, P)) + sup(image(G, Q)) ∧ " +
			"inf(image(H, R)) = inf(image(F, P)) + inf(image(G, Q))",
	}, func(
		a *Argument,
		P *Expr[Set[A]],
		Q *Expr[Set[B]],
		R *Expr[Set[D]],
		K *Arrow2[A, B, D],
		F *Arrow[A, Real],
		G *Arrow[B, Real],
		H *Arrow[D, Real],
		pairs Fact,
	) {
		onF, onG := At(FiniteImageExtrema, P, F), At(FiniteImageExtrema, Q, G)
		a.Show(
			"the extrema of H on the pairs are the sums of the extrema of F and G",
			SplitConj(
				Case(
					"the maximum of H is the sum of the maxima",
					Derive(func(b *Argument) {
						p, firstAttains := b.ObtainAs[A](
							"let F attain its maximum at p",
							"∃p:A. p ∈ P ∧ F(p) = sup(image(F, P))",
							By(pairs, onF))
						q, secondAttains := b.ObtainAs[B](
							"and G attain its maximum at q",
							"∃q:B. q ∈ Q ∧ G(q) = sup(image(G, Q))",
							By(pairs, onG))
						value := b.Have(
							"H at K(p, q) is F(p) + G(q)",
							"H(K(p, q)) = F(p) + G(q)",
							By(pairs, firstAttains, secondAttains))
						attained := b.Have(
							"the sum of the maxima is the value of H at K(p, q)",
							"∃u:D. u ∈ R ∧ H(u) = sup(image(F, P)) + sup(image(G, Q))",
							Derive(func(c *Argument) {
								c.Take(K.Apply(p, q))
								c.Show(
									"K(p, q) is a pair value and H there is F(p) + G(q)",
									SplitConj(
										Case(
											"K(p, q) lies in R",
											BySets(pairs, firstAttains, secondAttains)),
										Case(
											"H there is F(p) + G(q)",
											ByArith(value, firstAttains, secondAttains))))
							}))
						above := b.Have(
							"and bounds every value of H on R",
							"∀u:D. u ∈ R ⇒ H(u) ≤ sup(image(F, P)) + sup(image(G, Q))",
							Derive(func(c *Argument) {
								c.FixAs[D]("u")
								inR := c.Assume()
								_, _, source := c.Obtain2As[A, B](
									"u is K(i, j) for some i in P and j in Q",
									"∃i:A. ∃j:B. i ∈ P ∧ j ∈ Q ∧ u = K(i, j)",
									BySets(pairs, inR))
								first := c.Have(
									"F(i) is at most its maximum",
									"F(i) ≤ sup(image(F, P))",
									By(pairs, source, onF))
								second := c.Have(
									"G(j) is at most its maximum",
									"G(j) ≤ sup(image(G, Q))",
									By(pairs, source, onG))
								value := c.Have(
									"H(u) is F(i) + G(j)",
									"H(K(i, j)) = F(i) + G(j)",
									By(pairs, source))
								c.Show(
									"add the two bounds",
									ByArith(source, value, first, second))
							}))
						b.Show(
							"so it is the maximum",
							By(
								attained,
								above,
								At(SupImageAttained, R, H, b.TermAs[Real]("sup(image(F, P)) + sup(image(G, Q))"))))
					})),
				Case(
					"the minimum of H is the sum of the minima",
					Derive(func(b *Argument) {
						p, firstAttains := b.ObtainAs[A](
							"let F attain its minimum at p",
							"∃p:A. p ∈ P ∧ F(p) = inf(image(F, P))",
							By(pairs, onF))
						q, secondAttains := b.ObtainAs[B](
							"and G attain its minimum at q",
							"∃q:B. q ∈ Q ∧ G(q) = inf(image(G, Q))",
							By(pairs, onG))
						value := b.Have(
							"H at K(p, q) is F(p) + G(q)",
							"H(K(p, q)) = F(p) + G(q)",
							By(pairs, firstAttains, secondAttains))
						attained := b.Have(
							"the sum of the minima is the value of H at K(p, q)",
							"∃u:D. u ∈ R ∧ H(u) = inf(image(F, P)) + inf(image(G, Q))",
							Derive(func(c *Argument) {
								c.Take(K.Apply(p, q))
								c.Show(
									"K(p, q) is a pair value and H there is F(p) + G(q)",
									SplitConj(
										Case(
											"K(p, q) lies in R",
											BySets(pairs, firstAttains, secondAttains)),
										Case(
											"H there is F(p) + G(q)",
											ByArith(value, firstAttains, secondAttains))))
							}))
						below := b.Have(
							"and bounds every value of H on R from below",
							"∀u:D. u ∈ R ⇒ inf(image(F, P)) + inf(image(G, Q)) ≤ H(u)",
							Derive(func(c *Argument) {
								c.FixAs[D]("u")
								inR := c.Assume()
								_, _, source := c.Obtain2As[A, B](
									"u is K(i, j) for some i in P and j in Q",
									"∃i:A. ∃j:B. i ∈ P ∧ j ∈ Q ∧ u = K(i, j)",
									BySets(pairs, inR))
								first := c.Have(
									"F(i) is at least its minimum",
									"inf(image(F, P)) ≤ F(i)",
									By(pairs, source, onF))
								second := c.Have(
									"G(j) is at least its minimum",
									"inf(image(G, Q)) ≤ G(j)",
									By(pairs, source, onG))
								value := c.Have(
									"H(u) is F(i) + G(j)",
									"H(K(i, j)) = F(i) + G(j)",
									By(pairs, source))
								c.Show(
									"add the two bounds",
									ByArith(source, value, first, second))
							}))
						b.Show(
							"so it is the minimum",
							By(
								attained,
								below,
								At(InfImageAttained, R, H, b.TermAs[Real]("inf(image(F, P)) + inf(image(G, Q))"))))
					}))))
	}),
})}
