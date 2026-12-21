// real_coordinates.go — real coordinates on the host number field read off a
// listing of its archimedean places, and the determinant they carry.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/registry"
)

// RealCoordinatesDeterminant — list the archimedean places of a field inside ℂ
// as s real places p(0), …, p(s − 1) and t complex
// places p(s), …, p(s + t − 1), and read real coordinates F off them: the
// value of a real place, and the real and the imaginary part of a complex
// place. Some list u of the embeddings then has |det(u_i(b_j))| equal to 2^t
// times |det(F_i(b_j))| for every family b. List the real places, then each
// complex place followed by its conjugate: these are all the embeddings, the
// rows of a real place are real, and each conjugate pair of rows is x + iy,
// x − iy for the two real rows x, y of F.
var RealCoordinatesDeterminant = realCoordinatesDeterminantThm{family.Add(registry.ProofEntry{
	Name: "RealCoordinatesDeterminant",
	Key:  "prop_f7b9273a706a7839",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀s t:num. " +
			"∀p:(num → complex → complex). " +
			"∀F:(num → complex → real).",
		Hypotheses: []string{
			"∀i:num. i < s ⇒ p(i) ∈ nf_arch(K) ∧ nf_mult(p(i)) = 1",
			"∀l:num. l < t ⇒ p(s + l) ∈ nf_arch(K) ∧ nf_mult(p(s + l)) = 2",
			"∀u:(complex → complex). " +
				"    u ∈ nf_arch(K) ⇒ (∃i:num. i < s ∧ u = p(i)) ∨ (∃l:num. l < t ∧ u = p(s + l))",
			"∀i:num. ∀x:complex. i < s ⇒ F(i, x) = re(p(i, x))",
			"∀l:num. ∀x:complex. F(s + 2 * l, x) = re(p(s + l, x)) ∧ F(s + 2 * l + 1, x) = im(p(s + l, x))",
		},
		Conclusion: "∃u:(num → complex → complex). " +
			"    image(u, {i:num | i < s + 2 * t}) = nf_embeddings(K) ∧ " +
			"    (∀b:(num → complex). " +
			"        |determinant(complex_ring, s + 2 * t, λi j:num. u(i, b(j)))| = " +
			"        &2 ^ t * |determinant(real_ring, s + 2 * t, λi j:num. F(i, b(j)))|)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		s, t *Expr[Nat],
		p *Arrow2[Nat, Complex, Complex],
		F *Arrow2[Nat, Complex, Real],
		realPlaces, complexPlaces, covered, realCoordinates, pairCoordinates Fact,
	) {
		type place = Fun[Complex, Complex]
		arch := a.Conjuncts(
			ArchPlaces.At(K),
			"the places are embeddings",
			"each embedding or its conjugate is a place")
		embeddedPlaces, pairs := arch[0], arch[1]
		indices := a.Conjuncts(
			a.Have(
				"the indices of the real places and of the pairs lie below s + 2t",
				"(∀i:num. i < s ⇒ i < s + 2 * t) ∧ "+
					"(∀l:num. l < t ⇒ s + 2 * l < s + 2 * t ∧ s + 2 * l + 1 < s + 2 * t)",
				ByArith()),
			"a real place's index lies below s + 2t",
			"so do the two indices of a pair")
		realBelow, pairBelow := indices[0], indices[1]

		realValues := a.Have(
			"a place of weight 1 takes real values",
			"∀i:num. ∀x:complex. i < s ⇒ im(p(i, x)) = &0",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.FixAs[Complex]("x")
				below := c.Assume()
				pi := c.TermAs[place]("p(i)")
				c.Cases(c.Term("∀y:complex. im(p(i, y)) = &0"))
				c.When(
					"p(i) is real",
					func(d *Argument, real Fact) {
						d.Show(
							"in particular at x",
							By(real))
					})
				c.Otherwise(
					"a place that is not real has weight 2, not 1",
					func(d *Argument, notReal Fact) {
						two := d.Have(
							"p(i) has weight 2",
							"nf_mult(p(i)) = 2",
							By(notReal, NfMultDef.At(pi)))
						d.Show(
							"but p(i) has weight 1",
							ByArith(two, below, realPlaces.At(i)))
					})
			}))
		fixed := a.Have(
			"conjugation fixes a real place",
			"∀i:num. i < s ⇒ (λx:complex. conj(p(i, x))) = p(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				below := c.Assume()
				c.Do(Funext())
				x := c.FixAs[Complex]("x")
				z := c.TermAs[Complex]("p(i, x)")
				c.Show(
					"a real number is its own conjugate",
					ByArith(
						below,
						realValues.At(i, x),
						complex_field.ComplexEq.At(c.TermAs[Complex]("conj(p(i, x))"), z),
						complex_field.PartsConj.At(z)))
			}))
		realEmbedding := a.Have(
			"the real places are embeddings",
			"∀i:num. i < s ⇒ p(i) ∈ nf_embeddings(K)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				below := c.Assume()
				c.Show(
					"a place is an embedding",
					BySets(embeddedPlaces, below, realPlaces.At(i)))
			}))
		complexEmbedding := a.Have(
			"the complex places are embeddings",
			"∀l:num. l < t ⇒ p(s + l) ∈ nf_embeddings(K)",
			Derive(func(c *Argument) {
				l := c.FixAs[Nat]("l")
				below := c.Assume()
				c.Show(
					"a place is an embedding",
					BySets(embeddedPlaces, below, complexPlaces.At(l)))
			}))

		u, uList := a.UnpackAs[Fun2[Nat, Complex, Complex]](
			InterleavedList.At(
				s,
				p,
				a.TermAs[Fun[Nat, place]]("λl:num. p(s + l)"),
				a.TermAs[Fun[Nat, place]]("λl:num. λx:complex. conj(p(s + l, x))")),
			"u")
		uParts := a.Conjuncts(
			uList,
			"u lists the real places first",
			"then each complex place followed by its conjugate")

		listed := a.Have(
			"u lists embeddings",
			"∀i:num. i < s + 2 * t ⇒ u(i) ∈ nf_embeddings(K)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				bounded := c.Assume()
				c.Cases(c.Term("i < s"))
				c.When(
					"below s, u(i) is the real place p(i)",
					func(d *Argument, below Fact) {
						d.Show(
							"a real place is an embedding",
							By(Normalized, below, uParts[0].At(i), realEmbedding.At(i)))
					})
				c.Otherwise(
					"from s on, i is an index of a pair l",
					func(d *Argument, notBelow Fact) {
						from := d.Have(
							"s ≤ i",
							"s ≤ i",
							ByArith(notBelow))
						l, pair := d.UnpackAs[Nat](GroupPremises(from, bounded, PairIndex.At(s, t, i)), "l")
						d.Show(
							"u(i) is p(s + l) or its conjugate, and both are embeddings",
							By(
								pair,
								uParts[1].At(l),
								complexEmbedding.At(l),
								number_field_places.ConjugateEmbedding.At(K, d.TermAs[place]("p(s + l)"))))
					})
			}))
		covers := a.Have(
			"u lists every embedding",
			"∀v:(complex → complex). v ∈ nf_embeddings(K) ⇒ ∃i:num. i < s + 2 * t ∧ v = u(i)",
			Derive(func(c *Argument) {
				v := c.FixAs[place]("v")
				embedding := c.Assume()
				c.Cases(c.Term("v ∈ nf_arch(K)"))
				c.When(
					"a place is p(i) or p(s + l), which u lists at i or at s + 2l",
					func(d *Argument, isPlace Fact) {
						d.Show(
							"u lists v",
							GroupPremises(isPlace, covered.At(v)).SplitDisj(
								LeftHolds(
									"v = p(i) with i < s is u(i)",
									Given(func(e *Argument, real Fact) {
										i, at := e.UnpackAs[Nat](real, "i")
										e.Take(i)
										e.Show(
											"u(i) = p(i) = v",
											By(Normalized, at, realBelow.At(i), uParts[0].At(i)))
									})),
								RightHolds(
									"v = p(s + l) with l < t is u(s + 2l)",
									Given(func(e *Argument, complexPlace Fact) {
										l, at := e.UnpackAs[Nat](complexPlace, "l")
										e.Take(e.TermAs[Nat]("s + 2 * l"))
										e.Show(
											"u(s + 2l) = p(s + l) = v",
											By(at, pairBelow.At(l), uParts[1].At(l)))
									}))))
					})
				c.Otherwise(
					"otherwise the conjugate v̄ is a place, and v is the conjugate of v̄",
					func(d *Argument, notPlace Fact) {
						involution := d.Have(
							"conjugating twice gives back v",
							"(λx:complex. conj(conj(v(x)))) = v",
							By(complex_field.ConjConj))
						conjugatePlace := d.Have(
							"v̄ is a place",
							"(λx:complex. conj(v(x))) ∈ nf_arch(K)",
							By(notPlace, embedding, pairs.At(v)))
						d.Show(
							"u lists v",
							GroupPremises(conjugatePlace, covered.At(d.TermAs[place]("λx:complex. conj(v(x))"))).SplitDisj(
								LeftHolds(
									"v̄ = p(i) with i < s: p(i) is real, so v = p(i) = u(i)",
									Given(func(e *Argument, real Fact) {
										i, at := e.UnpackAs[Nat](real, "i")
										e.Take(i)
										e.Show(
											"v is the conjugate of the real place p(i), which is p(i)",
											By(at, involution, fixed.At(i), uParts[0].At(i), realBelow.At(i)))
									})),
								RightHolds(
									"v̄ = p(s + l) with l < t: v is its conjugate, u(s + 2l + 1)",
									Given(func(e *Argument, complexPlace Fact) {
										l, at := e.UnpackAs[Nat](complexPlace, "l")
										e.Take(e.TermAs[Nat]("s + 2 * l + 1"))
										e.Show(
											"v is the conjugate of p(s + l)",
											By(at, involution, uParts[1].At(l), pairBelow.At(l)))
									}))))
					})
			}))
		image := a.Have(
			"so u lists the embeddings",
			"image(u, {i:num | i < s + 2 * t}) = nf_embeddings(K)",
			BySets(covers, listed))

		determinants := a.Have(
			"for every family b, |det(u_i(b_j))| = 2^t |det(F_i(b_j))|",
			"∀b:(num → complex). "+
				"    |determinant(complex_ring, s + 2 * t, λi j:num. u(i, b(j)))| = "+
				"    &2 ^ t * |determinant(real_ring, s + 2 * t, λi j:num. F(i, b(j)))|",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Complex]]("b")
				realRows := c.Have(
					"the rows of (u_i(b_j)) below s are the real rows of F",
					"∀i j:num. i < s ∧ j < s + 2 * t ⇒ u(i, b(j)) = complex_of_real(F(i, b(j)))",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						d.FixAs[Nat]("j")
						inside := d.Assume()
						z := d.TermAs[Complex]("p(i, b(j))")
						re := d.TermAs[Real]("re(p(i, b(j)))")
						d.Show(
							"p(i) is real, so p(i, b(j)) is its real part",
							By(
								inside,
								uParts[0].At(i),
								realCoordinates.At(i, d.TermAs[Complex]("b(j)")),
								realValues.At(i, d.TermAs[Complex]("b(j)")),
								complex_field.ComplexEq.At(z, d.TermAs[Complex]("complex_of_real(re(p(i, b(j))))")),
								complex_field.PartsOfReal.At(re)))
					}))
				pairRows := c.Have(
					"the rows of a pair are z = x + iy and its conjugate, x and y the rows of F",
					Statement{
						Binders: "∀l j:num.",
						Hypotheses: []string{
							"l < t ∧ j < s + 2 * t",
						},
						Conclusion: "u(s + 2 * l, b(j)) = complex(F(s + 2 * l, b(j)), F(s + 2 * l + 1, b(j))) ∧ " +
							"u(s + 2 * l + 1, b(j)) = conj(u(s + 2 * l, b(j)))",
					},
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						d.FixAs[Nat]("j")
						d.Assume()
						z := d.TermAs[Complex]("p(s + l, b(j))")
						d.Show(
							"z is the complex number with its real and imaginary parts",
							By(
								uParts[1].At(l),
								pairCoordinates.At(l, d.TermAs[Complex]("b(j)")),
								complex_field.ComplexEq.At(
									z, d.TermAs[Complex]("complex(re(p(s + l, b(j))), im(p(s + l, b(j))))")),
								complex_field.ComplexReDef))
					}))
				c.Show(
					"rewriting each conjugate pair in real and imaginary parts multiplies |det| by 2",
					By(
						realRows,
						pairRows,
						ConjugatePairsDeterminant.At(
							s,
							t,
							c.TermAs[Fun2[Nat, Nat, Complex]]("λi j:num. u(i, b(j))"),
							c.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. F(i, b(j))"))))
			}))
		a.Take(u)
		a.Show(
			"u is the list",
			By(image, determinants))
	}),
})}
