// minkowski_embedding.go — the Minkowski embedding in real coordinates: the
// determinant of an embedding matrix whose rows come in conjugate pairs, read
// in the real and imaginary parts of the pairs.

package number_field_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// ConjugatePairsDeterminant — a complex matrix of size s + 2t whose first s
// rows are real and whose other rows come in conjugate pairs z, z̄ has |det|
// equal to 2^t times |det| of the real matrix M listing the real rows and, for
// each pair, the real and the imaginary part of z. Rewriting one pair
// (x + iy, x − iy) as (x, y) multiplies the determinant by −2i, of modulus 2;
// after the t pairs the matrix is M read in ℂ, whose determinant is M's.
var ConjugatePairsDeterminant = conjugatePairsDeterminantThm{family.Add(registry.ProofEntry{
	Name: "ConjugatePairsDeterminant",
	Key:  "prop_eda2f9c268164774",
	Build: family.Theorem(Statement{
		Binders: "∀s t:num. ∀A:(num → num → complex). ∀M:(num → num → real).",
		Hypotheses: []string{
			"∀i j:num. i < s ∧ j < s + 2 * t ⇒ A(i, j) = complex_of_real(M(i, j))",
			"∀l j:num. " +
				"    l < t ∧ j < s + 2 * t ⇒ " +
				"    A(s + 2 * l, j) = complex(M(s + 2 * l, j), M(s + 2 * l + 1, j)) ∧ " +
				"    A(s + 2 * l + 1, j) = conj(A(s + 2 * l, j))",
		},
		Conclusion: "|determinant(complex_ring, s + 2 * t, A)| = " +
			"&2 ^ t * |determinant(real_ring, s + 2 * t, M)|",
		Abbrev: Abbrev{
			{Name: "B", Text: "λm:num. λi j:num. " +
				"    COND(i < s + 2 * t ∧ j < s + 2 * t, " +
				"        COND(i < s + 2 * m, complex_of_real(M(i, j)), A(i, j)), " +
				"        complex_of_real(&0))"},
			{Name: "square", Text: "λi j:num. COND(i < s + 2 * t ∧ j < s + 2 * t, M(i, j), &0)"},
		},
	}, func(
		a *Argument,
		s, t *Expr[Nat],
		A *Arrow2[Nat, Nat, Complex],
		M *Arrow2[Nat, Nat, Real],
		realRows, pairRows Fact,
	) {
		n := a.TermAs[Nat]("s + 2 * t")
		everything := a.Have(
			"every complex number lies in ℂ's ring",
			"∀z:complex. z ∈ complex_ring.carrier",
			By(complex_field.ComplexRingDef, module_record.RingCarrierDef, set_basic.InUniv))
		conjugate := a.Have(
			"the conjugate of x + iy is x − iy",
			"∀x y:real. conj(complex(x, y)) = complex_of_real(x) + -complex_i * complex_of_real(y)",
			Simp(
				Fwd(complex_field.StandardForm),
				Fwd(complex_field.ConjAdd),
				Fwd(complex_field.ConjMul),
				Fwd(complex_field.ConjOfReal),
				Fwd(complex_field.ConjI)),
			Basic())
		i := a.TermAs[Complex]("complex_i")
		minusI := a.TermAs[Complex]("-complex_i")
		parts := a.Have(
			"−i − i has real part 0 and imaginary part −2",
			"re(-complex_i - complex_i) = &0 ∧ im(-complex_i - complex_i) = -&2",
			ByArith(complex_field.PartsSub.At(minusI, i), complex_field.PartsNeg.At(i), complex_field.PartsI))
		modulus := a.Have(
			"so |−i − i| = 2",
			"|-complex_i - complex_i| = &2",
			Simp(Fwd(complex_abs.ComplexAbsDef)),
			ByArith(parts, real_sqrt.SqrtUnique.At(a.TermAs[Real]("&4"), a.TermAs[Real]("&2"))))
		pairStep := determinant.DeterminantRowPair.Read(complex_field.CommRingOn)

		stage := a.Have(
			"rewriting the first m pairs in real and imaginary parts divides |det| by 2^m",
			Statement{
				Binders: "∀m:num.",
				Hypotheses: []string{
					"m ≤ t",
				},
				Conclusion: "|determinant(complex_ring, s + 2 * t, A)| = " +
					"&2 ^ m * |determinant(complex_ring, s + 2 * t, «B»(m))|",
			},
			Derive(func(b *Argument) {
				b.Induct("m")
				b.Base(
					"with no pair rewritten, «B»(0) is A in the square",
					func(c *Argument) {
						c.Assume()
						agree := c.Have(
							"in the square, A and «B»(0) agree",
							"∀i j:num. i < s + 2 * t ∧ j < s + 2 * t ⇒ A(i, j) = «B»(0, i, j)",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								j := d.FixAs[Nat]("j")
								inside := d.Assume()
								d.Show(
									"the rows below s are real, and the others are A's",
									ByArith(inside, realRows.At(i, j)))
							}))
						c.Show(
							"so the determinants agree, and 2⁰ = 1",
							ByArith(
								c.Have(
									"det A = det «B»(0)",
									"determinant(complex_ring, s + 2 * t, A) = determinant(complex_ring, s + 2 * t, «B»(0))",
									By(agree, determinant.DeterminantSquareAgree))))
					})
				b.Step(
					"rewriting pair m multiplies the determinant by −2i",
					func(c *Argument, ih Fact) {
						m := c.TermAs[Nat]("m")
						more := c.Assume()
						bounds := c.Have(
							"the rows of pair m lie below s + 2t, and m ≤ t",
							"s + 2 * m + 1 < s + 2 * t ∧ m ≤ t",
							ByArith(more))
						rows := c.Have(
							"«B»(m) is «B»(suc(m)) with rows s + 2m and s + 2m + 1 recombined as x ± iy",
							Statement{
								Binders: "∀i j:num.",
								Hypotheses: []string{
									"i < s + 2 * t",
									"j < s + 2 * t",
								},
								Conclusion: "«B»(m, i, j) = " +
									"COND(i = s + 2 * m, " +
									"    «B»(suc(m), s + 2 * m, j) + complex_i * «B»(suc(m), s + 2 * m + 1, j), " +
									"    COND(i = s + 2 * m + 1, " +
									"        «B»(suc(m), s + 2 * m, j) + -complex_i * «B»(suc(m), s + 2 * m + 1, j), " +
									"        «B»(suc(m), i, j)))",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								j := d.FixAs[Nat]("j")
								inside := d.Assume()
								x := d.TermAs[Real]("M(s + 2 * m, j)")
								y := d.TermAs[Real]("M(s + 2 * m + 1, j)")
								values := d.Have(
									"in «B»(suc(m)) the rows of pair m are the real x and y",
									"«B»(suc(m), s + 2 * m, j) = complex_of_real(M(s + 2 * m, j)) ∧ "+
										"«B»(suc(m), s + 2 * m + 1, j) = complex_of_real(M(s + 2 * m + 1, j))",
									ByArith(inside, more))
								pair := d.Have(
									"in A they are z = x + iy and its conjugate",
									"A(s + 2 * m, j) = complex(M(s + 2 * m, j), M(s + 2 * m + 1, j)) ∧ "+
										"A(s + 2 * m + 1, j) = conj(A(s + 2 * m, j))",
									ByArith(inside, more, pairRows.At(m, j)))
								d.Cases(d.Term("i = s + 2 * m"))
								d.When(
									"row s + 2m of «B»(m) is z = x + iy",
									func(e *Argument, first Fact) {
										e.Show(
											"z = x + i·y",
											ByArith(first, inside, pair, values, complex_field.StandardForm.At(x, y)))
									})
								d.Otherwise(
									"another row",
									func(e *Argument, notFirst Fact) {
										e.Cases(e.Term("i = s + 2 * m + 1"))
										e.When(
											"row s + 2m + 1 of «B»(m) is z̄ = x − iy",
											func(f *Argument, second Fact) {
												f.Show(
													"z̄ = x − i·y",
													ByArith(second, inside, pair, values, conjugate.At(x, y)))
											})
										e.Otherwise(
											"the rows outside pair m are the same in both",
											func(f *Argument, notSecond Fact) {
												f.Show(
													"both read M below the pair and A beyond it",
													ByArith(notFirst, notSecond, inside))
											})
									})
							}))
						over := c.Have(
							"both are matrices over ℂ",
							"matrix_over(complex_ring, s + 2 * t, «B»(m)) ∧ matrix_over(complex_ring, s + 2 * t, «B»(suc(m)))",
							By(
								everything,
								determinant.MatrixOverTruncation.Read(complex_field.CommRingOn),
								complex_field.ComplexRingDef,
								module_record.RingZeroDef))
						factor := c.Have(
							"so det «B»(m) = (−i − i) · det «B»(suc(m))",
							"determinant(complex_ring, s + 2 * t, «B»(m)) = "+
								"(-complex_i - complex_i) * determinant(complex_ring, s + 2 * t, «B»(suc(m)))",
							By(
								bounds,
								over,
								rows,
								pairStep.At(
									n,
									c.TermAs[Nat]("s + 2 * m"),
									c.TermAs[Fun2[Nat, Nat, Complex]]("«B»(m)"),
									c.TermAs[Fun2[Nat, Nat, Complex]]("«B»(suc(m))"),
									c.MemberOf[on.Any](i, everything.At(i)),
									c.MemberOf[on.Any](minusI, everything.At(minusI)))))
						halved := c.Have(
							"taking moduli, |det «B»(m)| = 2 |det «B»(suc(m))|",
							"|determinant(complex_ring, s + 2 * t, «B»(m))| = "+
								"&2 * |determinant(complex_ring, s + 2 * t, «B»(suc(m)))|",
							By(
								factor,
								modulus,
								complex_abs.AbsMul.At(
									c.TermAs[Complex]("-complex_i - complex_i"),
									c.TermAs[Complex]("determinant(complex_ring, s + 2 * t, «B»(suc(m)))"))))
						c.Let("D", c.Term("|determinant(complex_ring, s + 2 * t, «B»(m))|"))
						c.Let("E", c.Term("|determinant(complex_ring, s + 2 * t, «B»(suc(m)))|"))
						c.Show(
							"2^m · 2 = 2^(m + 1)",
							ByArith(halved, ih, bounds, real_pow.PowExpSucClause.At(c.TermAs[Real]("&2"), m)))
					})
			}))

		square := a.TermAs[Fun2[Nat, Nat, Real]]("«square»")
		realOver := a.Have(
			"M cut off outside the square is a matrix over ℝ",
			"matrix_over(real_ring, s + 2 * t, «square»)",
			By(
				determinant.MatrixOverTruncation.Read(real_ring.CommRingOn),
				real_ring.RealRingDef,
				module_record.RingZeroDef,
				module_record.RingCarrierDef,
				set_basic.InUniv))
		mapped := a.Have(
			"complex_of_real carries its real determinant to its determinant in ℂ",
			"complex_of_real(determinant(real_ring, s + 2 * t, «square»)) = "+
				"determinant(complex_ring, s + 2 * t, λi j:num. complex_of_real(«square»(i, j)))",
			By(
				realOver,
				complex_field.OfRealRingHomomorphism,
				determinant.DeterminantRingMap.At(
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					a.TermAs[module_record.RingOps[Complex]]("complex_ring"),
					a.TermAs[Fun[Real, Complex]]("complex_of_real"),
					n,
					square)))
		agree := a.Have(
			"in the square, that matrix read in ℂ is «B»(t)",
			"∀i j:num. i < s + 2 * t ∧ j < s + 2 * t ⇒ complex_of_real(«square»(i, j)) = «B»(t, i, j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				inside := b.Assume()
				b.Show(
					"every row lies below s + 2t, so «B»(t) reads M",
					ByArith(inside))
			}))
		sameComplex := a.Have(
			"so the determinants in ℂ agree",
			"determinant(complex_ring, s + 2 * t, λi j:num. complex_of_real(«square»(i, j))) = "+
				"determinant(complex_ring, s + 2 * t, «B»(t))",
			By(agree, determinant.DeterminantSquareAgree))
		sameReal := a.Have(
			"and cutting M off outside the square leaves its determinant",
			"determinant(real_ring, s + 2 * t, «square») = determinant(real_ring, s + 2 * t, M)",
			By(determinant.DeterminantSquareAgree))
		a.Show(
			"after all t pairs, |det A| = 2^t |det «B»(t)| = 2^t |det M|",
			By(
				stage.At(t),
				nat_order.LessEqRefl,
				mapped,
				sameComplex,
				sameReal,
				complex_abs.AbsOfReal.At(a.TermAs[Real]("determinant(real_ring, s + 2 * t, «square»)"))))
	}),
})}

// MinkowskiEmbedding — a fractional ideal I of the host number field in real
// coordinates: the places are listed as s real places p(0), …, p(s − 1) and t
// complex places p(s), …, p(s + t − 1), with [K:ℚ] = s + 2t, and a real matrix
// M has 2^t |det M| equal to the covolume of I and turns every integer vector k
// into a point x of I whose moduli at the places are read off the rows of M
// against k — a real place on one row, a complex place on two — all rows
// vanishing when x = 0. List the embeddings as w: the real places, then each
// complex place followed by its conjugate; on an integer basis b of I the
// matrix (w_i(b_j)) has |det| the covolume, and M lists the real places and
// the real and imaginary parts of the complex places on b. Rewriting each
// conjugate pair in its real and imaginary parts divides |det| by 2, and
// x = Σ k(j)·b(j) is read by each place as the same combination of its values
// on b.
var MinkowskiEmbedding = minkowskiEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "MinkowskiEmbedding",
	Key:  "prop_a7f91e80117bb8ea",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "∃s t:num. ∃p:(num → complex → complex). ∃M:(num → num → real). " +
			"    nf_degree(K) = s + 2 * t ∧ " +
			"    (∀i:num. i < s ⇒ p(i) ∈ nf_arch(K) ∧ nf_mult(p(i)) = 1) ∧ " +
			"    (∀l:num. l < t ⇒ p(s + l) ∈ nf_arch(K) ∧ nf_mult(p(s + l)) = 2) ∧ " +
			"    (∀u:(complex → complex). " +
			"        u ∈ nf_arch(K) ⇒ (∃i:num. i < s ∧ u = p(i)) ∨ (∃l:num. l < t ∧ u = p(s + l))) ∧ " +
			"    (∀f:((complex → complex) → real). " +
			"        Π_{u∈nf_arch(K)} f(u) = (Π_{i<s} f(p(i))) * Π_{l<t} f(p(s + l))) ∧ " +
			"    &2 ^ t * |determinant(real_ring, s + 2 * t, M)| = nf_volume(K, I) ∧ " +
			"    (∀k:(num → int). ∃x:complex. " +
			"        x ∈ I ∧ " +
			"        (∀i:num. i < s ⇒ |p(i, x)| = |Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j))|) ∧ " +
			"        (∀l:num. " +
			"            l < t ⇒ " +
			"            |p(s + l, x)| ^ 2 = " +
			"            (Σ_{j<s + 2 * t} M(s + 2 * l, j) * real_of_int(k(j))) ^ 2 + " +
			"            (Σ_{j<s + 2 * t} M(s + 2 * l + 1, j) * real_of_int(k(j))) ^ 2) ∧ " +
			"        (x = &0 ⇒ ∀i:num. i < s + 2 * t ⇒ Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j)) = &0))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], host, invertibleI Fact) {
		type place = Fun[Complex, Complex]
		s, t, p, enumerated := a.Unpack3As[Nat, Nat, Fun2[Nat, Complex, Complex]](
			GroupPremises(host, PlacesEnumerated.At(K)), "s", "t", "p")
		listing := a.Conjuncts(
			enumerated,
			"[K:ℚ] = s + 2t",
			"p(0), …, p(s − 1) are places of weight 1",
			"p(s), …, p(s + t − 1) are places of weight 2",
			"every place is listed",
			"a product over the places is the product along the list")
		degree, realPlaces, complexPlaces, covered, products :=
			listing[0], listing[1], listing[2], listing[3], listing[4]
		lattice := a.Conjuncts(
			GroupPremises(host, invertibleI, MinkowskiLattice.At(K, I)),
			"I has positive covolume",
			"the covolumes of I and of its dual multiply to 1",
			"I has an integer basis whose embedding matrices have |det| the covolume")
		b, basis := a.UnpackAs[Fun[Nat, Complex]](lattice[2], "b")
		basisParts := a.Conjuncts(
			basis,
			"b is an integer basis of I",
			"for every list u of the embeddings, |det(u_i(b_j))| is the covolume of I")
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

		integers := a.TermAs[module_record.RingOps[Complex]](
			"restrict_ring(field_ring(K), integer_image(field_ring(K)))")
		regular := a.TermAs[module_record.ModuleOps[Complex, Complex]]("regular_module(field_ring(K))")
		restricted := a.TermAs[module_record.ModuleOps[Complex, Complex]](
			"restrict_module(regular_module(field_ring(K)), I)")
		inI := a.Have(
			"the basis lies in I",
			"∀j:num. j < s + 2 * t ⇒ b(j) ∈ I",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				below := c.Assume()
				c.Show(
					"a basis of I as a module lies in its carrier, which is I",
					By(
						below,
						degree,
						basisParts[0],
						linear_independence.IndexedBasisInCarrier.At(
							integers, restricted, c.TermAs[Nat]("nf_degree(K)"), b, j),
						module_record.RestrictModuleFields.At(regular, I)))
			}))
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

		w, wList := a.UnpackAs[Fun2[Nat, Complex, Complex]](
			InterleavedList.At(
				s,
				p,
				a.TermAs[Fun[Nat, place]]("λl:num. p(s + l)"),
				a.TermAs[Fun[Nat, place]]("λl:num. λx:complex. conj(p(s + l, x))")),
			"w")
		wParts := a.Conjuncts(
			wList,
			"w lists the real places first",
			"then each complex place followed by its conjugate")
		M, mList := a.UnpackAs[Fun2[Nat, Nat, Real]](
			InterleavedList.At(
				s,
				a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. re(p(i, b(j)))"),
				a.TermAs[Fun2[Nat, Nat, Real]]("λl:num. λj:num. re(p(s + l, b(j)))"),
				a.TermAs[Fun2[Nat, Nat, Real]]("λl:num. λj:num. im(p(s + l, b(j)))")),
			"M")
		mParts := a.Conjuncts(
			mList,
			"M reads the real places on b first",
			"then the real and the imaginary part of each complex place on b")

		listed := a.Have(
			"w lists embeddings",
			"∀i:num. i < s + 2 * t ⇒ w(i) ∈ nf_embeddings(K)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				bounded := c.Assume()
				c.Cases(c.Term("i < s"))
				c.When(
					"below s, w(i) is the real place p(i)",
					func(d *Argument, below Fact) {
						d.Show(
							"a real place is an embedding",
							By(Normalized, below, wParts[0].At(i), realEmbedding.At(i)))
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
							"w(i) is p(s + l) or its conjugate, and both are embeddings",
							By(
								pair,
								wParts[1].At(l),
								complexEmbedding.At(l),
								number_field_places.ConjugateEmbedding.At(K, d.TermAs[place]("p(s + l)"))))
					})
			}))
		covers := a.Have(
			"w lists every embedding",
			"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ ∃i:num. i < s + 2 * t ∧ u = w(i)",
			Derive(func(c *Argument) {
				u := c.FixAs[place]("u")
				embedding := c.Assume()
				c.Cases(c.Term("u ∈ nf_arch(K)"))
				c.When(
					"a place is p(i) or p(s + l), which w lists at i or at s + 2l",
					func(d *Argument, isPlace Fact) {
						d.Show(
							"w lists u",
							GroupPremises(isPlace, covered.At(u)).SplitDisj(
								LeftHolds(
									"u = p(i) with i < s is w(i)",
									Given(func(e *Argument, real Fact) {
										i, at := e.UnpackAs[Nat](real, "i")
										e.Take(i)
										e.Show(
											"w(i) = p(i) = u",
											By(Normalized, at, realBelow.At(i), wParts[0].At(i)))
									})),
								RightHolds(
									"u = p(s + l) with l < t is w(s + 2l)",
									Given(func(e *Argument, complexPlace Fact) {
										l, at := e.UnpackAs[Nat](complexPlace, "l")
										e.Take(e.TermAs[Nat]("s + 2 * l"))
										e.Show(
											"w(s + 2l) = p(s + l) = u",
											By(at, pairBelow.At(l), wParts[1].At(l)))
									}))))
					})
				c.Otherwise(
					"otherwise the conjugate ū is a place, and u is the conjugate of ū",
					func(d *Argument, notPlace Fact) {
						involution := d.Have(
							"conjugating twice gives back u",
							"(λx:complex. conj(conj(u(x)))) = u",
							By(complex_field.ConjConj))
						conjugatePlace := d.Have(
							"ū is a place",
							"(λx:complex. conj(u(x))) ∈ nf_arch(K)",
							By(notPlace, embedding, pairs.At(u)))
						d.Show(
							"w lists u",
							GroupPremises(conjugatePlace, covered.At(d.TermAs[place]("λx:complex. conj(u(x))"))).SplitDisj(
								LeftHolds(
									"ū = p(i) with i < s: p(i) is real, so u = p(i) = w(i)",
									Given(func(e *Argument, real Fact) {
										i, at := e.UnpackAs[Nat](real, "i")
										e.Take(i)
										e.Show(
											"u is the conjugate of the real place p(i), which is p(i)",
											By(at, involution, fixed.At(i), wParts[0].At(i), realBelow.At(i)))
									})),
								RightHolds(
									"ū = p(s + l) with l < t: u is its conjugate, w(s + 2l + 1)",
									Given(func(e *Argument, complexPlace Fact) {
										l, at := e.UnpackAs[Nat](complexPlace, "l")
										e.Take(e.TermAs[Nat]("s + 2 * l + 1"))
										e.Show(
											"u is the conjugate of p(s + l)",
											By(at, involution, wParts[1].At(l), pairBelow.At(l)))
									}))))
					})
			}))
		image := a.Have(
			"so w lists the embeddings",
			"image(w, {i:num | i < nf_degree(K)}) = nf_embeddings(K)",
			BySets(covers, listed, degree))

		realRows := a.Have(
			"the rows of (w_i(b_j)) below s are the real rows of M",
			"∀i j:num. i < s ∧ j < s + 2 * t ⇒ w(i, b(j)) = complex_of_real(M(i, j))",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.FixAs[Nat]("j")
				inside := c.Assume()
				z := c.TermAs[Complex]("p(i, b(j))")
				re := c.TermAs[Real]("re(p(i, b(j)))")
				c.Show(
					"p(i) is real, so p(i, b(j)) is its real part",
					By(
						inside,
						wParts[0].At(i),
						mParts[0].At(i),
						realValues.At(i, c.TermAs[Complex]("b(j)")),
						complex_field.ComplexEq.At(z, c.TermAs[Complex]("complex_of_real(re(p(i, b(j))))")),
						complex_field.PartsOfReal.At(re)))
			}))
		pairRows := a.Have(
			"the rows of a pair are z = x + iy and its conjugate, x and y the rows of M",
			Statement{
				Binders: "∀l j:num.",
				Hypotheses: []string{
					"l < t ∧ j < s + 2 * t",
				},
				Conclusion: "w(s + 2 * l, b(j)) = complex(M(s + 2 * l, j), M(s + 2 * l + 1, j)) ∧ " +
					"w(s + 2 * l + 1, b(j)) = conj(w(s + 2 * l, b(j)))",
			},
			Derive(func(c *Argument) {
				l := c.FixAs[Nat]("l")
				c.FixAs[Nat]("j")
				c.Assume()
				z := c.TermAs[Complex]("p(s + l, b(j))")
				c.Show(
					"z is the complex number with its real and imaginary parts",
					By(
						wParts[1].At(l),
						mParts[1].At(l),
						complex_field.ComplexEq.At(z, c.TermAs[Complex]("complex(re(p(s + l, b(j))), im(p(s + l, b(j))))")),
						complex_field.ComplexReDef))
			}))
		volume := a.Have(
			"so 2^t |det M| = |det(w_i(b_j))|, the covolume of I",
			"&2 ^ t * |determinant(real_ring, s + 2 * t, M)| = nf_volume(K, I)",
			By(
				realRows,
				pairRows,
				image,
				degree,
				basisParts[1].At(w),
				ConjugatePairsDeterminant.At(
					s, t, a.TermAs[Fun2[Nat, Nat, Complex]]("λi:num. λj:num. w(i, b(j))"), M)))

		keepsZero := a.Have(
			"an embedding keeps 0",
			"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ u(&0) = &0",
			Derive(func(c *Argument) {
				c.FixAs[place]("u")
				embedding := c.Assume()
				hom := c.Have(
					"u is a ring homomorphism from K to ℂ",
					"ring_homomorphism(field_ring(K), complex_ring, u)",
					BySets(embedding, number_field_places.NfEmbeddingsDef))
				c.Show(
					"the zero of K is 0",
					By(
						host,
						number_field_places.HostOperations.At(K),
						field.FieldRingDef,
						ring_homomorphism.MapZero.Read(hom)))
			}))
		points := a.Have(
			"every integer vector k gives a point of I whose places read the rows of M against k",
			"∀k:(num → int). ∃x:complex. "+
				"    x ∈ I ∧ "+
				"    (∀i:num. i < s ⇒ |p(i, x)| = |Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j))|) ∧ "+
				"    (∀l:num. "+
				"        l < t ⇒ "+
				"        |p(s + l, x)| ^ 2 = "+
				"        (Σ_{j<s + 2 * t} M(s + 2 * l, j) * real_of_int(k(j))) ^ 2 + "+
				"        (Σ_{j<s + 2 * t} M(s + 2 * l + 1, j) * real_of_int(k(j))) ^ 2) ∧ "+
				"    (x = &0 ⇒ ∀i:num. i < s + 2 * t ⇒ Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j)) = &0)",
			Derive(func(c *Argument) {
				k := c.FixAs[Fun[Nat, Int]]("k")
				x, combination := c.UnpackAs[Complex](
					GroupPremises(host, invertibleI, inI, IdealCombination.At(K, I, b, k, c.TermAs[Nat]("s + 2 * t"))),
					"x")
				parts := c.Conjuncts(
					combination,
					"x = Σ k(j)·b(j) lies in I",
					"every embedding reads the parts of x as the same combination of its parts on b")
				realRow := c.Have(
					"at a real place p(i), p(i, x) is the real number Σ M(i, j)·k(j)",
					"∀i:num. i < s ⇒ p(i, x) = complex_of_real(Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j)))",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						d.Do(GroupPremises(below, mParts[0].At(i)).Rw())
						sum := d.TermAs[Real]("Σ_{j<s + 2 * t} re(p(i, b(j))) * real_of_int(k(j))")
						d.Show(
							"its real part is that combination, and its imaginary part is 0",
							By(
								below,
								realEmbedding.At(i),
								parts[1].At(d.TermAs[place]("p(i)")),
								realValues.At(i, x),
								complex_field.ComplexEq.At(
									d.TermAs[Complex]("p(i, x)"),
									d.TermAs[Complex]("complex_of_real(Σ_{j<s + 2 * t} re(p(i, b(j))) * real_of_int(k(j)))")),
								complex_field.PartsOfReal.At(sum)))
					}))
				pairRow := c.Have(
					"at a complex place p(s + l), the parts of p(s + l, x) are rows s + 2l and s + 2l + 1 against k",
					Statement{
						Binders: "∀l:num.",
						Hypotheses: []string{
							"l < t",
						},
						Conclusion: "re(p(s + l, x)) = Σ_{j<s + 2 * t} M(s + 2 * l, j) * real_of_int(k(j)) ∧ " +
							"im(p(s + l, x)) = Σ_{j<s + 2 * t} M(s + 2 * l + 1, j) * real_of_int(k(j))",
					},
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						below := d.Assume()
						rows := d.Conjuncts(
							mParts[1].At(l),
							"row s + 2l of M is the real part of p(s + l) on b",
							"row s + 2l + 1 is its imaginary part")
						d.Do(rows[0].Rw())
						d.Do(rows[1].Rw())
						d.Show(
							"p(s + l) is an embedding",
							By(below, complexEmbedding.At(l), parts[1].At(d.TermAs[place]("p(s + l)"))))
					}))
				vanish := c.Have(
					"if x = 0, every row of M against k is 0",
					"x = &0 ⇒ ∀i:num. i < s + 2 * t ⇒ Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j)) = &0",
					Derive(func(d *Argument) {
						zero := d.Assume()
						i := d.FixAs[Nat]("i")
						inside := d.Assume()
						d.Cases(d.Term("i < s"))
						d.When(
							"a real row is p(i, 0) = 0",
							func(e *Argument, below Fact) {
								e.Show(
									"complex_of_real(Σ) = p(i, 0) = 0",
									By(
										below,
										zero,
										realEmbedding.At(i),
										keepsZero.At(e.TermAs[place]("p(i)")),
										realRow.At(i),
										complex_field.OfRealInjective.At(
											e.TermAs[Real]("Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j))"),
											e.TermAs[Real]("&0"))))
							})
						d.Otherwise(
							"a row of a pair is a part of p(s + l, 0) = 0",
							func(e *Argument, notBelow Fact) {
								from := e.Have(
									"s ≤ i",
									"s ≤ i",
									ByArith(notBelow))
								l, pair := e.UnpackAs[Nat](GroupPremises(from, inside, PairIndex.At(s, t, i)), "l")
								e.Show(
									"both parts of 0 are 0",
									By(
										pair,
										zero,
										complexEmbedding.At(l),
										keepsZero.At(e.TermAs[place]("p(s + l)")),
										pairRow.At(l),
										complex_field.PartsOfReal.At(e.TermAs[Real]("&0"))))
							})
					}))
				realAbs := c.Have(
					"at a real place |p(i, x)| is the absolute value of row i against k",
					"∀i:num. i < s ⇒ |p(i, x)| = |Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j))|",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						d.Show(
							"the modulus of a real number is its absolute value",
							By(
								below,
								realRow.At(i),
								complex_abs.AbsOfReal.At(d.TermAs[Real]("Σ_{j<s + 2 * t} M(i, j) * real_of_int(k(j))"))))
					}))
				pairAbs := c.Have(
					"at a complex place |p(s + l, x)|² is the sum of the squares of its two rows against k",
					Statement{
						Binders: "∀l:num.",
						Hypotheses: []string{
							"l < t",
						},
						Conclusion: "|p(s + l, x)| ^ 2 = " +
							"(Σ_{j<s + 2 * t} M(s + 2 * l, j) * real_of_int(k(j))) ^ 2 + " +
							"(Σ_{j<s + 2 * t} M(s + 2 * l + 1, j) * real_of_int(k(j))) ^ 2",
					},
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						below := d.Assume()
						d.Show(
							"|z|² = re(z)² + im(z)²",
							ByArith(below, pairRow.At(l), complex_abs.AbsSquare.At(d.TermAs[Complex]("p(s + l, x)"))))
					}))
				c.Take(x)
				c.Show(
					"x is that point",
					By(parts[0], realAbs, pairAbs, vanish))
			}))

		a.Take(s)
		a.Take(t)
		a.Take(p)
		a.Take(M)
		a.Show(
			"p and M have the properties",
			By(degree, realPlaces, complexPlaces, covered, products, volume, points))
	}),
})}
