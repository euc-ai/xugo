// minkowski_coordinates.go — real coordinates on the host number field in
// which the trace form, the weighted squared moduli at the places and the
// embedding determinant read as Euclidean data.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// MinkowskiCoordinates — the host number field K of degree n carries two real
// coordinate maps φ, ψ: K → ℝⁿ, the coordinates indexed by places q(j) with
// weights w(j) ≥ 1, in which the trace form is the dot product, Tr(xy) =
// φ(x)·ψ(y); the squared moduli at the places, each counted with its
// multiplicity and scaled by f, are Σ (w_j f(q_j) φ_j(x))² and
// Σ (f(q_j) ψ_j(x)/w_j)²; a product over the places with multiplicities is
// the product over the coordinates; φ and ψ read an element whose embeddings
// are an integer combination of a family as the same combination of its
// coordinates; both are one-to-one on K and vanish beyond n; and the real
// matrix (φ_i(b_j)) has |det|·Π w_j equal to |det(u_i(b_j))| for a list u of
// the embeddings. List the places as s real places and t complex ones; a real
// place gives the coordinate p(x) of weight 1, a complex place gives re p(x)
// and im p(x), each of weight √2, while ψ doubles them and negates the
// imaginary one, so that Tr(xy) = Σ m_u re(u(x)u(y)) splits place by place.
var MinkowskiCoordinates = minkowskiCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "MinkowskiCoordinates",
	Key:  "prop_e3efbdf69e869429",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "∃q:(num → complex → complex). ∃w:(num → real). ∃φ ψ:(complex → num → real). " +
			"    (∀j:num. j < nf_degree(K) ⇒ q(j) ∈ nf_arch(K) ∧ &1 ≤ w(j)) ∧ " +
			"    (∀f:((complex → complex) → real). " +
			"        Π_{u∈nf_arch(K)} f(u) ^ nf_mult(u) = Π_{j<nf_degree(K)} f(q(j))) ∧ " +
			"    (∀x y:complex. " +
			"        x ∈ K.carrier ∧ y ∈ K.carrier ⇒ " +
			"        field_trace(K, rational_image(K), x * y) = " +
			"        complex_of_real(Σ_{j<nf_degree(K)} φ(x, j) * ψ(y, j))) ∧ " +
			"    (∀f:((complex → complex) → real). ∀x:complex. " +
			"        Σ_{u∈nf_arch(K)} &nf_mult(u) * (f(u) * |u(x)|) ^ 2 = " +
			"        Σ_{j<nf_degree(K)} (w(j) * f(q(j)) * φ(x, j)) ^ 2) ∧ " +
			"    (∀f:((complex → complex) → real). ∀x:complex. " +
			"        Σ_{u∈nf_arch(K)} &nf_mult(u) * (f(u) * |u(x)|) ^ 2 = " +
			"        Σ_{j<nf_degree(K)} (f(q(j)) * ψ(x, j) / w(j)) ^ 2) ∧ " +
			"    (∀x:complex. ∀b:(num → complex). ∀k:(num → int). ∀m:num. " +
			"        (∀u:(complex → complex). " +
			"            u ∈ nf_embeddings(K) ⇒ " +
			"            re(u(x)) = Σ_{j<m} re(u(b(j))) * real_of_int(k(j)) ∧ " +
			"            im(u(x)) = Σ_{j<m} im(u(b(j))) * real_of_int(k(j))) ⇒ " +
			"        (∀i:num. " +
			"            i < nf_degree(K) ⇒ " +
			"            φ(x, i) = Σ_{j<m} φ(b(j), i) * real_of_int(k(j)) ∧ " +
			"            ψ(x, i) = Σ_{j<m} ψ(b(j), i) * real_of_int(k(j)))) ∧ " +
			"    (∀x y:complex. " +
			"        x ∈ K.carrier ∧ y ∈ K.carrier ∧ (∀j:num. j < nf_degree(K) ⇒ φ(x, j) = φ(y, j)) ⇒ " +
			"        x = y) ∧ " +
			"    (∀x y:complex. " +
			"        x ∈ K.carrier ∧ y ∈ K.carrier ∧ (∀j:num. j < nf_degree(K) ⇒ ψ(x, j) = ψ(y, j)) ⇒ " +
			"        x = y) ∧ " +
			"    (∀x:complex. ∀j:num. nf_degree(K) ≤ j ⇒ φ(x, j) = &0 ∧ ψ(x, j) = &0) ∧ " +
			"    (∃u:(num → complex → complex). " +
			"        image(u, {i:num | i < nf_degree(K)}) = nf_embeddings(K) ∧ " +
			"        (∀b:(num → complex). " +
			"            |determinant(complex_ring, nf_degree(K), λi j:num. u(i, b(j)))| = " +
			"            |determinant(real_ring, nf_degree(K), λi j:num. φ(b(j), i))| * " +
			"            Π_{j<nf_degree(K)} w(j)))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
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
		n := a.TermAs[Nat]("nf_degree(K)")
		arch := a.TermAs[Set[place]]("nf_arch(K)")
		below := func(text string) *Expr[Set[Nat]] { return a.TermAs[Set[Nat]](text) }

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		counts := a.Conjuncts(
			GroupPremises(host, ArchPlacesFiniteNonempty.At(K)),
			"the places are finitely many",
			"there is a place",
			"K has positive degree")
		finiteArch, positive := counts[0], counts[2]
		sqrtTwo := a.Conjuncts(
			a.Have(
				"√2 is positive, at least 1, and squares to 2",
				"&0 < real_sqrt(&2) ∧ &1 ≤ real_sqrt(&2) ∧ real_sqrt(&2) * real_sqrt(&2) = &2",
				ByArith(
					real_sqrt.SqrtPos.At(a.TermAs[Real]("&2")),
					real_sqrt.SqrtLowerBound.At(a.TermAs[Real]("&1"), a.TermAs[Real]("&2")),
					real_sqrt.SqrtPowTwo.At(a.TermAs[Real]("&2")))),
			"√2 is positive",
			"√2 is at least 1",
			"√2 squares to 2")
		realValues := a.Have(
			"a place of weight 1 takes real values",
			"∀i:num. ∀z:complex. i < s ⇒ im(p(i, z)) = &0",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.FixAs[Complex]("z")
				inside := c.Assume()
				c.Cases(c.Term("∀y:complex. im(p(i, y)) = &0"))
				c.When(
					"p(i) is real",
					func(d *Argument, real Fact) {
						d.Show(
							"in particular at z",
							By(real))
					})
				c.Otherwise(
					"a place that is not real has weight 2, not 1",
					func(d *Argument, notReal Fact) {
						two := d.Have(
							"p(i) has weight 2",
							"nf_mult(p(i)) = 2",
							By(notReal, NfMultDef.At(d.TermAs[place]("p(i)"))))
						d.Show(
							"but p(i) has weight 1",
							ByArith(two, inside, realPlaces.At(i)))
					})
			}))
		multiplicative := a.Have(
			"each place is multiplicative on K",
			Statement{
				Binders: "∀u:(complex → complex). ∀x y:complex.",
				Hypotheses: []string{
					"u ∈ nf_arch(K)",
					"x ∈ K.carrier",
					"y ∈ K.carrier",
				},
				Conclusion: "u(x * y) = u(x) * u(y)",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[place]("u")
				x := c.FixAs[Complex]("x")
				y := c.FixAs[Complex]("y")
				parts := c.Conjuncts(
					c.Assume(),
					"u is a place",
					"x lies in K",
					"y lies in K")
				c.Show(
					"a place is an embedding, and an embedding keeps products",
					By(
						host,
						c.Have(
							"u is an embedding",
							"u ∈ nf_embeddings(K)",
							BySets(parts[0], ArchPlaces.At(K))),
						parts[1],
						parts[2],
						number_field_places.EmbeddingMultiplicative.At(K, u, x, y)))
			}))
		injectivePlace := a.Have(
			"a place, a homomorphism of fields, is one-to-one on K",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ injective_on(K.carrier, u)",
			Derive(func(c *Argument) {
				c.FixAs[place]("u")
				isPlace := c.Assume()
				hom := c.Have(
					"a place is a ring homomorphism from K into ℂ",
					"ring_homomorphism(field_ring(K), field_ring(complex_field_ops), u)",
					BySets(
						isPlace,
						ArchPlaces.At(K),
						number_field_places.NfEmbeddingsDef,
						complex_field.ComplexFieldRing))
				c.Show(
					"a homomorphism of fields is one-to-one",
					By(hom, complex_field.FieldOn, ring_homomorphism.FieldHomomorphismInjective.Read(fieldK)))
			}))

		q, qList := a.UnpackAs[Fun2[Nat, Complex, Complex]](
			InterleavedList.At(
				s,
				p,
				a.TermAs[Fun[Nat, place]]("λl:num. p(s + l)"),
				a.TermAs[Fun[Nat, place]]("λl:num. p(s + l)")),
			"q")
		w, wList := a.UnpackAs[Fun[Nat, Real]](
			InterleavedList.At(
				s,
				a.TermAs[Fun[Nat, Real]]("λi:num. &1"),
				a.TermAs[Fun[Nat, Real]]("λl:num. real_sqrt(&2)"),
				a.TermAs[Fun[Nat, Real]]("λl:num. real_sqrt(&2)")),
			"w")
		F, fList := a.UnpackAs[Fun2[Nat, Complex, Real]](
			InterleavedList.At(
				s,
				a.TermAs[Fun2[Nat, Complex, Real]]("λi:num. λx:complex. re(p(i, x))"),
				a.TermAs[Fun2[Nat, Complex, Real]]("λl:num. λx:complex. re(p(s + l, x))"),
				a.TermAs[Fun2[Nat, Complex, Real]]("λl:num. λx:complex. im(p(s + l, x))")),
			"F")
		_, gList := a.UnpackAs[Fun2[Nat, Complex, Real]](
			InterleavedList.At(
				s,
				a.TermAs[Fun2[Nat, Complex, Real]]("λi:num. λx:complex. re(p(i, x))"),
				a.TermAs[Fun2[Nat, Complex, Real]]("λl:num. λx:complex. &2 * re(p(s + l, x))"),
				a.TermAs[Fun2[Nat, Complex, Real]]("λl:num. λx:complex. -(&2 * im(p(s + l, x)))")),
			"G")
		realF := a.Have(
			"at a real place F reads the value",
			"∀i:num. ∀x:complex. i < s ⇒ F(i, x) = re(p(i, x))",
			By(fList))
		pairF := a.Have(
			"at a complex place F reads the real and the imaginary part",
			"∀l:num. ∀x:complex. F(s + 2 * l, x) = re(p(s + l, x)) ∧ F(s + 2 * l + 1, x) = im(p(s + l, x))",
			By(fList))
		realG := a.Have(
			"at a real place G reads the value too",
			"∀i:num. ∀x:complex. i < s ⇒ G(i, x) = re(p(i, x))",
			By(gList))
		realCoordinates := a.Have(
			"at a real place both coordinates are the value",
			"∀i:num. ∀x:complex. i < s ⇒ F(i, x) = re(p(i, x)) ∧ G(i, x) = re(p(i, x))",
			By(fList, gList))
		pairCoordinates := a.Have(
			"at a complex place F reads the real and imaginary parts, and G twice them, the second negated",
			"∀l:num. ∀x:complex. "+
				"    F(s + 2 * l, x) = re(p(s + l, x)) ∧ "+
				"    F(s + 2 * l + 1, x) = im(p(s + l, x)) ∧ "+
				"    G(s + 2 * l, x) = &2 * re(p(s + l, x)) ∧ "+
				"    G(s + 2 * l + 1, x) = -(&2 * im(p(s + l, x)))",
			By(fList, gList))
		wParts := a.Conjuncts(
			wList,
			"a real place has weight 1",
			"each coordinate of a complex place has weight √2")
		qParts := a.Conjuncts(
			qList,
			"q lists the real places first",
			"then each complex place twice")

		placed := a.Have(
			"each coordinate sits at a place, with weight at least 1",
			"∀j:num. j < nf_degree(K) ⇒ q(j) ∈ nf_arch(K) ∧ &1 ≤ w(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				c.Cases(c.Term("j < s"))
				c.When(
					"below s, the coordinate of the real place p(j), of weight 1",
					func(d *Argument, real Fact) {
						d.Show(
							"p(j) is a place",
							ByArith(real, wParts[0].At(j), qParts[0].At(j), realPlaces.At(j)))
					})
				c.Otherwise(
					"from s on, a coordinate of the complex place of its pair, of weight √2",
					func(d *Argument, notReal Fact) {
						l, pair := d.ObtainAs[Nat](
							"j is s + 2l or s + 2l + 1 for some l < t",
							"∃l:num. l < t ∧ (j = s + 2 * l ∨ j = s + 2 * l + 1)",
							ByArith(notReal, inside, degree, PairIndex.At(s, t, j)))
						bounded := d.Conjuncts(
							pair,
							"l < t",
							"j is one of the pair's two indices")
						d.Show(
							"p(s + l) is a place",
							GroupPremises(bounded[1]).SplitDisj(
								LeftHolds(
									"j = s + 2l",
									Given(func(e *Argument, at Fact) {
										e.Show(
											"the real part of p(s + l)",
											By(at, wParts[1].At(l), qParts[1].At(l), complexPlaces.At(l), bounded[0], sqrtTwo[1]))
									})),
								RightHolds(
									"j = s + 2l + 1",
									Given(func(e *Argument, at Fact) {
										e.Show(
											"the imaginary part of p(s + l)",
											By(Normalized, at, wParts[1].At(l), qParts[1].At(l), complexPlaces.At(l), bounded[0], sqrtTwo[1]))
									}))))
					})
			}))

		productFormula := a.Have(
			"a product over the places with multiplicities is the product over the coordinates",
			"∀f:((complex → complex) → real). Π_{u∈nf_arch(K)} f(u) ^ nf_mult(u) = Π_{j<nf_degree(K)} f(q(j))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[place, Real]]("f")
				realFactors := c.Have(
					"a real place contributes its value once",
					"∀i:num. i < s ⇒ f(p(i)) ^ nf_mult(p(i)) = f(q(i))",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						inside := d.Assume()
						d.Show(
							"weight 1",
							By(inside, realPlaces.At(i), qParts[0].At(i), real_pow.PowOne))
					}))
				pairFactors := c.Have(
					"a complex place contributes its value twice",
					"∀l:num. l < t ⇒ f(p(s + l)) ^ nf_mult(p(s + l)) = f(q(s + 2 * l)) * f(q(s + 2 * l + 1))",
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						inside := d.Assume()
						d.Show(
							"weight 2",
							By(inside, complexPlaces.At(l), qParts[1].At(l), real_pow.PowTwo))
					}))
				c.Show(
					"along the list, then pair by pair",
					degree.Rw(),
					By(
						products.At(c.TermAs[Fun[place, Real]]("λu:(complex → complex). f(u) ^ nf_mult(u)")),
						realFactors,
						pairFactors,
						real_product.Congruence.At(
							below("{i:num | i < s}"),
							c.TermAs[Fun[Nat, Real]]("λi:num. f(p(i)) ^ nf_mult(p(i))"),
							c.TermAs[Fun[Nat, Real]]("λi:num. f(q(i))")),
						real_product.Congruence.At(
							below("{l:num | l < t}"),
							c.TermAs[Fun[Nat, Real]]("λl:num. f(p(s + l)) ^ nf_mult(p(s + l))"),
							c.TermAs[Fun[Nat, Real]]("λl:num. f(q(s + 2 * l)) * f(q(s + 2 * l + 1))")),
						real_product.InterleavedProduct.At(s, t, c.TermAs[Fun[Nat, Real]]("λj:num. f(q(j))"))))
			}))

		listedSum := func(c *Argument, g string) Fact {
			return SumAlongListing.At(arch, s, t, p, c.TermAs[Fun[place, Real]](g))
		}
		trace := a.Have(
			"the trace form is the dot product of φ and ψ",
			Statement{
				Binders: "∀x y:complex.",
				Hypotheses: []string{
					"x ∈ K.carrier",
					"y ∈ K.carrier",
				},
				Conclusion: "field_trace(K, rational_image(K), x * y) = " +
					"complex_of_real( " +
					"    Σ_{j<nf_degree(K)} COND(j < nf_degree(K), F(j, x), &0) * COND(j < nf_degree(K), G(j, y), &0))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				y := c.FixAs[Complex]("y")
				members := c.Conjuncts(
					c.Assume(),
					"x lies in K",
					"y lies in K")
				xIn, yIn := members[0], members[1]
				product := c.Have(
					"xy lies in K",
					"x * y ∈ K.carrier",
					By(
						Normalized,
						xIn,
						yIn,
						host,
						comm_ring.MulIn.Read(field.RingOn.Read(fieldK)).AsFact().At(x, y),
						field.FieldRingDef,
						number_field_places.HostOperations.At(K)))
				realTerms := c.Have(
					"at a real place, m·re(p(xy)) = re p(x)·re p(y) = F(i, x)·G(i, y)",
					"∀i:num. i < s ⇒ &nf_mult(p(i)) * re(p(i, x * y)) = F(i, x) * G(i, y)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						inside := d.Assume()
						d.Show(
							"p(i) is multiplicative and real-valued, of weight 1",
							ByArith(
								inside,
								realPlaces.At(i),
								GroupPremises(xIn, yIn, multiplicative.At(d.TermAs[place]("p(i)"), x, y)),
								realValues.At(i, x),
								realValues.At(i, y),
								realCoordinates.At(i, x),
								realCoordinates.At(i, y),
								complex_field.PartsMul.At(d.TermAs[Complex]("p(i, x)"), d.TermAs[Complex]("p(i, y)"))))
					}))
				pairTerms := c.Have(
					"at a complex place, 2·re(p(xy)) = 2(re p(x) re "+
						"p(y) − im p(x) im p(y)), its two coordinate products",
					Statement{
						Binders:    "∀l:num.",
						Hypotheses: []string{"l < t"},
						Conclusion: "&nf_mult(p(s + l)) * re(p(s + l, x * y)) = " +
							"F(s + 2 * l, x) * G(s + 2 * l, y) + F(s + 2 * l + 1, x) * G(s + 2 * l + 1, y)",
					},
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						inside := d.Assume()
						value := d.Have(
							"p(s + l) is multiplicative",
							"p(s + l, x * y) = p(s + l, x) * p(s + l, y)",
							By(
								inside,
								complexPlaces.At(l),
								GroupPremises(xIn, yIn, multiplicative.At(d.TermAs[place]("p(s + l)"), x, y))))
						d.Show(
							"weight 2, and the product's real part",
							Simp(Fwd(pairCoordinates)),
							ByArith(
								inside,
								complexPlaces.At(l),
								value,
								complex_field.PartsMul.At(d.TermAs[Complex]("p(s + l, x)"), d.TermAs[Complex]("p(s + l, y)"))))
					}))
				placeSum := c.Have(
					"the trace's real sum splits place by place",
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * re(u(x * y)) = "+
						"Σ_{i<s} &nf_mult(p(i)) * re(p(i, x * y)) + Σ_{l<t} &nf_mult(p(s + l)) * re(p(s + l, x * y))",
					By(finiteArch, products, listedSum(c, "λu:(complex → complex). &nf_mult(u) * re(u(x * y))")))
				realSum := c.Have(
					"the real places give the products of their coordinates",
					"Σ_{i<s} &nf_mult(p(i)) * re(p(i, x * y)) = Σ_{i<s} F(i, x) * G(i, y)",
					By(
						realTerms,
						real_sum.Congruence.At(
							below("{i:num | i < s}"),
							c.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(p(i)) * re(p(i, x * y))"),
							c.TermAs[Fun[Nat, Real]]("λi:num. F(i, x) * G(i, y)"))))
				pairSum := c.Have(
					"each complex place gives the products of its two coordinates",
					"Σ_{l<t} &nf_mult(p(s + l)) * re(p(s + l, x * y)) = "+
						"Σ_{l<t} (F(s + 2 * l, x) * G(s + 2 * l, y) + F(s + 2 * l + 1, x) * G(s + 2 * l + 1, y))",
					By(
						pairTerms,
						real_sum.Congruence.At(
							below("{l:num | l < t}"),
							c.TermAs[Fun[Nat, Real]]("λl:num. &nf_mult(p(s + l)) * re(p(s + l, x * y))"),
							c.TermAs[Fun[Nat, Real]](
								"λl:num. F(s + 2 * l, x) * G(s + 2 * l, y) + F(s + 2 * l + 1, x) * G(s + 2 * l + 1, y)"))))
				coordinateSum := c.Have(
					"the dot product runs along the interleaved list",
					"Σ_{j<nf_degree(K)} COND(j < nf_degree(K), F(j, x), &0) * COND(j < nf_degree(K), G(j, y), &0) = "+
						"Σ_{i<s} F(i, x) * G(i, y) + "+
						"Σ_{l<t} (F(s + 2 * l, x) * G(s + 2 * l, y) + F(s + 2 * l + 1, x) * G(s + 2 * l + 1, y))",
					By(
						degree,
						real_sum.Congruence.At(
							below("{j:num | j < nf_degree(K)}"),
							c.TermAs[Fun[Nat, Real]](
								"λj:num. COND(j < nf_degree(K), F(j, x), &0) * COND(j < nf_degree(K), G(j, y), &0)"),
							c.TermAs[Fun[Nat, Real]]("λj:num. F(j, x) * G(j, y)")),
						real_sum.InterleavedSum.At(s, t, c.TermAs[Fun[Nat, Real]]("λj:num. F(j, x) * G(j, y)"))))
				c.Show(
					"split the trace over the places and the dot product over the coordinates",
					By(
						product,
						host,
						TraceArchSum.At(K, c.TermAs[Complex]("x * y")),
						c.Have(
							"so the two real sums agree",
							"Σ_{u∈nf_arch(K)} &nf_mult(u) * re(u(x * y)) = "+
								"Σ_{j<nf_degree(K)} COND(j < nf_degree(K), F(j, x), &0) * COND(j < nf_degree(K), G(j, y), &0)",
							ByArith(placeSum, realSum, pairSum, coordinateSum))))
			}))
		thetaF := a.Have(
			"the weighted squared moduli at the places are Σ (w_j f(q_j) φ_j(x))²",
			"∀f:((complex → complex) → real). ∀x:complex. "+
				"    Σ_{u∈nf_arch(K)} &nf_mult(u) * (f(u) * |u(x)|) ^ 2 = "+
				"    Σ_{j<nf_degree(K)} (w(j) * f(q(j)) * COND(j < nf_degree(K), F(j, x), &0)) ^ 2",
			Derive(func(c *Argument) {
				c.FixAs[Fun[place, Real]]("f")
				x := c.FixAs[Complex]("x")
				realTerms := c.Have(
					"a real place has |p(x)|² = (re p(x))² and weight 1",
					"∀i:num. i < s ⇒ &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2 = (w(i) * f(q(i)) * F(i, x)) ^ 2",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						inside := d.Assume()
						z := d.TermAs[Complex]("p(i, x)")
						modulus := d.Have(
							"a real number's squared modulus is its square",
							"|p(i, x)| * |p(i, x)| = re(p(i, x)) * re(p(i, x))",
							ByArith(inside, realValues.At(i, x), complex_abs.AbsSquare.At(z)))
						d.Show(
							"weight 1, the coordinate is re p(x)",
							GroupPremises(inside, qParts[0].At(i)).Rw(),
							ByArith(
								inside,
								realPlaces.At(i),
								wParts[0].At(i),
								qParts[0].At(i),
								realF.At(i, x),
								Scaled(d.TermAs[Real]("f(p(i)) * f(p(i))"), modulus)))
					}))
				pairTerms := c.Have(
					"a complex place has 2|p(x)|² = (√2 re p(x))² + (√2 im p(x))²",
					Statement{
						Binders:    "∀l:num.",
						Hypotheses: []string{"l < t"},
						Conclusion: "&nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2 = " +
							"(w(s + 2 * l) * f(q(s + 2 * l)) * F(s + 2 * l, x)) ^ 2 + " +
							"(w(s + 2 * l + 1) * f(q(s + 2 * l + 1)) * F(s + 2 * l + 1, x)) ^ 2",
					},
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						inside := d.Assume()
						z := d.TermAs[Complex]("p(s + l, x)")
						d.Show(
							"weight 2, the coordinates are re p(x) and im p(x) at weight √2",
							Simp(Fwd(qParts[1]), Fwd(pairF)),
							ByArith(
								inside,
								complexPlaces.At(l),
								wParts[1].At(l),
								qParts[1].At(l),
								Scaled(d.TermAs[Real]("&2 * f(p(s + l)) * f(p(s + l))"), complex_abs.AbsSquare.At(z)),
								Scaled(
									d.TermAs[Real]("f(p(s + l)) * "+
										"f(p(s + l)) * "+
										"(re(p(s + l, x)) * re(p(s + l, x)) + im(p(s + l, x)) * im(p(s + l, x)))"),
									sqrtTwo[2])))
					}))
				placeSum := c.Have(
					"the sum over the places splits place by place",
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * (f(u) * |u(x)|) ^ 2 = "+
						"Σ_{i<s} &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2 + "+
						"Σ_{l<t} &nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2",
					By(finiteArch, products, listedSum(c, "λu:(complex → complex). &nf_mult(u) * (f(u) * |u(x)|) ^ 2")))
				realSum := c.Have(
					"the real places give their coordinates",
					"Σ_{i<s} &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2 = Σ_{i<s} (w(i) * f(q(i)) * F(i, x)) ^ 2",
					By(
						realTerms,
						real_sum.Congruence.At(
							below("{i:num | i < s}"),
							c.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2"),
							c.TermAs[Fun[Nat, Real]]("λi:num. (w(i) * f(q(i)) * F(i, x)) ^ 2"))))
				pairSum := c.Have(
					"each complex place gives its two coordinates",
					"Σ_{l<t} &nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2 = "+
						"Σ_{l<t} ((w(s + 2 * l) * f(q(s + 2 * l)) * F(s + 2 * l, x)) ^ 2 + (w(s + 2 * l + 1) * f(q(s + 2 * l + 1)) * F(s + 2 * l + 1, x)) ^ 2)",
					By(
						pairTerms,
						real_sum.Congruence.At(
							below("{l:num | l < t}"),
							c.TermAs[Fun[Nat, Real]]("λl:num. &nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2"),
							c.TermAs[Fun[Nat, Real]](
								"λl:num. "+
									"    (w(s + 2 * l) * f(q(s + 2 * l)) * F(s + 2 * l, x)) ^ 2 + "+
									"    (w(s + 2 * l + 1) * f(q(s + 2 * l + 1)) * F(s + 2 * l + 1, x)) ^ 2"))))
				coordinateSum := c.Have(
					"the sum over the coordinates runs along the interleaved list",
					"Σ_{j<nf_degree(K)} (w(j) * f(q(j)) * COND(j < nf_degree(K), F(j, x), &0)) ^ 2 = "+
						"Σ_{i<s} (w(i) * f(q(i)) * F(i, x)) ^ 2 + "+
						"Σ_{l<t} ((w(s + 2 * l) * f(q(s + 2 * l)) * F(s + 2 * l, x)) ^ 2 + (w(s + 2 * l + 1) * f(q(s + 2 * l + 1)) * F(s + 2 * l + 1, x)) ^ 2)",
					By(
						degree,
						real_sum.Congruence.At(
							below("{j:num | j < nf_degree(K)}"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (w(j) * f(q(j)) * COND(j < nf_degree(K), F(j, x), &0)) ^ 2"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (w(j) * f(q(j)) * F(j, x)) ^ 2")),
						real_sum.InterleavedSum.At(
							s, t, c.TermAs[Fun[Nat, Real]]("λj:num. (w(j) * f(q(j)) * F(j, x)) ^ 2"))))
				c.Show(
					"split the sum over the places and the sum over the coordinates",
					ByArith(placeSum, realSum, pairSum, coordinateSum))
			}))
		thetaG := a.Have(
			"and they are Σ (f(q_j) ψ_j(x)/w_j)²",
			"∀f:((complex → complex) → real). ∀x:complex. "+
				"    Σ_{u∈nf_arch(K)} &nf_mult(u) * (f(u) * |u(x)|) ^ 2 = "+
				"    Σ_{j<nf_degree(K)} (f(q(j)) * COND(j < nf_degree(K), G(j, x), &0) / w(j)) ^ 2",
			Derive(func(c *Argument) {
				c.FixAs[Fun[place, Real]]("f")
				x := c.FixAs[Complex]("x")
				realTerms := c.Have(
					"a real place has |p(x)|² = (re p(x))² and weight 1",
					"∀i:num. i < s ⇒ &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2 = (f(q(i)) * G(i, x) / w(i)) ^ 2",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						inside := d.Assume()
						z := d.TermAs[Complex]("p(i, x)")
						modulus := d.Have(
							"a real number's squared modulus is its square",
							"|p(i, x)| * |p(i, x)| = re(p(i, x)) * re(p(i, x))",
							ByArith(inside, realValues.At(i, x), complex_abs.AbsSquare.At(z)))
						d.Show(
							"weight 1, the coordinate is re p(x)",
							GroupPremises(inside, qParts[0].At(i)).Rw(),
							GroupPremises(inside, realG.At(i, x)).Rw(),
							ByArith(
								d.Have(
									"the weight 1 is positive",
									"&0 < w(i)",
									ByArith(inside, wParts[0].At(i))),
								inside,
								realPlaces.At(i),
								wParts[0].At(i),
								Scaled(d.TermAs[Real]("f(p(i)) * f(p(i))"), modulus)))
					}))
				pairTerms := c.Have(
					"a complex place has 2|p(x)|² = (2 re p(x)/√2)² + (2 im p(x)/√2)²",
					Statement{
						Binders:    "∀l:num.",
						Hypotheses: []string{"l < t"},
						Conclusion: "&nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2 = " +
							"(f(q(s + 2 * l)) * G(s + 2 * l, x) / w(s + 2 * l)) ^ 2 + " +
							"(f(q(s + 2 * l + 1)) * G(s + 2 * l + 1, x) / w(s + 2 * l + 1)) ^ 2",
					},
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						inside := d.Assume()
						z := d.TermAs[Complex]("p(s + l, x)")
						d.Show(
							"weight 2, the coordinates are 2 re p(x) and −2 im p(x) at weight √2",
							Simp(Fwd(qParts[1]), Fwd(wParts[1]), Fwd(pairCoordinates)),
							ByArith(
								inside,
								complexPlaces.At(l),
								wParts[1].At(l),
								qParts[1].At(l),
								sqrtTwo[0],
								real_sqrt.SqrtPowTwo.At(d.TermAs[Real]("&2")),
								Scaled(d.TermAs[Real]("&2 * f(p(s + l)) * f(p(s + l))"), complex_abs.AbsSquare.At(z))))
					}))
				placeSum := c.Have(
					"the sum over the places splits place by place",
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * (f(u) * |u(x)|) ^ 2 = "+
						"Σ_{i<s} &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2 + "+
						"Σ_{l<t} &nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2",
					By(finiteArch, products, listedSum(c, "λu:(complex → complex). &nf_mult(u) * (f(u) * |u(x)|) ^ 2")))
				realSum := c.Have(
					"the real places give their coordinates",
					"Σ_{i<s} &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2 = Σ_{i<s} (f(q(i)) * G(i, x) / w(i)) ^ 2",
					By(
						realTerms,
						real_sum.Congruence.At(
							below("{i:num | i < s}"),
							c.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(p(i)) * (f(p(i)) * |p(i, x)|) ^ 2"),
							c.TermAs[Fun[Nat, Real]]("λi:num. (f(q(i)) * G(i, x) / w(i)) ^ 2"))))
				pairSum := c.Have(
					"each complex place gives its two coordinates",
					"Σ_{l<t} &nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2 = "+
						"Σ_{l<t} ((f(q(s + 2 * l)) * G(s + 2 * l, x) / w(s + 2 * l)) ^ 2 + (f(q(s + 2 * l + 1)) * G(s + 2 * l + 1, x) / w(s + 2 * l + 1)) ^ 2)",
					By(
						pairTerms,
						real_sum.Congruence.At(
							below("{l:num | l < t}"),
							c.TermAs[Fun[Nat, Real]]("λl:num. &nf_mult(p(s + l)) * (f(p(s + l)) * |p(s + l, x)|) ^ 2"),
							c.TermAs[Fun[Nat, Real]](
								"λl:num. "+
									"    (f(q(s + 2 * l)) * G(s + 2 * l, x) / w(s + 2 * l)) ^ 2 + "+
									"    (f(q(s + 2 * l + 1)) * G(s + 2 * l + 1, x) / w(s + 2 * l + 1)) ^ 2"))))
				coordinateSum := c.Have(
					"the sum over the coordinates runs along the interleaved list",
					"Σ_{j<nf_degree(K)} (f(q(j)) * COND(j < nf_degree(K), G(j, x), &0) / w(j)) ^ 2 = "+
						"Σ_{i<s} (f(q(i)) * G(i, x) / w(i)) ^ 2 + "+
						"Σ_{l<t} ((f(q(s + 2 * l)) * G(s + 2 * l, x) / w(s + 2 * l)) ^ 2 + (f(q(s + 2 * l + 1)) * G(s + 2 * l + 1, x) / w(s + 2 * l + 1)) ^ 2)",
					By(
						degree,
						real_sum.Congruence.At(
							below("{j:num | j < nf_degree(K)}"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (f(q(j)) * COND(j < nf_degree(K), G(j, x), &0) / w(j)) ^ 2"),
							c.TermAs[Fun[Nat, Real]]("λj:num. (f(q(j)) * G(j, x) / w(j)) ^ 2")),
						real_sum.InterleavedSum.At(
							s, t, c.TermAs[Fun[Nat, Real]]("λj:num. (f(q(j)) * G(j, x) / w(j)) ^ 2"))))
				c.Show(
					"split the sum over the places and the sum over the coordinates",
					ByArith(placeSum, realSum, pairSum, coordinateSum))
			}))

		realEmbedding := a.Have(
			"the places are embeddings",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ u ∈ nf_embeddings(K)",
			BySets(ArchPlaces.At(K)))
		linear := a.Have(
			"φ and ψ read an integer combination as the same combination of the coordinates",
			Statement{
				Binders: "∀x:complex. ∀b:(num → complex). ∀k:(num → int). ∀m:num.",
				Hypotheses: []string{
					"∀u:(complex → complex). " +
						"    u ∈ nf_embeddings(K) ⇒ " +
						"    re(u(x)) = Σ_{j<m} re(u(b(j))) * real_of_int(k(j)) ∧ " +
						"    im(u(x)) = Σ_{j<m} im(u(b(j))) * real_of_int(k(j))",
				},
				Conclusion: "∀i:num. " +
					"    i < nf_degree(K) ⇒ " +
					"    COND(i < nf_degree(K), F(i, x), &0) = " +
					"    Σ_{j<m} COND(i < nf_degree(K), F(i, b(j)), &0) * real_of_int(k(j)) ∧ " +
					"    COND(i < nf_degree(K), G(i, x), &0) = " +
					"    Σ_{j<m} COND(i < nf_degree(K), G(i, b(j)), &0) * real_of_int(k(j))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				c.FixAs[Fun[Nat, Complex]]("b")
				c.FixAs[Fun[Nat, Int]]("k")
				c.FixAs[Nat]("m")
				combination := c.Assume()
				i := c.FixAs[Nat]("i")
				inside := c.Assume()
				sums := c.TermAs[Set[Nat]]("{j:num | j < m}")
				c.Do(Simp(Fwd(inside)))
				c.Cases(c.Term("i < s"))
				c.When(
					"at a real place both coordinates are re p(x), a combination of the re p(b_j)",
					func(d *Argument, real Fact) {
						termsF := d.Have(
							"each term reads F as p(i)",
							"∀j:num. F(i, b(j)) * real_of_int(k(j)) = re(p(i, b(j))) * real_of_int(k(j))",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("j")
								e.Show(
									"p(i) is a real place",
									By(Normalized, real, realF.At(i, e.TermAs[Complex]("b(j)"))))
							}))
						termsG := d.Have(
							"and G as p(i)",
							"∀j:num. G(i, b(j)) * real_of_int(k(j)) = re(p(i, b(j))) * real_of_int(k(j))",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("j")
								e.Show(
									"p(i) is a real place",
									By(Normalized, real, realG.At(i, e.TermAs[Complex]("b(j)"))))
							}))
						d.Show(
							"the embedding p(i) reads x as the combination",
							By(
								real,
								realPlaces.At(i),
								realEmbedding,
								combination.At(d.TermAs[place]("p(i)")),
								realCoordinates.At(i, x),
								termsF,
								termsG,
								real_sum.CongruenceEverywhere.At(
									sums,
									d.TermAs[Fun[Nat, Real]]("λj:num. F(i, b(j)) * real_of_int(k(j))"),
									d.TermAs[Fun[Nat, Real]]("λj:num. re(p(i, b(j))) * real_of_int(k(j))")),
								real_sum.CongruenceEverywhere.At(
									sums,
									d.TermAs[Fun[Nat, Real]]("λj:num. G(i, b(j)) * real_of_int(k(j))"),
									d.TermAs[Fun[Nat, Real]]("λj:num. re(p(i, b(j))) * real_of_int(k(j))"))))
					})
				c.Otherwise(
					"at a complex place the coordinates are re and im of p(x), and twice them up to sign",
					func(d *Argument, notReal Fact) {
						l, pair := d.ObtainAs[Nat](
							"i is s + 2l or s + 2l + 1 for some l < t",
							"∃l:num. l < t ∧ (i = s + 2 * l ∨ i = s + 2 * l + 1)",
							ByArith(notReal, inside, degree, PairIndex.At(s, t, i)))
						bounded := d.Conjuncts(
							pair,
							"l < t",
							"i is one of the pair's two indices")
						embedding := d.Have(
							"p(s + l) is a place, hence an embedding",
							"p(s + l) ∈ nf_embeddings(K)",
							By(bounded[0], complexPlaces.At(l), realEmbedding))
						parts := d.Conjuncts(
							GroupPremises(embedding, combination.At(d.TermAs[place]("p(s + l)"))),
							"the real part of p(s + l, x) is the combination",
							"and so is its imaginary part")
						d.Show(
							"each coordinate is the combination, the factor ±2 drawn out of the sum",
							GroupPremises(bounded[1]).SplitDisj(
								LeftHolds(
									"i = s + 2l reads the real part",
									Given(func(e *Argument, at Fact) {
										regroup := e.Have(
											"2 times each term",
											"∀j:num. "+
												"    &2 * (re(p(s + l, b(j))) * real_of_int(k(j))) = &2 * re(p(s + l, b(j))) * real_of_int(k(j))",
											e.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
										e.Show(
											"F reads re p(x) and G twice it",
											at.Rw(),
											Simp(Fwd(pairCoordinates)),
											ByArith(
												parts[0],
												real_sum.ScalarLeft.At(
													e.TermAs[Real]("&2"),
													e.TermAs[Fun[Nat, Real]]("λj:num. re(p(s + l, b(j))) * real_of_int(k(j))"),
													sums),
												regroup,
												real_sum.CongruenceEverywhere.At(
													sums,
													e.TermAs[Fun[Nat, Real]]("λj:num. &2 * (re(p(s + l, b(j))) * real_of_int(k(j)))"),
													e.TermAs[Fun[Nat, Real]]("λj:num. &2 * re(p(s + l, b(j))) * real_of_int(k(j))"))))
									})),
								RightHolds(
									"i = s + 2l + 1 reads the imaginary part",
									Given(func(e *Argument, at Fact) {
										regroup := e.Have(
											"−2 times each term",
											"∀j:num. "+
												"    -&2 * (im(p(s + l, b(j))) * real_of_int(k(j))) = "+
												"    -(&2 * im(p(s + l, b(j)))) * real_of_int(k(j))",
											e.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
										e.Show(
											"F reads im p(x) and G minus twice it",
											at.Rw(),
											Simp(Fwd(pairCoordinates)),
											ByArith(
												parts[1],
												real_sum.ScalarLeft.At(
													e.TermAs[Real]("-&2"),
													e.TermAs[Fun[Nat, Real]]("λj:num. im(p(s + l, b(j))) * real_of_int(k(j))"),
													sums),
												regroup,
												real_sum.CongruenceEverywhere.At(
													sums,
													e.TermAs[Fun[Nat, Real]]("λj:num. -&2 * (im(p(s + l, b(j))) * real_of_int(k(j)))"),
													e.TermAs[Fun[Nat, Real]]("λj:num. -(&2 * im(p(s + l, b(j)))) * real_of_int(k(j))"))))
									}))))
					})
			}))

		injective := func(label, coordinate, realLabel, pairLabel string, realFact, pairFact Fact) Fact {
			return a.Have(
				label,
				Statement{
					Binders: "∀x y:complex.",
					Hypotheses: []string{
						"x ∈ K.carrier",
						"y ∈ K.carrier",
						coordinate,
					},
					Conclusion: "x = y",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Complex]("x")
					y := c.FixAs[Complex]("y")
					parts := c.Conjuncts(
						c.Assume(),
						"x lies in K",
						"y lies in K",
						"the coordinates agree")
					c.Cases(c.Term("0 < s"))
					c.When(
						realLabel,
						func(d *Argument, someReal Fact) {
							zero := d.TermAs[Nat]("0")
							d.Show(
								"p(0) takes the same real value at x and y, and is one-to-one",
								By(
									parts[0],
									parts[1],
									someReal,
									positive,
									parts[2].At(zero),
									realFact,
									realValues.At(zero, x),
									realValues.At(zero, y),
									realPlaces.At(zero),
									complex_field.ComplexEq.At(d.TermAs[Complex]("p(0, x)"), d.TermAs[Complex]("p(0, y)")),
									injectivePlace.At(d.TermAs[place]("p(0)")),
									functions.InjectiveOnDef))
						})
					c.Otherwise(
						pairLabel,
						func(d *Argument, noReal Fact) {
							bounds := d.Have(
								"so s = 0 and the first pair sits at 0 and 1, below n",
								"s = 0 ∧ 0 < t ∧ 0 < nf_degree(K) ∧ 1 < nf_degree(K)",
								ByArith(noReal, positive, degree))
							zero := d.TermAs[Nat]("0")
							parts0 := d.Have(
								"p(0) is the place s = 0 of the first pair, and it reads x and y alike",
								"p(0) ∈ nf_arch(K) ∧ re(p(0, x)) = re(p(0, y)) ∧ im(p(0, x)) = im(p(0, y))",
								ByArith(
									bounds,
									complexPlaces.At(zero),
									parts[2].At(zero),
									parts[2].At(d.TermAs[Nat]("1")),
									pairFact.At(zero, x),
									pairFact.At(zero, y)))
							d.Show(
								"p(0) takes the same value at x and y, and is one-to-one",
								By(
									parts[0],
									parts[1],
									parts0,
									complex_field.ComplexEq.At(d.TermAs[Complex]("p(0, x)"), d.TermAs[Complex]("p(0, y)")),
									injectivePlace.At(d.TermAs[place]("p(0)")),
									functions.InjectiveOnDef))
						})
				}))
		}
		injectiveF := injective(
			"φ is one-to-one on K",
			"∀j:num. j < nf_degree(K) ⇒ COND(j < nf_degree(K), "+
				"F(j, x), &0) = COND(j < nf_degree(K), F(j, y), &0)",
			"with a real place p(0), its coordinate is its value",
			"with none, the coordinates of the complex place p(0) are its real and imaginary parts",
			realF,
			pairF)
		injectiveG := injective(
			"ψ is one-to-one on K",
			"∀j:num. j < nf_degree(K) ⇒ COND(j < nf_degree(K), "+
				"G(j, x), &0) = COND(j < nf_degree(K), G(j, y), &0)",
			"with a real place p(0), its coordinate is its value",
			"with none, the coordinates of the complex place p(0) are twice its real and imaginary parts",
			realCoordinates,
			pairCoordinates)
		vanish := a.Have(
			"φ and ψ vanish beyond n",
			Statement{
				Binders: "∀x:complex. ∀j:num.",
				Hypotheses: []string{
					"nf_degree(K) ≤ j",
				},
				Conclusion: "COND(j < nf_degree(K), F(j, x), &0) = &0 ∧ COND(j < nf_degree(K), G(j, x), &0) = &0",
			},
			Derive(func(c *Argument) {
				c.FixAs[Complex]("x")
				c.FixAs[Nat]("j")
				beyond := c.Assume()
				c.Show(
					"the index is not below n",
					ByArith(beyond))
			}))

		weights := a.Have(
			"the weights multiply to 2^t",
			"Π_{j<nf_degree(K)} w(j) = &2 ^ t",
			Derive(func(c *Argument) {
				realWeights := c.Have(
					"the real places have weight 1",
					"Π_{i<s} w(i) = &1",
					By(wParts[0], real_product.EqOne.At(below("{i:num | i < s}"), w)))
				pairWeights := c.Have(
					"each pair has weights √2·√2 = 2",
					"Π_{l<t} (w(s + 2 * l) * w(s + 2 * l + 1)) = &2 ^ t",
					By(
						wParts[1],
						sqrtTwo[2],
						real_product.Congruence.At(
							below("{l:num | l < t}"),
							c.TermAs[Fun[Nat, Real]]("λl:num. w(s + 2 * l) * w(s + 2 * l + 1)"),
							c.TermAs[Fun[Nat, Real]]("λl:num. &2")),
						real_product.ProductConst.At(below("{l:num | l < t}"), c.TermAs[Real]("&2")),
						num_segment.FiniteBelowStrict.At(t),
						num_segment.CardBelowStrict.At(t)))
				c.Show(
					"along the interleaved list",
					degree.Rw(),
					ByArith(realWeights, pairWeights, real_product.InterleavedProduct.At(s, t, w)))
			}))
		_, listed := a.UnpackAs[Fun2[Nat, Complex, Complex]](
			GroupPremises(
				realPlaces, complexPlaces, covered, realF, pairF, RealCoordinatesDeterminant.At(K, s, t, p, F)),
			"u")
		listing2 := a.Conjuncts(
			listed,
			"u lists the embeddings",
			"|det(u_i(b_j))| = 2^t |det(F_i(b_j))| for every b")
		volume := a.Have(
			"so |det(u_i(b_j))| is |det(φ_i(b_j))| times the product of the weights",
			"image(u, {i:num | i < nf_degree(K)}) = nf_embeddings(K) ∧ "+
				"(∀b:(num → complex). "+
				"    |determinant(complex_ring, nf_degree(K), λi j:num. u(i, b(j)))| = "+
				"    |determinant(real_ring, nf_degree(K), λi j:num. COND(i < nf_degree(K), F(i, b(j)), &0))| * "+
				"    Π_{j<nf_degree(K)} w(j))",
			Derive(func(c *Argument) {
				images := c.Have(
					"u lists the n embeddings",
					"image(u, {i:num | i < nf_degree(K)}) = nf_embeddings(K)",
					By(degree, listing2[0]))
				each := c.Have(
					"for each family b",
					"∀b:(num → complex). "+
						"    |determinant(complex_ring, nf_degree(K), λi j:num. u(i, b(j)))| = "+
						"    |determinant(real_ring, nf_degree(K), λi j:num. COND(i < nf_degree(K), F(i, b(j)), &0))| * "+
						"    Π_{j<nf_degree(K)} w(j)",
					Derive(func(d *Argument) {
						b := d.FixAs[Fun[Nat, Complex]]("b")
						agree := d.Have(
							"cut off beyond n, the coordinate matrix is unchanged in the square",
							"determinant(real_ring, nf_degree(K), λi j:num. COND(i < nf_degree(K), F(i, b(j)), &0)) = "+
								"determinant(real_ring, nf_degree(K), λi j:num. F(i, b(j)))",
							By(
								determinant.DeterminantSquareAgree.At(
									d.TermAs[RingOps[Real]]("real_ring"),
									n,
									d.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. COND(i < nf_degree(K), F(i, b(j)), &0)"),
									d.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. F(i, b(j))"))))
						d.Show(
							"2^t |det F| is |det φ| times the weights",
							agree.Rw(),
							weights.Rw(),
							degree.Rw(),
							ByArith(listing2[1].At(b)))
					}))
				c.Show(
					"both",
					By(images, each))
			}))

		a.Take(q)
		a.Take(w)
		a.Take(
			a.TermAs[Fun2[Complex, Nat, Real]]("λx:complex. λj:num. COND(j < nf_degree(K), F(j, x), &0)"))
		a.Take(
			a.TermAs[Fun2[Complex, Nat, Real]]("λx:complex. λj:num. COND(j < nf_degree(K), G(j, x), &0)"))
		a.Show(
			"these coordinates have the properties",
			By(placed, productFormula, trace, thetaF, thetaG, linear, injectiveF, injectiveG, vanish, volume))
	}),
})}
