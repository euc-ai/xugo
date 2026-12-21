// ideal_theta.go — the theta series of a fractional ideal and of its trace
// dual.

package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// ThetaLatticeSum — a set Λ carried one-to-one onto a set L of real vectors by
// coordinates χ, in which the weighted squared moduli at the places scaled by
// t are a form E, has as theta series the series of exp(−πE) over L: the
// series over Λ is the series over L reindexed by χ, term by term.
var ThetaLatticeSum = thetaLatticeSumThm{family.Add(registry.ProofEntry{
	Name: "ThetaLatticeSum",
	Key:  "prop_783aaaa0a14b6ce0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀Λ:set(complex). " +
			"∀t:((complex → complex) → real). " +
			"∀L:set(num → real). " +
			"∀χ:(complex → num → real). " +
			"∀E:((num → real) → real).",
		Hypotheses: []string{
			"injective_on(Λ, χ)",
			"image(χ, Λ) = L",
			"∀x:complex. x ∈ Λ ⇒ Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2 = E(χ(x))",
		},
		Conclusion: "nf_theta(K, Λ, t) = unordered_complex_sum(L, «gauss»)",
		Abbrev: Abbrev{
			{Name: "gauss", Text: "λy:(num → real). complex_of_real(exp(-π * E(y)))"},
			{Name: "term", Text: "λx:complex. " +
				"    complex_of_real(exp(-π * Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		Λ *Expr[Set[Complex]],
		t *Expr[Fun[Fun[Complex, Complex], Real]],
		L *Expr[Set[Fun[Nat, Real]]],
		χ *Expr[Fun2[Complex, Nat, Real]],
		E *Expr[Fun[Fun[Nat, Real], Real]],
		injective, onto, moduli Fact,
	) {
		gauss := a.TermAs[Fun[Fun[Nat, Real], Complex]]("«gauss»")
		term := a.TermAs[Fun[Complex, Complex]]("«term»")
		composite := a.TermAs[Fun[Complex, Complex]]("«gauss» ∘ χ")
		agree := a.Have(
			"read through χ the terms over L are the theta terms",
			"∀x:complex. x ∈ Λ ⇒ («gauss» ∘ χ)(x) = «term»(x)",
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				inside := c.Assume()
				c.Show(
					"the exponents agree",
					Simp(Fwd(functions.ComposeApply)),
					By(inside, moduli.At(x)))
			}))
		sums := a.Have(
			"the series over L and the theta series sum to the same values",
			"∀z:complex. unordered_complex_sums(L, «gauss», z) ⇔ unordered_complex_sums(Λ, «term», z)",
			Derive(func(c *Argument) {
				z := c.FixAs[Complex]("z")
				reindexed := c.Have(
					"reindex L by χ",
					"unordered_complex_sums(L, «gauss», z) ⇔ unordered_complex_sums(Λ, «gauss» ∘ χ, z)",
					By(injective, onto, unordered_sum.SumReindex.At(Λ, L, χ, gauss, z)))
				c.Iff()
				c.Forward(
					"the reindexed series has the theta terms on Λ",
					func(d *Argument, summed Fact) {
						d.Show(
							"so it sums as the theta series",
							By(summed, reindexed, agree, unordered_sum.SumsEqOn.At(Λ, composite, term, z)))
					})
				c.Backward(
					"and conversely",
					func(d *Argument, summed Fact) {
						d.Show(
							"the theta series has the reindexed terms on Λ",
							By(summed, reindexed, agree, unordered_sum.SumsEqOn.At(Λ, term, composite, z)))
					})
			}))
		a.Show(
			"so the chosen sums agree",
			Simp(Fwd(NfThetaDef), Fwd(unordered_sum.SumDef)),
			Simp(Fwd(sums)),
			Refl())
	}),
})}

// IdealBasisLattice — let J be an invertible fractional ideal of the host
// number field with an integer basis e in J and a dual basis f in its trace
// dual, and let α, β be real coordinates on K whose dot product is the trace,
// α one-to-one on K, linear on integer combinations and vanishing beyond the
// degree. Then α carries J one-to-one onto the lattice of the matrix M with
// the columns α(e_j), and the theta series of J is the Gaussian series over
// that lattice. A point x of J is M applied to its traces Tr(x f_j), which are
// integers since f_j lies in the trace dual, and every integer combination of
// e lies in J; so lattice_poisson.IntegralCoordinatesLattice puts α(J) onto the lattice, and
// ThetaLatticeSum reindexes the series.
var IdealBasisLattice = idealBasisLatticeThm{family.Add(registry.ProofEntry{
	Name: "IdealBasisLattice",
	Key:  "prop_28eaa1f2391cf159",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀J:set(complex). " +
			"∀e f:(num → complex). " +
			"∀α β:(complex → num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, J)",
			"∀j:num. j < nf_degree(K) ⇒ e(j) ∈ J ∧ f(j) ∈ «dual»(J)",
			"∀i l:num. " +
				"    i < nf_degree(K) ∧ l < nf_degree(K) ⇒ " +
				"    poisson_dot(nf_degree(K), λj:num. α(e(j), i), λj:num. β(f(j), l)) = COND(i = l, &1, &0)",
			"∀x y:complex. " +
				"    x ∈ K.carrier ∧ y ∈ K.carrier ⇒ " +
				"    field_trace(K, rational_image(K), x * y) = &poisson_dot(nf_degree(K), α(x), β(y))",
			"∀x:complex. ∀b:(num → complex). ∀k:(num → int). ∀m:num. " +
				"    (∀u:(complex → complex). " +
				"        u ∈ nf_embeddings(K) ⇒ " +
				"        re(u(x)) = Σ_{j<m} re(u(b(j))) * real_of_int(k(j)) ∧ " +
				"        im(u(x)) = Σ_{j<m} im(u(b(j))) * real_of_int(k(j))) ⇒ " +
				"    ∀i:num. i < nf_degree(K) ⇒ α(x, i) = Σ_{j<m} α(b(j), i) * real_of_int(k(j))",
			"∀x y:complex. " +
				"    x ∈ K.carrier ∧ y ∈ K.carrier ∧ (∀j:num. j < nf_degree(K) ⇒ α(x, j) = α(y, j)) ⇒ x = y",
			"∀x:complex. ∀j:num. nf_degree(K) ≤ j ⇒ α(x, j) = &0",
		},
		Conclusion: "injective_on(J, α) ∧ " +
			"image(α, J) = poisson_lattice(nf_degree(K), «M») ∧ " +
			"(∀t:((complex → complex) → real). ∀E:((num → real) → real). " +
			"    (∀x:complex. x ∈ J ⇒ Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2 = E(α(x))) ⇒ " +
			"    nf_theta(K, J, t) = " +
			"    unordered_complex_sum(poisson_lattice(nf_degree(K), «M»), " +
			"        λy:(num → real). complex_of_real(exp(-π * E(y)))))",
		Abbrev: Abbrev{
			{Name: "M", Text: "λi j:num. α(e(j), i)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		J *Expr[Set[Complex]],
		e, f *Expr[Fun[Nat, Complex]],
		α, β *Expr[Fun2[Complex, Nat, Real]],
		host, invertibleJ, members, rows, trace, linear, injective, vanish Fact,
	) {
		n := a.TermAs[Nat]("nf_degree(K)")
		below := a.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}")
		ops := GroupPremises(host, number_field_places.HostOperations.At(K))
		dualInvertible := a.Conjuncts(
			GroupPremises(host, invertibleJ, number_field_lattice.TraceIdealDual.At(K, J)),
			"the trace dual of J is invertible",
			"it is 𝒪*·J⁻¹",
			"dualizing twice gives J",
			"duality respects ideal classes")[0]
		integersO := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		inJ := a.Have(
			"the basis e lies in J",
			"∀j:num. j < nf_degree(K) ⇒ e(j) ∈ J",
			By(members))

		integral := a.Have(
			"a point of J is M applied to its traces against f, which are integers",
			Statement{
				Binders: "∀x:complex. ∀j:num.",
				Hypotheses: []string{
					"x ∈ J",
					"j < nf_degree(K)",
				},
				Conclusion: "∃z:int. Σ_{l<nf_degree(K)} β(f(j), l) * α(x, l) = real_of_int(z)",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				j := c.FixAs[Nat]("j")
				parts := c.Conjuncts(
					c.Assume(),
					"x lies in J",
					"j < n")
				dualMember := GroupPremises(parts[1], members.At(j))
				integer := c.Have(
					"f_j lies in the trace dual of J, so Tr(f_j x) is an integer",
					"field_trace(K, rational_image(K), K.mul(f(j), x)) ∈ integer_image(field_ring(K))",
					BySets(parts[0], dualMember, trace_dual.TraceDualDef))
				z, value := c.UnpackAs[Int](
					c.Simplified(integer, Fwd(characteristic_zero.IntegerImageDef), Fwd(set_basic.InImage)),
					"z")
				c.Take(z)
				dot := c.Have(
					"Tr(x f_j) is the dot product α(x)·β(f_j)",
					"complex_of_real(poisson_dot(nf_degree(K), α(x), β(f(j)))) = complex_of_real(real_of_int(z))",
					By(
						value,
						ops,
						c.Have(
							"x and f_j lie in K",
							"x ∈ K.carrier ∧ f(j) ∈ K.carrier",
							BySets(
								parts[0],
								dualMember,
								invertibleJ,
								dualInvertible,
								fractional_ideal.InvertibleFractionalInField.At(K, integersO, J),
								fractional_ideal.InvertibleFractionalInField.At(
									K, integersO, c.TermAs[Set[Complex]]("«dual»(J)")))),
						trace.At(x, c.TermAs[Complex]("f(j)")),
						c.Have(
							"f_j x = x f_j",
							"f(j) * x = x * f(j)",
							ByArith())))
				c.Show(
					"the dot product is the integer z",
					ByArith(
						complex_field.OfRealInjective.At(
							c.TermAs[Real]("poisson_dot(nf_degree(K), α(x), β(f(j)))"), c.TermAs[Real]("real_of_int(z)")),
						dot,
						lattice_poisson.PoissonDotDef.At(
							n, c.TermAs[Fun[Nat, Real]]("α(x)"), c.TermAs[Fun[Nat, Real]]("β(f(j))")),
						real_sum.CongruenceEverywhere.At(
							below,
							c.TermAs[Fun[Nat, Real]]("λl:num. β(f(j), l) * α(x, l)"),
							c.TermAs[Fun[Nat, Real]]("λl:num. α(x, l) * β(f(j), l)")),
						c.Have(
							"each term commutes",
							"∀l:num. β(f(j), l) * α(x, l) = α(x, l) * β(f(j), l)",
							c.ForEach(func(l *Expr[Nat]) Action { return ByArith() }))))
			}))
		attained := a.Have(
			"every integer combination of e lies in J, read by α as the combination of the columns of M",
			"∀k:(num → int). ∃x:complex. "+
				"    x ∈ J ∧ "+
				"    (∀i:num. i < nf_degree(K) ⇒ α(x, i) = Σ_{j<nf_degree(K)} α(e(j), i) * real_of_int(k(j)))",
			Derive(func(c *Argument) {
				k := c.FixAs[Fun[Nat, Int]]("k")
				x, combination := c.UnpackAs[Complex](
					GroupPremises(host, invertibleJ, inJ, number_field_lattice.IdealCombination.At(K, J, e, k, n)), "x")
				parts := c.Conjuncts(
					combination,
					"x = Σ k_j e_j lies in J",
					"every embedding reads x as the combination")
				c.Take(x)
				c.Show(
					"α reads the combination",
					By(parts[0], GroupPremises(parts[1], linear.At(x, e, k, n))))
			}))
		lattice := a.Have(
			"so α carries J onto the lattice of M",
			"image(α, J) = poisson_lattice(nf_degree(K), «M»)",
			By(
				a.Simplified(rows, Fwd(lattice_poisson.PoissonDotDef)),
				integral,
				attained,
				vanish,
				a.Simplified(
					lattice_poisson.IntegralCoordinatesLattice.At(
						n,
						a.TermAs[Fun2[Nat, Nat, Real]]("«M»"),
						a.TermAs[Fun2[Nat, Nat, Real]]("λj l:num. β(f(j), l)"),
						J,
						α),
					Fwd(lattice_poisson.PoissonDotDef))))
		injectiveOn := a.Have(
			"α is one-to-one on J",
			"injective_on(J, α)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				y := c.FixAs[Complex]("y")
				parts := c.Conjuncts(
					c.Assume(),
					"x lies in J",
					"y lies in J",
					"α(x) = α(y)")
				c.Show(
					"α is one-to-one on K, which contains J",
					By(
						Normalized,
						c.Have(
							"x and y lie in K",
							"x ∈ K.carrier ∧ y ∈ K.carrier",
							BySets(
								parts[0],
								parts[1],
								invertibleJ,
								fractional_ideal.InvertibleFractionalInField.At(K, integersO, J))),
						parts[2],
						injective.At(x, y)))
			}))
		theta := a.Have(
			"so the theta series of J is the series over the lattice reindexed by α",
			Statement{
				Binders: "∀t:((complex → complex) → real). ∀E:((num → real) → real).",
				Hypotheses: []string{
					"∀x:complex. x ∈ J ⇒ Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2 = E(α(x))",
				},
				Conclusion: "nf_theta(K, J, t) = " +
					"unordered_complex_sum(poisson_lattice(nf_degree(K), «M»), " +
					"    λy:(num → real). complex_of_real(exp(-π * E(y))))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[Fun[Fun[Complex, Complex], Real]]("t")
				E := c.FixAs[Fun[Fun[Nat, Real], Real]]("E")
				moduli := c.Assume()
				c.Show(
					"reindex the series of J by α",
					By(
						injectiveOn,
						lattice,
						moduli,
						ThetaLatticeSum.At(
							K, J, t, c.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(nf_degree(K), «M»)"), α, E)))
			}))
		a.Show(
			"α is one-to-one on J, carries it onto the lattice, and reindexes its theta series",
			By(injectiveOn, lattice, theta))
	}),
})}

// IdealCoordinates — an invertible fractional ideal I of the host number
// field and its trace dual are, in real coordinates, the lattice of a matrix
// M and the lattice of the dual matrix N, the coordinates sitting at places
// q(j) with weights w(j) ≥ 1, so that |det M|·Π w is the covolume of I, a
// product over the places with multiplicities is a product over the
// coordinates, and the theta series of I and of its dual are the theta series
// of the two lattices, at the widths w_j t(q_j) and t(q_j)/w_j. Take the
// Minkowski coordinates φ, ψ, an integer basis b of I and its trace-dual
// basis d; M has the columns φ(b_j) and N the columns ψ(d_j). The trace form
// being the dot product of φ and ψ, the columns of M and N are dual, hence so
// are their rows; IdealBasisLattice, at I with the bases b, d and at the dual
// of I with the bases d, b, gives the two series.
var IdealCoordinates = idealCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "IdealCoordinates",
	Key:  "prop_11614a34ac74cca",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "∃n:num. ∃M N:(num → num → real). ∃q:(num → complex → complex). ∃w:(num → real). " +
			"    determinant(real_ring, n, M) ≠ &0 ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)) ∧ " +
			"    (∀j:num. j < n ⇒ q(j) ∈ nf_arch(K) ∧ &1 ≤ w(j)) ∧ " +
			"    |determinant(real_ring, n, M)| * Π_{j<n} w(j) = nf_volume(K, I) ∧ " +
			"    (∀t:((complex → complex) → real). Π_{u∈nf_arch(K)} t(u) ^ nf_mult(u) = Π_{j<n} t(q(j))) ∧ " +
			"    (∀t:((complex → complex) → real). " +
			"        nf_theta(K, I, t) = lattice_theta(n, M, λj:num. w(j) * t(q(j)))) ∧ " +
			"    (∀t:((complex → complex) → real). " +
			"        nf_theta(K, «dual»(I), t) = lattice_theta(n, N, λj:num. t(q(j)) / w(j)))",
		Abbrev: Abbrev{
			{Name: "ℤ", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "V", Text: "regular_module(field_ring(K))"},
			{Name: "M", Text: "λi j:num. φ(b(j), i)"},
			{Name: "N", Text: "λi j:num. ψ(d(j), i)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], host, invertibleI Fact) {
		type place = Fun[Complex, Complex]
		q, w, φ, ψ, minkowski := a.Unpack4As[Fun2[Nat, Complex, Complex], Fun[Nat, Real], Fun2[Complex, Nat, Real], Fun2[Complex, Nat, Real]](
			GroupPremises(host, number_field_lattice.MinkowskiCoordinates.At(K)), "q", "w", "φ", "ψ")
		coordinates := a.Conjuncts(
			minkowski,
			"each coordinate sits at a place, with weight at least 1",
			"a product over the places is a product over the coordinates",
			"the trace form is the dot product of φ and ψ",
			"the weighted squared moduli are Σ (w_j t(q_j) φ_j)²",
			"and Σ (t(q_j) ψ_j / w_j)²",
			"φ and ψ read integer combinations as combinations of coordinates",
			"φ is one-to-one on K",
			"ψ is one-to-one on K",
			"φ and ψ vanish beyond n",
			"the coordinate determinant against a list of the embeddings")
		placed, products, trace, thetaφ, thetaψ, linear, injectiveφ, injectiveψ, vanish, volumes :=
			coordinates[0], coordinates[1], coordinates[2], coordinates[3], coordinates[4],
			coordinates[5], coordinates[6], coordinates[7], coordinates[8], coordinates[9]
		n := a.TermAs[Nat]("nf_degree(K)")
		ops := GroupPremises(host, number_field_places.HostOperations.At(K))
		dual := a.TermAs[Set[Complex]]("«dual»(I)")

		lattice := a.Conjuncts(
			GroupPremises(host, invertibleI, number_field_lattice.MinkowskiLattice.At(K, I)),
			"I has positive covolume",
			"the covolumes of I and of its dual multiply to 1",
			"I has an integer basis whose embedding matrices have |det| the covolume")
		b, basis := a.UnpackAs[Fun[Nat, Complex]](lattice[2], "b")
		basisParts := a.Conjuncts(
			basis,
			"b is an integer basis of I",
			"for every list u of the embeddings, |det(u_i(b_j))| is the covolume of I")
		d, dualBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(host, invertibleI, basisParts[0], number_field_lattice.IdealDualBasis.At(K, I, b)),
			"d")
		dualParts := a.Conjuncts(
			dualBasis,
			"d lies in the trace dual of I",
			"Tr(b_i d_j) is 1 when i = j and 0 otherwise")
		duality := a.Conjuncts(
			GroupPremises(host, invertibleI, number_field_lattice.TraceIdealDual.At(K, I)),
			"the trace dual of I is invertible",
			"it is 𝒪*·I⁻¹",
			"dualizing twice gives I",
			"duality respects ideal classes")
		dualInvertible, twice := duality[0], duality[2]

		integersO := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		inI := a.Have(
			"the basis lies in I",
			"∀j:num. j < nf_degree(K) ⇒ b(j) ∈ I",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				c.Show(
					"a basis of I as a module lies in its carrier, which is I",
					By(
						inside,
						basisParts[0],
						linear_independence.IndexedBasisInCarrier.At(
							c.TermAs[module_record.RingOps[Complex]]("«ℤ»"),
							c.TermAs[module_record.ModuleOps[Complex, Complex]]("restrict_module(«V», I)"),
							n,
							b,
							j),
						module_record.RestrictModuleFields.At(
							c.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»"), I)))
			}))
		inK := a.Have(
			"the basis and its trace dual lie in K",
			"∀j:num. j < nf_degree(K) ⇒ b(j) ∈ K.carrier ∧ d(j) ∈ K.carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				c.Show(
					"I and its dual lie in K",
					BySets(
						inside,
						inI.At(j),
						dualParts[0].At(j),
						invertibleI,
						dualInvertible,
						fractional_ideal.InvertibleFractionalInField.At(K, integersO, I),
						fractional_ideal.InvertibleFractionalInField.At(K, integersO, dual)))
			}))

		columns := a.Have(
			"the trace form makes the columns φ(b_k) and ψ(d_l) dual",
			Statement{
				Binders: "∀k l:num.",
				Hypotheses: []string{
					"k < nf_degree(K)",
					"l < nf_degree(K)",
				},
				Conclusion: "Σ_{j<nf_degree(K)} φ(b(k), j) * ψ(d(l), j) = COND(k = l, &1, &0)",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				l := c.FixAs[Nat]("l")
				bounds := c.Assume()
				sum := c.TermAs[Real]("Σ_{j<nf_degree(K)} φ(b(k), j) * ψ(d(l), j)")
				pairing := c.Have(
					"Tr(b_k d_l) is the dot product, and also 1 or 0",
					"complex_of_real(Σ_{j<nf_degree(K)} φ(b(k), j) * ψ(d(l), j)) = COND(k = l, K.one, K.zero)",
					By(
						bounds,
						inK.At(k),
						inK.At(l),
						trace.At(c.TermAs[Complex]("b(k)"), c.TermAs[Complex]("d(l)")),
						dualParts[1].At(k, l)))
				c.Cases(c.Term("k = l"))
				c.When(
					"the diagonal",
					func(e *Argument, same Fact) {
						e.Show(
							"the real number whose image is 1 is 1",
							By(same, pairing, ops, complex_field.OfRealInjective.At(sum, e.TermAs[Real]("&1"))))
					})
				c.Otherwise(
					"off the diagonal",
					func(e *Argument, different Fact) {
						e.Show(
							"the real number whose image is 0 is 0",
							By(different, pairing, ops, complex_field.OfRealInjective.At(sum, e.TermAs[Real]("&0"))))
					})
			}))

		M := a.TermAs[Fun2[Nat, Nat, Real]]("«M»")
		transposed := a.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. φ(b(i), j)")
		cut := a.TermAs[Fun2[Nat, Nat, Real]](
			"λi j:num. COND(i < nf_degree(K) ∧ j < nf_degree(K), φ(b(j), i), &0)")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		volume := a.Have(
			"|det M|·Π w is the covolume of I",
			"|determinant(real_ring, nf_degree(K), «M»)| * Π_{j<nf_degree(K)} w(j) = nf_volume(K, I)",
			Derive(func(c *Argument) {
				u, listing := c.UnpackAs[Fun2[Nat, Complex, Complex]](volumes, "u")
				listed := c.Conjuncts(
					listing,
					"u lists the embeddings",
					"|det(u_i(b_j))| is |det(φ_i(b_j))| times the weights")
				c.Show(
					"both are |det(u_i(b_j))|",
					By(listed[0], listed[1].At(b), basisParts[1].At(u)))
			}))
		nonsingular := a.Have(
			"so det M ≠ 0, the covolume being positive",
			"determinant(real_ring, nf_degree(K), «M») ≠ &0",
			ByArith(volume, lattice[0]))
		// The transpose law is stated for a matrix over the ring, which is zero
		// outside its n × n block: M is cut to that block, where it agrees with M.
		square := a.Have(
			"M cut to n × n is a real matrix",
			"matrix_over(real_ring, "+
				"    nf_degree(K), "+
				"    λi j:num. COND(i < nf_degree(K) ∧ j < nf_degree(K), φ(b(j), i), &0))",
			Simp(Fwd(matrix.MatrixOverEntries.Read(real_ring.CommRingOn)), Fwd(real_ring.RealRingDef)),
			By(set_basic.InUniv, nat_order.NotLessThan))
		transposedNonsingular := a.Have(
			"M and its transpose have one determinant, so det Mᵀ ≠ 0",
			"determinant(real_ring, nf_degree(K), λi j:num. φ(b(i), j)) ≠ &0",
			By(
				nonsingular,
				square,
				determinant.DeterminantTranspose.Read(real_ring.CommRingOn).At(n, cut),
				determinant.DeterminantSquareAgree.At(realRing, n, cut, M),
				determinant.DeterminantSquareAgree.At(
					realRing,
					n,
					a.TermAs[Fun2[Nat, Nat, Real]](
						"transpose(λi j:num. COND(i < nf_degree(K) ∧ j < nf_degree(K), φ(b(j), i), &0))"),
					transposed),
				matrix.TransposeDef))
		rows := a.Have(
			"the columns being dual, so are the rows of M and N",
			Statement{
				Binders: "∀i l:num.",
				Hypotheses: []string{
					"i < nf_degree(K)",
					"l < nf_degree(K)",
				},
				Conclusion: "poisson_dot(nf_degree(K), λj:num. φ(b(j), i), λj:num. ψ(d(j), l)) = " +
					"COND(i = l, &1, &0)",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				l := c.FixAs[Nat]("l")
				bounds := c.Conjuncts(
					c.Assume(),
					"i < n",
					"l < n")
				c.Show(
					"an invertible matrix whose columns are dual to another's has its rows dual to the other's too",
					By(
						bounds[0],
						bounds[1],
						columns,
						transposedNonsingular,
						determinant.DualColumns.At(
							n, transposed, c.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. ψ(d(i), j)"), i, l),
						lattice_poisson.PoissonDotDef.At(
							n,
							c.TermAs[Fun[Nat, Real]]("λj:num. φ(b(j), i)"),
							c.TermAs[Fun[Nat, Real]]("λj:num. ψ(d(j), l)"))))
			}))
		dualRows := a.Have(
			"the rows of N and M are dual",
			Statement{
				Binders: "∀i l:num.",
				Hypotheses: []string{
					"i < nf_degree(K)",
					"l < nf_degree(K)",
				},
				Conclusion: "poisson_dot(nf_degree(K), λj:num. ψ(d(j), i), λj:num. φ(b(j), l)) = " +
					"COND(i = l, &1, &0)",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				l := c.FixAs[Nat]("l")
				inside := c.Assume()
				c.Show(
					"the form is symmetric",
					ByArith(
						inside,
						rows.At(l, i),
						lattice_poisson.PoissonDotComm.At(
							n, c.TermAs[Fun[Nat, Real]]("λj:num. φ(b(j), l)"), c.TermAs[Fun[Nat, Real]]("λj:num. ψ(d(j), i)"))))
			}))
		traceForm := a.Have(
			"the trace form is the dot product of φ and ψ",
			Statement{
				Binders: "∀x y:complex.",
				Hypotheses: []string{
					"x ∈ K.carrier",
					"y ∈ K.carrier",
				},
				Conclusion: "field_trace(K, rational_image(K), x * y) = &poisson_dot(nf_degree(K), φ(x), ψ(y))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				y := c.FixAs[Complex]("y")
				inside := c.Assume()
				c.Show(
					"the dot product is the sum",
					By(
						inside,
						trace.At(x, y),
						lattice_poisson.PoissonDotDef.At(
							n, c.TermAs[Fun[Nat, Real]]("φ(x)"), c.TermAs[Fun[Nat, Real]]("ψ(y)"))))
			}))

		linearφ := a.Have(
			"φ reads integer combinations as combinations of coordinates",
			Statement{
				Binders: "∀x:complex. ∀c:(num → complex). ∀k:(num → int). ∀m:num.",
				Hypotheses: []string{
					"∀u:(complex → complex). " +
						"    u ∈ nf_embeddings(K) ⇒ " +
						"    re(u(x)) = Σ_{j<m} re(u(c(j))) * real_of_int(k(j)) ∧ " +
						"    im(u(x)) = Σ_{j<m} im(u(c(j))) * real_of_int(k(j))",
				},
				Conclusion: "∀i:num. i < nf_degree(K) ⇒ φ(x, i) = Σ_{j<m} φ(c(j), i) * real_of_int(k(j))",
			},
			By(linear))
		linearψ := a.Have(
			"and so does ψ",
			Statement{
				Binders: "∀x:complex. ∀c:(num → complex). ∀k:(num → int). ∀m:num.",
				Hypotheses: []string{
					"∀u:(complex → complex). " +
						"    u ∈ nf_embeddings(K) ⇒ " +
						"    re(u(x)) = Σ_{j<m} re(u(c(j))) * real_of_int(k(j)) ∧ " +
						"    im(u(x)) = Σ_{j<m} im(u(c(j))) * real_of_int(k(j))",
				},
				Conclusion: "∀i:num. i < nf_degree(K) ⇒ ψ(x, i) = Σ_{j<m} ψ(c(j), i) * real_of_int(k(j))",
			},
			By(linear))
		ofI := a.Conjuncts(
			GroupPremises(
				host,
				invertibleI,
				a.Have(
					"b lies in I and d in its dual",
					"∀j:num. j < nf_degree(K) ⇒ b(j) ∈ I ∧ d(j) ∈ «dual»(I)",
					By(inI, dualParts[0])),
				rows,
				traceForm,
				linearφ,
				injectiveφ,
				a.Have(
					"φ vanishes beyond n",
					"∀x:complex. ∀j:num. nf_degree(K) ≤ j ⇒ φ(x, j) = &0",
					By(vanish)),
				IdealBasisLattice.At(K, I, b, d, φ, ψ)),
			"φ is one-to-one on I",
			"φ carries I onto the lattice of M",
			"so the theta series of I is a Gaussian series there")
		ofDual := a.Conjuncts(
			GroupPremises(
				host,
				dualInvertible,
				a.Have(
					"d lies in the dual of I and b in the dual of the dual, which is I",
					"∀j:num. j < nf_degree(K) ⇒ d(j) ∈ «dual»(I) ∧ b(j) ∈ «dual»(«dual»(I))",
					By(Normalized, inI, dualParts[0], twice)),
				dualRows,
				a.Have(
					"the trace form is also the dot product of ψ and φ, the trace of xy being that of yx",
					Statement{
						Binders: "∀x y:complex.",
						Hypotheses: []string{
							"x ∈ K.carrier",
							"y ∈ K.carrier",
						},
						Conclusion: "field_trace(K, rational_image(K), x * y) = &poisson_dot(nf_degree(K), ψ(x), φ(y))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Complex]("x")
						y := c.FixAs[Complex]("y")
						inside := c.Assume()
						c.Show(
							"Tr(xy) = Tr(yx), and the form is symmetric",
							By(
								inside,
								traceForm.At(y, x),
								lattice_poisson.PoissonDotComm.At(
									n, c.TermAs[Fun[Nat, Real]]("φ(y)"), c.TermAs[Fun[Nat, Real]]("ψ(x)")),
								c.Have(
									"xy = yx",
									"x * y = y * x",
									ByArith())))
					})),
				linearψ,
				injectiveψ,
				a.Have(
					"ψ vanishes beyond n",
					"∀x:complex. ∀j:num. nf_degree(K) ≤ j ⇒ ψ(x, j) = &0",
					By(vanish)),
				IdealBasisLattice.At(K, dual, d, b, ψ, φ)),
			"ψ is one-to-one on the dual of I",
			"ψ carries the dual onto the lattice of N",
			"so the theta series of the dual is a Gaussian series there")

		thetaI := a.Have(
			"the theta series of I is the theta series of the lattice of M at the widths w_j t(q_j)",
			"∀t:((complex → complex) → real). "+
				"    nf_theta(K, I, t) = lattice_theta(nf_degree(K), «M», λj:num. w(j) * t(q(j)))",
			Derive(func(c *Argument) {
				t := c.FixAs[Fun[place, Real]]("t")
				c.Show(
					"reindex the series of I by φ",
					Simp(Fwd(lattice_poisson.LatticeThetaDef)),
					By(
						c.Have(
							"in φ the weighted squared moduli are the Gaussian exponent",
							Statement{
								Binders:    "∀x:complex.",
								Hypotheses: []string{"x ∈ I"},
								Conclusion: "Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2 = " +
									"Σ_{j<nf_degree(K)} (w(j) * t(q(j)) * φ(x, j)) ^ 2",
							},
							By(thetaφ)),
						ofI[2].At(
							t,
							c.TermAs[Fun[Fun[Nat, Real], Real]](
								"λy:(num → real). Σ_{j<nf_degree(K)} (w(j) * t(q(j)) * y(j)) ^ 2"))))
			}))
		thetaDual := a.Have(
			"the theta series of the dual is the theta series of the lattice of N at the widths t(q_j)/w_j",
			"∀t:((complex → complex) → real). "+
				"    nf_theta(K, «dual»(I), t) = lattice_theta(nf_degree(K), «N», λj:num. t(q(j)) / w(j))",
			Derive(func(c *Argument) {
				t := c.FixAs[Fun[place, Real]]("t")
				c.Show(
					"reindex the series of the dual by ψ",
					Simp(Fwd(lattice_poisson.LatticeThetaDef)),
					By(
						c.Have(
							"in ψ the weighted squared moduli are the dual Gaussian exponent",
							Statement{
								Binders:    "∀x:complex.",
								Hypotheses: []string{"x ∈ «dual»(I)"},
								Conclusion: "Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2 = " +
									"Σ_{j<nf_degree(K)} (t(q(j)) / w(j) * ψ(x, j)) ^ 2",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[Complex]("x")
								d.Assume()
								d.Show(
									"t(q_j) ψ_j / w_j is ψ_j scaled by t(q_j)/w_j",
									By(
										thetaψ.At(t, x),
										d.Have(
											"term by term",
											"∀j:num. (t(q(j)) * ψ(x, j) / w(j)) ^ 2 = (t(q(j)) / w(j) * ψ(x, j)) ^ 2",
											d.ForEach(func(j *Expr[Nat]) Action { return ByArith() })),
										real_sum.CongruenceEverywhere.At(
											d.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
											d.TermAs[Fun[Nat, Real]]("λj:num. (t(q(j)) * ψ(x, j) / w(j)) ^ 2"),
											d.TermAs[Fun[Nat, Real]]("λj:num. (t(q(j)) / w(j) * ψ(x, j)) ^ 2"))))
							})),
						ofDual[2].At(
							t,
							c.TermAs[Fun[Fun[Nat, Real], Real]](
								"λy:(num → real). Σ_{j<nf_degree(K)} (t(q(j)) / w(j) * y(j)) ^ 2"))))
			}))

		a.Take(n)
		a.Take(M)
		a.Take(a.TermAs[Fun2[Nat, Nat, Real]]("«N»"))
		a.Take(q)
		a.Take(w)
		a.Show(
			"M, N, q and w are the coordinates sought",
			By(nonsingular, rows, placed, volume, products, thetaI, thetaDual))
	}),
})}

// ThetaUnitInvariant — scaling the width of the theta series of a fractional
// ideal I at each place u by |u(a)|, for a unit a of the integers, leaves the
// series unchanged: the scaled series is the series of aI, and multiplication
// by a carries I onto itself, I being closed under multiplication by the
// integers a and a⁻¹.
var ThetaUnitInvariant = thetaUnitInvariantThm{family.Add(registry.ProofEntry{
	Name: "ThetaUnitInvariant",
	Key:  "prop_4ae9f1e431b42cb6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀t:((complex → complex) → real). ∀a:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"a ∈ nf_units(K)",
		},
		Conclusion: "nf_theta(K, I, λu:(complex → complex). t(u) * |u(a)|) = nf_theta(K, I, t)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "gauss", Text: "λx:complex. " +
				"    complex_of_real(exp(-π * Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2))"},
			{Name: "scaled", Text: "λx:complex. " +
				"    complex_of_real(exp(-π * Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(a)| * |u(x)|) ^ 2))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		t *Expr[Fun[Fun[Complex, Complex], Real]],
		a *Expr[Complex],
		host, invertibleI, unit Fact,
	) {
		type place = Fun[Complex, Complex]
		ops := GroupPremises(host, number_field_places.HostOperations.At(K))
		unitParts := arg.Conjuncts(
			arg.Have(
				"a is an integer of K with an integral inverse",
				"a ∈ «O» ∧ (∃b:complex. b ∈ «O» ∧ a * b = &1)",
				BySets(
					host,
					arg.Simplified(
						unit,
						Fwd(unit_theorem.NfUnitsDef),
						Fwd(ring_ideal.RingUnitDef),
						Fwd(number_field_places.NfIntegersDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(field.FieldRingDef)),
					number_field_places.HostOperations,
					field.FieldRingDef)),
			"a is an integer of K",
			"with an integral inverse")
		aInO := unitParts[0]
		b, inverse := arg.UnpackAs[Complex](unitParts[1], "b")
		bParts := arg.Conjuncts(
			inverse,
			"b is an integer of K",
			"ab = 1")
		bInO, abOne := bParts[0], bParts[1]
		nonzero := arg.Have(
			"so a is not zero",
			"a ≠ &0",
			ByArith(abOne))
		integersInK := arg.Have(
			"the integers of K lie in K",
			"«O» ⊆ K.carrier",
			BySets(integral_closure.RingOfIntegersDef, field.FieldRingDef))
		aInK := arg.Have(
			"so a lies in K",
			"a ∈ K.carrier",
			BySets(aInO, integersInK))

		module := arg.Have(
			"I is a module over the integers of K",
			"submodule(restrict_ring(field_ring(K), nf_integers(K).carrier), regular_module(field_ring(K)), I)",
			By(invertibleI, fractional_ideal.InvertibleFractionalDef))
		records := arg.Have(
			"its scalars are the integers of K, its scaling is the product of ℂ, and its vectors lie in K",
			"restrict_ring(field_ring(K), nf_integers(K).carrier).carrier = «O» ∧ "+
				"regular_module(field_ring(K)).smul = complex_mul ∧ "+
				"regular_module(field_ring(K)).carrier = K.carrier",
			By(
				ops,
				module_record.RegularModuleDef,
				field.FieldRingDef,
				number_field_places.NfIntegersDef,
				module_record.RestrictRingDef,
				module_record.RingCarrierDef))
		scalarRing := arg.TermAs[module_record.RingOps[Complex]](
			"restrict_ring(field_ring(K), nf_integers(K).carrier)")
		regular := arg.TermAs[module_record.ModuleOps[Complex, Complex]]("regular_module(field_ring(K))")
		inK := arg.Have(
			"I lies in K",
			"I ⊆ K.carrier",
			By(
				invertibleI,
				fractional_ideal.InvertibleFractionalInField.At(
					K,
					arg.TermAs[Set[Complex]]("nf_integers(K).carrier"),
					I)))
		closed := arg.Have(
			"I is closed under multiplication by the integers of K",
			"∀c x:complex. c ∈ «O» ∧ x ∈ I ⇒ c * x ∈ I",
			Derive(func(c *Argument) {
				scalar := c.FixAs[Complex]("c")
				x := c.FixAs[Complex]("x")
				members := c.Assume()
				c.Show(
					"a submodule is closed under scaling",
					By(
						Normalized,
						members,
						records,
						module,
						submodule.SubmoduleSmul.At(scalarRing, regular, I, scalar, x)))
			}))

		onto := arg.Have(
			"multiplication by a carries I onto itself",
			"image(λx:complex. a * x, I) = I",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
			Derive(func(c *Argument) {
				y := c.FixAs[Complex]("y")
				c.Iff()
				c.Backward(
					"a multiple of a point of I by the integer a lies in I",
					func(d *Argument, multiple Fact) {
						x, xParts := d.UnpackAs[Complex](multiple, "x")
						d.Show(
							"I is closed under multiplication by a",
							By(Normalized, xParts, aInO, closed.At(a, x)))
					})
				c.Forward(
					"a point y of I is a times the point by of I",
					func(d *Argument, yIn Fact) {
						d.Take(d.Term("b * y"))
						back := d.Have(
							"a(by) = (ab)y = y",
							"y = a * (b * y)",
							ByArith(Scaled(y, abOne)))
						d.Show(
							"by lies in I",
							By(back, yIn, bInO, closed.At(b, y)))
					})
			}))
		arg.Show(
			"so the scaled series is the series of aI = I",
			By(onto, host, inK, aInK, nonzero, At(ThetaScaledIdeal, K, I, a, t)))
	}),
})}

// ThetaScaledIdeal — the theta series of the multiple aI of a set I in K, for
// a nonzero a in K, is the series of I with each width t(u) scaled by |u(a)|:
// multiplication by a carries I one-to-one onto aI, and |u(ax)| =
// |u(a)|·|u(x)|, so the series of aI is the scaled series of I reindexed by
// x ↦ ax.
var ThetaScaledIdeal = thetaScaledIdealThm{family.Add(registry.ProofEntry{
	Name: "ThetaScaledIdeal",
	Key:  "prop_6b7463d797a2c89b",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀I:set(complex). ∀a:complex. ∀t:((complex → complex) → real).",
		Hypotheses: []string{"nf_host(K)", "I ⊆ K.carrier", "a ∈ K.carrier", "a ≠ &0"},
		Conclusion: "nf_theta(K, image(λx:complex. a * x, I), t) = " +
			"nf_theta(K, I, λu:(complex → complex). t(u) * |u(a)|)",
		Abbrev: Abbrev{
			{Name: "gauss", Text: "λx:complex. " +
				"    complex_of_real(exp(-π * Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2))"},
			{Name: "scaled", Text: "λx:complex. " +
				"    complex_of_real(exp(-π * Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(a)| * |u(x)|) ^ 2))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		a *Expr[Complex],
		t *Arrow[Fun[Complex, Complex], Real],
		host, inK, aInK, nonzero Fact,
	) {
		type place = Fun[Complex, Complex]
		oneToOne := arg.Have(
			"multiplication by the nonzero a is one-to-one",
			"injective_on(I, λx:complex. a * x)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(c *Argument) {
				c.FixAs[Complex]("x")
				c.FixAs[Complex]("y")
				same := c.Conjuncts(
					c.Assume(),
					"x lies in I",
					"y lies in I",
					"ax = ay")[2]
				c.Show(
					"cancel the nonzero a",
					ByArith(same, nonzero))
			}))
		arch := arg.TermAs[Set[place]]("nf_arch(K)")
		agree := arg.Have(
			"the series of aI at ax has the scaled widths at x",
			"∀x:complex. x ∈ I ⇒ («gauss» ∘ (λx:complex. a * x))(x) = «scaled»(x)",
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				xIn := c.Assume()
				xInK := c.Have(
					"x lies in K",
					"x ∈ K.carrier",
					BySets(xIn, inK))
				termwise := c.Have(
					"at each place, |u(ax)| = |u(a)|·|u(x)|",
					Statement{
						Binders:    "∀u:(complex → complex).",
						Hypotheses: []string{"u ∈ nf_arch(K)"},
						Conclusion: "&nf_mult(u) * (t(u) * |u(a * x)|) ^ 2 = &nf_mult(u) * (t(u) * |u(a)| * |u(x)|) ^ 2",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[place]("u")
						isPlace := d.Assume()
						embedding := d.Have(
							"a place is an embedding",
							"u ∈ nf_embeddings(K)",
							BySets(isPlace, number_field_lattice.ArchPlaces.At(K)))
						product := d.Have(
							"an embedding keeps products",
							"u(a * x) = u(a) * u(x)",
							By(host, embedding, aInK, xInK, number_field_places.EmbeddingMultiplicative.At(K, u, a, x)))
						modulus := d.Have(
							"and so does the modulus",
							"|u(a * x)| = |u(a)| * |u(x)|",
							By(
								Normalized,
								product,
								complex_abs.AbsMul.At(d.TermAs[Complex]("u(a)"), d.TermAs[Complex]("u(x)"))))
						d.Show(
							"regroup the product",
							ByArith(modulus))
					}))
				c.Show(
					"the two sums over the places agree term by term",
					Simp(Fwd(functions.ComposeApply)),
					By(
						termwise,
						real_sum.Congruence.At(
							arch,
							c.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * (t(u) * |u(a * x)|) ^ 2"),
							c.TermAs[Fun[place, Real]](
								"λu:(complex → complex). &nf_mult(u) * (t(u) * |u(a)| * |u(x)|) ^ 2"))))
			}))
		gauss := arg.TermAs[Fun[Complex, Complex]]("«gauss»")
		scaled := arg.TermAs[Fun[Complex, Complex]]("«scaled»")
		scale := arg.TermAs[Fun[Complex, Complex]]("λx:complex. a * x")
		multiple := arg.TermAs[Set[Complex]]("image(λx:complex. a * x, I)")
		composite := arg.TermAs[Fun[Complex, Complex]]("«gauss» ∘ (λx:complex. a * x)")
		sums := arg.Have(
			"the series of aI and the scaled series of I sum to the same values",
			"∀z:complex. "+
				"    unordered_complex_sums(image(λx:complex. a * x, I), «gauss», z) ⇔ "+
				"    unordered_complex_sums(I, «scaled», z)",
			Derive(func(c *Argument) {
				z := c.FixAs[Complex]("z")
				reindexed := c.Have(
					"reindex the series of aI by x ↦ ax",
					"unordered_complex_sums(image(λx:complex. a * x, I), «gauss», z) ⇔ "+
						"unordered_complex_sums(I, «gauss» ∘ (λx:complex. a * x), z)",
					By(oneToOne, unordered_sum.SumReindex.At(I, multiple, scale, gauss, z)))
				c.Iff()
				c.Forward(
					"the reindexed series has the scaled terms on I",
					func(d *Argument, summed Fact) {
						d.Show(
							"so it sums as the scaled series",
							By(summed, reindexed, agree, unordered_sum.SumsEqOn.At(I, composite, scaled, z)))
					})
				c.Backward(
					"and conversely",
					func(d *Argument, summed Fact) {
						d.Show(
							"the scaled series has the reindexed terms on I",
							By(summed, reindexed, agree, unordered_sum.SumsEqOn.At(I, scaled, composite, z)))
					})
			}))
		arg.Show(
			"so the chosen sums agree",
			Simp(Fwd(NfThetaDef), Fwd(unordered_sum.SumDef)),
			Simp(Fwd(sums)),
			Refl())
	}),
})}

// IdealTheta — the theta series of an invertible fractional ideal I of the host
// number field at widths t: times the covolume of I and Π_u t(u)^{m_u} it is
// the theta series of the trace dual at the inverse widths; it is unchanged
// when the widths are scaled place by place by |u(a)| for a unit a; and scaled
// by a ≥ 1 from widths bounded below by δ it exceeds 1 by at most C·exp(−d a²).
// In the Minkowski coordinates of I and its dual the two series are Gaussian
// series over a lattice and its dual lattice, so Poisson summation gives the
// first assertion and the decay of the lattice Gaussian series the third; the
// second is the reindexing of I by multiplication by a.
var IdealTheta = idealThetaThm{family.Add(registry.ProofEntry{
	Name: "IdealTheta",
	Key:  "prop_73dd500cf3d31f07",
	Reading: "The theta series of an ideal, times its covolume and the product of its widths, " +
		"is the trace dual's series at the inverse widths; scaling the widths by a unit leaves it " +
		"unchanged, and scaled by a ≥ 1 from widths at least δ it exceeds 1 by at most C·exp(−d a²).",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀t:((complex → complex) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < t(u)",
		},
		Conclusion: "nf_theta(K, I, t) * " +
			"complex_of_real( " +
			"    nf_volume(K, I) * real_product(nf_arch(K), λu:(complex → complex). t(u) ^ nf_mult(u))) = " +
			"nf_theta(K, «dual»(I), λu:(complex → complex). &1 / t(u)) ∧ " +
			"((∀a:complex. " +
			"        a ∈ nf_units(K) ⇒ " +
			"        nf_theta(K, I, λu:(complex → complex). t(u) * |u(a)|) = nf_theta(K, I, t)) ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ⇒ " +
			"        ∃C d:real. " +
			"            &0 < d ∧ " +
			"            (∀a:real. ∀v:((complex → complex) → real). " +
			"                &1 ≤ a ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ δ ≤ v(u)) ⇒ " +
			"                |nf_theta(K, I, λu:(complex → complex). a * v(u)) - &1| ≤ C * exp(-d * a ^ 2))))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		t *Expr[Fun[Fun[Complex, Complex], Real]],
		host, invertibleI, positive Fact,
	) {
		type place = Fun[Complex, Complex]
		n, M, N, _, w, coordinates := arg.Unpack5As[Nat, Fun2[Nat, Nat, Real], Fun2[Nat, Nat, Real], Fun2[Nat, Complex, Complex], Fun[Nat, Real]](
			GroupPremises(host, invertibleI, IdealCoordinates.At(K, I)), "n", "M", "N", "q", "w")
		parts := arg.Conjuncts(
			coordinates,
			"det M ≠ 0",
			"the rows of M and N are dual",
			"each coordinate sits at a place, with weight at least 1",
			"|det M|·Π w is the covolume of I",
			"a product over the places is a product over the coordinates",
			"the theta series of I is a Gaussian series over the lattice of M",
			"that of the dual is a Gaussian series over the lattice of N")
		nonsingular, dual, placed, volume, products, thetaI, thetaDual :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6]
		below := arg.TermAs[Set[Nat]]("{j:num | j < n}")

		widths := arg.Have(
			"the widths w_j t(q_j) are positive",
			"∀j:num. j < n ⇒ &0 < w(j) * t(q(j))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				at := c.Conjuncts(
					GroupPremises(inside, placed.At(j)),
					"q(j) is a place",
					"w(j) ≥ 1")
				c.Show(
					"a product of positive numbers",
					ByArith(at[1], GroupPremises(at[0], positive.At(c.TermAs[place]("q(j)")))))
			}))
		inversion := arg.Have(
			"Poisson summation inverts the widths and passes to the dual ideal",
			"nf_theta(K, I, t) * "+
				"complex_of_real( "+
				"    nf_volume(K, I) * real_product(nf_arch(K), λu:(complex → complex). t(u) ^ nf_mult(u))) = "+
				"nf_theta(K, «dual»(I), λu:(complex → complex). &1 / t(u))",
			Derive(func(c *Argument) {
				reciprocal := c.Have(
					"at the inverse widths the dual series is the theta "+
						"series of N at the inverse widths 1/(w_j t(q_j))",
					"nf_theta(K, «dual»(I), λu:(complex → complex). &1 / t(u)) = "+
						"lattice_theta(n, N, λj:num. &1 / (w(j) * t(q(j))))",
					By(
						thetaDual.At(c.TermAs[Fun[place, Real]]("λu:(complex → complex). &1 / t(u)")),
						GroupPremises(
							c.Have(
								"(1/t(q_j))/w_j = 1/(w_j t(q_j))",
								"∀j:num. j < n ⇒ &1 / t(q(j)) / w(j) = &1 / (w(j) * t(q(j)))",
								c.ForEach(func(j *Expr[Nat]) Action { return ByArith() })),
							lattice_poisson.LatticeThetaCongruence.At(
								n,
								N,
								c.TermAs[Fun[Nat, Real]]("λj:num. &1 / t(q(j)) / w(j)"),
								c.TermAs[Fun[Nat, Real]]("λj:num. &1 / (w(j) * t(q(j)))")))))
				size := c.Have(
					"the covolume times Π t^m is |det M| times the product of the widths",
					"nf_volume(K, I) * real_product(nf_arch(K), λu:(complex → complex). t(u) ^ nf_mult(u)) = "+
						"|determinant(real_ring, n, M)| * Π_{j<n} (w(j) * t(q(j)))",
					ByArith(
						Scaled(
							c.TermAs[Real]("real_product(nf_arch(K), λu:(complex → complex). t(u) ^ nf_mult(u))"), volume),
						c.Have(
							"the product of the widths splits into the weights and Π t^m",
							"Π_{j<n} (w(j) * t(q(j))) = "+
								"(Π_{j<n} w(j)) * real_product(nf_arch(K), λu:(complex → complex). t(u) ^ nf_mult(u))",
							By(
								products.At(t),
								num_segment.FiniteBelowStrict,
								real_product.Pointwise.At(below, w, c.TermAs[Fun[Nat, Real]]("λj:num. t(q(j))"))))))
				c.Show(
					"Gaussian Poisson summation over the lattice of M and its dual",
					size.Rw(),
					ByArith(
						thetaI.At(t),
						reciprocal,
						GroupPremises(
							nonsingular,
							dual,
							widths,
							lattice_poisson.GaussianLatticePoisson.At(
								n, M, N, c.TermAs[Fun[Nat, Real]]("λj:num. w(j) * t(q(j))")))))
			}))
		units := arg.Have(
			"scaling the widths by |u(a)| for a unit a leaves the series unchanged",
			Statement{
				Binders: "∀a:complex.",
				Hypotheses: []string{
					"a ∈ nf_units(K)",
				},
				Conclusion: "nf_theta(K, I, λu:(complex → complex). t(u) * |u(a)|) = nf_theta(K, I, t)",
			},
			Derive(func(c *Argument) {
				a := c.FixAs[Complex]("a")
				unit := c.Assume()
				c.Show(
					"multiplication by a permutes I",
					By(host, invertibleI, unit, ThetaUnitInvariant.At(K, I, t, a)))
			}))
		decay := arg.Have(
			"scaled by a ≥ 1 from widths at least δ, the series exceeds 1 by at most C·exp(−d a²)",
			Statement{
				Binders: "∀δ:real.",
				Hypotheses: []string{
					"&0 < δ",
				},
				Conclusion: "∃C d:real. " +
					"    &0 < d ∧ " +
					"    (∀a:real. ∀v:((complex → complex) → real). " +
					"        &1 ≤ a ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ δ ≤ v(u)) ⇒ " +
					"        |nf_theta(K, I, λu:(complex → complex). a * v(u)) - &1| ≤ C * exp(-d * a ^ 2))",
			},
			Derive(func(c *Argument) {
				δ := c.FixAs[Real]("δ")
				positiveδ := c.Assume()
				C, d, bound := c.Unpack2As[Real, Real](
					GroupPremises(nonsingular, dual, positiveδ, lattice_poisson.LatticeThetaDecay.At(n, M, N, δ)),
					"C",
					"d")
				boundParts := c.Conjuncts(
					bound,
					"d is positive",
					"the lattice Gaussian series exceeds 1 by at most C·exp(−d a²)")
				c.Take(C)
				c.Take(d)
				c.Show(
					"d > 0, and the series exceeds 1 by at most C·exp(−d a²) at every scale a ≥ 1 and widths v ≥ δ",
					By(
						boundParts[0],
						c.Have(
							"for every scale a and widths v",
							Statement{
								Binders: "∀a:real. ∀v:((complex → complex) → real).",
								Hypotheses: []string{
									"&1 ≤ a",
									"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ δ ≤ v(u)",
								},
								Conclusion: "|nf_theta(K, I, λu:(complex → complex). a * v(u)) - &1| ≤ C * exp(-d * a ^ 2)",
							},
							Derive(func(e *Argument) {
								a := e.FixAs[Real]("a")
								e.FixAs[Fun[place, Real]]("v")
								hypotheses := e.Conjuncts(
									e.Assume(),
									"a ≥ 1",
									"the widths v are at least δ")
								lower := e.Have(
									"the coordinate widths w_j v(q_j) are at least δ",
									"∀j:num. j < n ⇒ δ ≤ w(j) * v(q(j))",
									Derive(func(f *Argument) {
										j := f.FixAs[Nat]("j")
										inside := f.Assume()
										at := f.Conjuncts(
											GroupPremises(inside, placed.At(j)),
											"q(j) is a place",
											"w(j) ≥ 1")
										atLeast := f.Have(
											"v(q_j) ≥ δ",
											"δ ≤ v(q(j))",
											By(GroupPremises(at[0], hypotheses[1].At(f.TermAs[place]("q(j)")))))
										f.Show(
											"a weight at least 1 times a width at least δ > 0",
											ByArith(
												positiveδ,
												atLeast,
												at[1],
												real_order_ring.LessEqMulRight.At(
													f.TermAs[Real]("&1"),
													f.TermAs[Real]("w(j)"),
													f.TermAs[Real]("v(q(j))"))))
									}))
								scaled := e.Have(
									"the theta series at a·v is the lattice series at the widths a·(w_j v(q_j))",
									"nf_theta(K, I, λu:(complex → complex). a * v(u)) = "+
										"lattice_theta(n, M, λj:num. a * (w(j) * v(q(j))))",
									By(
										thetaI.At(e.TermAs[Fun[place, Real]]("λu:(complex → complex). a * v(u)")),
										GroupPremises(
											e.Have(
												"w_j (a v(q_j)) = a (w_j v(q_j))",
												"∀j:num. j < n ⇒ w(j) * (a * v(q(j))) = a * (w(j) * v(q(j)))",
												e.ForEach(func(j *Expr[Nat]) Action { return ByArith() })),
											lattice_poisson.LatticeThetaCongruence.At(
												n,
												M,
												e.TermAs[Fun[Nat, Real]]("λj:num. w(j) * (a * v(q(j)))"),
												e.TermAs[Fun[Nat, Real]]("λj:num. a * (w(j) * v(q(j)))")))))
								e.Show(
									"the decay of the lattice series",
									By(
										scaled,
										GroupPremises(
											hypotheses[0],
											lower,
											boundParts[1].At(a, e.TermAs[Fun[Nat, Real]]("λj:num. w(j) * v(q(j))")))))
							}))))
			}))
		arg.Show(
			"the three assertions",
			By(inversion, units, decay))
	}),
})}

// ThetaDependsOnArchWidths — the theta series of an ideal reads its widths only
// at the archimedean places: two width functions that agree there give the
// same Gaussian summands, hence the same series.
var ThetaDependsOnArchWidths = thetaDependsOnArchWidthsThm{family.Add(registry.ProofEntry{
	Name: "ThetaDependsOnArchWidths",
	Key:  "prop_a5801c02d2535822",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀I:set(complex). ∀t v:((complex → complex) → real).",
		Hypotheses: []string{"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ t(u) = v(u)"},
		Conclusion: "nf_theta(K, I, t) = nf_theta(K, I, v)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		t, v *Arrow[Fun[Complex, Complex], Real],
		agree Fact,
	) {
		type place = Fun[Complex, Complex]
		summands := a.Have(
			"the Gaussian summands at the two widths agree",
			"(λx:complex. complex_of_real(exp(-π * Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2))) = "+
				"λx:complex. complex_of_real(exp(-π * Σ_{u∈nf_arch(K)} &nf_mult(u) * (v(u) * |u(x)|) ^ 2))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				termwise := b.Have(
					"at each archimedean place the weighted squares agree",
					Statement{
						Binders:    "∀u:(complex → complex).",
						Hypotheses: []string{"u ∈ nf_arch(K)"},
						Conclusion: "&nf_mult(u) * (t(u) * |u(x)|) ^ 2 = &nf_mult(u) * (v(u) * |u(x)|) ^ 2",
					},
					By(Normalized, agree))
				sums := b.Have(
					"so do their sums over the places",
					"Σ_{u∈nf_arch(K)} &nf_mult(u) * (t(u) * |u(x)|) ^ 2 = "+
						"Σ_{u∈nf_arch(K)} &nf_mult(u) * (v(u) * |u(x)|) ^ 2",
					By(
						termwise,
						At(
							real_sum.Congruence.Inst[place](),
							b.TermAs[Set[place]]("nf_arch(K)"),
							b.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * (t(u) * |u(x)|) ^ 2"),
							b.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * (v(u) * |u(x)|) ^ 2"))))
				b.Show(
					"so the summands at x agree",
					By(sums))
			}))
		a.Show(
			"so the two theta series agree",
			By(summands, At(NfThetaDef, K, I, t), At(NfThetaDef, K, I, v)))
	}),
})}

// ThetaInversionAtLogWidths — theta inversion read at logarithmic widths e^x:
// the normalized scale N(I)·exp(Σ_u m_u x(u)) of I and that of its trace dual
// at the opposite widths are positive and reciprocal, and the theta series of
// I times its scale is the dual's series at e^(−x). The covolumes of I and its
// dual are reciprocal, the exponential factors are, and the product of the
// widths e^(x(u)) to the multiplicities m_u is the exponential factor.
var ThetaInversionAtLogWidths = thetaInversionAtLogWidthsThm{family.Add(registry.ProofEntry{
	Name: "ThetaInversionAtLogWidths",
	Key:  "prop_d98f171aea216002",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀x:((complex → complex) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "&0 < «scale»(I, x) ∧ " +
			"&0 < «scale»(«dual»(I), λu:(complex → complex). -x(u)) ∧ " +
			"«scale»(I, x) * «scale»(«dual»(I), λu:(complex → complex). -x(u)) = &1 ∧ " +
			"nf_theta(K, I, λu:(complex → complex). exp(x(u))) * complex_of_real(«scale»(I, x)) = " +
			"nf_theta(K, «dual»(I), λu:(complex → complex). exp(-x(u)))",
		Abbrev: Abbrev{
			{Name: "scale", Text: "λI:set(complex). λx:((complex → complex) → real). " +
				"    nf_volume(K, I) * exp(Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * x(u))"},
			{Name: "weighted", Text: "Σ_{u∈nf_arch(K)} &nf_mult(u) * x(u)"},
			{Name: "negated", Text: "Σ_{u∈nf_arch(K)} &nf_mult(u) * -x(u)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		x *Arrow[Fun[Complex, Complex], Real],
		host, invertible Fact,
	) {
		type place = Fun[Complex, Complex]
		places := a.TermAs[Set[place]]("nf_arch(K)")
		finitePlaces := a.Have(
			"there are finitely many archimedean places",
			"finite(nf_arch(K))",
			By(host, number_field_lattice.ArchPlacesFiniteNonempty))
		volumes := a.Have(
			"the covolume of I is positive and reciprocal to that of its dual",
			"&0 < nf_volume(K, I) ∧ nf_volume(K, I) * nf_volume(K, «dual»(I)) = &1",
			By(host, invertible, number_field_lattice.VolumeReciprocal))
		dualInvertible := a.Have(
			"the dual of I is invertible",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, «dual»(I))",
			By(host, invertible, number_field_lattice.TraceIdealDual))
		dualVolume := a.Have(
			"so its covolume is positive",
			"&0 < nf_volume(K, «dual»(I))",
			By(host, dualInvertible, number_field_lattice.VolumeReciprocal))
		negatedTerms := a.Have(
			"negating the widths negates each weighted term",
			"∀u:(complex → complex). &nf_mult(u) * -x(u) = -(&nf_mult(u) * x(u))",
			a.ForEach(func(u *Expr[place]) Action { return ByArith() }))
		negatedSum := a.Have(
			"and so the weighted sum",
			"«negated» = -«weighted»",
			By(
				negatedTerms,
				At(
					real_sum.Congruence.Inst[place](),
					places,
					a.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * -x(u)"),
					a.TermAs[Fun[place, Real]]("λu:(complex → complex). -(&nf_mult(u) * x(u))")),
				At(
					real_sum.Neg.Inst[place](),
					a.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * x(u)"),
					places)))
		cancelling := a.Have(
			"so the two weighted sums cancel",
			"«weighted» + «negated» = &0",
			ByArith(negatedSum))
		reciprocalExponentials := a.Have(
			"so their exponentials are reciprocal",
			"exp(«weighted») * exp(«negated») = &1",
			By(
				cancelling,
				At(real_exp_log.ExpAdd, a.TermAs[Real]("«weighted»"), a.TermAs[Real]("«negated»")),
				real_exp_log.ExpZero))
		scalePositive := a.Have(
			"the scale of I is positive",
			"&0 < «scale»(I, x)",
			By(volumes, At(real_exp_log.ExpPositive, a.TermAs[Real]("«weighted»")), real_order_ring.MulPos))
		dualScalePositive := a.Have(
			"so is the scale of its dual at the opposite widths",
			"&0 < «scale»(«dual»(I), λu:(complex → complex). -x(u))",
			By(dualVolume, At(real_exp_log.ExpPositive, a.TermAs[Real]("«negated»")), real_order_ring.MulPos))
		regrouped := a.Have(
			"the product of the two scales regroups into covolumes and exponentials",
			"«scale»(I, x) * «scale»(«dual»(I), λu:(complex → complex). -x(u)) = "+
				"nf_volume(K, I) * nf_volume(K, «dual»(I)) * (exp(«weighted») * exp(«negated»))",
			ByArith())
		reciprocalScales := a.Have(
			"so the two scales are reciprocal",
			"«scale»(I, x) * «scale»(«dual»(I), λu:(complex → complex). -x(u)) = &1",
			ByArith(regrouped, volumes, reciprocalExponentials))
		widthsPositive := a.Have(
			"the widths e^(x(u)) are positive",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < exp(x(u))",
			By(real_exp_log.ExpPositive))
		powers := a.Have(
			"a power of e^(x(u)) is the exponential of the multiple",
			"∀u:(complex → complex). exp(x(u)) ^ nf_mult(u) = exp(&nf_mult(u) * x(u))",
			By(real_exp_log.ExpNatMul))
		widthProduct := a.Have(
			"so the product of the widths to their multiplicities is exp(Σ_u m_u x(u))",
			"Π_{u∈nf_arch(K)} exp(x(u)) ^ nf_mult(u) = exp(«weighted»)",
			By(
				finitePlaces,
				powers,
				At(
					real_product.Congruence.Inst[place](),
					places,
					a.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(x(u)) ^ nf_mult(u)"),
					a.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(&nf_mult(u) * x(u))")),
				At(
					real_exp_log.ProductExp.Inst[place](),
					places,
					a.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * x(u)"))))
		inverseWidths := a.Have(
			"the inverse widths are e^(−x(u))",
			"(λu:(complex → complex). &1 / exp(x(u))) = λu:(complex → complex). exp(-x(u))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[place]("u")
				b.Show(
					"1/e^y = e^(−y)",
					ByArith(
						At(real_exp_log.ExpNeg, b.TermAs[Real]("x(u)")),
						At(real_field.RealDivDef, b.TermAs[Real]("&1"), b.TermAs[Real]("exp(x(u))"))))
			}))
		inversion := a.Have(
			"so theta inversion at the widths e^x is the dual's series at e^(−x)",
			"nf_theta(K, I, λu:(complex → complex). exp(x(u))) * complex_of_real(«scale»(I, x)) = "+
				"nf_theta(K, «dual»(I), λu:(complex → complex). exp(-x(u)))",
			By(
				host,
				invertible,
				widthsPositive,
				widthProduct,
				inverseWidths,
				At(IdealTheta, K, I, a.TermAs[Fun[place, Real]]("λu:(complex → complex). exp(x(u))"))))
		a.Show(
			"the scales are positive and reciprocal, and invert the theta series",
			By(scalePositive, dualScalePositive, reciprocalScales, inversion))
	}),
})}
