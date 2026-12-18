// certificates.go — a finite system of comparisons between combinations of
// finitely many elements of an ordered monoid that absorbs no copies of the
// unit has a real solution: an infeasibility certificate with natural
// weights would sum the comparisons into one that absorbs copies of the
// unit.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// RowComparisonsFeasible — in a commutative monoid with a relation r that
// holds at zero, adds, and absorbs no positive number of copies of u
// (k·u + h ≤ h fails), a finite system of row comparisons
// l(i)·u + Σⱼ L(i, j)·v(j) ≤ t(i)·u + Σⱼ R(i, j)·v(j) has a real solution y:
// Σⱼ (L(i, j) − R(i, j))·y(j) ≤ t(i) − l(i) on every row. Otherwise Farkas'
// lemma gives natural weights c(i) balancing every v(j) with
// Σ c(i)·t(i) < Σ c(i)·l(i), and summing c(i) copies of each row gives a
// comparison that absorbs the difference in copies of u.
var RowComparisonsFeasible = rowComparisonsFeasibleThm{family.Add(registry.ProofEntry{
	Name: "RowComparisonsFeasible",
	Key:  "prop_ae32053ac685397e",
	Build: family.Sections(Statement{
		Binders: "∀M:set(A). " +
			"∀a:(A → A → A). " +
			"∀z u:A. " +
			"∀v:(num → A). " +
			"∀m n:num. " +
			"∀r:(A → A → bool). " +
			"∀l t:(num → num). " +
			"∀L R:(num → num → num).",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"u ∈ M",
			"∀j:num. j < n ⇒ v(j) ∈ M",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"∀h:A. ∀k:num. h ∈ M ∧ 0 < k ⇒ ¬r(a(«times»(k, u), h), h)",
			"∀i:num. i < m ⇒ r(«combination»(l(i), λj:num. L(i, j)), «combination»(t(i), λj:num. R(i, j)))",
		},
		Conclusion: "∃y:(num → real). ∀i:num. " +
			"    i < m ⇒ " +
			"    Σ_{j<n} (real_of_num(L(i, j)) - real_of_num(R(i, j))) * y(j) ≤ " +
			"    real_of_num(t(i)) - real_of_num(l(i))",
		Abbrev: Abbrev{
			{Name: "times", Text: "λk:num. λx:A. monoid_pow(a, z, x, k)"},
			{Name: "linear", Text: "λK:(num → num). " +
				"    module_sum(a, z, {j:num | j < n}, λj:num. monoid_pow(a, z, v(j), K(j)))"},
			{Name: "combination", Text: "λk:num. λK:(num → num). " +
				"    a(monoid_pow(a, z, u, k), " +
				"        module_sum(a, z, {j:num | j < n}, λj:num. monoid_pow(a, z, v(j), K(j))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		common := commonDenominator(ctx)
		rationalWeights := rationalCertificate(ctx)
		naturalWeights := naturalCertificate(ctx, rationalWeights, common)
		repeated := compareRepeatedSums(ctx)
		combinationIn := combinationInCarrier(ctx)
		regroup := regroupCertificateRows(ctx, combinationIn)
		return ctx.Theorem(headline, func(
			arg *Argument,
			M *Expr[Set[A]],
			a *Arrow2[A, A, A],
			z, u *Expr[A],
			v *Arrow[Nat, A],
			m, n *Expr[Nat],
			r *Arrow2[A, A, Bool],
			l, t *Arrow[Nat, Nat],
			L, R *Arrow2[Nat, Nat, Nat],
			monoid, uIn, vIn, reflexiveZero, additive, unabsorbed, rows Fact,
		) {
			rowSet := arg.TermAs[Set[Nat]]("{i:num | i < m}")
			infeasible := arg.SupposeNot()
			rationalEntries := arg.Have(
				"the coefficients L(i, j) − R(i, j) are rational",
				"∀i j:num. i < m ∧ j < n ⇒ rational(real_of_num(L(i, j)) - real_of_num(R(i, j)))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					b.Assume()
					left := b.TermAs[Nat]("L(i, j)")
					right := b.TermAs[Nat]("R(i, j)")
					b.Show(
						"a difference of natural numbers",
						By(
							rational.RationalSub.At(
								b.TermAs[Real]("real_of_num(L(i, j))"), b.TermAs[Real]("real_of_num(R(i, j))")),
							rational.OfNumRational.At(left),
							rational.OfNumRational.At(right)))
				}))
			c, certificate := arg.ObtainAs[Fun[Nat, Nat]](
				"so the system has a natural certificate of infeasibility",
				"∃c:(num → num). "+
					"    (∀j:num. "+
					"        j < n ⇒ "+
					"        Σ_{i<m} real_of_num(c(i)) * (real_of_num(L(i, j)) - real_of_num(R(i, j))) = &0) ∧ "+
					"    Σ_{i<m} real_of_num(c(i)) * (real_of_num(t(i)) - real_of_num(l(i))) < &0",
				Named("c"),
				By(
					rationalEntries,
					infeasible,
					At(
						naturalWeights,
						m,
						n,
						arg.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. real_of_num(L(i, j)) - real_of_num(R(i, j))"),
						arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(t(i)) - real_of_num(l(i))"))))
			weights := arg.Conjuncts(
				certificate,
				"c balances every column",
				"c makes the constants negative")
			balanced := arg.Have(
				"the weighted counts of each v(j) agree",
				"∀j:num. j < n ⇒ Σ_{i<m} c(i) * L(i, j) = Σ_{i<m} c(i) * R(i, j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					column := b.Assume()
					b.Show(
						"the real column sum is the difference of the natural ones",
						ByArith(
							weights[0].At(j),
							column,
							At(
								real_sum.RealOfNatWeightedDifference,
								m,
								c,
								b.TermAs[Fun[Nat, Nat]]("λi:num. L(i, j)"),
								b.TermAs[Fun[Nat, Nat]]("λi:num. R(i, j)"))))
				}))
			unitDrops := arg.Have(
				"and the weighted count of u drops",
				"Σ_{i<m} c(i) * t(i) < Σ_{i<m} c(i) * l(i)",
				ByArith(weights[1], At(real_sum.RealOfNatWeightedDifference, m, c, t, l)))
			scaledRows := arg.Have(
				"c(i) copies of each row compare",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ {i:num | i < m}"},
					Conclusion: "«times»(c(i), «combination»(l(i), λj:num. L(i, j))) ∈ M ∧ " +
						"«times»(c(i), «combination»(t(i), λj:num. R(i, j))) ∈ M ∧ " +
						"r(«times»(c(i), «combination»(l(i), λj:num. L(i, j))), " +
						"    «times»(c(i), «combination»(t(i), λj:num. R(i, j))))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					isRow := b.Have(
						"i is a row",
						"i < m",
						BySets(b.Assume()))
					left := b.TermAs[A]("«combination»(l(i), λj:num. L(i, j))")
					right := b.TermAs[A]("«combination»(t(i), λj:num. R(i, j))")
					leftParts := b.Conjuncts(
						GroupPremises(
							monoid,
							uIn,
							vIn,
							At(combinationIn, M, a, z, u, v, n, l.Apply(i), b.TermAs[Fun[Nat, Nat]]("λj:num. L(i, j)"))),
						"l(i)·u lies in M",
						"the v-part of the left side lies in M",
						"the left side lies in M")
					rightParts := b.Conjuncts(
						GroupPremises(
							monoid,
							uIn,
							vIn,
							At(combinationIn, M, a, z, u, v, n, t.Apply(i), b.TermAs[Fun[Nat, Nat]]("λj:num. R(i, j)"))),
						"t(i)·u lies in M",
						"the v-part of the right side lies in M",
						"the right side lies in M")
					b.Show(
						"repeat the row c(i) times",
						By(
							monoid,
							reflexiveZero,
							additive,
							leftParts[2],
							rightParts[2],
							isRow,
							rows.At(i),
							At(repeated, M, a, z, r, left, right, b.TermAs[Nat]("c(i)")),
							At(comm_monoid.PowIn.Read(monoid), left, b.TermAs[Nat]("c(i)")),
							At(comm_monoid.PowIn.Read(monoid), right, b.TermAs[Nat]("c(i)"))))
				}))
			summed := arg.Have(
				"summing the rows compares the totals",
				"r(module_sum(a, "+
					"        z, "+
					"        {i:num | i < m}, "+
					"        λi:num. «times»(c(i), «combination»(l(i), λj:num. L(i, j)))), "+
					"    module_sum(a, "+
					"        z, "+
					"        {i:num | i < m}, "+
					"        λi:num. «times»(c(i), «combination»(t(i), λj:num. R(i, j)))))",
				By(
					monoid,
					reflexiveZero,
					additive,
					num_segment.FiniteBelowStrict.At(m),
					scaledRows,
					At(
						finite_sum.ModuleSumCompare,
						M,
						a,
						z,
						r,
						rowSet,
						arg.TermAs[Fun[Nat, A]]("λi:num. «times»(c(i), «combination»(l(i), λj:num. L(i, j)))"),
						arg.TermAs[Fun[Nat, A]]("λi:num. «times»(c(i), «combination»(t(i), λj:num. R(i, j)))"))))
			leftTotal := arg.Have(
				"the left total regroups by coordinates",
				"module_sum(a, "+
					"    z, "+
					"    {i:num | i < m}, "+
					"    λi:num. «times»(c(i), «combination»(l(i), λj:num. L(i, j)))) = "+
					"«combination»(Σ_{i<m} c(i) * l(i), λj:num. Σ_{i<m} c(i) * L(i, j))",
				By(monoid, uIn, vIn, At(regroup, M, a, z, u, v, m, n, c, l, L)))
			rightTotal := arg.Have(
				"and so does the right total",
				"module_sum(a, "+
					"    z, "+
					"    {i:num | i < m}, "+
					"    λi:num. «times»(c(i), «combination»(t(i), λj:num. R(i, j)))) = "+
					"«combination»(Σ_{i<m} c(i) * t(i), λj:num. Σ_{i<m} c(i) * R(i, j))",
				By(monoid, uIn, vIn, At(regroup, M, a, z, u, v, m, n, c, t, R)))
			sameLinear := arg.Have(
				"the two v-parts agree, column by column",
				"«linear»(λj:num. Σ_{i<m} c(i) * L(i, j)) = «linear»(λj:num. Σ_{i<m} c(i) * R(i, j))",
				By(
					balanced,
					finite_sum.ModuleSumCongruence.At(
						a,
						z,
						arg.TermAs[Set[Nat]]("{j:num | j < n}"),
						arg.TermAs[Fun[Nat, A]]("λj:num. «times»(Σ_{i<m} c(i) * L(i, j), v(j))"),
						arg.TermAs[Fun[Nat, A]]("λj:num. «times»(Σ_{i<m} c(i) * R(i, j), v(j))"))))
			gap := arg.TermAs[Nat]("Σ_{i<m} c(i) * l(i) - Σ_{i<m} c(i) * t(i)")
			below := arg.TermAs[Nat]("Σ_{i<m} c(i) * t(i)")
			gapPositive := arg.Have(
				"the gap Σ c(i)·l(i) − Σ c(i)·t(i) is positive",
				"0 < Σ_{i<m} c(i) * l(i) - Σ_{i<m} c(i) * t(i)",
				ByArith(unitDrops))
			rightParts := arg.Conjuncts(
				GroupPremises(
					monoid,
					uIn,
					vIn,
					At(
						combinationIn,
						M,
						a,
						z,
						u,
						v,
						n,
						below,
						arg.TermAs[Fun[Nat, Nat]]("λj:num. Σ_{i<m} c(i) * R(i, j)"))),
				"(Σ c(i)·t(i))·u lies in M",
				"the v-part of the right total lies in M",
				"the right total lies in M")
			gapRestores := arg.Have(
				"the gap and Σ c(i)·t(i) add up to Σ c(i)·l(i)",
				"(Σ_{i<m} c(i) * l(i) - Σ_{i<m} c(i) * t(i)) + Σ_{i<m} c(i) * t(i) = Σ_{i<m} c(i) * l(i)",
				ByArith(unitDrops))
			gapIn := arg.Have(
				"gap copies of u lie in M",
				"«times»(Σ_{i<m} c(i) * l(i) - Σ_{i<m} c(i) * t(i), u) ∈ M",
				By(uIn, At(comm_monoid.PowIn.Read(monoid), u, gap)))
			splitUnits := arg.Have(
				"(Σ c(i)·l(i))·u is gap copies of u plus (Σ c(i)·t(i))·u",
				"«times»(Σ_{i<m} c(i) * l(i), u) = "+
					"a(«times»(Σ_{i<m} c(i) * l(i) - Σ_{i<m} c(i) * t(i), u), «times»(Σ_{i<m} c(i) * t(i), u))",
				By(uIn, gapRestores, At(comm_monoid.PowAddOn.Read(monoid), u, gap, below)))
			absorbs := arg.Have(
				"so the left total is gap copies of u plus the right total",
				"«combination»(Σ_{i<m} c(i) * l(i), λj:num. Σ_{i<m} c(i) * L(i, j)) = "+
					"a(«times»(Σ_{i<m} c(i) * l(i) - Σ_{i<m} c(i) * t(i), u), "+
					"    «combination»(Σ_{i<m} c(i) * t(i), λj:num. Σ_{i<m} c(i) * R(i, j)))",
				By(
					splitUnits,
					sameLinear,
					gapIn,
					rightParts[0],
					rightParts[1],
					At(
						comm_monoid.AssocOn.Read(monoid),
						arg.TermAs[A]("«times»(Σ_{i<m} c(i) * l(i) - Σ_{i<m} c(i) * t(i), u)"),
						arg.TermAs[A]("«times»(Σ_{i<m} c(i) * t(i), u)"),
						arg.TermAs[A]("«linear»(λj:num. Σ_{i<m} c(i) * R(i, j))"))))
			arg.Show(
				"the totals would absorb a positive number of copies of u",
				By(
					summed,
					leftTotal,
					rightTotal,
					absorbs,
					rightParts[2],
					gapPositive,
					unabsorbed.At(
						arg.TermAs[A]("«combination»(Σ_{i<m} c(i) * t(i), λj:num. Σ_{i<m} c(i) * R(i, j))"),
						gap)))
		})
	}),
})}

// commonDenominator — finitely many rationals w(0), …, w(m − 1) have a
// common denominator: one positive natural d makes every d·w(i) an integer.
// They are the values of w on the indices below m, a finite set of
// rationals.
func commonDenominator(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀w:(num → real). ∀m:num.",
		Hypotheses: []string{"∀i:num. i < m ⇒ rational(w(i))"},
		Conclusion: "∃d:num. 0 < d ∧ (∀i:num. i < m ⇒ integer(real_of_num(d) * w(i)))",
	}, func(arg *Argument, w *Arrow[Nat, Real], m *Expr[Nat], rationalEntries Fact) {
		indices := arg.TermAs[Set[Nat]]("{i:num | i < m}")
		values := arg.TermAs[Set[Real]]("image(w, {i:num | i < m})")
		valuesFinite := arg.Have(
			"the values of w below m form a finite set",
			"finite(image(w, {i:num | i < m}))",
			By(num_segment.FiniteBelowStrict.At(m), finite_set.FiniteImage.At(w, indices)))
		valuesRational := arg.Have(
			"of rationals",
			"∀r:real. r ∈ image(w, {i:num | i < m}) ⇒ rational(r)",
			BySets(rationalEntries))
		d, common := arg.ObtainAs[Nat](
			"so they have a common denominator d",
			"∃d:num. "+
				"    0 < d ∧ "+
				"    (∀r:real. r ∈ image(w, {i:num | i < m}) ⇒ ∃z:int. real_of_num(d) * r = real_of_int(z))",
			Named("d"),
			By(valuesFinite, valuesRational, rational.RationalCommonDenominator.At(values)))
		dParts := arg.Conjuncts(
			common,
			"d is positive",
			"d clears every value")
		arg.Take(d)
		arg.Show(
			"d·w(i) is an integer for every i < m",
			SplitConj(
				Case(
					"d is positive",
					By(dParts[0])),
				Case(
					"d clears every w(i)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						isIndex := b.Assume()
						value := b.Have(
							"w(i) is one of the values",
							"w(i) ∈ image(w, {i:num | i < m})",
							BySets(isIndex))
						_, cleared := b.ObtainAs[Int](
							"d·w(i) is an integer z",
							"∃z:int. real_of_num(d) * w(i) = real_of_int(z)",
							Named("z"),
							By(value, dParts[1].At(w.Apply(i))))
						b.Show(
							"and the image of an integer is one",
							By(cleared, real_int.RepresentativeIsInteger))
					}))))
	})
}

// rationalCertificate — Farkas' lemma for a finite system with rational
// coefficients: if no y satisfies Σⱼ A(i, j)·y(j) ≤ b(i) on the rows i < m,
// nonnegative rational weights w on the rows cancel every column and make
// Σᵢ w(i)·b(i) negative. Projecting out all n columns leaves finitely many
// certificates, which decide the system with no variables left; the zero
// vector fails one of them.
func rationalCertificate(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀m n:num. ∀A:(num → num → real). ∀b:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < m ∧ j < n ⇒ rational(A(i, j))",
			"¬(∃y:(num → real). ∀i:num. i < m ⇒ Σ_{j<n} A(i, j) * y(j) ≤ b(i))",
		},
		Conclusion: "∃w:(num → real). " +
			"    (∀i:num. i < m ⇒ &0 ≤ w(i) ∧ rational(w(i))) ∧ " +
			"    (∀j:num. j < n ⇒ Σ_{i<m} w(i) * A(i, j) = &0) ∧ " +
			"    Σ_{i<m} w(i) * b(i) < &0",
	}, func(
		arg *Argument,
		m, n *Expr[Nat],
		A *Arrow2[Nat, Nat, Real],
		b *Arrow[Nat, Real],
		rationalEntries, infeasible Fact,
	) {
		noColumnsKept := arg.Have(
			"no column is kept",
			"0 ≤ n",
			ByArith())
		_, projection := arg.UnpackAs[Set[Fun[Nat, Real]]](
			GroupPremises(
				noColumnsKept, At(finite_polyhedra.FiniteProjection, m, n, arg.TermAs[Nat]("0"), A, b)),
			"C")
		parts := arg.Conjuncts(
			projection,
			"there are finitely many certificates",
			"each certificate is nonnegative, rational, and cancels every column",
			"the certificates decide the projected system")
		w, violated := arg.ObtainAs[Fun[Nat, Real]](
			"the system being infeasible, the empty assignment fails some certificate w",
			"∃w:(num → real). w ∈ C ∧ ¬(Σ_{i<m} w(i) * (Σ_{j<0} A(i, j) * &0 - b(i)) ≤ &0)",
			Named("w"),
			By(infeasible, parts[2].At(arg.TermAs[Fun[Nat, Real]]("λj:num. real_of_num(0)"))))
		wParts := arg.Conjuncts(
			violated,
			"w is a certificate",
			"w is violated with no columns")
		properties := arg.Conjuncts(
			GroupPremises(wParts[0], parts[1].At(w)),
			"w is nonnegative and rational on the rows",
			"w cancels every column")
		arg.Take(w)
		arg.Show(
			"w is the certificate",
			SplitConjAll(
				Case(
					"w is nonnegative and rational",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						isRow := c.Assume()
						c.Show(
							"the entries are rational",
							By(properties[0].At(i), isRow, rationalEntries))
					})),
				Case(
					"w cancels every column",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						isColumn := c.Assume()
						c.Show(
							"every column is projected out",
							ByArith(properties[1].At(j), isColumn))
					})),
				Case(
					"Σ w(i)·b(i) is negative",
					Derive(func(c *Argument) {
						emptyRows := c.Have(
							"with no columns a row reads −w(i)·b(i)",
							"∀i:num. w(i) * (Σ_{j<0} A(i, j) * &0 - b(i)) = -(w(i) * b(i))",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("i")
								e.Show(
									"the empty sum is zero",
									ByArith(real_sum.BelowClauses.At(e.TermAs[Fun[Nat, Real]]("λj:num. A(i, j) * &0"))))
							}))
						asNegated := c.Have(
							"so the violated sum is −Σ w(i)·b(i)",
							"Σ_{i<m} w(i) * (Σ_{j<0} A(i, j) * &0 - b(i)) = Σ_{i<m} -(w(i) * b(i))",
							By(
								emptyRows,
								real_sum.CongruenceEverywhere.At(
									arg.TermAs[Set[Nat]]("{i:num | i < m}"),
									c.TermAs[Fun[Nat, Real]]("λi:num. w(i) * (Σ_{j<0} A(i, j) * &0 - b(i))"),
									c.TermAs[Fun[Nat, Real]]("λi:num. -(w(i) * b(i))"))))
						c.Show(
							"−Σ w(i)·b(i) > 0",
							ByArith(
								wParts[1],
								asNegated,
								real_sum.Neg.At(
									c.TermAs[Fun[Nat, Real]]("λi:num. w(i) * b(i)"),
									arg.TermAs[Set[Nat]]("{i:num | i < m}"))))
					}))))
	})
}

// naturalCertificate — the certificate of an infeasible rational system can
// be taken with natural weights: a common denominator d of the rational
// weights w makes every d·w(i) a natural number c(i), and scaling by d > 0
// keeps both properties.
func naturalCertificate(ctx *Script, rationalWeights, common *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀m n:num. ∀A:(num → num → real). ∀b:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < m ∧ j < n ⇒ rational(A(i, j))",
			"¬(∃y:(num → real). ∀i:num. i < m ⇒ Σ_{j<n} A(i, j) * y(j) ≤ b(i))",
		},
		Conclusion: "∃c:(num → num). " +
			"    (∀j:num. j < n ⇒ Σ_{i<m} real_of_num(c(i)) * A(i, j) = &0) ∧ " +
			"    Σ_{i<m} real_of_num(c(i)) * b(i) < &0",
	}, func(
		arg *Argument,
		m, n *Expr[Nat],
		A *Arrow2[Nat, Nat, Real],
		b *Arrow[Nat, Real],
		rationalEntries, infeasible Fact,
	) {
		w, rational := arg.UnpackAs[Fun[Nat, Real]](
			GroupPremises(rationalEntries, infeasible, At(rationalWeights, m, n, A, b)),
			"w")
		wParts := arg.Conjuncts(
			rational,
			"w is nonnegative and rational",
			"w cancels every column",
			"w makes the constants negative")
		_, denominator := arg.ObtainAs[Nat](
			"the weights have a common denominator d",
			"∃d:num. 0 < d ∧ (∀i:num. i < m ⇒ integer(real_of_num(d) * w(i)))",
			Named("d"),
			By(wParts[0], At(common, w, m)))
		dParts := arg.Conjuncts(
			denominator,
			"d is positive",
			"each d·w(i) is an integer")
		natural := arg.Have(
			"each d·w(i) is a natural number",
			"∀i:num. ∃k:num. i < m ⇒ real_of_num(k) = real_of_num(d) * w(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Cases(c.TermAs[Bool]("i < m"))
				c.When(
					"on a row, d·w(i) is a nonnegative integer",
					func(e *Argument, isRow Fact) {
						k, absolute := e.UnpackAs[Nat](
							e.Unfolded(GroupPremises(isRow, dParts[1].At(i)), real_int.IntegerDef),
							"k")
						e.Take(k)
						nonnegative := e.Have(
							"d·w(i) is nonnegative",
							"&0 ≤ real_of_num(d) * w(i)",
							ByArith(wParts[0].At(i), isRow))
						e.Show(
							"so it is its own absolute value k",
							By(
								nonnegative,
								absolute,
								real_sgn_abs.AbsFixedIffNonneg.At(e.TermAs[Real]("real_of_num(d) * w(i)"))))
					})
				c.Otherwise(
					"off the rows any k serves",
					func(e *Argument, notRow Fact) {
						e.Take(e.TermAs[Nat]("0"))
						e.Show(
							"the row condition fails",
							By(notRow))
					})
			}))
		c, scaled := arg.ObtainAs[Fun[Nat, Nat]](
			"choose them as one function c",
			"∃c:(num → num). ∀i:num. i < m ⇒ real_of_num(c(i)) = real_of_num(d) * w(i)",
			Named("c"),
			By(natural))
		arg.Take(c)
		arg.Show(
			"c = d·w is a natural certificate",
			SplitConj(
				Case(
					"c cancels every column",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						isColumn := e.Assume()
						e.Show(
							"d times a vanishing column sum",
							ByArith(
								scaled,
								wParts[1].At(j),
								isColumn,
								At(
									real_sum.ScaledWeights,
									m,
									e.TermAs[Real]("real_of_num(d)"),
									w,
									e.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(c(i))"),
									e.TermAs[Fun[Nat, Real]]("λi:num. A(i, j)"))))
					})),
				Case(
					"Σ c(i)·b(i) is negative",
					ByArith(
						scaled,
						wParts[2],
						dParts[0],
						At(
							real_sum.ScaledWeights,
							m,
							arg.TermAs[Real]("real_of_num(d)"),
							w,
							arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(c(i))"),
							b),
						real_order_ring.LessThanMulLeft.At(
							arg.TermAs[Real]("real_of_num(d)"),
							arg.TermAs[Real]("Σ_{i<m} w(i) * b(i)"),
							arg.TermAs[Real]("&0"))))))
	})
}

// compareRepeatedSums — k copies of x compare with k copies of y when x ≤ y:
// they are the sums of the constant terms x and y over k indices.
func compareRepeatedSums(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:set(A). ∀a:(A → A → A). ∀z:A. ∀r:(A → A → bool). ∀x y:A. ∀k:num.",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"x ∈ M",
			"y ∈ M",
			"r(x, y)",
		},
		Conclusion: "r(monoid_pow(a, z, x, k), monoid_pow(a, z, y, k))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z *Expr[A],
		r *Arrow2[A, A, Bool],
		x, y *Expr[A],
		k *Expr[Nat],
		monoid, reflexiveZero, additive, xIn, yIn, compared Fact,
	) {
		indices := arg.TermAs[Set[Nat]]("{j:num | j < k}")
		finite := arg.Have(
			"there are finitely many indices below k",
			"finite({j:num | j < k})",
			By(num_segment.FiniteBelowStrict.At(k)))
		sums := arg.Have(
			"the sum of x over them is below the sum of y",
			"r(module_sum(a, z, {j:num | j < k}, λi:num. x), module_sum(a, z, {j:num | j < k}, λi:num. y))",
			By(
				monoid,
				reflexiveZero,
				additive,
				finite,
				xIn,
				yIn,
				compared,
				At(
					finite_sum.ModuleSumCompare,
					M,
					a,
					z,
					r,
					indices,
					arg.TermAs[Fun[Nat, A]]("λi:num. x"),
					arg.TermAs[Fun[Nat, A]]("λi:num. y"))))
		constantSums := arg.Have(
			"a constant summed over k indices is k copies of it",
			"module_sum(a, z, {j:num | j < k}, λi:num. x) = monoid_pow(a, z, x, k) ∧ "+
				"module_sum(a, z, {j:num | j < k}, λi:num. y) = monoid_pow(a, z, y, k)",
			By(
				xIn,
				yIn,
				finite,
				num_segment.CardBelowStrict.At(k),
				At(finite_sum.ModuleSumConstant.Read(monoid), indices, x),
				At(finite_sum.ModuleSumConstant.Read(monoid), indices, y)))
		arg.Show(
			"so k copies of x are below k copies of y",
			By(sums, constantSums))
	})
}

// combinationInCarrier — a combination k·u + Σⱼ K(j)·v(j) of elements of M
// lies in M, and so do its two parts.
func combinationInCarrier(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀M:set(A). ∀a:(A → A → A). ∀z u:A. ∀v:(num → A). ∀n k:num. ∀K:(num → num).",
		Hypotheses: []string{"comm_monoid_on(M, a, z)", "u ∈ M", "∀j:num. j < n ⇒ v(j) ∈ M"},
		Conclusion: "«times»(k, u) ∈ M ∧ «linear»(K) ∈ M ∧ «combination»(k, K) ∈ M",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z, u *Expr[A],
		v *Arrow[Nat, A],
		n, k *Expr[Nat],
		K *Arrow[Nat, Nat],
		monoid, uIn, vIn Fact,
	) {
		termsIn := arg.Have(
			"each K(j)·v(j) lies in M",
			"∀j:num. j ∈ {j:num | j < n} ⇒ «times»(K(j), v(j)) ∈ M",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				isColumn := b.Assume()
				b.Show(
					"a multiple of v(j)",
					By(isColumn, vIn.At(j), At(comm_monoid.PowIn.Read(monoid), v.Apply(j), K.Apply(j))))
			}))
		unitPart := arg.Have(
			"k·u lies in M",
			"«times»(k, u) ∈ M",
			By(uIn, At(comm_monoid.PowIn.Read(monoid), u, k)))
		linearPart := arg.Have(
			"Σⱼ K(j)·v(j) lies in M",
			"«linear»(K) ∈ M",
			By(
				termsIn,
				num_segment.FiniteBelowStrict.At(n),
				At(
					finite_sum.ModuleSumIn.Read(monoid),
					arg.TermAs[Set[Nat]]("{j:num | j < n}"),
					arg.TermAs[Fun[Nat, A]]("λj:num. «times»(K(j), v(j))"))))
		arg.Show(
			"and so does their sum",
			By(
				unitPart,
				linearPart,
				At(comm_monoid.OpIn.Read(monoid), arg.TermAs[A]("«times»(k, u)"), arg.TermAs[A]("«linear»(K)"))))
	})
}

// regroupCertificateRows — c(i) copies of the combinations
// l(i)·u + Σⱼ L(i, j)·v(j), summed over the rows, regroup by coordinates into
// (Σᵢ c(i)·l(i))·u + Σⱼ (Σᵢ c(i)·L(i, j))·v(j): copies distribute over sums
// and multiply, and the double sum swaps.
func regroupCertificateRows(ctx *Script, combinationIn *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:set(A). " +
			"∀a:(A → A → A). " +
			"∀z u:A. " +
			"∀v:(num → A). " +
			"∀m n:num. " +
			"∀c l:(num → num). " +
			"∀L:(num → num → num).",
		Hypotheses: []string{"comm_monoid_on(M, a, z)", "u ∈ M", "∀j:num. j < n ⇒ v(j) ∈ M"},
		Conclusion: "module_sum(a, " +
			"    z, " +
			"    {i:num | i < m}, " +
			"    λi:num. «times»(c(i), «combination»(l(i), λj:num. L(i, j)))) = " +
			"«combination»(Σ_{i<m} c(i) * l(i), λj:num. Σ_{i<m} c(i) * L(i, j))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z, u *Expr[A],
		v *Arrow[Nat, A],
		m, n *Expr[Nat],
		c, l *Arrow[Nat, Nat],
		L *Arrow2[Nat, Nat, Nat],
		monoid, uIn, vIn Fact,
	) {
		rowSet := arg.TermAs[Set[Nat]]("{i:num | i < m}")
		columnSet := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		rowsFinite := arg.Have(
			"there are finitely many rows and columns",
			"finite({i:num | i < m}) ∧ finite({j:num | j < n})",
			By(num_segment.FiniteBelowStrict.At(m), num_segment.FiniteBelowStrict.At(n)))
		termsIn := arg.Have(
			"every term (c(i)·L(i, j))·v(j) lies in M",
			"∀i j:num. i ∈ {i:num | i < m} ∧ j ∈ {j:num | j < n} ⇒ «times»(c(i) * L(i, j), v(j)) ∈ M",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				inRange := b.Conjuncts(
					b.Assume(),
					"i is a row",
					"j is a column")
				b.Show(
					"a multiple of v(j)",
					By(
						inRange[1],
						vIn.At(j),
						At(comm_monoid.PowIn.Read(monoid), v.Apply(j), b.TermAs[Nat]("c(i) * L(i, j)"))))
			}))
		eachRow := arg.Have(
			"c(i) copies of row i are (c(i)·l(i))·u + Σⱼ (c(i)·L(i, j))·v(j)",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < m}"},
				Conclusion: "«times»(c(i), «combination»(l(i), λj:num. L(i, j))) = " +
					"«combination»(c(i) * l(i), λj:num. c(i) * L(i, j))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Assume()
				rowCopies := c.Apply(i)
				unitPart := b.TermAs[A]("«times»(l(i), u)")
				linearPart := b.TermAs[A]("«linear»(λj:num. L(i, j))")
				parts := b.Conjuncts(
					GroupPremises(
						monoid,
						uIn,
						vIn,
						At(combinationIn, M, a, z, u, v, n, l.Apply(i), b.TermAs[Fun[Nat, Nat]]("λj:num. L(i, j)"))),
					"l(i)·u lies in M",
					"Σⱼ L(i, j)·v(j) lies in M",
					"row i lies in M")
				distribute := b.Have(
					"copies distribute over the sum of the two parts",
					"«times»(c(i), «combination»(l(i), λj:num. L(i, j))) = "+
						"a(«times»(c(i), «times»(l(i), u)), «times»(c(i), «linear»(λj:num. L(i, j))))",
					By(parts[0], parts[1], At(comm_monoid.MulPowOn.Read(monoid), unitPart, linearPart, rowCopies)))
				unitCopies := b.Have(
					"c(i) copies of l(i)·u are (c(i)·l(i))·u",
					"«times»(c(i), «times»(l(i), u)) = «times»(c(i) * l(i), u)",
					By(
						uIn,
						At(comm_monoid.PowPowOn.Read(monoid), u, l.Apply(i), rowCopies),
						nat_arith.MulSym.At(l.Apply(i), rowCopies)))
				copiesAdd := b.Have(
					"taking c(i) copies preserves sums",
					"∀s w:A. s ∈ M ∧ w ∈ M ⇒ «times»(c(i), a(s, w)) = a(«times»(c(i), s), «times»(c(i), w))",
					Derive(func(e *Argument) {
						s := e.FixAs[A]("s")
						w := e.FixAs[A]("w")
						inM := e.Assume()
						e.Show(
							"the power of a sum",
							By(inM, At(comm_monoid.MulPowOn.Read(monoid), s, w, rowCopies)))
					}))
				rowTermsIn := b.Have(
					"each L(i, j)·v(j) lies in M",
					"∀j:num. j ∈ {j:num | j < n} ⇒ «times»(L(i, j), v(j)) ∈ M",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						isColumn := e.Assume()
						e.Show(
							"a multiple of v(j)",
							By(isColumn, vIn.At(j), At(comm_monoid.PowIn.Read(monoid), v.Apply(j), e.TermAs[Nat]("L(i, j)"))))
					}))
				throughSum := b.Have(
					"so c(i) copies pass through the sum over the columns",
					"«times»(c(i), «linear»(λj:num. L(i, j))) = "+
						"module_sum(a, z, {j:num | j < n}, λj:num. «times»(c(i), «times»(L(i, j), v(j))))",
					By(
						copiesAdd,
						rowTermsIn,
						rowsFinite,
						At(comm_monoid.IdentityPowOn.Read(monoid), rowCopies),
						At(
							finite_sum.ModuleSumMonoidHomomorphism.Read(monoid),
							a,
							z,
							b.TermAs[Fun[A, A]]("λx:A. «times»(c(i), x)"),
							columnSet,
							b.TermAs[Fun[Nat, A]]("λj:num. «times»(L(i, j), v(j))"))))
				columnCopies := b.Have(
					"c(i) copies of L(i, j)·v(j) are (c(i)·L(i, j))·v(j)",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j ∈ {j:num | j < n}"},
						Conclusion: "«times»(c(i), «times»(L(i, j), v(j))) = «times»(c(i) * L(i, j), v(j))",
					},
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						isColumn := e.Assume()
						entry := e.TermAs[Nat]("L(i, j)")
						e.Show(
							"powers multiply",
							By(
								isColumn,
								vIn.At(j),
								At(comm_monoid.PowPowOn.Read(monoid), v.Apply(j), entry, rowCopies),
								nat_arith.MulSym.At(entry, rowCopies)))
					}))
				linearCopies := b.Have(
					"so c(i) copies of the v-part are Σⱼ (c(i)·L(i, j))·v(j)",
					"module_sum(a, z, {j:num | j < n}, λj:num. «times»(c(i), «times»(L(i, j), v(j)))) = "+
						"«linear»(λj:num. c(i) * L(i, j))",
					By(
						columnCopies,
						finite_sum.ModuleSumCongruence.At(
							a,
							z,
							columnSet,
							b.TermAs[Fun[Nat, A]]("λj:num. «times»(c(i), «times»(L(i, j), v(j)))"),
							b.TermAs[Fun[Nat, A]]("λj:num. «times»(c(i) * L(i, j), v(j))"))))
				b.Show(
					"assemble the two parts",
					By(distribute, unitCopies, throughSum, linearCopies))
			}))
		rowsRegrouped := arg.Have(
			"so the rows regroup term by term",
			"module_sum(a, "+
				"    z, "+
				"    {i:num | i < m}, "+
				"    λi:num. «times»(c(i), «combination»(l(i), λj:num. L(i, j)))) = "+
				"module_sum(a, z, {i:num | i < m}, λi:num. «combination»(c(i) * l(i), λj:num. c(i) * L(i, j)))",
			By(
				eachRow,
				finite_sum.ModuleSumCongruence.At(
					a,
					z,
					rowSet,
					arg.TermAs[Fun[Nat, A]]("λi:num. «times»(c(i), «combination»(l(i), λj:num. L(i, j)))"),
					arg.TermAs[Fun[Nat, A]]("λi:num. «combination»(c(i) * l(i), λj:num. c(i) * L(i, j))"))))
		partsIn := arg.Have(
			"the two parts of each regrouped row lie in M",
			"∀i:num. i ∈ {i:num | i < m} ⇒ «times»(c(i) * l(i), u) ∈ M ∧ «linear»(λj:num. c(i) * L(i, j)) ∈ M",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				parts := b.Conjuncts(
					GroupPremises(
						monoid,
						uIn,
						vIn,
						At(
							combinationIn,
							M,
							a,
							z,
							u,
							v,
							n,
							b.TermAs[Nat]("c(i) * l(i)"),
							b.TermAs[Fun[Nat, Nat]]("λj:num. c(i) * L(i, j)"))),
					"(c(i)·l(i))·u lies in M",
					"Σⱼ (c(i)·L(i, j))·v(j) lies in M",
					"the regrouped row lies in M")
				b.Show(
					"both parts",
					By(parts[0], parts[1]))
			}))
		split := arg.Have(
			"the sum splits into the u-part and the v-part",
			"module_sum(a, z, {i:num | i < m}, λi:num. «combination»(c(i) * l(i), λj:num. c(i) * L(i, j))) = "+
				"a(module_sum(a, z, {i:num | i < m}, λi:num. «times»(c(i) * l(i), u)), "+
				"    module_sum(a, z, {i:num | i < m}, λi:num. «linear»(λj:num. c(i) * L(i, j))))",
			By(
				partsIn,
				rowsFinite,
				At(
					finite_sum.ModuleSumAdd.Read(monoid),
					rowSet,
					arg.TermAs[Fun[Nat, A]]("λi:num. «times»(c(i) * l(i), u)"),
					arg.TermAs[Fun[Nat, A]]("λi:num. «linear»(λj:num. c(i) * L(i, j))"))))
		unitTotal := arg.Have(
			"the u-part is (Σᵢ c(i)·l(i))·u",
			"module_sum(a, z, {i:num | i < m}, λi:num. «times»(c(i) * l(i), u)) = "+
				"«times»(Σ_{i<m} c(i) * l(i), u)",
			By(
				uIn,
				rowsFinite,
				At(finite_sum.PowNatSum.Read(monoid), u, rowSet, arg.TermAs[Fun[Nat, Nat]]("λi:num. c(i) * l(i)"))))
		swapped := arg.Have(
			"the v-part sums over the columns first",
			"module_sum(a, z, {i:num | i < m}, λi:num. «linear»(λj:num. c(i) * L(i, j))) = "+
				"module_sum(a, "+
				"    z, "+
				"    {j:num | j < n}, "+
				"    λj:num. module_sum(a, z, {i:num | i < m}, λi:num. «times»(c(i) * L(i, j), v(j))))",
			By(
				rowsFinite,
				termsIn,
				At(
					finite_sum.ModuleSumSwap.Read(monoid),
					rowSet,
					columnSet,
					arg.TermAs[Fun2[Nat, Nat, A]]("λi j:num. «times»(c(i) * L(i, j), v(j))"))))
		columnTotals := arg.Have(
			"each column total is (Σᵢ c(i)·L(i, j))·v(j)",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < n}"},
				Conclusion: "module_sum(a, z, {i:num | i < m}, λi:num. «times»(c(i) * L(i, j), v(j))) = " +
					"«times»(Σ_{i<m} c(i) * L(i, j), v(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				isColumn := b.Assume()
				b.Show(
					"copies of v(j) add",
					By(
						isColumn,
						vIn.At(j),
						rowsFinite,
						At(
							finite_sum.PowNatSum.Read(monoid),
							v.Apply(j),
							rowSet,
							b.TermAs[Fun[Nat, Nat]]("λi:num. c(i) * L(i, j)"))))
			}))
		linearTotal := arg.Have(
			"so the v-part is Σⱼ (Σᵢ c(i)·L(i, j))·v(j)",
			"module_sum(a, "+
				"    z, "+
				"    {j:num | j < n}, "+
				"    λj:num. module_sum(a, z, {i:num | i < m}, λi:num. «times»(c(i) * L(i, j), v(j)))) = "+
				"«linear»(λj:num. Σ_{i<m} c(i) * L(i, j))",
			By(
				columnTotals,
				finite_sum.ModuleSumCongruence.At(
					a,
					z,
					columnSet,
					arg.TermAs[Fun[Nat, A]](
						"λj:num. module_sum(a, z, {i:num | i < m}, λi:num. «times»(c(i) * L(i, j), v(j)))"),
					arg.TermAs[Fun[Nat, A]]("λj:num. «times»(Σ_{i<m} c(i) * L(i, j), v(j))"))))
		arg.Show(
			"assemble the u-part and the v-part",
			By(rowsRegrouped, split, unitTotal, swapped, linearTotal))
	})
}
