package determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// DeterminantRingMap — a ring homomorphism commutes with the determinant:
// the image of det P is the determinant of the matrix of the images of the
// entries. The map passes through the Leibniz sum term by term: it keeps
// each sign, one or minus one, and each product of entries, as a
// homomorphism of the multiplicative monoids.
var DeterminantRingMap = determinantRingMapThm{family.Add(registry.ProofEntry{
	Name: "DeterminantRingMap",
	Key:  "prop_37ddd6e6b1e02f1d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"matrix_over(R, n, P)",
		},
		Conclusion: "f(determinant(R, n, P)) = determinant(T, n, λi:num. λj:num. f(P(i, j)))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{k:num | k < n}"},
			{Name: "product", Text: "λq:permutation(num). " +
				"    module_sum(R.mul, R.one, «indices», λk:num. P(k, permutation_map(q, k)))"},
			{Name: "imageProduct", Text: "λq:permutation(num). " +
				"    module_sum(T.mul, T.one, «indices», λk:num. f(P(k, permutation_map(q, k))))"},
			{Name: "sourceSign", Text: "λq:permutation(num). " +
				"    COND(permutation_even(n, q), R.one, R.neg(R.one))"},
			{Name: "imageSign", Text: "λq:permutation(num). COND(permutation_even(n, q), T.one, T.neg(T.one))"},
			{Name: "term", Text: "λq:permutation(num). R.mul(«sourceSign»(q), «product»(q))"},
			{Name: "imageTerm", Text: "λq:permutation(num). T.mul(«imageSign»(q), «imageProduct»(q))"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			n *Expr[Nat],
			P *Arrow2[Nat, Nat, A],
			hom, over Fact,
		) {
			ring := ring_homomorphism.Source.Read(hom)
			monoid := comm_ring.MulMonoidOn.Read(ring)
			entries := a.Have(
				"every matrix entry belongs to the source ring",
				"∀i j:num. P(i, j) ∈ R.carrier",
				By(over, At(matrix.MatrixOverEntries.Read(ring), n, P)))
			finiteRows := a.Have(
				"the set of rows is finite",
				"finite(«indices»)",
				By(At(num_segment.FiniteBelowStrict, n)))
			finitePermutations := a.Have(
				"the permutations of the rows form a finite set",
				"finite(symmetric_group(«indices»))",
				By(
					finiteRows,
					At(symmetric_group.SymmetricGroupFinite.Inst[Nat](), a.TermAs[Set[Nat]]("«indices»"))))
			mapProducts := a.Have(
				"the map takes the product down the rows to the product of the images",
				"∀q:permutation(num). f(«product»(q)) = «imageProduct»(q)",
				By(
					ring_homomorphism.MapOne.Read(hom),
					ring_homomorphism.MapMul.Read(hom),
					finiteRows,
					entries,
					At(
						finite_sum.ModuleSumMonoidHomomorphism.Read(monoid),
						a.TermAs[Op[B]]("T.mul"),
						a.TermAs[B]("T.one"),
						f,
						a.TermAs[Set[Nat]]("«indices»"))))
			mapSigns := a.Have(
				"the map preserves each permutation sign",
				"∀q:permutation(num). f(«sourceSign»(q)) = «imageSign»(q)",
				By(
					comm_ring.OneIn.Read(ring),
					ring_homomorphism.MapOne.Read(hom),
					At(ring_homomorphism.MapNeg.Read(hom), a.TermAs[A]("R.one"))))
			mapTerms := a.Have(
				"the map preserves each signed product",
				"∀q:permutation(num). «term»(q) ∈ R.carrier ∧ f(«term»(q)) = «imageTerm»(q)",
				Derive(func(b *Argument) {
					q := b.FixAs[Permutation[Nat]]("q")
					b.Show(
						"multiplicativity combines the sign and product formulas",
						By(
							At(mapSigns, q),
							At(mapProducts, q),
							over,
							LeibnizFactorsIn.Read(ring).At(n, P, q),
							At(ring_homomorphism.MapMul.Read(hom), b.TermAs[A]("«sourceSign»(q)"), b.TermAs[A]("«product»(q)")),
							At(comm_ring.MulIn.Read(ring), b.TermAs[A]("«sourceSign»(q)"), b.TermAs[A]("«product»(q)"))))
				}))
			mapSum := a.Have(
				"the map takes the Leibniz sum to the sum of the images",
				"f(module_sum(R.add, R.zero, symmetric_group(«indices»), «term»)) = "+
					"module_sum(T.add, T.zero, symmetric_group(«indices»), λq:permutation(num). f(«term»(q)))",
				By(
					finitePermutations,
					mapTerms,
					At(
						ring_homomorphism.MapSum.Read(hom),
						a.TermAs[Set[Permutation[Nat]]]("symmetric_group(«indices»)"),
						a.TermAs[Fun[Permutation[Nat], A]]("«term»"))))
			sameSum := a.Have(
				"the image of each term is the term of the image matrix",
				"module_sum(T.add, T.zero, symmetric_group(«indices»), λq:permutation(num). f(«term»(q))) = "+
					"module_sum(T.add, T.zero, symmetric_group(«indices»), «imageTerm»)",
				By(
					mapTerms,
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[B](), TypeBinder.BindD[Permutation[Nat]]()),
						a.TermAs[Op[B]]("T.add"),
						a.TermAs[B]("T.zero"),
						a.TermAs[Set[Permutation[Nat]]]("symmetric_group(«indices»)"),
						a.TermAs[Fun[Permutation[Nat], B]]("λq:permutation(num). f(«term»(q))"),
						a.TermAs[Fun[Permutation[Nat], B]]("«imageTerm»"))))
			a.Show(
				"the two Leibniz sums agree",
				Simp(Fwd(DeterminantDef)),
				By(mapSum, sameSum))
		}),
})}

// DeterminantRestrictRing — the determinant does not see the carrier of its
// ring: restricting the ring to any set leaves every determinant as it was.
// The Leibniz sum is built from the sum, zero, product, one and negation of
// the ring, and the restriction keeps all five.
var DeterminantRestrictRing = determinantRestrictRingThm{family.Add(registry.ProofEntry{
	Name: "DeterminantRestrictRing",
	Key:  "prop_e712c1c7ae815076",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀S:set(A). ∀n:num. ∀P:(num → num → A). "+
			"    determinant(restrict_ring(R, S), n, P) = determinant(R, n, P)",
		func(a *Argument, R *Expr[RingOps[A]], S *Expr[Set[A]], n *Expr[Nat], P *Arrow2[Nat, Nat, A]) {
			a.Show(
				"both Leibniz sums are built from the same operations",
				Simp(Fwd(DeterminantDef), Fwd(module_record.RestrictRingDef)),
				Refl())
		}),
})}

// DeterminantDerivation — a derivation L of the ring differentiates a
// determinant one column at a time: L(det P) is the sum over i of the
// determinants of P with column i replaced by its derivative. L passes
// through a finite product by induction, adjoining one factor at a time,
// and through each Leibniz term, whose sign ±1 a derivation kills; the
// sums over permutations and over columns then exchange, and transposing
// reads each sum over permutations as the determinant with one column
// differentiated.
var DeterminantDerivation = determinantDerivationThm{family.Add(registry.ProofEntry{
	Name: "DeterminantDerivation",
	Key:  "prop_b2a8c8cbe6dd143a",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L:(A → A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
			"∀u:A. u ∈ R.carrier ⇒ L(u) ∈ R.carrier",
			"∀u v:A. u ∈ R.carrier ∧ v ∈ R.carrier ⇒ L(u + v) = L(u) + L(v) ∧ L(u * v) = L(u) * v + u * L(v)",
		},
		Conclusion: "L(determinant(R, n, P)) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    {k:num | k < n}, " +
			"    λi:num. determinant(R, n, matrix_replace_column(R, n, P, i, λr:num. L(P(r, i)))))",
		Abbrev: Abbrev{
			{Name: "product", Text: "λs:set(B). λG:(B → A). module_sum(R.mul, R.one, s, G)"},
			{Name: "differentiatedFactor", Text: "λi:B. λj:B. COND(i = j, L(F(j)), F(j))"},
			{Name: "differentiatedProduct", Text: "λs:set(B). λi:B. «product»(s, «differentiatedFactor»(i))"},
			{Name: "derivativeSum", Text: "λs:set(B). " +
				"    module_sum(R.add, R.zero, s, «differentiatedProduct»(s))"},
			{Name: "indices", Text: "{k:num | k < n}"},
			{Name: "signValue", Text: "λq:permutation(num). COND(permutation_even(n, q), R.one, R.neg(R.one))"},
			{Name: "entry", Text: "λq:permutation(num). λj:num. P(permutation_map(q, j), j)"},
			{Name: "permutationProduct", Text: "λq:permutation(num). " +
				"    module_sum(R.mul, R.one, «indices», «entry»(q))"},
			{Name: "columnProduct", Text: "λq:permutation(num). λi:num. " +
				"    module_sum(R.mul, R.one, «indices», λj:num. COND(i = j, L(«entry»(q, j)), «entry»(q, j)))"},
			{Name: "signedProduct", Text: "λq:permutation(num). " +
				"    R.mul(«signValue»(q), «permutationProduct»(q))"},
			{Name: "signedColumnProduct", Text: "λq:permutation(num). λi:num. " +
				"    R.mul(«signValue»(q), «columnProduct»(q, i))"},
			{Name: "replaceColumn", Text: "λi:num. matrix_replace_column(R, n, P, i, λr:num. L(P(r, i)))"},
			{Name: "termDerivative", Text: "λq:permutation(num). " +
				"    module_sum(R.add, R.zero, «indices», λi:num. «signedColumnProduct»(q, i))"},
			{Name: "columnLeibnizSum", Text: "λi:num. " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        symmetric_group(«indices»), " +
				"        λq:permutation(num). «signedColumnProduct»(q, i))"},
		},
	},
		determinantDerivation),
})}

// finiteProductDerivation is the product rule for a finite product: L of
// the product of F over s is the sum over i in s of the product with the
// i-th factor differentiated. By induction on s, adjoining one fresh
// factor at a time.
func finiteProductDerivation(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L:(A → A). ∀F:(B → A).",
		Hypotheses: []string{
			"L(R.one) = R.zero",
			"∀u:A. u ∈ R.carrier ⇒ L(u) ∈ R.carrier",
			"∀u v:A. u ∈ R.carrier ∧ v ∈ R.carrier ⇒ L(u * v) = L(u) * v + u * L(v)",
			"∀i:B. F(i) ∈ R.carrier",
		},
		Conclusion: "∀s:set(B). finite(s) ⇒ L(«product»(s, F)) = «derivativeSum»(s)",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], L *Arrow[A, A], F *Arrow[B, A], h Fact) {
		multiplicative := a.Have(
			"the product uses the multiplicative monoid",
			"comm_monoid_on(R.carrier, R.mul, R.one)",
			By(comm_ring.MulMonoidOn.Read(R)))
		additive := a.Have(
			"the sum of derivatives uses the additive monoid",
			"comm_monoid_on(R.carrier, R.add, R.zero)",
			By(comm_ring.AddMonoidOn.Read(R)))
		factorsIn := a.Have(
			"differentiating one factor keeps every factor in the ring",
			"∀i j:B. «differentiatedFactor»(i, j) ∈ R.carrier",
			By(h))
		productsIn := a.Have(
			"the ordinary and differentiated finite products lie in the ring",
			Statement{
				Binders: "∀s:set(B).",
				Hypotheses: []string{
					"finite(s)",
				},
				Conclusion: "«product»(s, F) ∈ R.carrier ∧ (∀i:B. «differentiatedProduct»(s, i) ∈ R.carrier)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Set[B]]("s")
				finite := b.Assume()
				b.Show(
					"closure of the multiplicative fold applies to both families",
					By(factorsIn, h, finite, At(finite_sum.ModuleSumIn.Read(multiplicative), s)))
			}))
		empty := a.Have(
			"the empty product is one and its derivative is zero",
			"L(«product»(∅, F)) = «derivativeSum»(∅)",
			Simp(Fwd(finite_sum.ModuleSumEmpty)),
			By(h))
		insert := a.Have(
			"the product rule for a new factor preserves the formula",
			Statement{
				Binders: "∀x:B. ∀t:set(B).",
				Hypotheses: []string{
					"finite(t)",
					"x ∉ t",
					"L(«product»(t, F)) = «derivativeSum»(t)",
				},
				Conclusion: "L(«product»(insert(x, t), F)) = «derivativeSum»(insert(x, t))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				t := b.FixAs[Set[B]]("t")
				finiteFreshFormula := b.Assume()
				product := b.Have(
					"the fresh factor splits off the product",
					"«product»(insert(x, t), F) = R.mul(F(x), «product»(t, F))",
					By(finiteFreshFormula, h, At(finite_sum.ModuleSumInsert.Read(multiplicative), t, x, F)))
				differentiated := b.Have(
					"the fresh factor splits off each product with one differentiated factor",
					"∀i:B. "+
						"    «differentiatedProduct»(insert(x, t), i) = "+
						"    R.mul(«differentiatedFactor»(i, x), «differentiatedProduct»(t, i))",
					Derive(func(d *Argument) {
						d.FixAs[B]("i")
						d.Show(
							"the fresh factor splits off each product with one differentiated factor",
							By(
								finiteFreshFormula,
								factorsIn,
								At(
									finite_sum.ModuleSumInsert.Read(multiplicative),
									t,
									x,
									d.TermAs[Fun[B, A]]("«differentiatedFactor»(i)"))))
					}))
				outside := b.Have(
					"a derivative at the fresh index leaves the product over the old set unchanged",
					"«differentiatedProduct»(t, x) = «product»(t, F)",
					By(
						finiteFreshFormula,
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[B]()),
							b.TermAs[Op[A]]("R.mul"),
							b.TermAs[A]("R.one"),
							t,
							b.TermAs[Fun[B, A]]("λj:B. «differentiatedFactor»(x, j)"),
							F)))
				freshTerm := b.Have(
					"differentiating the new factor multiplies its derivative by the old product",
					"«differentiatedProduct»(insert(x, t), x) = R.mul(L(F(x)), «product»(t, F))",
					By(differentiated.At(x), outside))
				oldTerms := b.Have(
					"differentiating an old factor leaves the new factor unchanged",
					Statement{
						Binders: "∀i:B.",
						Hypotheses: []string{
							"i ∈ t",
						},
						Conclusion: "«differentiatedProduct»(insert(x, t), i) = R.mul(F(x), «differentiatedProduct»(t, i))",
					},
					By(finiteFreshFormula, differentiated))
				sumOld := b.Have(
					"sum the old differentiated terms after pulling out their common factor",
					"module_sum(R.add, R.zero, t, λi:B. «differentiatedProduct»(insert(x, t), i)) = "+
						"module_sum(R.add, R.zero, t, λi:B. R.mul(F(x), «differentiatedProduct»(t, i)))",
					By(
						oldTerms,
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[B]()),
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							t,
							b.TermAs[Fun[B, A]]("λi:B. «differentiatedProduct»(insert(x, t), i)"),
							b.TermAs[Fun[B, A]]("λi:B. F(x) * «differentiatedProduct»(t, i)"))))
				scale := b.Have(
					"the new factor multiplies the whole old sum",
					"R.mul(F(x), «derivativeSum»(t)) = "+
						"module_sum(R.add, R.zero, t, λi:B. R.mul(F(x), «differentiatedProduct»(t, i)))",
					By(
						finiteFreshFormula,
						h,
						productsIn.At(t),
						At(
							ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)),
							t,
							b.TermAs[A]("F(x)"),
							b.TermAs[Fun[B, A]]("λi:B. «differentiatedProduct»(t, i)"))))
				finiteInsert := b.Have(
					"adjoining the new factor preserves finiteness",
					"finite(insert(x, t))",
					By(finiteFreshFormula, finite_set.FiniteInsert))
				splitSum := b.Have(
					"the derivative sum splits into the new term and the old indices",
					"«derivativeSum»(insert(x, t)) = "+
						"R.add(«differentiatedProduct»(insert(x, t), x), "+
						"    module_sum(R.add, R.zero, t, λi:B. «differentiatedProduct»(insert(x, t), i)))",
					By(
						finiteFreshFormula,
						finiteInsert,
						At(productsIn, b.TermAs[Set[B]]("insert(x, t)")),
						At(
							finite_sum.ModuleSumInsert.Read(additive),
							t,
							x,
							b.TermAs[Fun[B, A]]("λi:B. «differentiatedProduct»(insert(x, t), i)"))))
				leibniz := b.Have(
					"apply the binary product rule to the fresh factor and the old product",
					"L(R.mul(F(x), «product»(t, F))) = "+
						"R.add(R.mul(L(F(x)), «product»(t, F)), R.mul(F(x), L(«product»(t, F))))",
					By(finiteFreshFormula, h, productsIn.At(t)))
				b.Show(
					"the binary product rule and the induction hypothesis give the sum for the enlarged set",
					By(product, finiteFreshFormula, freshTerm, sumOld, scale, splitSum, leibniz))
			}))
		s := a.FixAs[Set[B]]("s")
		finite := a.Assume()
		a.Show(
			"finite induction proves the differentiated product formula",
			By(
				empty,
				insert,
				finite,
				At(
					finite_set.FiniteInductFresh.Inst[B](),
					a.TermAs[Set[Set[B]]]("λt:set(B). L(«product»(t, F)) = «derivativeSum»(t)"),
					s)))
	})
}

// determinantDerivation differentiates each Leibniz term by the product
// rule and groups the differentiated terms by the column whose entry is
// differentiated.
func determinantDerivation(ctx *Script, headline string) *GoalStackNode {
	productRuleSection := finiteProductDerivation(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Arrow[A, A],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over, closed, rules Fact,
	) {
		zero := a.MemberOf[on.R](a.TermAs[A]("R.zero"), comm_ring.ZeroIn.Read(R))
		one := a.MemberOf[on.R](a.TermAs[A]("R.one"), comm_ring.OneIn.Read(R))
		minusOne := comm_ring.NegIn.Read(R).At(one)
		units := a.Have(
			"zero is its own double, one its own square, and one and minus one sum to zero",
			"R.zero + R.zero = R.zero ∧ R.one * R.one = R.one ∧ R.one + -R.one = R.zero",
			ByArith(R, zero, one, minusOne))
		// L(0) = L(0 + 0) = 2·L(0), L(1) = L(1 · 1) = 2·L(1), and L(1) + L(−1) = L(0).
		constants := a.Have(
			"the derivation vanishes at zero, one and minus one",
			"L(R.zero) = R.zero ∧ L(R.one) = R.zero ∧ L(-R.one) = R.zero",
			ByArith(
				R,
				units,
				zero,
				one,
				minusOne,
				closed.At(zero),
				closed.At(one),
				closed.At(minusOne),
				rules.At(zero, zero),
				rules.At(one, one),
				rules.At(one, minusOne)))
		multiplicative := a.Have(
			"the entries multiply in the ring monoid",
			"comm_monoid_on(R.carrier, R.mul, R.one)",
			By(comm_ring.MulMonoidOn.Read(R)))
		additive := a.Have(
			"the signed terms add in the ring monoid",
			"comm_monoid_on(R.carrier, R.add, R.zero)",
			By(comm_ring.AddMonoidOn.Read(R)))
		finiteRows := a.Have(
			"the row indices are finite",
			"finite(«indices»)",
			By(At(num_segment.FiniteBelowStrict, n)))
		finitePerms := a.Have(
			"the group permuting the rows is finite",
			"finite(symmetric_group(«indices»))",
			By(
				finiteRows,
				At(symmetric_group.SymmetricGroupFinite.Inst[Nat](), a.TermAs[Set[Nat]]("«indices»"))))
		entries := a.Have(
			"every entry of the matrix lies in the ring",
			"∀i j:num. P(i, j) ∈ R.carrier",
			By(over, At(matrix.MatrixOverEntries.Read(R), n, P)))
		signs := a.Have(
			"each sign lies in the ring and its derivative vanishes",
			"∀q:permutation(num). «signValue»(q) ∈ R.carrier ∧ L(«signValue»(q)) = R.zero",
			By(one, minusOne, constants))
		products := a.Have(
			"all products of selected entries and their differentiated variants lie in the ring",
			"∀q:permutation(num). "+
				"    «permutationProduct»(q) ∈ R.carrier ∧ (∀i:num. «columnProduct»(q, i) ∈ R.carrier)",
			By(
				closed,
				entries,
				finiteRows,
				At(finite_sum.ModuleSumIn.Read(multiplicative), a.TermAs[Set[Nat]]("«indices»"))))
		productRule := a.Have(
			"differentiate one selected entry at a time",
			"∀q:permutation(num). "+
				"    L(«permutationProduct»(q)) = "+
				"    module_sum(R.add, R.zero, «indices», λi:num. «columnProduct»(q, i))",
			Derive(func(b *Argument) {
				b.FixAs[Permutation[Nat]]("q")
				b.Show(
					"apply the finite-product rule to this permutation",
					By(
						constants,
						closed,
						rules,
						entries,
						finiteRows,
						R,
						At(
							ctx.AtTypeVars(productRuleSection, TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
							b.TermAs[RingOps[A]]("R"),
							L,
							b.TermAs[Fun[Nat, A]]("λj:num. «entry»(q, j)"),
							b.TermAs[Set[Nat]]("«indices»"))))
			}))
		signedIn := a.Have(
			"the signed products also lie in the ring",
			"∀q:permutation(num). "+
				"    «signedProduct»(q) ∈ R.carrier ∧ (∀i:num. «signedColumnProduct»(q, i) ∈ R.carrier)",
			By(comm_ring.MulIn.Read(R), products, signs))
		differentiateTerm := a.Have(
			"the sign distributes over the sum of differentiated entries",
			"∀q:permutation(num). L(«signedProduct»(q)) = «termDerivative»(q)",
			Derive(func(b *Argument) {
				q := b.FixAs[Permutation[Nat]]("q")
				binaryRule := b.Have(
					"apply the binary product rule to the sign and the product of entries",
					"L(«signedProduct»(q)) = "+
						"R.add(R.mul(L(«signValue»(q)), «permutationProduct»(q)), "+
						"    R.mul(«signValue»(q), L(«permutationProduct»(q))))",
					By(rules, signs.At(q), products.At(q)))
				productDerivativesIn := b.Have(
					"the derivatives of the entry product and of the signed product belong to the ring",
					"L(«permutationProduct»(q)) ∈ R.carrier ∧ L(«signedProduct»(q)) ∈ R.carrier",
					By(products.At(q), signedIn.At(q), closed))
				constantSign := b.Have(
					"the sign is constant, so only the derivative of the product contributes",
					"L(«signedProduct»(q)) = R.mul(«signValue»(q), L(«permutationProduct»(q)))",
					ByArith(R, binaryRule, signs.At(q), products.At(q), productDerivativesIn))
				b.Show(
					"distribute the sign over the differentiated products",
					By(
						constantSign,
						productRule.At(q),
						products.At(q),
						signs.At(q),
						finiteRows,
						At(
							ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)),
							b.TermAs[Set[Nat]]("«indices»"),
							b.TermAs[A]("«signValue»(q)"),
							b.TermAs[Fun[Nat, A]]("λi:num. «columnProduct»(q, i)"))))
			}))
		detSum := a.Have(
			"write the determinant as a Leibniz sum indexed by columns",
			"determinant(R, n, P) = module_sum(R.add, R.zero, symmetric_group(«indices»), «signedProduct»)",
			Derive(func(b *Argument) {
				transposeSum := b.Have(
					"the Leibniz sum of the transpose reads the entries by columns",
					"determinant(R, n, transpose(P)) = "+
						"module_sum(R.add, R.zero, symmetric_group(«indices»), «signedProduct»)",
					Simp(Fwd(DeterminantDef), Fwd(matrix.TransposeDef)),
					Refl())
				b.Show(
					"transposing preserves the determinant",
					By(transposeSum, over, At(DeterminantTranspose.Read(R), n, P)))
			}))
		differentiateSum := a.Have(
			"additivity carries the derivative through the outer Leibniz sum",
			"L(module_sum(R.add, R.zero, symmetric_group(«indices»), «signedProduct»)) = "+
				"module_sum(R.add, R.zero, symmetric_group(«indices»), λq:permutation(num). L(«signedProduct»(q)))",
			By(
				constants,
				rules,
				finitePerms,
				signedIn,
				At(
					finite_sum.ModuleSumMonoidHomomorphism.Read(additive),
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					L,
					a.TermAs[Set[Permutation[Nat]]]("symmetric_group(«indices»)"),
					a.TermAs[Fun[Permutation[Nat], A]]("«signedProduct»"))))
		substituteTerms := a.Have(
			"replace every derivative by its sum over the differentiated column",
			"module_sum(R.add, "+
				"    R.zero, "+
				"    symmetric_group(«indices»), "+
				"    λq:permutation(num). L(«signedProduct»(q))) = "+
				"module_sum(R.add, R.zero, symmetric_group(«indices»), «termDerivative»)",
			By(
				differentiateTerm,
				At(
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Permutation[Nat]]()),
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[Permutation[Nat]]]("symmetric_group(«indices»)"),
					a.TermAs[Fun[Permutation[Nat], A]]("λq:permutation(num). L(«signedProduct»(q))"),
					a.TermAs[Fun[Permutation[Nat], A]]("«termDerivative»"))))
		exchange := a.Have(
			"sum first over permutations for each fixed column",
			"module_sum(R.add, R.zero, symmetric_group(«indices»), «termDerivative») = "+
				"module_sum(R.add, R.zero, «indices», «columnLeibnizSum»)",
			By(
				finiteRows,
				finitePerms,
				signedIn,
				At(
					finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(R)),
					a.TermAs[Set[Permutation[Nat]]]("symmetric_group(«indices»)"),
					a.TermAs[Set[Nat]]("«indices»"),
					a.TermAs[Fun2[Permutation[Nat], Nat, A]]("«signedColumnProduct»"))))
		replacedOver := a.Have(
			"differentiating one column gives a matrix over the ring",
			"∀i:num. matrix_over(R, n, «replaceColumn»(i))",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(matrix.ColumnReplaceDef)))
				derivativesIn := b.Have(
					"all differentiated entries belong to the ring",
					"∀r j:num. L(P(r, j)) ∈ R.carrier",
					By(closed, entries))
				b.Show(
					"every entry is in the ring and exterior entries are zero",
					Simp(Fwd(matrix.MatrixOverEntries.Read(R))),
					By(comm_ring.ZeroIn.Read(R), entries, derivativesIn, nat_order.NotLessThan))
			}))
		column := a.Have(
			"the sum over permutations is the determinant with that column differentiated",
			"∀i:num. determinant(R, n, «replaceColumn»(i)) = «columnLeibnizSum»(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				chosen := b.Have(
					"read the selected entry of the replaced column",
					Statement{
						Binders:    "∀q:permutation(num).",
						Hypotheses: []string{"q ∈ symmetric_group(«indices»)"},
						Conclusion: "∀j:num. " +
							"    j ∈ «indices» ⇒ " +
							"    transpose(«replaceColumn»(i), j, permutation_map(q, j)) = " +
							"    COND(i = j, L(«entry»(q, j)), «entry»(q, j))",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[Permutation[Nat]]("q")
						perm := d.Assume()
						j := d.FixAs[Nat]("j")
						active := d.Assume()
						inside := d.Have(
							"a permutation of the row indices preserves the active range",
							"j < n ∧ permutation_map(q, j) < n",
							BySets(
								active,
								perm,
								At(
									symmetric_group.SymmetricGroupMapsInto.Inst[Nat](),
									d.TermAs[Set[Nat]]("«indices»"),
									q,
									j)))
						d.Show(
							"the replaced column differentiates precisely its selected entry",
							Simp(Fwd(matrix.TransposeDef), Fwd(matrix.ColumnReplaceDef)),
							By(inside))
					}))
				replacementProduct := b.Have(
					"the selected products agree on all active indices",
					Statement{
						Binders:    "∀q:permutation(num).",
						Hypotheses: []string{"q ∈ symmetric_group(«indices»)"},
						Conclusion: "module_sum(R.mul, " +
							"    R.one, " +
							"    «indices», " +
							"    λj:num. transpose(«replaceColumn»(i), j, permutation_map(q, j))) = " +
							"«columnProduct»(q, i)",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[Permutation[Nat]]("q")
						perm := d.Assume()
						d.Show(
							"multiply equal factors over the active rows",
							By(
								chosen.At(q),
								perm,
								At(
									finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
									d.TermAs[Op[A]]("R.mul"),
									d.TermAs[A]("R.one"),
									d.TermAs[Set[Nat]]("«indices»"),
									d.TermAs[Fun[Nat, A]]("λj:num. transpose(«replaceColumn»(i), j, permutation_map(q, j))"),
									d.TermAs[Fun[Nat, A]]("λj:num. COND(i = j, L(«entry»(q, j)), «entry»(q, j))"))))
					}))
				transposeSum := b.Have(
					"the signed products give the Leibniz sum of the transposed replacement",
					"determinant(R, n, transpose(«replaceColumn»(i))) = «columnLeibnizSum»(i)",
					Simp(Fwd(DeterminantDef)),
					By(
						replacementProduct,
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Permutation[Nat]]()),
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Permutation[Nat]]]("symmetric_group(«indices»)"),
							b.TermAs[Fun[Permutation[Nat], A]](
								"λq:permutation(num). "+
									"    R.mul(«signValue»(q), "+
									"        module_sum(R.mul, "+
									"            R.one, "+
									"            «indices», "+
									"            λj:num. transpose(«replaceColumn»(i), j, permutation_map(q, j))))"),
							b.TermAs[Fun[Permutation[Nat], A]]("λq:permutation(num). «signedColumnProduct»(q, i)"))))
				b.Show(
					"transpose back to the differentiated matrix",
					By(
						replacedOver.At(i),
						transposeSum,
						At(DeterminantTranspose.Read(R), n, b.TermAs[Fun2[Nat, Nat, A]]("«replaceColumn»(i)"))))
			}))
		assemble := a.Have(
			"sum the replacement determinants over the column indices",
			"module_sum(R.add, R.zero, «indices», «columnLeibnizSum») = "+
				"module_sum(R.add, R.zero, «indices», λi:num. determinant(R, n, «replaceColumn»(i)))",
			By(
				column,
				At(
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[Nat]]("«indices»"),
					a.TermAs[Fun[Nat, A]]("«columnLeibnizSum»"),
					a.TermAs[Fun[Nat, A]]("λi:num. determinant(R, n, «replaceColumn»(i))"))))
		a.Show(
			"exchange the two finite sums and read each column determinant",
			By(detSum, differentiateSum, substituteTerms, exchange, assemble))
	})
}

// DeterminantCofactorDerivative — Jacobi's formula, in cofactor form: a
// derivation L of the ring takes det P to the sum over i and j of
// L(P(j, i)) adj(P)(i, j), which DeterminantDerivativeTrace reads as a
// trace. DeterminantDerivation differentiates det P one column at a time,
// and each determinant with column i differentiated expands along that
// column against the cofactors (DeterminantReplaceColumnExpansion).
var DeterminantCofactorDerivative = determinantCofactorDerivativeThm{family.Add(registry.ProofEntry{
	Name: "DeterminantCofactorDerivative",
	Key:  "prop_6c4337b1c90c8267",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L:(A → A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
			"∀u:A. u ∈ R.carrier ⇒ L(u) ∈ R.carrier",
			"∀u v:A. u ∈ R.carrier ∧ v ∈ R.carrier ⇒ L(u + v) = L(u) + L(v) ∧ L(u * v) = L(u) * v + u * L(v)",
		},
		Conclusion: "L(determinant(R, n, P)) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    {i:num | i < n}, " +
			"    λi:num. " +
			"        module_sum(R.add, " +
			"            R.zero, " +
			"            {j:num | j < n}, " +
			"            λj:num. L(P(j, i)) * matrix_adjugate(R, n, P, i, j)))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{k:num | k < n}"},
			{Name: "replaceColumn", Text: "λi:num. matrix_replace_column(R, n, P, i, λr:num. L(P(r, i)))"},
			// The i-th diagonal entry of adj(P)·L(P), L applied entrywise.
			{Name: "traceTerm", Text: "λi:num. " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        «indices», " +
				"        λj:num. R.mul(L(P(j, i)), matrix_adjugate(R, n, P, i, j)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Arrow[A, A],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		columns := a.Have(
			"differentiate one column of the determinant at a time",
			"L(determinant(R, n, P)) = "+
				"module_sum(R.add, R.zero, «indices», λi:num. determinant(R, n, «replaceColumn»(i)))",
			By(given, DeterminantDerivation.Read(R).At(L, n, P)))
		entries := a.Have(
			"all differentiated entries belong to the ring",
			"∀i j:num. L(P(j, i)) ∈ R.carrier",
			By(given, matrix.MatrixOverEntries.Read(R).At(n, P)))
		column := a.Have(
			"expand each differentiated column against its cofactors",
			"∀i:num. i < n ⇒ determinant(R, n, «replaceColumn»(i)) = «traceTerm»(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inside := b.Assume()
				b.Show(
					"the replacement vector consists of the differentiated entries",
					By(
						given,
						entries,
						inside,
						DeterminantReplaceColumnExpansion.Read(R).At(
							n,
							P,
							i,
							b.TermAs[Fun[Nat, A]]("λr:num. L(P(r, i))"))))
			}))
		a.Show(
			"sum the cofactor expansions over the active columns",
			BySets(
				columns,
				column,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[Nat]]("«indices»"),
					a.TermAs[Fun[Nat, A]]("λi:num. determinant(R, n, «replaceColumn»(i))"),
					a.TermAs[Fun[Nat, A]]("«traceTerm»"))))
	}),
})}

// DeterminantDerivativeTrace — Jacobi's formula: a derivation L of the
// ring takes det P to the trace of adj(P) times the matrix of the
// derivatives of the entries of P. The i-th diagonal entry of that product
// is the sum over j of adj(P)(i, j) L(P(j, i)), the i-th inner sum of
// DeterminantCofactorDerivative with each product's factors commuted.
var DeterminantDerivativeTrace = determinantDerivativeTraceThm{family.Add(registry.ProofEntry{
	Name: "DeterminantDerivativeTrace",
	Key:  "prop_93413f94e691a75f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L:(A → A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
			"∀u:A. u ∈ R.carrier ⇒ L(u) ∈ R.carrier",
			"∀u v:A. u ∈ R.carrier ∧ v ∈ R.carrier ⇒ L(u + v) = L(u) + L(v) ∧ L(u * v) = L(u) * v + u * L(v)",
		},
		Conclusion: "L(determinant(R, n, P)) = " +
			"matrix_trace(R, n, matrix_product(R, n, matrix_adjugate(R, n, P), λi:num. λj:num. L(P(i, j))))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Arrow[A, A],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		commute := a.Have(
			"each differentiated entry commutes with its cofactor",
			"∀i j:num. "+
				"    L(P(j, i)) * matrix_adjugate(R, n, P, i, j) = matrix_adjugate(R, n, P, i, j) * L(P(j, i))",
			By(
				given,
				comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(R)),
				matrix.MatrixOverEntries.Read(R).At(n, P),
				AdjugateOver.Read(R).At(n, P),
				matrix.MatrixOverEntries.Read(R).At(n, a.TermAs[Fun2[Nat, Nat, A]]("matrix_adjugate(R, n, P)"))))
		a.Show(
			"the diagonal of adj(P) times the derivatives, its factors commuted, is the cofactor sum",
			Simp(Fwd(matrix.MatrixTraceDef), Fwd(matrix.MatrixProductDef), Rev(commute)),
			By(given, DeterminantCofactorDerivative.Read(R).At(L, n, P)))
	}),
})}
