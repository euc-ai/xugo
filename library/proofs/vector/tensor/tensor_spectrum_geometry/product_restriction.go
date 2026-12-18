package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductPreservesBothRestrictions — over a commutative ring, restrictions of both factors give a
// restriction of their tensor products: a local map of the first factor is the local map of the
// product by its Kronecker product with the identity, which acts by the matrix on the even halves of
// the labels and leaves the odd halves alone, so the restriction chain of the first factor lifts step
// by step to the product, and exchanging the factors, which is a restriction, carries the second
// restriction across.
var ProductPreservesBothRestrictions = productPreservesBothRestrictionsThm{family.Add(registry.ProofEntry{
	Name:    "ProductPreservesBothRestrictions",
	Key:     "prop_f9940c03ca303830",
	Reading: "The product of two tensor restrictions is a restriction of their products.",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U V K:site_tensor(A, B).",
		Hypotheses: []string{
			"site_restriction(R, J, T, U)",
			"site_restriction(R, J, V, K)",
		},
		Conclusion: "site_restriction(R, J, site_product(R, T, V), site_product(R, U, K))",
		// A label of a product pairs a label of each factor, at its even and its odd places. A local
		// matrix M of the first factor acts on the product as its Kronecker product with the identity:
		// M between the even halves of two labels whose odd halves agree, nothing between two whose odd
		// halves differ. A word updated at one site replaces its label there.
		Abbrev: Abbrev{
			{Name: "even", Text: "λw:(num → num). λk:num. w(2 * k)"},
			{Name: "odd", Text: "λw:(num → num). λk:num. w(2 * k + 1)"},
			{Name: "evens", Text: "λx:(B → num → num). λt:B. «even»(x(t))"},
			{Name: "odds", Text: "λx:(B → num → num). λt:B. «odd»(x(t))"},
			{Name: "kronecker", Text: "λR:ring_ops(A). λM:((num → num) → (num → num) → A). λa b:(num → num). " +
				"    COND(«odd»(a) = «odd»(b), M(«even»(a), «even»(b)), R.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		localMapCoefficient := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀J:set(B). " +
				"∀T:site_tensor(A, B). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"s ∈ J",
				"y ∈ indexed_functions(J, λt:B. λk:num. 0, site_map(R, s, L, M, T).labels)",
			},
			Conclusion: "site_map(R, s, L, M, T).coeff(y) = " +
				"module_sum(R.add, R.zero, T.labels(s), λu:(num → num). M(y(s), u) * T.coeff(«updated»(y, s, u)))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			y *Arrow2[B, Nat, Nat],
			onT, active, word Fact,
		) {
			mappedWord := a.Simplified(
				word,
				Fwd(site_tensor.SiteMapDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(indexed_functions.IndexedFunctionsDef))
			newLabel := a.Have(
				"at the mapped site the word reads an output label",
				"y(s) ∈ L",
				BySets(active, mappedWord))
			oldLabels := a.Have(
				"elsewhere it reads a label of the tensor, the zero label off the sites",
				"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					elsewhere := b.Assume()
					b.Show(
						"read the word at the site",
						BySets(elsewhere, mappedWord, onT, site_tensor.OnOutside.At(R, J, T, t)))
				}))
			a.Show(
				"the local map sums the matrix row against the coefficients of the updated words",
				Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
				By(newLabel, oldLabels))
		})

		sumOverFibre := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀T V:site_tensor(A, B). " +
				"∀s:B. " +
				"∀b:(num → num). " +
				"∀f:((num → num) → A).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, V)",
				"b ∈ V.labels(s)",
				"∀w:(num → num). f(w) ∈ R.carrier",
				"∀w:(num → num). «odd»(w) ≠ b ⇒ f(w) = R.zero",
			},
			Conclusion: "module_sum(R.add, R.zero, site_product(R, T, V).labels(s), f) = " +
				"module_sum(R.add, R.zero, T.labels(s), λu:(num → num). f(label_pair(u, b)))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			b *Arrow[Nat, Nat],
			f *Arrow[Fun[Nat, Nat], A],
			onT, onV, inV, inCarrier, offFibreVanishes Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			pairWith := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λu:(num → num). label_pair(u, b)")
			labelsT := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)")
			fibre := a.TermAs[Set[Fun[Nat, Nat]]]("image(λu:(num → num). label_pair(u, b), T.labels(s))")
			productLabels := a.TermAs[Set[Fun[Nat, Nat]]]("site_product(R, T, V).labels(s)")
			fibreInProduct := a.Have(
				"pairing a label of the first factor with b gives a label of the product",
				"image(λu:(num → num). label_pair(u, b), T.labels(s)) ⊆ site_product(R, T, V).labels(s)",
				BySets(inV))
			offFibre := a.Have(
				"off the fibre over b the summand vanishes",
				Statement{
					Binders: "∀w:(num → num).",
					Hypotheses: []string{
						"w ∈ site_product(R, T, V).labels(s)",
						"w ∉ image(λu:(num → num). label_pair(u, b), T.labels(s))",
					},
					Conclusion: "f(w) = R.zero",
				},
				Derive(func(c *Argument) {
					w := c.FixAs[Fun[Nat, Nat]]("w")
					outside := c.Assume()
					otherOdd := c.Have(
						"a label of the product off the fibre has another odd half",
						"«odd»(w) ≠ b",
						By(outside, ProductLabelHalves.At(ops, T, V, s, w), set_basic.InImage.At(pairWith, labelsT, w)))
					c.Show(
						"the summand vanishes there",
						By(otherOdd, offFibreVanishes.At(w)))
				}))
			injective := a.Have(
				"pairing with b is one-to-one",
				"injective_on(T.labels(s), λu:(num → num). label_pair(u, b))",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					samePair := c.Assume()
					c.Show(
						"a pair determines its halves",
						By(samePair, site_tensor.LabelPairInjective.At(x, b, y, b)))
				}))
			productOn := a.Have(
				"the product lies on the sites",
				"site_tensor_on(R, J, site_product(R, T, V))",
				By(onT, onV, At(site_tensor.ProductOn.Read(R), J, T, V)))
			toFibre := a.Have(
				"the sum over the labels of the product is the sum over the fibre",
				"module_sum(R.add, R.zero, site_product(R, T, V).labels(s), f) = "+
					"module_sum(R.add, R.zero, image(λu:(num → num). label_pair(u, b), T.labels(s)), f)",
				By(
					At(site_tensor.OnLabelsFinite.Read(productOn), s),
					fibreInProduct,
					inCarrier,
					offFibre,
					At(finite_sum.ModuleSumSupport.Read(comm_ring.AddMonoidOn.Read(R)), productLabels, fibre, f)))
			a.Show(
				"reindex the fibre by the labels of the first factor",
				By(
					toFibre,
					At(site_tensor.OnLabelsFinite.Read(onT), s),
					injective,
					inCarrier,
					At(finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(R)), labelsT, pairWith, f)))
		})

		kroneckerEntriesIn := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀M:((num → num) → (num → num) → A).",
			Hypotheses: []string{"∀u v:(num → num). M(u, v) ∈ R.carrier"},
			Conclusion: "∀u v:(num → num). «kronecker»(R, M, u, v) ∈ R.carrier",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			entriesM Fact,
		) {
			a.FixAs[Fun[Nat, Nat]]("u")
			a.FixAs[Fun[Nat, Nat]]("v")
			a.Show(
				"its entries are entries of M or zero",
				By(
					comm_ring.ZeroIn.Read(R),
					entriesM.At(a.TermAs[Fun[Nat, Nat]]("«even»(u)"), a.TermAs[Fun[Nat, Nat]]("«even»(v)"))))
		})

		kroneckerRowSum := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀T V:site_tensor(A, B). " +
				"∀s:B. " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, V)",
				"∀u v:(num → num). M(u, v) ∈ R.carrier",
				"∀t:B. t ≠ s ⇒ «even»(y(t)) ∈ T.labels(t)",
				"∀t:B. «odd»(y(t)) ∈ V.labels(t)",
				"(λt:B. label_pair(«even»(y(t)), «odd»(y(t)))) = y",
			},
			Conclusion: "module_sum(R.add, R.zero, site_product(R, T, V).labels(s), «row») = " +
				"module_sum(R.add, " +
				"    R.zero, " +
				"    T.labels(s), " +
				"    λu:(num → num). M(«even»(y(s)), u) * T.coeff(«updated»(«evens»(y), s, u))) * " +
				"V.coeff(«odds»(y))",
			// The row of the Kronecker matrix at y(s), against the coefficients of the product at the
			// words y updated at s.
			Abbrev: Abbrev{
				{Name: "row", Text: "λw:(num → num). " +
					"    «kronecker»(R, M, y(s), w) * site_product(R, T, V).coeff(«updated»(y, s, w))"},
			},
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			y *Arrow2[B, Nat, Nat],
			onT, onV, entriesM, evenLabels, oddLabels, halves Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
			labelsT := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)")
			evenAtS := a.TermAs[Fun[Nat, Nat]]("«even»(y(s))")
			oddAtS := a.TermAs[Fun[Nat, Nat]]("«odd»(y(s))")
			odds := a.TermAs[Fun2[B, Nat, Nat]]("«odds»(y)")
			productOn := a.Have(
				"the product lies on the sites",
				"site_tensor_on(R, J, site_product(R, T, V))",
				By(onT, onV, At(site_tensor.ProductOn.Read(R), J, T, V)))
			termsIn := a.Have(
				"every term of the row lies in the ring",
				"∀w:(num → num). «row»(w) ∈ R.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("w")
					b.Show(
						"an entry of M or zero times a coefficient of the product",
						By(
							comm_ring.ZeroIn.Read(R),
							entriesM.At(evenAtS, b.TermAs[Fun[Nat, Nat]]("«even»(w)")),
							productOn,
							At(site_tensor.OnCoeffIn.Read(R), J, product, b.TermAs[Fun2[B, Nat, Nat]]("«updated»(y, s, w)")),
							At(
								comm_ring.MulIn.Read(R),
								b.TermAs[A]("«kronecker»(R, M, y(s), w)"),
								b.TermAs[A]("site_product(R, T, V).coeff(«updated»(y, s, w))"))))
				}))
			offFibre := a.Have(
				"a term whose odd half differs from that of y(s) vanishes",
				"∀w:(num → num). «odd»(w) ≠ «odd»(y(s)) ⇒ «row»(w) = R.zero",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("w")
					otherOdd := b.Assume()
					noEntry := b.Have(
						"the Kronecker matrix has no entry between different odd halves",
						"«kronecker»(R, M, y(s), w) = R.zero",
						By(otherOdd))
					b.Show(
						"a zero entry kills the term",
						noEntry.Rw(),
						By(
							productOn,
							At(site_tensor.OnCoeffIn.Read(R), J, product, b.TermAs[Fun2[B, Nat, Nat]]("«updated»(y, s, w)")),
							At(
								comm_ring.MulLeftZeroOn.Read(R), b.TermAs[A]("site_product(R, T, V).coeff(«updated»(y, s, w))"))))
				}))
			factors := a.Have(
				"on the fibre each term is the entry of M times the coefficients of the two factors",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"u ∈ T.labels(s)"},
					Conclusion: "«row»(label_pair(u, «odd»(y(s)))) = " +
						"M(«even»(y(s)), u) * T.coeff(«updated»(«evens»(y), s, u)) * V.coeff(«odds»(y))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Nat]]("u")
					inT := b.Assume()
					updatedEvens := b.TermAs[Fun2[B, Nat, Nat]]("«updated»(«evens»(y), s, u)")
					evenWord := b.Have(
						"the even word updated at s by u reads labels of the first factor",
						"∀t:B. «updated»(«evens»(y), s, u, t) ∈ T.labels(t)",
						Derive(func(c *Argument) {
							t := c.FixAs[B]("t")
							c.Cases(c.TermAs[Bool]("t = s"))
							c.When(
								"at s it reads u",
								func(d *Argument, here Fact) {
									d.Show(
										"u is a label of the first factor there",
										By(Normalized, here, inT))
								})
							c.Otherwise(
								"elsewhere it reads the even half of y",
								func(d *Argument, elsewhere Fact) {
									d.Show(
										"the even half is a label of the first factor there",
										By(elsewhere, evenLabels.At(t)))
								})
						}))
					pairedWord := b.Have(
						"updating y at s by the pair of u and the odd half updates its even word",
						"«updated»(y, s, label_pair(u, «odd»(y(s)))) = "+
							"(λt:B. label_pair(«updated»(«evens»(y), s, u, t), «odds»(y, t)))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[B]("t")
							c.Cases(c.TermAs[Bool]("t = s"))
							c.When(
								"at s both read the new pair",
								func(d *Argument, here Fact) {
									d.Show(
										"read the pair at s",
										By(here))
								})
							c.Otherwise(
								"elsewhere y is the pair of its halves",
								func(d *Argument, elsewhere Fact) {
									d.Show(
										"pair the halves of y",
										By(elsewhere, halves))
								})
						}))
					entry := b.Have(
						"on the fibre the Kronecker entry is the entry of M",
						"«kronecker»(R, M, y(s), label_pair(u, «odd»(y(s)))) = M(«even»(y(s)), u)",
						By(At(site_tensor.LabelPairEval, u, oddAtS)))
					coefficient := b.Have(
						"the product's coefficient at the paired word is the product of the factors' coefficients",
						"site_product(R, T, V).coeff(«updated»(y, s, label_pair(u, «odd»(y(s))))) = "+
							"T.coeff(«updated»(«evens»(y), s, u)) * V.coeff(«odds»(y))",
						By(
							evenWord,
							oddLabels,
							pairedWord,
							site_tensor.ProductCoeffPairing.At(ops, T, V, updatedEvens, odds)))
					b.Show(
						"regroup the three factors",
						By(
							entry,
							coefficient,
							entriesM.At(evenAtS, u),
							onT,
							onV,
							At(site_tensor.OnCoeffIn.Read(R), J, T, updatedEvens),
							At(site_tensor.OnCoeffIn.Read(R), J, V, odds),
							At(
								ring.MulAssocOn.Read(comm_ring.RingOn.Read(R)),
								b.TermAs[A]("M(«even»(y(s)), u)"),
								b.TermAs[A]("T.coeff(«updated»(«evens»(y), s, u))"),
								b.TermAs[A]("V.coeff(«odds»(y))"))))
				}))
			entriesIn := a.Have(
				"each term of the row of M lies in the ring",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"u ∈ T.labels(s)"},
					Conclusion: "M(«even»(y(s)), u) * T.coeff(«updated»(«evens»(y), s, u)) ∈ R.carrier",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Nat]]("u")
					b.Assume()
					b.Show(
						"an entry of M times a coefficient of the first factor",
						By(
							entriesM.At(evenAtS, u),
							onT,
							At(site_tensor.OnCoeffIn.Read(R), J, T, b.TermAs[Fun2[B, Nat, Nat]]("«updated»(«evens»(y), s, u)")),
							At(
								comm_ring.MulIn.Read(R),
								b.TermAs[A]("M(«even»(y(s)), u)"),
								b.TermAs[A]("T.coeff(«updated»(«evens»(y), s, u))"))))
				}))
			onFibre := a.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). «row»(label_pair(u, «odd»(y(s))))")
			factored := a.TermAs[Fun[Fun[Nat, Nat], A]](
				"λu:(num → num). M(«even»(y(s)), u) * T.coeff(«updated»(«evens»(y), s, u)) * V.coeff(«odds»(y))")
			a.Show(
				"the row factors through the row of M",
				CalcEq(
					Leg(
						a.TermAs[A](
							"module_sum(R.add, R.zero, T.labels(s), λu:(num → num). «row»(label_pair(u, «odd»(y(s)))))"),
						"the row runs over the labels whose odd half is that of y(s)",
						By(
							R,
							onT,
							onV,
							oddLabels.At(s),
							termsIn,
							offFibre,
							At(
								ctx.AtTypeVars(sumOverFibre, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								ops,
								J,
								T,
								V,
								s,
								oddAtS,
								a.TermAs[Fun[Fun[Nat, Nat], A]]("«row»")))),
					Leg(
						a.TermAs[A]("module_sum(R.add, "+
							"    R.zero, "+
							"    T.labels(s), "+
							"    λu:(num → num). "+
							"        M(«even»(y(s)), u) * T.coeff(«updated»(«evens»(y), s, u)) * V.coeff(«odds»(y)))"),
						"on the fibre each term is the entry of M times the coefficients of the two factors",
						By(
							factors,
							finite_sum.ModuleSumCongruence.At(
								a.TermAs[Op[A]]("R.add"),
								a.TermAs[A]("R.zero"),
								labelsT,
								onFibre,
								factored))),
					FinalLeg(
						"the coefficient of the second factor comes out of the sum",
						By(
							entriesIn,
							onV,
							At(site_tensor.OnCoeffIn.Read(R), J, V, odds),
							At(site_tensor.OnLabelsFinite.Read(onT), s),
							At(
								ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(R)),
								labelsT,
								a.TermAs[A]("V.coeff(«odds»(y))"),
								a.TermAs[Fun[Fun[Nat, Nat], A]](
									"λu:(num → num). M(«even»(y(s)), u) * T.coeff(«updated»(«evens»(y), s, u))"))))))
		})

		liftedCoefficientAtWord := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀T V:site_tensor(A, B). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀x:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, V)",
				"s ∈ J",
				"finite(L)",
				"∀u v:(num → num). M(u, v) ∈ R.carrier",
				"«lifted».labels = «mappedProduct».labels",
				"x ∈ indexed_functions(J, λt:B. λk:num. 0, «mappedProduct».labels)",
			},
			Conclusion: "«lifted».coeff(x) = «mappedProduct».coeff(x)",
			Abbrev: Abbrev{
				{Name: "mappedProduct", Text: "site_product(R, site_map(R, s, L, M, T), V)"},
				{Name: "lifted", Text: "site_map(R, " +
					"    s, " +
					"    «mappedProduct».labels(s), " +
					"    «kronecker»(R, M), " +
					"    site_product(R, T, V))"},
			},
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			x *Arrow2[B, Nat, Nat],
			onT, onV, active, finiteL, entriesM, sameLabels, isWord Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			mapped := a.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)")
			mappedProduct := a.TermAs[SiteTensor[A, B]]("«mappedProduct»")
			product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
			evens := a.TermAs[Fun2[B, Nat, Nat]]("«evens»(x)")
			mappedOn := a.Have(
				"the local map keeps the first factor on the sites",
				"site_tensor_on(R, J, site_map(R, s, L, M, T))",
				By(onT, active, finiteL, entriesM, At(site_tensor.MapOn.Read(R), J, s, L, M, T)))
			mappedProductOn := a.Have(
				"the product with the mapped factor lies on the sites",
				"site_tensor_on(R, J, «mappedProduct»)",
				By(mappedOn, onV, At(site_tensor.ProductOn.Read(R), J, mapped, V)))
			labelled := a.Have(
				"the word reads a label of the mapped product at every site",
				"∀t:B. x(t) ∈ «mappedProduct».labels(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					b.Show(
						"a word reads a label at every site",
						By(mappedProductOn, isWord, WordLabelAtSite.At(ops, J, mappedProduct, x, t)))
				}))
			halves := a.Conjuncts(
				GroupPremises(labelled, ProductWordComponents.At(ops, mapped, V, x)),
				"the even halves are labels of the mapped factor",
				"the odd halves are labels of the second factor",
				"the halves pair back to the word",
				"the coefficient is the product of the factors' coefficients")
			evenWord := a.Have(
				"the even halves form a word of the mapped factor",
				"«evens»(x) ∈ indexed_functions(J, λt:B. λk:num. 0, site_map(R, s, L, M, T).labels)",
				By(mappedOn, halves[0], LabelledWordOnSites.At(ops, J, mapped, evens)))
			evensAway := a.Have(
				"away from s the even halves are labels of the first factor",
				"∀t:B. t ≠ s ⇒ «even»(x(t)) ∈ T.labels(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					elsewhere := b.Assume()
					b.Show(
						"the local map keeps the labels there",
						By(
							elsewhere,
							halves[0].At(t),
							site_tensor.SiteMapDef.At(ops, s, L, M, T),
							site_tensor.SiteLabelsDef))
				}))
			liftedWord := a.Have(
				"the word is a word of the lifted map, which has the same labels",
				"x ∈ indexed_functions(J, λt:B. λk:num. 0, «lifted».labels)",
				By(isWord, sameLabels))
			liftedCoefficient := a.Have(
				"the lifted map sums the Kronecker row against the product",
				"«lifted».coeff(x) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    site_product(R, T, V).labels(s), "+
					"    λw:(num → num). «kronecker»(R, M, x(s), w) * site_product(R, T, V).coeff(«updated»(x, s, w)))",
				By(
					onT,
					onV,
					At(site_tensor.ProductOn.Read(R), J, T, V),
					active,
					liftedWord,
					At(
						ctx.AtTypeVars(localMapCoefficient, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						ops,
						J,
						product,
						s,
						a.TermAs[Set[Fun[Nat, Nat]]]("«mappedProduct».labels(s)"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«kronecker»(R, M)"),
						x)))
			mappedCoefficient := a.Have(
				"the mapped factor sums the row of M against the first factor",
				"site_map(R, s, L, M, T).coeff(«evens»(x)) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    T.labels(s), "+
					"    λu:(num → num). M(«even»(x(s)), u) * T.coeff(«updated»(«evens»(x), s, u)))",
				By(
					onT,
					active,
					evenWord,
					At(
						ctx.AtTypeVars(localMapCoefficient, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						ops,
						J,
						T,
						s,
						L,
						M,
						evens)))
			rowSum := a.Have(
				"the Kronecker row factors through the row of M",
				"module_sum(R.add, "+
					"    R.zero, "+
					"    site_product(R, T, V).labels(s), "+
					"    λw:(num → num). "+
					"        «kronecker»(R, M, x(s), w) * site_product(R, T, V).coeff(«updated»(x, s, w))) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    T.labels(s), "+
					"    λu:(num → num). M(«even»(x(s)), u) * T.coeff(«updated»(«evens»(x), s, u))) * "+
					"V.coeff(«odds»(x))",
				By(
					R,
					onT,
					onV,
					entriesM,
					evensAway,
					halves[1],
					halves[2],
					At(
						ctx.AtTypeVars(kroneckerRowSum, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						ops,
						J,
						T,
						V,
						s,
						M,
						x)))
			a.Show(
				"both sides are the row of M times the coefficient of the second factor",
				By(liftedCoefficient, rowSum, mappedCoefficient, halves[3]))
		})

		kroneckerLiftIsMappedProduct := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀T V:site_tensor(A, B). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, V)",
				"s ∈ J",
				"finite(L)",
				"∀u v:(num → num). M(u, v) ∈ R.carrier",
			},
			Conclusion: "«lifted» = «mappedProduct»",
			Abbrev: Abbrev{
				{Name: "mappedProduct", Text: "site_product(R, site_map(R, s, L, M, T), V)"},
				{Name: "lifted", Text: "site_map(R, " +
					"    s, " +
					"    «mappedProduct».labels(s), " +
					"    «kronecker»(R, M), " +
					"    site_product(R, T, V))"},
			},
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			onT, onV, active, finiteL, entriesM Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
			mappedProduct := a.TermAs[SiteTensor[A, B]]("«mappedProduct»")
			lifted := a.TermAs[SiteTensor[A, B]]("«lifted»")
			mappedOn := a.Have(
				"the local map keeps the first factor on the sites",
				"site_tensor_on(R, J, site_map(R, s, L, M, T))",
				By(onT, active, finiteL, entriesM, At(site_tensor.MapOn.Read(R), J, s, L, M, T)))
			productOn := a.Have(
				"the product lies on the sites",
				"site_tensor_on(R, J, site_product(R, T, V))",
				By(onT, onV, At(site_tensor.ProductOn.Read(R), J, T, V)))
			mappedProductOn := a.Have(
				"the product with the mapped factor lies on the sites",
				"site_tensor_on(R, J, «mappedProduct»)",
				By(
					mappedOn,
					onV,
					At(site_tensor.ProductOn.Read(R), J, a.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)"), V)))
			liftedOn := a.Have(
				"the lifted map lies on the sites",
				"site_tensor_on(R, J, «lifted»)",
				By(
					productOn,
					active,
					At(site_tensor.OnLabelsFinite.Read(mappedProductOn), s),
					R,
					entriesM,
					At(ctx.AtTypeVars(kroneckerEntriesIn, TypeBinder.BindA[A]()), ops, M),
					At(
						site_tensor.MapOn.Read(R),
						J,
						s,
						a.TermAs[Set[Fun[Nat, Nat]]]("«mappedProduct».labels(s)"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«kronecker»(R, M)"),
						product)))
			sameLabels := a.Have(
				"the lifted map and the mapped product have the same labels",
				"«lifted».labels = «mappedProduct».labels",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[B]("t")
					b.Do(Simp(
						Fwd(site_tensor.SiteProductDef),
						Fwd(site_tensor.SiteMapDef),
						Fwd(site_tensor.SiteLabelsDef)))
					b.Cases(b.TermAs[Bool]("t = s"))
					b.When(
						"at s the lifted map takes the labels of the mapped product",
						func(c *Argument, here Fact) {
							c.Show(
								"read the labels at s",
								By(here))
						})
					b.Otherwise(
						"elsewhere both pair the labels of the two factors",
						func(c *Argument, elsewhere Fact) {
							c.Show(
								"the local map keeps the labels there",
								By(Normalized, elsewhere))
						})
				}))
			sameCoefficients := a.Have(
				"the lifted map and the mapped product have the same coefficients",
				"«lifted».coeff = «mappedProduct».coeff",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun2[B, Nat, Nat]]("x")
					b.Cases(b.TermAs[Bool]("x ∈ indexed_functions(J, λt:B. λk:num. 0, «mappedProduct».labels)"))
					b.When(
						"at a word of the mapped product",
						func(c *Argument, isWord Fact) {
							c.Show(
								"compare the coefficients at the word",
								By(
									R,
									onT,
									onV,
									active,
									finiteL,
									entriesM,
									sameLabels,
									isWord,
									At(
										ctx.AtTypeVars(liftedCoefficientAtWord, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										ops,
										J,
										T,
										V,
										s,
										L,
										M,
										x)))
						})
					b.Otherwise(
						"off the words both coefficients vanish",
						func(c *Argument, notWord Fact) {
							notLiftedWord := c.Have(
								"it is no word of the lifted map either, which has the same labels",
								"x ∉ indexed_functions(J, λt:B. λk:num. 0, «lifted».labels)",
								By(notWord, sameLabels))
							c.Show(
								"a tensor on the sites has no coefficient off its words",
								By(
									notWord,
									notLiftedWord,
									At(site_tensor.OnOffChoiceZero.Read(mappedProductOn), x),
									At(site_tensor.OnOffChoiceZero.Read(liftedOn), x)))
						})
				}))
			a.Show(
				"tensors with the same labels and coefficients are equal",
				By(
					sameLabels,
					sameCoefficients,
					At(
						ctx.AtTypes(ctx.Dep(site_tensor.SiteTensorData.Ext), MakeVarType("A"), MakeVarType("B")),
						lifted,
						mappedProduct)))
		})

		localMapOnFirstFactor := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀T V:site_tensor(A, B). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, V)",
				"s ∈ J",
				"finite(L)",
				"∀u v:(num → num). M(u, v) ∈ R.carrier",
			},
			Conclusion: "site_restriction(R, " +
				"    J, " +
				"    site_product(R, site_map(R, s, L, M, T), V), " +
				"    site_product(R, T, V))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			onT, onV, active, finiteL, entriesM Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
			mappedOn := a.Have(
				"the local map keeps the first factor on the sites",
				"site_tensor_on(R, J, site_map(R, s, L, M, T))",
				By(onT, active, finiteL, entriesM, At(site_tensor.MapOn.Read(R), J, s, L, M, T)))
			productOn := a.Have(
				"the product lies on the sites",
				"site_tensor_on(R, J, site_product(R, T, V))",
				By(onT, onV, At(site_tensor.ProductOn.Read(R), J, T, V)))
			mappedProductOn := a.Have(
				"the product with the mapped factor lies on the sites",
				"site_tensor_on(R, J, site_product(R, site_map(R, s, L, M, T), V))",
				By(
					mappedOn,
					onV,
					At(site_tensor.ProductOn.Read(R), J, a.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)"), V)))
			lifted := a.Have(
				"the Kronecker matrix acting at s gives a restriction of the product",
				"site_restriction(R, "+
					"    J, "+
					"    site_map(R, "+
					"        s, "+
					"        site_product(R, site_map(R, s, L, M, T), V).labels(s), "+
					"        «kronecker»(R, M), "+
					"        site_product(R, T, V)), "+
					"    site_product(R, T, V))",
				By(
					productOn,
					active,
					At(site_tensor.OnLabelsFinite.Read(mappedProductOn), s),
					R,
					entriesM,
					At(ctx.AtTypeVars(kroneckerEntriesIn, TypeBinder.BindA[A]()), ops, M),
					site_tensor.RestrictionRefl.At(ops, J, product),
					site_tensor.RestrictionMap.At(
						ops,
						J,
						s,
						a.TermAs[Set[Fun[Nat, Nat]]]("site_product(R, site_map(R, s, L, M, T), V).labels(s)"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«kronecker»(R, M)"),
						product,
						product)))
			a.Show(
				"the Kronecker matrix acting at s gives the product with the mapped factor",
				By(
					lifted,
					R,
					onT,
					onV,
					active,
					finiteL,
					entriesM,
					At(
						ctx.AtTypeVars(kroneckerLiftIsMappedProduct, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						ops,
						J,
						T,
						V,
						s,
						L,
						M)))
		})

		restrictFirstFactor := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U V:site_tensor(A, B).",
			Hypotheses: []string{
				"site_restriction(R, J, T, U)",
				"site_tensor_on(R, J, V)",
			},
			Conclusion: "site_restriction(R, J, site_product(R, T, V), site_product(R, U, V))",
			Abbrev: Abbrev{
				{Name: "localStep", Text: "λX Y:site_tensor(A, B). " +
					"∃s:B. " +
					"∃L:set(num → num). " +
					"∃M:((num → num) → (num → num) → A). " +
					"    s ∈ J ∧ finite(L) ∧ (∀u v:(num → num). M(u, v) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)"},
				{Name: "liftsToProduct", Text: "λX:site_tensor(A, B). " +
					"    site_tensor_on(R, J, X) ∧ " +
					"    site_restriction(R, J, site_product(R, X, V), site_product(R, U, V))"},
			},
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			restricts, onV Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			chain := a.Have(
				"a restriction is a chain of local maps ending at the target",
				"site_tensor_on(R, J, U) ∧ reflexive_transitive_closure(«localStep», T, U)",
				By(restricts, site_tensor.SiteRestrictionDef.At(ops, J, T, U)))
			eachStep := a.Have(
				"each local map of the chain lifts to the product",
				"∀X Y:site_tensor(A, B). «localStep»(X, Y) ∧ «liftsToProduct»(Y) ⇒ «liftsToProduct»(X)",
				Derive(func(b *Argument) {
					b.FixAs[SiteTensor[A, B]]("X")
					Y := b.FixAs[SiteTensor[A, B]]("Y")
					stepAndPrior := b.Assume()
					s, L, M, local := b.Obtain3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
						"choose the site, the output labels and the matrix of the step",
						"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
							"    s ∈ J ∧ finite(L) ∧ (∀u v:(num → num). M(u, v) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)",
						By(stepAndPrior))
					mappedOn := b.Have(
						"the step stays on the sites",
						"site_tensor_on(R, J, X)",
						By(Normalized, stepAndPrior, local, At(site_tensor.MapOn.Read(R), J, s, L, M, Y)))
					stepLifts := b.Have(
						"the step acts on the first factor of the product",
						"site_restriction(R, J, site_product(R, X, V), site_product(R, Y, V))",
						By(
							Normalized,
							R,
							stepAndPrior,
							local,
							onV,
							At(
								ctx.AtTypeVars(localMapOnFirstFactor, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								ops,
								J,
								Y,
								V,
								s,
								L,
								M)))
					b.Show(
						"compose with the restriction already lifted",
						By(
							stepAndPrior,
							mappedOn,
							stepLifts,
							site_tensor.RestrictionTrans.At(
								ops,
								J,
								b.TermAs[SiteTensor[A, B]]("site_product(R, X, V)"),
								b.TermAs[SiteTensor[A, B]]("site_product(R, Y, V)"),
								b.TermAs[SiteTensor[A, B]]("site_product(R, U, V)"))))
				}))
			atTarget := a.Have(
				"at the target the product restricts to itself",
				"«liftsToProduct»(U)",
				By(
					chain,
					onV,
					At(site_tensor.ProductOn.Read(R), J, U, V),
					site_tensor.RestrictionRefl.At(ops, J, a.TermAs[SiteTensor[A, B]]("site_product(R, U, V)"))))
			lifted := a.Have(
				"the lifting passes back along the chain to the source",
				"«liftsToProduct»(T)",
				By(
					eachStep,
					chain,
					atTarget,
					ReflexiveTransitiveClosureReflects.At(
						a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«localStep»"),
						a.TermAs[Set[SiteTensor[A, B]]]("«liftsToProduct»"),
						T,
						U)))
			a.Show(
				"read the restriction of the products",
				By(lifted))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U, V, K *Expr[SiteTensor[A, B]],
			first, second Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			restrictFirst := ctx.AtTypeVars(restrictFirstFactor, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			onU := a.Have(
				"the target of the first restriction lies on the sites",
				"site_tensor_on(R, J, U)",
				By(first, site_tensor.SiteRestrictionDef.At(ops, J, T, U)))
			onV := a.Have(
				"the source of the second restriction lies on the sites",
				"site_tensor_on(R, J, V)",
				By(second, At(site_tensor.RestrictionOn.Read(R), J, V, K)))
			onK := a.Have(
				"the target of the second restriction lies on the sites",
				"site_tensor_on(R, J, K)",
				By(second, site_tensor.SiteRestrictionDef.At(ops, J, V, K)))
			restricted := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("site_restriction(R, J)")
			restriction := CalcRel{
				Rel: func(x, y Term) Prop { return MakeProp(ext.Apply(restricted.Core(), x, y)) },
				Trans: At(
					site_tensor.RestrictionTrans.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J),
			}
			a.Show(
				"restrict the first factor, exchange the factors, restrict the second and exchange them back",
				restriction.Calc(
					a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)"),
					Leg(
						a.TermAs[SiteTensor[A, B]]("site_product(R, U, V)"),
						"restrict the first factor",
						By(R, first, onV, At(restrictFirst, ops, J, T, U, V))),
					Leg(
						a.TermAs[SiteTensor[A, B]]("site_product(R, V, U)"),
						"exchange the factors",
						By(R, onU, onV, ProductCommutativeUpToRestriction.At(ops, J, U, V))),
					Leg(
						a.TermAs[SiteTensor[A, B]]("site_product(R, K, U)"),
						"restrict the factor now in front",
						By(R, second, onU, At(restrictFirst, ops, J, V, K, U))),
					Leg(
						a.TermAs[SiteTensor[A, B]]("site_product(R, U, K)"),
						"exchange the factors back",
						By(R, onK, onU, ProductCommutativeUpToRestriction.At(ops, J, K, U)))))
		})
	}),
})}
