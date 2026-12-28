// products.go — the laws of the tensor product: what its coefficients are at the pairings of
// choices of its factors' labels; and the tensor powers of a tensor, tensors on J, nonzero with it,
// and with the powers of its label counts.
//
// A cut of one factor, its labels among another's and its coefficients theirs there, passes to the
// products with a third tensor; a label of a product is the pair of its halves, and a choice of
// labels of a product reads its factors' labels in its halves.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductCoeffPairing — where y takes a label of T and z a label of U at every
// site, the tensor product's coefficient at their pairing is T's at y times U's
// at z: the pairing passes the product's test, and its even and odd halves read
// y and z back.
var ProductCoeffPairing = productCoeffPairingThm{family.Add(registry.ProofEntry{
	Name: "ProductCoeffPairing",
	Key:  "prop_6b8302fb6ca88b60",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀y z:(B → num → num).",
		Hypotheses: []string{
			"∀s:B. y(s) ∈ T.labels(s)",
			"∀s:B. z(s) ∈ U.labels(s)",
		},
		Conclusion: "site_product(R, T, U).coeff(λs:B. label_pair(y(s), z(s))) = T.coeff(y) * U.coeff(z)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, B]],
		y, z *Arrow2[B, Nat, Nat],
		labelsT, labelsU Fact,
	) {
		a.Show(
			"the pairing passes the product's test, y and z giving a "+
				"label of each factor at every site, and its halves are y and z",
			Simp(Fwd(SiteProductDef), Fwd(SiteCoeffDef), Fwd(LabelPairEval)),
			By(labelsT, labelsU))
	}),
})}

// ProductNonzero — over an integral domain, where T is nonzero at y and U at
// z, their tensor product is nonzero at the pairing of y and z. A coefficient
// that does not vanish sits at a choice of labels, so y takes a label of T and
// z one of U at every site; the pairing then passes the product's test, its
// even and odd halves are y and z, and its coefficient is T's at y times U's
// at z: two nonzero members of the carrier, whose product a domain keeps
// nonzero.
var ProductNonzero = productNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ProductNonzero",
	Key:  "prop_969a76bf524aeba6",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀y z:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"T.coeff(y) ≠ R.zero",
			"U.coeff(z) ≠ R.zero",
		},
		Conclusion: "site_product(R, T, U).coeff(λs:B. label_pair(y(s), z(s))) ≠ R.zero",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		y, z *Arrow2[B, Nat, Nat],
		onT, onU, nonzeroT, nonzeroU Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R") // the ring_ops term R, for the members bound at ring_ops
		coefficient := a.Have(
			"y and z take a label of each factor at every site, so the "+
				"product's coefficient at their pairing is T's at y times U's at z",
			"site_product(R, T, U).coeff(λs:B. label_pair(y(s), z(s))) = T.coeff(y) * U.coeff(z)",
			By(
				onT,
				onU,
				nonzeroT,
				nonzeroU,
				At(NonzeroAtLabels, ring, J, T, y),
				At(NonzeroAtLabels, ring, J, U, z),
				At(ProductCoeffPairing, ring, T, U, y, z)))
		a.Show(
			"both factors' coefficients are nonzero and lie in the carrier, and a domain has no zero divisors",
			By(
				integral_domain.NoZeroDivisors.Read(R),
				nonzeroT,
				nonzeroU,
				coefficient,
				onT,
				onU,
				OnCoeffIn.Read(integral_domain.Ring.Read(R))))
	}),
})}

// SiteProductNonzero — over an integral domain the product of two nonzero tensors on the same sites
// is nonzero: pairing a word with a nonzero coefficient of each gives a word of the product whose
// coefficient is their nonzero product.
var SiteProductNonzero = siteProductNonzeroThm{family.Add(registry.ProofEntry{
	Name:       "SiteProductNonzero",
	Key:        "prop_1ac0e5d7df4edd85",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
		},
		Conclusion: "site_nonzero(R, site_product(R, T, U))",
	}, func(
		arg *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU, nonzeroT, nonzeroU Fact,
	) {
		ring := arg.TermAs[RingOps[A]]("R")
		y, atY := arg.ObtainAs[Fun2[B, Nat, Nat]](
			"T has a word y with a nonzero coefficient",
			"∃y:(B → num → num). T.coeff(y) ≠ R.zero",
			By(nonzeroT, SiteNonzeroDef.At(ring, T)))
		z, atZ := arg.ObtainAs[Fun2[B, Nat, Nat]](
			"and U a word z",
			"∃z:(B → num → num). U.coeff(z) ≠ R.zero",
			By(nonzeroU, SiteNonzeroDef.At(ring, U)))
		paired := arg.Have(
			"the word pairing y with z has a nonzero coefficient in the product",
			"∃w:(B → num → num). site_product(R, T, U).coeff(w) ≠ R.zero",
			Witness(arg.TermAs[Fun2[B, Nat, Nat]]("λs:B. label_pair(y(s), z(s))")),
			By(R, onT, onU, atY, atZ, ProductNonzero.At(ring, J, T, U, y, z)))
		arg.Show(
			"so the product is nonzero",
			By(paired, SiteNonzeroDef.At(ring, arg.TermAs[SiteTensor[A, B]]("site_product(R, T, U)"))))
	}),
})}

// PowerOn — the tensor powers of a tensor on J are tensors on J. By
// induction on the exponent: the zeroth power is the unit, a tensor on J
// because J, the sites of T, is finite; the next power is the product of T
// with the power before it, two tensors on J.
var PowerOn = powerOnThm{family.Add(registry.ProofEntry{
	Name:       "PowerOn",
	Key:        "prop_83492e6b4056a6cd",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "site_tensor_on(R, J, monoid_pow(site_product(R), site_unit(R), T, n))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		onT Fact,
	) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, a tensor on J since J is finite, as T is a tensor on it",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			By(R, OnFinite.Read(onT), UnitOn))
		a.Step(
			"the next power is T times the power before it, both tensors on J",
			func(d *Argument, ih Fact) {
				d.Do(Simp(Fwd(comm_monoid.MonoidPowDef)), By(R, onT, ih, ProductOn))
			})
	}),
})}

// PowerNonzero — over an integral domain, every tensor power of a tensor on J
// that is nonzero somewhere is nonzero somewhere. By induction on the
// exponent: the zeroth power is the unit, whose coefficient at the labels
// λs. λk. 0 is one; where the power before is nonzero at z, the next power is
// T times it, two tensors on J, so nonzero at the pairing of y and z.
var PowerNonzero = powerNonzeroThm{family.Add(registry.ProofEntry{
	Name: "PowerNonzero",
	Key:  "prop_be8f491210326336",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀n:num. " +
			"∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"T.coeff(y) ≠ R.zero",
		},
		Conclusion: "site_nonzero(R, monoid_pow(site_product(R), site_unit(R), T, n))",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		y *Arrow2[B, Nat, Nat],
		onT, nonzero Fact,
	) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, nonzero at the labels λs. λk. 0",
			func(b *Argument) {
				b.Do(Simp(Fwd(SiteNonzeroDef)))
				b.Take(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"))
				b.Show(
					"the unit's coefficient there is one, and one is not zero in a domain",
					Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(SiteUnitDef), Fwd(SiteCoeffDef)),
					By(integral_domain.OneNotZero.Read(R)))
			})
		a.Step(
			"where the power before is nonzero at z, the next is nonzero at the pairing of y and z",
			func(b *Argument, ih Fact) {
				z, nonzeroPower := b.UnpackAs[Fun2[B, Nat, Nat]](b.Unfolded(ih, SiteNonzeroDef), "z")
				b.Do(Simp(Fwd(SiteNonzeroDef)))
				b.Take(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. label_pair(y(s), z(s))"))
				ring := b.TermAs[RingOps[A]]("R")
				power := b.TermAs[SiteTensor[A, B]]("monoid_pow(site_product(R), site_unit(R), T, n)")
				b.Show(
					"the next power is T times the power before it, both tensors on J and nonzero at y and z",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					By(
						integral_domain.Ring.Read(R),
						onT,
						nonzero,
						nonzeroPower,
						At(ProductNonzero, ring, J, T, power, y, z),
						At(PowerOn, ring, J, T, n)))
			})
	}),
})}

// PowerLabelsCard — where a tensor has finitely many labels at a site, its
// n-th tensor power has finitely many there too, as many as the n-th power of
// their number. By induction on the exponent: the zeroth power is the unit,
// whose one label at every site is λk. 0; the labels of the next power are the
// pairs of a label of T and one of the power before it, finitely many since
// both sets are finite, and as many as the product of their numbers.
var PowerLabelsCard = powerLabelsCardThm{family.Add(registry.ProofEntry{
	Name: "PowerLabelsCard",
	Key:  "prop_dff468f4777c346c",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T:site_tensor(A, B). ∀n:num. ∀s:B.",
		Hypotheses: []string{"finite(T.labels(s))"},
		Conclusion: "finite(monoid_pow(site_product(R), site_unit(R), T, n).labels(s)) ∧ " +
			"card(monoid_pow(site_product(R), site_unit(R), T, n).labels(s)) = card(T.labels(s)) ^ n",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		s *Expr[B],
		finite Fact,
	) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, whose labels at s are the one label λk. 0",
			Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(SiteUnitDef), Fwd(SiteLabelsDef)),
			By(Normalized, finite_set.FiniteSing, cardinality.CardSing, nat_arith.NatPow))
		a.Step(
			"the next power's labels at s pair a label of T with one of "+
				"the power before it, finitely many, the two numbers multiplied",
			func(b *Argument, ih Fact) {
				b.Do(
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(finite, ih, finite_set.FiniteProductDependent, LabelPairsCard, nat_arith.NatPow))
			})
	}),
})}

// SiteProductCut — a product with one tensor keeps a cut: if T is U cut down to its own labels, the
// product of T with W is the product of U with W cut down to its labels. The pairs of T's labels with
// W's are among the pairs of U's with W's, and at a choice of such pairs the products read T and U at
// its even half, a choice of T's labels, where the two agree.
var SiteProductCut = siteProductCutThm{family.Add(registry.ProofEntry{
	Name: "SiteProductCut",
	Key:  "prop_c14bc980e5ef6337",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T U W:site_tensor(A, B).",
		Hypotheses: []string{"site_cut(T, U)"},
		Conclusion: "site_cut(site_product(R, T, W), site_product(R, U, W))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U, W *Expr[SiteTensor[A, B]],
		cut Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(cut, SiteCutDef),
			"T's labels are among U's",
			"and T agrees with U at a choice of its labels")
		fewer, agree := parts[0], parts[1]
		labels := a.Have(
			"pairs of T's labels with W's are pairs of U's labels with W's",
			"∀s:B. site_product(R, T, W).labels(s) ⊆ site_product(R, U, W).labels(s)",
			Simp(Fwd(SiteProductDef), Fwd(SiteLabelsDef)),
			BySets(fewer))
		coefficients := a.Have(
			"on a choice of the pairs of T's labels with W's the products agree",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. z(s) ∈ site_product(R, T, W).labels(s)",
				},
				Conclusion: "site_product(R, T, W).coeff(z) = site_product(R, U, W).coeff(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				paired := b.Assume()
				pairs := b.Have(
					"at each site z is a pair of a label of T and one of W",
					"∀s:B. ∃u v:(num → num). u ∈ T.labels(s) ∧ v ∈ W.labels(s) ∧ z(s) = label_pair(u, v)",
					BySets(paired))
				evenHalf := b.Have(
					"so its even half reads a label of T at each site",
					"∀s:B. (λk:num. z(s, 2 * k)) ∈ T.labels(s)",
					By(paired, PairLabelProjections, SiteProductDef, SiteLabelsDef))
				pairsU := b.Have(
					"and z is a pair of a label of U and one of W too",
					"∀s:B. ∃u v:(num → num). u ∈ U.labels(s) ∧ v ∈ W.labels(s) ∧ z(s) = label_pair(u, v)",
					BySets(pairs, fewer))
				agreeAt := b.Have(
					"T and U agree at the even half",
					"T.coeff(λs:B. λk:num. z(s, 2 * k)) = U.coeff(λs:B. λk:num. z(s, 2 * k))",
					By(evenHalf, agree.At(b.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. z(s, 2 * k)"))))
				b.Show(
					"so the products agree at z",
					Simp(Fwd(SiteProductDef), Fwd(SiteCoeffDef)),
					By(pairs, pairsU, agreeAt))
			}))
		a.Show(
			"so the product of T with W is the product of U with W cut down to its labels",
			Simp(Fwd(SiteCutDef)),
			By(labels, coefficients))
	}),
})}

// A label of a tensor product at a site pairs a label of each factor: its even places are the first
// factor's label and its odd places the second's. The laws below read a label of a product by its
// halves, a word of a tensor by its labels and a choice of labels as a word, and the product with
// the unit tensor as the tensor itself.

// ProductLabelHalves — a label of a tensor product at a site is exactly a pairing of a label of the
// first factor, read at its even places, with a label of the second, read at its odd places.
var ProductLabelHalves = productLabelHalvesThm{family.Add(registry.ProofEntry{
	Name: "ProductLabelHalves",
	Key:  "prop_26399ba8b0371083",
	Build: family.Theorem("∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀s:B. ∀w:(num → num). "+
		"    w ∈ site_product(R, T, U).labels(s) ⇔ "+
		"    (λk:num. w(2 * k)) ∈ T.labels(s) ∧ "+
		"    (λk:num. w(2 * k + 1)) ∈ U.labels(s) ∧ "+
		"    label_pair(λk:num. w(2 * k), λk:num. w(2 * k + 1)) = w",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T, U *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
		) {
			a.Do(Simp(Fwd(SiteProductDef), Fwd(SiteLabelsDef)))
			a.Iff()
			a.Forward(
				"the halves of label_pair(u, v) are u and v",
				func(b *Argument, paired Fact) {
					_, _, pairing := b.Unpack2As[Fun[Nat, Nat], Fun[Nat, Nat]](paired, "u", "v")
					b.Show(
						"read label_pair(u, v) at its even and odd places",
						By(Normalized, pairing, LabelPairEval))
				})
			a.Backward(
				"a label whose halves are labels of the factors pairs them",
				func(b *Argument, halves Fact) {
					b.Show(
						"w is the pairing of its halves",
						BySets(halves))
				})
		}),
})}

// ProductWordComponents — a word of a tensor product splits, site by site, into a word of each
// factor: the even and odd halves of its labels are labels of the two factors and pair back to the
// word, and the product's coefficient there is the product of the factors' coefficients.
var ProductWordComponents = productWordComponentsThm{family.Add(registry.ProofEntry{
	Name: "ProductWordComponents",
	Key:  "prop_692b547534f2dc9b",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{"∀s:B. y(s) ∈ site_product(R, T, U).labels(s)"},
		Conclusion: "(∀s:B. (λk:num. y(s, 2 * k)) ∈ T.labels(s)) ∧ " +
			"(∀s:B. (λk:num. y(s, 2 * k + 1)) ∈ U.labels(s)) ∧ " +
			"(λs:B. label_pair(λk:num. y(s, 2 * k), λk:num. y(s, 2 * k + 1))) = y ∧ " +
			"site_product(R, T, U).coeff(y) = " +
			"T.coeff(λs:B. λk:num. y(s, 2 * k)) * U.coeff(λs:B. λk:num. y(s, 2 * k + 1))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		labelled Fact,
	) {
		// At a site, the word's label lies in the product's labels, which split into halves.
		halves := func(b *Argument) (Fact, Fact) {
			s := b.FixAs[B]("s")
			return labelled.At(s), ProductLabelHalves.At(R, T, U, s, b.TermAs[Fun[Nat, Nat]]("y(s)"))
		}
		a.Show(
			"split each label of the word into its two halves",
			SplitConjAll(
				Case(
					"the even halves are labels of the first factor",
					Derive(func(b *Argument) {
						b.Show(
							"read the first half",
							By(halves(b)))
					})),
				Case(
					"the odd halves are labels of the second factor",
					Derive(func(b *Argument) {
						b.Show(
							"read the second half",
							By(halves(b)))
					})),
				Case(
					"the halves pair back to the word",
					Funext(),
					Derive(func(b *Argument) {
						b.Show(
							"pair the halves at the site",
							By(halves(b)))
					})),
				Case(
					"the coefficient is the product of the factors' coefficients",
					labelled.Simp(Fwd(SiteProductDef), Fwd(SiteLabelsDef)),
					Simp(Fwd(SiteProductDef), Fwd(SiteCoeffDef)),
					SetTacMembership())))
	}),
})}
