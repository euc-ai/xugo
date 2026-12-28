// site_juxtapose.go — two tensors on numbered legs side by side: a tensor on the legs below m beside
// one on the legs below n is a tensor on the legs below m + n, and over an integral domain it is
// nonzero where both are; two words side by side are one word; three tensors side by side do not
// depend on which two are set side by side first; and a choice of labels at the indices standing at
// a site splits into a choice of each tensor's labels there, and two such choices join into one.

package tensor_family

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteJuxtaposeOn — a tensor on the legs below m beside a tensor on the legs below n is a tensor on
// the legs below m + n. A leg below m is T's and a leg from m on is U's, so every leg has finitely
// many labels and a leg from m + n on carries the empty label alone; a coefficient is T's times U's,
// in the ring; and where it is not zero neither factor is, so the part of the choice on T's legs is a
// choice of T's labels and the part on U's legs one of U's, and together they are a choice of the
// labels of the pair.
var SiteJuxtaposeOn = siteJuxtaposeOnThm{family.Add(registry.ProofEntry{
	Name: "SiteJuxtaposeOn",
	Key:  "prop_207060bd284afc8f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀m n:num. ∀T U:site_tensor(A, num).",
		Hypotheses: []string{
			"site_tensor_on(R, {j:num | j < m}, T)",
			"site_tensor_on(R, {j:num | j < n}, U)",
		},
		Conclusion: "site_tensor_on(R, {j:num | j < m + n}, site_juxtapose(R, m, T, U))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		m, n *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		onT, onU Fact,
	) {
		ringOps := a.TermAs[RingOps[A]]("R")
		legsT := a.TermAs[Set[Nat]]("{j:num | j < m}")
		legsU := a.TermAs[Set[Nat]]("{j:num | j < n}")
		labels := a.Have(
			"a leg below m is T's leg, and a leg from m on is U's leg j - m",
			"∀j:num. site_juxtapose(R, m, T, U).labels(j) = COND(j < m, T.labels(j), U.labels(j - m))",
			By(SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		coefficients := a.Have(
			"a coefficient is T's at the labels on T's legs times U's at the labels on U's legs",
			"∀y:(num → num → num). "+
				"    site_juxtapose(R, m, T, U).coeff(y) = "+
				"    T.coeff(λj:num. COND(j < m, y(j), λk:num. 0)) * U.coeff(λj:num. y(m + j))",
			By(SiteJuxtaposeDef, site_tensor.SiteCoeffDef))
		finiteLegs := a.Have(
			"every leg has finitely many labels, a leg of T or of U",
			"∀s:num. finite(site_juxtapose(R, m, T, U).labels(s))",
			By(labels, site_tensor.OnLabelsFinite.Read(onT), site_tensor.OnLabelsFinite.Read(onU)))
		outside := a.Have(
			"a leg from m + n on is a leg of U from n on, which carries the empty label alone",
			"∀s:num. s ∉ {j:num | j < m + n} ⇒ site_juxtapose(R, m, T, U).labels(s) = {λk:num. 0}",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]()
				past := b.Assume()
				beyond := b.Have(
					"s lies past m, and s - m past n",
					"¬(s < m) ∧ s - m ∉ {j:num | j < n}",
					ByArith(past))
				b.Show(
					"U's leg s - m carries the empty label alone",
					By(labels.At(s), beyond, site_tensor.OnOutside.Read(onU).At(b.TermAs[Nat]("s - m"))))
			}))
		inRing := a.Have(
			"every coefficient lies in the ring, a product of two coefficients in it",
			"∀y:(num → num → num). site_juxtapose(R, m, T, U).coeff(y) ∈ R.carrier",
			By(coefficients, onT, onU, site_tensor.OnCoeffIn.Read(R), comm_ring.MulIn.Read(R)))
		choice := a.Have(
			"a nonzero coefficient sits at a choice of the labels of the pair",
			Statement{
				Binders:    "∀y:(num → num → num).",
				Hypotheses: []string{"site_juxtapose(R, m, T, U).coeff(y) ≠ R.zero"},
				Conclusion: "y ∈ " +
					"indexed_functions({j:num | j < m + n}, λs:num. λk:num. 0, site_juxtapose(R, m, T, U).labels)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]()
				nonzero := b.Assume()
				partT := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < m, y(j), λk:num. 0)")
				partU := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(m + j)")
				coefficientT := b.TermAs[A]("T.coeff(λj:num. COND(j < m, y(j), λk:num. 0))")
				coefficientU := b.TermAs[A]("U.coeff(λj:num. y(m + j))")
				factors := b.Have(
					"neither factor of the nonzero coefficient is zero",
					"T.coeff(λj:num. COND(j < m, y(j), λk:num. 0)) ≠ R.zero ∧ U.coeff(λj:num. y(m + j)) ≠ R.zero",
					By(
						nonzero,
						coefficients.At(y),
						onT,
						onU,
						At(site_tensor.OnCoeffIn.Read(R), legsT, T, partT),
						At(site_tensor.OnCoeffIn.Read(R), legsU, U, partU),
						At(comm_ring.MulLeftZeroOn.Read(R), coefficientU),
						At(comm_ring.MulRightZeroOn.Read(R), coefficientT)))
				each := b.Have(
					"so y reads a label of the pair on every leg",
					"∀s:num. y(s) ∈ site_juxtapose(R, m, T, U).labels(s)",
					Derive(func(c *Argument) {
						s := c.FixAs[Nat]()
						c.Cases(c.TermAs[Bool]("s < m"))
						c.When(
							"below m, y reads at s a label of T, where T's factor is not zero",
							func(d *Argument, below Fact) {
								d.Show(
									"T's leg s",
									By(labels.At(s), below, factors, onT, At(site_tensor.NonzeroAtLabels, ringOps, legsT, T, partT, s)))
							})
						c.Otherwise(
							"from m on, y reads at s the label U's factor reads at s - m",
							func(d *Argument, notBelow Fact) {
								back := d.Have(
									"adding m back to s - m gives s",
									"m + (s - m) = s",
									ByArith(notBelow))
								d.Show(
									"U's leg s - m",
									By(
										labels.At(s),
										notBelow,
										back,
										factors,
										onU,
										At(site_tensor.NonzeroAtLabels, ringOps, legsU, U, partU, d.TermAs[Nat]("s - m"))))
							})
					}))
				b.Show(
					"and the empty label past m + n",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(each, outside))
			}))
		a.Show(
			"finitely many legs with finitely many labels, coefficients in the ring, zero off the choices",
			Simp(Fwd(site_tensor.SiteTensorOnDef)),
			By(num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("m + n")), finiteLegs, outside, inRing, choice))
	}),
})}

// SiteJuxtaposeNonzero — a nonzero tensor on the legs below m beside a nonzero tensor on the legs below
// n over an integral domain is nonzero. Take a choice y with T's coefficient nonzero and a choice z with
// U's: y reads the empty label past m, where T has no other label, so the choice reading y below m and
// z, shifted by m, from m on has the coefficient T's at y times U's at z, a product of two nonzero
// elements of the domain.
var SiteJuxtaposeNonzero = siteJuxtaposeNonzeroThm{family.Add(registry.ProofEntry{
	Name: "SiteJuxtaposeNonzero",
	Key:  "prop_8e0ee9aff844a797",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀m n:num. ∀T U:site_tensor(A, num).",
		Hypotheses: []string{
			"site_tensor_on(R, {j:num | j < m}, T)",
			"site_tensor_on(R, {j:num | j < n}, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
		},
		Conclusion: "site_nonzero(R, site_juxtapose(R, m, T, U))",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		m, n *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		onT, onU, nonzeroT, nonzeroU Fact,
	) {
		ringOps := a.TermAs[RingOps[A]]("R")
		legsT := a.TermAs[Set[Nat]]("{j:num | j < m}")
		y, atY := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(nonzeroT, site_tensor.SiteNonzeroDef), "y")
		_, atZ := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(nonzeroU, site_tensor.SiteNonzeroDef), "z")
		zeroPast := a.Have(
			"past m, y reads the empty label, the only label of T there",
			"∀j:num. ¬(j < m) ⇒ y(j) = (λk:num. 0)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]()
				past := b.Assume()
				b.Show(
					"y reads a label of T at j, where T has the empty label alone",
					BySets(
						past,
						atY,
						onT,
						At(site_tensor.NonzeroAtLabels, ringOps, legsT, T, y, j),
						site_tensor.OnOutside.Read(onT).At(j)))
			}))
		onTLegs := a.Have(
			"read on T's legs, the joined choice is y",
			"(λj:num. COND(j < m, COND(j < m, y(j), z(j - m)), λk:num. 0)) = y",
			By(zeroPast))
		onULegs := a.Have(
			"read on U's legs, it is z",
			"(λj:num. COND(m + j < m, y(m + j), z(m + j - m))) = z",
			Funext(),
			By(nat_monus.JoinedPast))
		coefficients := a.Have(
			"a coefficient of the pair is T's at the labels on T's legs times U's at the labels on U's legs",
			"∀v:(num → num → num). "+
				"    site_juxtapose(R, m, T, U).coeff(v) = "+
				"    T.coeff(λj:num. COND(j < m, v(j), λk:num. 0)) * U.coeff(λj:num. v(m + j))",
			By(SiteJuxtaposeDef, site_tensor.SiteCoeffDef))
		product := a.Have(
			"so its coefficient is T's at y times U's at z",
			"site_juxtapose(R, m, T, U).coeff(λj:num. COND(j < m, y(j), z(j - m))) = T.coeff(y) * U.coeff(z)",
			By(
				coefficients.At(a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < m, y(j), z(j - m))")),
				onTLegs,
				onULegs))
		a.Show(
			"a product of two nonzero elements of a domain is nonzero",
			By(
				site_tensor.SiteNonzeroDef,
				product,
				atY,
				atZ,
				onT,
				onU,
				site_tensor.OnCoeffIn.Read(integral_domain.Ring.Read(R)),
				integral_domain.NoZeroDivisors.Read(R)))
	}),
})}

// SiteJuxtaposeWords — the word of a choice u of labels with the empty label beyond its first m legs,
// beside the word of a choice v, is the word of u on the first m legs followed by v: the
// juxtaposed coefficient at a choice y is the product of the two words' coefficients at the
// first m legs of y and at the rest, one exactly when they are u and v, which is when y is u
// followed by v.
var SiteJuxtaposeWords = siteJuxtaposeWordsThm{family.Add(registry.ProofEntry{
	Name: "SiteJuxtaposeWords",
	Key:  "prop_5a8d5a55ca161fc",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀m:num. ∀L N:(num → set(num → num)). ∀u v:(num → num → num).",
		Hypotheses: []string{"∀j:num. m ≤ j ⇒ u(j) = λk:num. 0"},
		Conclusion: "site_juxtapose(R, m, site_word(R, L, u), site_word(R, N, v)) = " +
			"site_word(R, λj:num. COND(j < m, L(j), N(j - m)), «side»)",
		Abbrev: Abbrev{
			{Name: "side", Text: "λj:num. COND(j < m, u(j), v(j - m))"},
			{Name: "juxtaposed", Text: "site_juxtapose(R, m, site_word(R, L, u), site_word(R, N, v))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		m *Expr[Nat],
		L, N *Arrow[Nat, Set[Fun[Nat, Nat]]],
		u, v *Arrow2[Nat, Nat, Nat],
		beyond Fact,
	) {
		sideFirst := a.Have(
			"on its first m legs the joined choice is u, and beyond them u is the empty label",
			"(λj:num. COND(j < m, «side»(j), λk:num. 0)) = u",
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Fix()
				b.Cases(b.Term("j < m"))
				b.When(
					"on a first leg the joined choice reads u",
					func(c *Argument, first Fact) {
						c.Show(
							"so both sides read u there",
							By(first))
					})
				b.Otherwise(
					"beyond the first m legs both sides are the empty label",
					func(c *Argument, later Fact) {
						c.Show(
							"as u is zero from m on",
							ByArith(later, beyond.At(j)))
					})
			}))
		sideRest := a.Have(
			"after its first m legs the joined choice is v",
			"(λj:num. «side»(m + j)) = v",
			Funext(),
			By(nat_monus.JoinedPast))
		sides := a.Have(
			"a choice is u followed by v exactly when its first m legs give u and the rest give v",
			"∀y:(num → num → num). "+
				"    y = «side» ⇔ (λj:num. COND(j < m, y(j), λk:num. 0)) = u ∧ (λj:num. y(m + j)) = v",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.Iff()
				b.Forward(
					"u followed by v gives u and v back",
					func(c *Argument, joined Fact) {
						c.Show(
							"by the two halves of the joined choice",
							joined.Rw(),
							By(sideFirst, sideRest))
					})
				b.Backward(
					"a choice whose two halves are u and v",
					func(c *Argument, halves Fact) {
						parts := c.Conjuncts(
							halves,
							"its first m legs give u",
							"the rest give v")
						firstLegs, restLegs := parts[0], parts[1]
						c.Show(
							"is u followed by v, leg by leg",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								d.Fix()
								d.Cases(d.Term("j < m"))
								d.When(
									"a first leg reads u",
									func(e *Argument, first Fact) {
										e.Show(
											"by the first half",
											By(first, firstLegs))
									})
								d.Otherwise(
									"a later leg j is the leg j - m of the rest",
									func(e *Argument, later Fact) {
										e.Show(
											"by the second half",
											ByArith(later, restLegs))
									})
							}))
					})
			}))
		formula := a.Have(
			"the juxtaposed coefficient at y is the product of the two words' at the two halves of y",
			"∀y:(num → num → num). "+
				"    «juxtaposed».coeff(y) = "+
				"    COND((λj:num. COND(j < m, y(j), λk:num. 0)) = u, R.one, R.zero) * "+
				"    COND((λj:num. y(m + j)) = v, R.one, R.zero)",
			By(SiteJuxtaposeDef, site_tensor.SiteWordDef, site_tensor.SiteCoeffDef))
		coefficients := a.Have(
			"a product of two values one or zero is one exactly "+
				"when both are, which is when y is u followed by v",
			"∀y:(num → num → num). «juxtaposed».coeff(y) = COND(y = «side», R.one, R.zero)",
			By(
				formula,
				sides,
				comm_ring.MulRightZeroOn.Read(R),
				comm_ring.MulLeftZeroOn.Read(R),
				comm_ring.OneIn.Read(R),
				comm_ring.ZeroIn.Read(R),
				comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R))))
		labels := a.Have(
			"the juxtaposed labels are L on the first m legs and N after them",
			"«juxtaposed».labels = site_word(R, λj:num. COND(j < m, L(j), N(j - m)), «side»).labels",
			By(SiteJuxtaposeDef, site_tensor.SiteWordDef, site_tensor.SiteLabelsDef))
		a.Show(
			"the two tensors have one format and one set of coefficients",
			By(
				coefficients,
				labels,
				site_tensor.SiteTensorData.Ext,
				site_tensor.SiteWordDef,
				site_tensor.SiteCoeffDef))
	}),
})}

// SiteJuxtaposeAssoc — T and U side by side and then V after them is T and then U and V side by
// side, for tensors on numbered legs whose coefficients lie in a commutative ring: both read T's leg
// j below m, U's leg j - m from m to m + n and V's leg j - m - n past it, and both coefficients are
// the product of the three blocks' coefficients at the same choices of labels, grouped one way and
// the other.
var SiteJuxtaposeAssoc = siteJuxtaposeAssocThm{family.Add(registry.ProofEntry{
	Name: "SiteJuxtaposeAssoc",
	Key:  "prop_44bbc9035a0350a0",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀m n:num. ∀T U V:site_tensor(A, num).",
		Hypotheses: []string{
			"∀y:(num → num → num). T.coeff(y) ∈ R.carrier ∧ U.coeff(y) ∈ R.carrier ∧ V.coeff(y) ∈ R.carrier",
		},
		Conclusion: "«pairFirst» = «pairLast»",
		Abbrev: Abbrev{
			// T beside U on the first m + n legs, then V; and T, then U beside V.
			{Name: "pairFirst", Text: "site_juxtapose(R, m + n, site_juxtapose(R, m, T, U), V)"},
			{Name: "pairLast", Text: "site_juxtapose(R, m, T, site_juxtapose(R, n, U, V))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		m, n *Expr[Nat],
		T, U, V *Expr[SiteTensor[A, Nat]],
		inR Fact,
	) {
		labels := a.Have(
			"both read T's leg j below m, U's leg j - m up to m + n and V's leg j - m - n past it",
			"∀j:num. «pairFirst».labels(j) = «pairLast».labels(j)",
			Derive(func(b *Argument) {
				b.Fix("j")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"below m both read T's leg j, which lies below m + n",
					func(c *Argument, below Fact) {
						c.Show(
							"where j lies below m + n too",
							Simp(Fwd(SiteJuxtaposeDef), Fwd(site_tensor.SiteLabelsDef)),
							ByArith(below))
					})
				b.Otherwise(
					"from m on, j lies below m + n exactly when j - m lies below n",
					func(c *Argument, notBelow Fact) {
						c.Show(
							"and past both, the leg j - (m + n) of V is its leg j - m - n",
							Simp(Fwd(SiteJuxtaposeDef), Fwd(site_tensor.SiteLabelsDef)),
							ByArith(notBelow))
					})
			}))
		coefficients := a.Have(
			"both multiply T's coefficient on the legs below m, U's on the next n and V's on the rest",
			"∀y:(num → num → num). «pairFirst».coeff(y) = «pairLast».coeff(y)",
			Derive(func(b *Argument) {
				b.Fix("y")
				legs := b.Have(
					"cut at m + n and then at m the choice is the one cut "+
						"at m; read from m on, its cut at m + n is the cut at n",
					"∀j:num. "+
						"    COND(j < m, COND(j < m + n, y(j), λk:num. 0), λk:num. 0) = COND(j < m, y(j), λk:num. 0) ∧ "+
						"    COND(m + j < m + n, y(m + j), λk:num. 0) = COND(j < n, y(m + j), λk:num. 0)",
					Derive(func(c *Argument) {
						c.Fix("j")
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"below m, j lies below m + n",
							func(d *Argument, below Fact) {
								d.Show(
									"so both cuts keep y(j)",
									ByArith(below))
							})
						c.Otherwise(
							"from m on, the first cut is the empty label on both sides",
							func(d *Argument, notBelow Fact) {
								d.Show(
									"and m + j < m + n exactly when j < n",
									ByArith(notBelow))
							})
					}))
				choices := b.Have(
					"so the blocks read the same choices of labels either way",
					"(λj:num. COND(j < m, COND(j < m + n, y(j), λk:num. 0), λk:num. 0)) = "+
						"(λj:num. COND(j < m, y(j), λk:num. 0)) ∧ "+
						"(λj:num. COND(m + j < m + n, y(m + j), λk:num. 0)) = (λj:num. COND(j < n, y(m + j), λk:num. 0))",
					By(legs))
				b.Show(
					"and a product of three members of the ring does not depend on its grouping",
					Simp(Fwd(SiteJuxtaposeDef), Fwd(site_tensor.SiteCoeffDef)),
					ByArith(R, choices, inR))
			}))
		a.Show(
			"tensors with the same labels and the same coefficients are equal",
			By(labels, coefficients, site_tensor.SiteTensorData.Ext))
	}),
})}

// SiteJuxtaposeChoiceSplit — a choice of labels of T beside U at the indices standing at s, the
// first m indices standing at z₁ and the index m + i at z₂(i), splits into a choice of T's labels
// at the indices z₁ sends to s, read below m, and one of U's at those z₂ sends there, read from m
// on. Below m the side by side tensor carries T's labels and from m on U's; past m, where the first
// part reads the empty label, T has that label alone.
var SiteJuxtaposeChoiceSplit = siteJuxtaposeChoiceSplitThm{family.Add(registry.ProofEntry{
	Name: "SiteJuxtaposeChoiceSplit",
	Key:  "prop_e152caad8607a1cd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀T U:site_tensor(A, num). " +
			"∀z₁ z₂:(num → num → real). " +
			"∀s:(num → real). " +
			"∀t:(num → num → num).",
		Hypotheses: []string{
			"t ∈ " +
				"indexed_functions({i:num | COND(i < m, z₁(i), z₂(i - m)) = s}, " +
				"    λi:num. λk:num. 0, " +
				"    site_juxtapose(R, m, T, U).labels)",
			"∀i:num. ¬(i < m) ⇒ T.labels(i) = {λk:num. 0}",
		},
		Conclusion: "(λi:num. COND(i < m, t(i), λk:num. 0)) ∈ " +
			"indexed_functions({i:num | z₁(i) = s}, λi:num. λk:num. 0, T.labels) ∧ " +
			"(λi:num. t(m + i)) ∈ indexed_functions({i:num | z₂(i) = s}, λi:num. λk:num. 0, U.labels)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		z1, z2 *Arrow[Nat, Fun[Nat, Real]],
		s *Expr[Fun[Nat, Real]],
		t *Arrow2[Nat, Nat, Nat],
		choice, offLegs Fact,
	) {
		at := a.Have(
			"at an index standing at s, t reads a label of the side by side tensor",
			"∀i:num. COND(i < m, z₁(i), z₂(i - m)) = s ⇒ t(i) ∈ site_juxtapose(R, m, T, U).labels(i)",
			ByIndex(choice))
		away := a.Have(
			"and the empty label at the others",
			"∀i:num. ¬(COND(i < m, z₁(i), z₂(i - m)) = s) ⇒ t(i) = (λk:num. 0)",
			ByIndex(choice))
		labels := a.Have(
			"side by side, T's labels come first and U's after them",
			"∀i:num. site_juxtapose(R, m, T, U).labels(i) = COND(i < m, T.labels(i), U.labels(i - m))",
			By(SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		firstAt := a.Have(
			"the first part reads a label of T at an index z₁ sends to s",
			"∀i:num. z₁(i) = s ⇒ COND(i < m, t(i), λk:num. 0) ∈ T.labels(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				standing := b.Assume()
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"below m, where the side by side tensor carries T's labels",
					func(c *Argument, below Fact) {
						c.Show(
							"t reads one of them",
							BySets(below, standing, labels, at))
					})
				b.Otherwise(
					"past m, where T has the empty label alone",
					func(c *Argument, past Fact) {
						c.Show(
							"the first part reads it",
							BySets(past, offLegs.At(i)))
					})
			}))
		firstAway := a.Have(
			"and the empty label at an index z₁ does not send to s",
			"∀i:num. ¬(z₁(i) = s) ⇒ COND(i < m, t(i), λk:num. 0) = (λk:num. 0)",
			By(away))
		shifted := a.Have(
			"the index m + i is past m, read back as i",
			"∀i:num. ¬(m + i < m) ∧ m + i - m = i",
			ByArith())
		secondAt := a.Have(
			"the second part reads a label of U at an index z₂ sends to s",
			"∀i:num. z₂(i) = s ⇒ t(m + i) ∈ U.labels(i)",
			By(shifted, at, labels))
		secondAway := a.Have(
			"and the empty label at an index z₂ does not send there",
			"∀i:num. ¬(z₂(i) = s) ⇒ t(m + i) = (λk:num. 0)",
			By(shifted, away))
		a.Show(
			"so the two parts are choices of T's and of U's labels",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			By(firstAt, firstAway, secondAt, secondAway))
	}),
})}

// SiteJuxtaposeChoiceJoin — a choice t₁ of T's labels at the indices z₁ sends to s and a choice t₂
// of U's at those z₂ sends there join into a choice of the labels of T beside U at the indices
// standing at s, t₁ below m and t₂ from m on; where T has the empty label alone past m, the join
// splits back into t₁ and t₂.
var SiteJuxtaposeChoiceJoin = siteJuxtaposeChoiceJoinThm{family.Add(registry.ProofEntry{
	Name: "SiteJuxtaposeChoiceJoin",
	Key:  "prop_232d71cb8644ec1f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀T U:site_tensor(A, num). " +
			"∀z₁ z₂:(num → num → real). " +
			"∀s:(num → real). " +
			"∀t₁ t₂:(num → num → num).",
		Hypotheses: []string{
			"t₁ ∈ indexed_functions({i:num | z₁(i) = s}, λi:num. λk:num. 0, T.labels)",
			"t₂ ∈ indexed_functions({i:num | z₂(i) = s}, λi:num. λk:num. 0, U.labels)",
			"∀i:num. ¬(i < m) ⇒ T.labels(i) = {λk:num. 0}",
		},
		Conclusion: "(λi:num. COND(i < m, t₁(i), t₂(i - m))) ∈ " +
			"indexed_functions({i:num | COND(i < m, z₁(i), z₂(i - m)) = s}, " +
			"    λi:num. λk:num. 0, " +
			"    site_juxtapose(R, m, T, U).labels) ∧ " +
			"(λi:num. COND(i < m, COND(i < m, t₁(i), t₂(i - m)), λk:num. 0)) = t₁ ∧ " +
			"(λi:num. COND(m + i < m, t₁(m + i), t₂(m + i - m))) = t₂",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		z1, z2 *Arrow[Nat, Fun[Nat, Real]],
		s *Expr[Fun[Nat, Real]],
		t1, t2 *Arrow2[Nat, Nat, Nat],
		first, second, offLegs Fact,
	) {
		firstAt := a.Have(
			"t₁ reads a label of T at an index z₁ sends to s",
			"∀i:num. z₁(i) = s ⇒ t₁(i) ∈ T.labels(i)",
			ByIndex(first))
		firstAway := a.Have(
			"and the empty label at the others",
			"∀i:num. ¬(z₁(i) = s) ⇒ t₁(i) = (λk:num. 0)",
			ByIndex(first))
		secondAt := a.Have(
			"t₂ reads a label of U at an index z₂ sends to s",
			"∀i:num. z₂(i) = s ⇒ t₂(i) ∈ U.labels(i)",
			ByIndex(second))
		secondAway := a.Have(
			"and the empty label at the others",
			"∀i:num. ¬(z₂(i) = s) ⇒ t₂(i) = (λk:num. 0)",
			ByIndex(second))
		labels := a.Have(
			"side by side, T's labels come first and U's after them",
			"∀i:num. site_juxtapose(R, m, T, U).labels(i) = COND(i < m, T.labels(i), U.labels(i - m))",
			By(SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		joinedAt := a.Have(
			"at an index standing at s the join reads a label of the side by side tensor",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"COND(i < m, z₁(i), z₂(i - m)) = s"},
				Conclusion: "COND(i < m, t₁(i), t₂(i - m)) ∈ site_juxtapose(R, m, T, U).labels(i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				standing := b.Assume()
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"below m it reads t₁, at an index z₁ sends to s",
					func(c *Argument, below Fact) {
						c.Show(
							"a label of T",
							By(below, standing, firstAt, labels))
					})
				b.Otherwise(
					"from m on it reads t₂ at i - m, an index z₂ sends to s",
					func(c *Argument, past Fact) {
						c.Show(
							"a label of U",
							By(past, standing, secondAt, labels))
					})
			}))
		joinedAway := a.Have(
			"and the empty label at the others",
			"∀i:num. ¬(COND(i < m, z₁(i), z₂(i - m)) = s) ⇒ COND(i < m, t₁(i), t₂(i - m)) = (λk:num. 0)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				away := b.Assume()
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"below m it reads t₁ at an index z₁ does not send to s",
					func(c *Argument, below Fact) {
						c.Show(
							"the empty label",
							By(Normalized, below, away, firstAway))
					})
				b.Otherwise(
					"from m on it reads t₂ at an index z₂ does not send there",
					func(c *Argument, past Fact) {
						c.Show(
							"the empty label",
							By(Normalized, past, away, secondAway))
					})
			}))
		joined := a.Have(
			"so the join is a choice of the side by side tensor's labels",
			"(λi:num. COND(i < m, t₁(i), t₂(i - m))) ∈ "+
				"indexed_functions({i:num | COND(i < m, z₁(i), z₂(i - m)) = s}, "+
				"    λi:num. λk:num. 0, "+
				"    site_juxtapose(R, m, T, U).labels)",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			By(joinedAt, joinedAway))
		pastFirst := a.Have(
			"past m, t₁ reads the empty label, T's only label there",
			"∀i:num. ¬(i < m) ⇒ t₁(i) = (λk:num. 0)",
			BySets(firstAt, firstAway, offLegs))
		splitFirst := a.Have(
			"so the join read below m is t₁",
			"(λi:num. COND(i < m, COND(i < m, t₁(i), t₂(i - m)), λk:num. 0)) = t₁",
			By(pastFirst))
		splitSecond := a.Have(
			"and read from m on it is t₂",
			"(λi:num. COND(m + i < m, t₁(m + i), t₂(m + i - m))) = t₂",
			Funext(),
			By(nat_monus.JoinedPast))
		a.Show(
			"the join is a choice whose two parts are t₁ and t₂",
			By(joined, splitFirst, splitSecond))
	}),
})}
