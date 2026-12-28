// read_sites.go — a tap of a value read off a tensor costs at most the increase of the width over
// the sites the value is read at, where further taps of it that read it off their own site come
// free.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TapReadSitesBound — let T be a nonzero tensor on m indices placed at z with explicit taps of g, a
// value below q, at the sites of Z, and let k ≥ 1 further taps of g, at the sites ρ(i), each read g
// off the labels placed at its own site. Then one tap of g at b raises the functional by at most
// the increase of the width of Z with the sites ρ(i) from without b to with b, times log q. Put the
// k read taps beside the one at b and move that one last (TapsMonotone, TapMovedOntoLast); T with
// the k read taps has explicit taps of g at Z and at the ρ(i), and the last tap is one more tap of
// it (tensor_family.SiteTappedStep), an ordinary tap (OrdinaryTapBound), and the k read taps cost
// nothing (TappedReadFree). Indices past those of a tensor carry no label, so where they stand does
// not move its grouping.
var TapReadSitesBound = tapReadSitesBoundThm{family.Add(registry.ProofEntry{
	Name: "TapReadSitesBound",
	Key:  "prop_56ab1f09ab5d202d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q k:num. " +
			"∀T:site_tensor(A, num). " +
			"∀g:((num → num → num) → num). " +
			"∀z ρ:(num → num → real). " +
			"∀b:(num → real). " +
			"∀Z:set(num → real). " +
			"∀H:(num → (num → num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"∀i:num. i < k ⇒ ρ(i) ∈ vec_plane",
			"b ∈ vec_plane",
			"1 ≤ k",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀i:num. ∀w v:(num → num → num). " +
				"    i < k ∧ (∀j:num. j ≠ m + i ∧ «sites»(j) = ρ(i) ⇒ w(j) = v(j)) ⇒ H(i, w) = H(i, v)",
			"∀i:num. ∀w:(num → num → num). " +
				"    i < k ∧ T.coeff(label_cut(m, w)) ≠ K.zero ⇒ H(i, w) = number_label(g(label_cut(m, w)))",
		},
		Conclusion: "p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b))) ≤ " +
			"p(site_group(field_ring(K), T, z)) + " +
			"(plane_width(Z ∪ {b} ∪ {ρ(i) | i | i < k}) - plane_width(Z ∪ {ρ(i) | i | i < k})) * log(&q)",
		Abbrev: Abbrev{
			// T's indices at z, the read taps after them at the ρ(i).
			{Name: "sites", Text: "λj:num. COND(j < m, z(j), ρ(j - m))"},
			// g read at the choice cut at m.
			{Name: "gCut", Text: "λy:(num → num → num). g(label_cut(m, y))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		z, ρ *Arrow2[Nat, Nat, Real],
		b *Arrow[Nat, Real],
		Z *Expr[Set[Fun[Nat, Real]]],
		H *Arrow2[Nat, Op[Nat], Fun[Nat, Nat]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, below, onZ, onRho, onB, someTaps, taps, local, reads Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		one := a.TermAs[Nat]("1")
		more := a.TermAs[Nat]("k + 1")
		readAtZ := a.Unfolded(taps, site_tensor.SiteExplicitTapsDef)
		onOne := a.Have(
			"T with one tap is a tensor on m + 1 indices",
			"site_tensor_on(field_ring(K), {j:num | j < m + 1}, «tapped»(1))",
			By(isField, onT, below, At(tensor_family.TappedTensorOn, K, m, q, one, T, g)))
		onRead := a.Have(
			"T with the k read taps is a tensor on m + k indices",
			"site_tensor_on(field_ring(K), {j:num | j < m + k}, «tapped»(k))",
			By(isField, onT, below, At(tensor_family.TappedTensorOn, K, m, q, k, T, g)))
		nonzeroRead := a.Have(
			"T with the k read taps is not zero",
			"site_nonzero(field_ring(K), «tapped»(k))",
			By(onT, nonzeroT, At(tensor_family.TappedTensorNonzero, K, m, q, k, T, g)))
		support := a.Have(
			"where T with the k read taps does not vanish, its taps "+
				"carry the label of g at the cut, where T does not vanish",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"«tapped»(k).coeff(y) ≠ K.zero",
				},
				Conclusion: "(∀i:num. i < k ⇒ y(m + i) = number_label(g(label_cut(m, y)))) ∧ " +
					"T.coeff(label_cut(m, y)) ≠ K.zero",
			},
			Derive(func(b *Argument) {
				b.FixAs[Op[Nat]]("y")
				nonzero := b.Assume()
				b.Show(
					"the coefficient of T with k taps is T's at the cut "+
						"choice where the taps carry g, and zero elsewhere",
					By(nonzero))
			}))
		sitesInPlane := a.Have(
			"T's indices and the read taps stand in the plane",
			"∀j:num. j < m + k ⇒ «sites»(j) ∈ vec_plane",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				index := b.Assume()
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"an index of T stands at z(j)",
					func(c *Argument, ofT Fact) {
						c.Show(
							"in the plane",
							By(onZ, ofT))
					})
				b.Otherwise(
					"a read tap stands at ρ(j - m)",
					func(c *Argument, tap Fact) {
						tapIndex := c.Have(
							"j - m is below k",
							"j - m < k",
							ByArith(tap, index))
						c.Show(
							"in the plane",
							By(onRho, tap, tapIndex))
					})
			}))
		lastInPlane := a.Have(
			"with the tap at b after the read taps",
			"∀j:num. j < m + (k + 1) ⇒ COND(j < m + k, «sites»(j), b) ∈ vec_plane",
			By(sitesInPlane, onB))
		firstInPlane := a.Have(
			"and with b first and last",
			"∀j:num. j < m + (k + 1) ⇒ COND(j = m, b, COND(j < m + k, «sites»(j), b)) ∈ vec_plane",
			By(lastInPlane, onB))
		sameFirst := a.Have(
			"on the m + 1 indices of T with one tap, the tap at b and b put first agree",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ∈ {j:num | j < m + 1}",
				},
				Conclusion: "COND(i < m, z(i), b) = COND(i = m, b, COND(i < m + k, «sites»(i), b))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				index := b.Assume()
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"an index of T is neither m nor past the read taps: both read z(i)",
					func(c *Argument, ofT Fact) {
						inside := c.Have(
							"i is not m and is below m + k",
							"i ≠ m ∧ i < m + k",
							ByArith(ofT))
						c.Show(
							"z(i)",
							By(ofT, inside))
					})
				b.Otherwise(
					"the one tap sits at m: both read b",
					func(c *Argument, tap Fact) {
						belowNext := c.Have(
							"i is below m + 1",
							"i < m + 1",
							BySets(index))
						atM := c.Have(
							"so i is m",
							"i = m",
							ByArith(tap, belowNext))
						c.Show(
							"b",
							By(tap, atM))
					})
			}))
		regrouped := a.Have(
			"so T with one tap is grouped alike with b at m and with b first and last",
			"site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b)) = "+
				"site_group(field_ring(K), «tapped»(1), λj:num. COND(j = m, b, COND(j < m + k, «sites»(j), b)))",
			By(sameFirst, site_tensor.OnOutside.Read(onOne), index_placement.GroupCongruence))
		counts := a.Have(
			"one and two are at most k + 1",
			"1 ≤ k + 1 ∧ 2 ≤ k + 1",
			ByArith(someTaps))
		moreTaps := a.Have(
			"the read taps beside the one at b do not lower the value",
			"p(site_group(field_ring(K), "+
				"        «tapped»(1), "+
				"        λj:num. COND(j = m, b, COND(j < m + k, «sites»(j), b)))) ≤ "+
				"p(site_group(field_ring(K), "+
				"        «tapped»(k + 1), "+
				"        λj:num. COND(j = m, b, COND(j < m + k, «sites»(j), b))))",
			By(
				functional,
				onT,
				nonzeroT,
				below,
				firstInPlane,
				counts,
				At(TapsMonotone,
					K,
					ν,
					p,
					m,
					q,
					one,
					more,
					T,
					g,
					a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j = m, b, COND(j < m + k, «sites»(j), b))"))))
		lastOntoFirst := a.Have(
			"the last of the k + 1 taps stands at b, so moving the first onto it puts the first at b",
			"(λj:num. "+
				"    COND(j = m, "+
				"        COND(m + (k + 1) - 1 < m + k, «sites»(m + (k + 1) - 1), b), "+
				"        COND(j < m + k, «sites»(j), b))) = "+
				"(λj:num. COND(j = m, b, COND(j < m + k, «sites»(j), b)))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"m + (k + 1) - 1 is no read tap",
					ByArith())
			}))
		movedLast := a.Have(
			"and the tap at b moved from the first tap onto the last does not lower it",
			"p(site_group(field_ring(K), "+
				"        «tapped»(k + 1), "+
				"        λj:num. COND(j = m, b, COND(j < m + k, «sites»(j), b)))) ≤ "+
				"p(site_group(field_ring(K), «tapped»(k + 1), λj:num. COND(j < m + k, «sites»(j), b)))",
			By(
				lastOntoFirst,
				functional,
				onT,
				nonzeroT,
				below,
				lastInPlane,
				counts,
				At(TapMovedOntoLast,
					K,
					ν,
					p,
					m,
					q,
					more,
					T,
					g,
					a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j < m + k, «sites»(j), b)"))))
		lastTap := a.Have(
			"T with k + 1 taps is T with the k read taps and one more tap after them, of g at the cut",
			"«tapped»(k + 1) = site_tapped(field_ring(K), m + k, q, 1, «tapped»(k), «gCut»)",
			By(At(tensor_family.SiteTappedStep, K, m, q, k, T, g)))
		readBelow := a.Have(
			"where the k read taps do not vanish, g at the cut is below q",
			"∀y:(num → num → num). «tapped»(k).coeff(y) ≠ K.zero ⇒ «gCut»(y) < q",
			By(support, below))
		first := a.Have(
			"the first read tap is one of the sites, so there are some",
			"Z ∪ {ρ(i) | i | i < k} ≠ ∅",
			BySets(a.Have(
				"k is positive",
				"0 < k",
				ByArith(someTaps))))
		readAt := a.Have(
			"the k read taps have explicit taps of g at Z, where T does, and at each ρ(i), on the tap i",
			"site_explicit_taps(field_ring(K), m + k, «tapped»(k), «sites», «gCut», Z ∪ {ρ(i) | i | i < k})",
			Simp(Fwd(site_tensor.SiteExplicitTapsDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("c")
				read := b.Assume()
				b.Cases(b.TermAs[Bool]("c ∈ Z"))
				b.When(
					"a site of Z is read by T on an index j, which the cut keeps",
					func(d *Argument, atZ Fact) {
						j, leg := d.ObtainAs[Nat](
							"an index j of T at c that carries g",
							"∃j:num. "+
								"    j < m ∧ z(j) = c ∧ (∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ y(j) = number_label(g(y)))",
							By(readAtZ, atZ),
							Named("j"))
						parts := d.Conjuncts(
							leg,
							"j is an index of T",
							"standing at c",
							"carrying g")
						jIndex, jAtC, jCarries := parts[0], parts[1], parts[2]
						kept := d.Have(
							"the cut at m keeps the index j of T",
							"∀y:(num → num → num). label_cut(m, y)(j) = y(j)",
							Simp(Fwd(tensor_family.LabelCutDef)),
							ByArith(jIndex))
						d.Take(j)
						d.Show(
							"j is below m + k and the cut keeps its label",
							By(
								jIndex,
								jAtC,
								jCarries,
								kept,
								support,
								d.Have(
									"j is below m + k",
									"j < m + k",
									ByArith(jIndex))))
					})
				b.Otherwise(
					"a site off Z is one of the read taps, ρ(i), read on the index m + i",
					func(d *Argument, offZ Fact) {
						_, tap := d.ObtainAs[Nat](
							"the read tap i at c",
							"∃i:num. i < k ∧ ρ(i) = c",
							BySets(offZ, read),
							Named("i"))
						parts := d.Conjuncts(
							tap,
							"i is below k",
							"standing at c")
						iBelow, iAtC := parts[0], parts[1]
						d.Take(d.TermAs[Nat]("m + i"))
						d.Show(
							"the tap m + i stands at ρ(i) and carries g at the cut",
							By(
								iBelow,
								iAtC,
								support,
								d.Have(
									"m + i is a read tap, the i-th",
									"m + i < m + k ∧ ¬(m + i < m) ∧ m + i - m = i",
									ByArith(iBelow))))
					})
			}))
		ordinary := a.Have(
			"the tap at b after the k read taps is an ordinary tap of g read at Z and at the read taps",
			"p(site_group(field_ring(K), «tapped»(k + 1), λj:num. COND(j < m + k, «sites»(j), b))) ≤ "+
				"p(site_group(field_ring(K), «tapped»(k), «sites»)) + "+
				"(plane_width(Z ∪ {ρ(i) | i | i < k} ∪ {b}) - plane_width(Z ∪ {ρ(i) | i | i < k})) * log(&q)",
			lastTap.Rw(),
			By(
				functional,
				onRead,
				nonzeroRead,
				sitesInPlane,
				onB,
				readAt,
				first,
				readBelow,
				At(OrdinaryTapBound,
					K,
					ν,
					p,
					a.TermAs[Nat]("m + k"),
					a.TermAs[SiteTensor[A, Nat]]("«tapped»(k)"),
					a.TermAs[Fun2[Nat, Nat, Real]]("«sites»"),
					b,
					a.TermAs[Fun[Op[Nat], Nat]]("«gCut»"),
					a.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {ρ(i) | i | i < k}"),
					q)))
		atOwnSite := a.Have(
			"a read tap's own site is ρ(i), so it reads g off the labels placed there",
			Statement{
				Binders: "∀i:num. ∀w v:(num → num → num).",
				Hypotheses: []string{
					"i < k",
					"∀j:num. j ≠ m + i ∧ «sites»(j) = «sites»(m + i) ⇒ w(j) = v(j)",
				},
				Conclusion: "H(i, w) = H(i, v)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Op[Nat]]("w")
				b.FixAs[Op[Nat]]("v")
				given := b.Conjuncts(
					b.Assume(),
					"i is below k",
					"w and v agree at the site of the tap m + i")
				iBelow, agreeAtTap := given[0], given[1]
				site := b.Have(
					"the tap m + i stands at ρ(i)",
					"«sites»(m + i) = ρ(i)",
					By(
						Normalized,
						b.Have(
							"m + i is a read tap, the i-th",
							"¬(m + i < m) ∧ m + i - m = i",
							ByArith())))
				b.Show(
					"H reads the labels there",
					By(local, iBelow, agreeAtTap, site))
			}))
		free := a.Have(
			"the k read taps are free",
			"p(site_group(field_ring(K), «tapped»(k), «sites»)) ≤ p(site_group(field_ring(K), T, «sites»))",
			By(
				functional,
				onT,
				nonzeroT,
				below,
				sitesInPlane,
				atOwnSite,
				reads,
				At(TappedReadFree, K, ν, p, m, q, k, T, g, a.TermAs[Fun2[Nat, Nat, Real]]("«sites»"), H)))
		sameT := a.Have(
			"T is grouped alike with or without the read taps' sites",
			"site_group(field_ring(K), T, «sites») = site_group(field_ring(K), T, z)",
			By(
				a.Have(
					"on T's indices the sites are z",
					"∀i:num. i ∈ {j:num | j < m} ⇒ «sites»(i) = z(i)",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						index := b.Assume()
						b.Show(
							"an index of T",
							By(b.Have(
								"i is below m",
								"i < m",
								BySets(index))))
					})),
				site_tensor.OnOutside.Read(onT),
				index_placement.GroupCongruence))
		a.Show(
			"the four steps chain, and b may join the readable sites in either order",
			ByArith(
				regrouped,
				moreTaps,
				movedLast,
				ordinary,
				free,
				sameT,
				a.Have(
					"Z with b and the read taps",
					"Z ∪ {b} ∪ {ρ(i) | i | i < k} = Z ∪ {ρ(i) | i | i < k} ∪ {b}",
					BySets())))
	}),
})}
