package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// ClipGateCoordinates — the gate of the clip has four coordinates more than G: below the size of G
// its slopes and limits are those of G, and at the four new coordinates they are (1, 0), (0, N),
// (−1, X) and (0, N). Each append adds one coordinate at the old size (DiskGateAppendDef).
var ClipGateCoordinates = clipGateCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ClipGateCoordinates",
	Key:  "prop_a2448ec126bb14d1",
	Build: family.Theorem(Statement{
		Binders: "∀G:disk_gate. ∀N X:num.",
		Conclusion: "disk_clip_gate(G, N, X).size = G.size + 4 ∧ " +
			"(∀k:num. " +
			"    k < G.size ⇒ " +
			"    disk_clip_gate(G, N, X).slope(k) = G.slope(k) ∧ " +
			"    disk_clip_gate(G, N, X).limit(k) = G.limit(k)) ∧ " +
			"disk_clip_gate(G, N, X).slope(G.size) = &1 ∧ " +
			"disk_clip_gate(G, N, X).limit(G.size) = &0 ∧ " +
			"disk_clip_gate(G, N, X).slope(G.size + 1) = &0 ∧ " +
			"disk_clip_gate(G, N, X).limit(G.size + 1) = &N ∧ " +
			"disk_clip_gate(G, N, X).slope(G.size + 2) = -&1 ∧ " +
			"disk_clip_gate(G, N, X).limit(G.size + 2) = &X ∧ " +
			"disk_clip_gate(G, N, X).slope(G.size + 3) = &0 ∧ " +
			"disk_clip_gate(G, N, X).limit(G.size + 3) = &N",
	}, func(a *Argument, G *Expr[disk_knit.DiskGate], N, X *Expr[Nat]) {
		a.Show(
			"each append adds one coordinate at the old size",
			Simp(
				Fwd(DiskClipGateDef),
				Fwd(disk_knit.DiskGateAppendDef),
				Fwd(disk_knit.DiskCoordinateAppendDef),
				disk_knit.DiskGateData.Parts),
			ByArith())
	}),
})}

// ClipGate — the clip as a gate: extend a gate G by four coordinates — the old exponent (slope 1,
// limit 0), the volume m (slope 0, limit N), the negated old exponent (slope −1, limit L·w·N) and B
// times the low shift (slope 0, limit N) — and charge each part its tariff, moving its exponent by
// ε. The extended gate passes the parts with a nonpositive new exponent exactly when G passes them
// with a nonpositive old exponent, their volumes sum to at most N, and the shifts pass the clip at
// the old exponent. Below the size of G the extended gate is G (ClipGateCoordinates) and a tariff
// the old charge; at each new coordinate the sum of the tariffs is the old exponent, the total
// volume, its negative and B times the number of low shifts, so the coordinate reads as the
// corresponding condition. A round applies the gate with B the density of its schedule, twice the
// damage.
var ClipGate = clipGateThm{family.Add(registry.ProofEntry{
	Name: "ClipGate",
	Key:  "prop_6007c73fe9ff84d7",
	Build: family.Sections(Statement{
		Binders: "∀I:set(A). " +
			"∀c:(A → num → int). " +
			"∀e ε:(A → int). " +
			"∀m:(A → num). " +
			"∀G:disk_gate. " +
			"∀B L w N:num. " +
			"∀b:int.",
		Hypotheses: []string{
			"finite(I)",
		},
		Conclusion: "disk_gate_passes(disk_clip_gate(G, N, L * w * N), b, «tariffs») ∧ " +
			"b + Σ_{i∈I} e(i) + Σ_{i∈I} ε(i) ≤ &0 ⇔ " +
			"disk_gate_passes(G, b, λk:num. Σ_{i∈I} c(i, k)) ∧ " +
			"b + Σ_{i∈I} e(i) ≤ &0 ∧ " +
			"Σ_{i∈I} m(i) ≤ N ∧ " +
			"-&(L * w * N) ≤ b + Σ_{i∈I} e(i) ∧ " +
			"B * Σ_{i∈I} disk_low_shift(L * w, ε(i)) ≤ N ∧ " +
			"b + Σ_{i∈I} e(i) + Σ_{i∈I} ε(i) ≤ &0",
		Abbrev: Abbrev{
			{Name: "tariff", Text: "λi:A. " +
				"    disk_clip_tariff(G.size, c(i), e(i), &m(i), &(B * disk_low_shift(L * w, ε(i))))"},
			{Name: "tariffs", Text: "λk:num. Σ_{i∈I} «tariff»(i, k)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A gate of d + 4 charges accepts exactly when its first d coordinates read as the old
		// gate's and each of the four new ones reads as its condition.
		extended := ctx.Lemma(Statement{
			Binders: "∀P Q:(num → bool). ∀d:num. ∀p₀ p₁ p₂ p₃:bool.",
			Hypotheses: []string{
				"∀k:num. k < d ⇒ (P(k) ⇔ Q(k))",
				"P(d) ⇔ p₀",
				"P(d + 1) ⇔ p₁",
				"P(d + 2) ⇔ p₂",
				"P(d + 3) ⇔ p₃",
			},
			Conclusion: "(∀k:num. k < d + 4 ⇒ P(k)) ⇔ (∀k:num. k < d ⇒ Q(k)) ∧ p₀ ∧ p₁ ∧ p₂ ∧ p₃",
		}, func(
			a *Argument,
			P, Q *Arrow[Nat, Bool],
			d *Expr[Nat],
			p0, p1, p2, p3 *Expr[Bool],
			below, at0, at1, at2, at3 Fact,
		) {
			a.Iff()
			a.Forward(
				"each coordinate below d + 4 is accepted, the first d and the four new ones among them",
				func(b *Argument, all Fact) {
					b.Show(
						"so the old coordinates and the four conditions hold",
						ByArith(all, below, at0, at1, at2, at3))
				})
			a.Backward(
				"the old coordinates and the four conditions accept every coordinate below d + 4",
				func(b *Argument, accepted Fact) {
					b.FixAs[Nat]("k")
					bound := b.Assume()
					b.Cases(b.TermAs[Bool]("k < d"))
					b.When(
						"below d the coordinate is an old one",
						func(c *Argument, old Fact) {
							c.Show(
								"which the old gate accepts",
								By(old, below, accepted))
						})
					b.Otherwise(
						"from d on it is one of the four new coordinates",
						func(c *Argument, fresh Fact) {
							which := c.Have(
								"k is d, d + 1, d + 2 or d + 3",
								"k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3",
								ByArith(fresh, bound))
							c.Show(
								"each of which its condition accepts",
								By(Normalized, which, at0, at1, at2, at3, accepted))
						})
				})
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			I *Expr[Set[A]],
			c *Arrow2[A, Nat, Int],
			e, ε *Arrow[A, Int],
			m *Arrow[A, Nat],
			G *Expr[disk_knit.DiskGate],
			B, L, w, N *Expr[Nat],
			b *Expr[Int],
			finite Fact,
		) {
			coordinates := arg.Have(
				"the extended gate has four coordinates more than G, which it keeps below the size of G",
				"disk_clip_gate(G, N, L * w * N).size = G.size + 4 ∧ "+
					"(∀k:num. "+
					"    k < G.size ⇒ "+
					"    disk_clip_gate(G, N, L * w * N).slope(k) = G.slope(k) ∧ "+
					"    disk_clip_gate(G, N, L * w * N).limit(k) = G.limit(k)) ∧ "+
					"disk_clip_gate(G, N, L * w * N).slope(G.size) = &1 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size) = &0 ∧ "+
					"disk_clip_gate(G, N, L * w * N).slope(G.size + 1) = &0 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size + 1) = &N ∧ "+
					"disk_clip_gate(G, N, L * w * N).slope(G.size + 2) = -&1 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size + 2) = &(L * w * N) ∧ "+
					"disk_clip_gate(G, N, L * w * N).slope(G.size + 3) = &0 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size + 3) = &N",
				By(At(ClipGateCoordinates, G, N, arg.TermAs[Nat]("L * w * N"))))
			kept := arg.Have(
				"below the size of G its slopes and limits are those of G",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < G.size"},
					Conclusion: "disk_clip_gate(G, N, L * w * N).slope(k) = G.slope(k) ∧ " +
						"disk_clip_gate(G, N, L * w * N).limit(k) = G.limit(k)",
				},
				By(coordinates))
			oldCharges := arg.Have(
				"below the size of G a tariff is the old charge",
				"∀i:A. ∀k:num. k < G.size ⇒ «tariff»(i, k) = c(i, k)",
				Simp(Fwd(DiskClipTariffDef), Fwd(disk_knit.DiskCoordinateAppendDef)),
				ByArith())
			newCharges := arg.Have(
				"at the four new coordinates it is the exponent, the "+
					"volume, the negated exponent and B times the low shift",
				"∀i:A. "+
					"    «tariff»(i, G.size) = e(i) ∧ "+
					"    «tariff»(i, G.size + 1) = &m(i) ∧ "+
					"    «tariff»(i, G.size + 2) = -e(i) ∧ "+
					"    «tariff»(i, G.size + 3) = &(B * disk_low_shift(L * w, ε(i)))",
				Simp(Fwd(DiskClipTariffDef), Fwd(disk_knit.DiskCoordinateAppendDef)),
				ByArith())
			exponentCharge := arg.Have(
				"the exponent coordinate charges the parts their old exponent",
				"Σ_{i∈I} «tariff»(i, G.size) = Σ_{i∈I} e(i)",
				By(newCharges, int_sum.Congruence.At(I, arg.TermAs[Fun[A, Int]]("λi:A. «tariff»(i, G.size)"), e)))
			volumeCharge := arg.Have(
				"the volume coordinate charges their total volume",
				"Σ_{i∈I} «tariff»(i, G.size + 1) = &(Σ_{i∈I} m(i))",
				By(
					finite,
					newCharges,
					int_sum.Congruence.At(
						I,
						arg.TermAs[Fun[A, Int]]("λi:A. «tariff»(i, G.size + 1)"),
						arg.TermAs[Fun[A, Int]]("λi:A. &m(i)")),
					int_sum.IntOfNatSum.At(I, m)))
			negatedCharge := arg.Have(
				"the negated-exponent coordinate charges the negative of their old exponents",
				"Σ_{i∈I} «tariff»(i, G.size + 2) = -Σ_{i∈I} e(i)",
				ByArith(
					finite,
					newCharges,
					int_sum.Congruence.At(
						I,
						arg.TermAs[Fun[A, Int]]("λi:A. «tariff»(i, G.size + 2)"),
						arg.TermAs[Fun[A, Int]]("λi:A. -e(i)")),
					int_sum.ScalarLeft.At(arg.TermAs[Int]("-&1"), I, e)))
			lowShift := arg.TermAs[Fun[A, Nat]]("λi:A. disk_low_shift(L * w, ε(i))")
			lowCharge := arg.Have(
				"the low-shift coordinate charges B times the number of low shifts",
				"Σ_{i∈I} «tariff»(i, G.size + 3) = &(B * Σ_{i∈I} disk_low_shift(L * w, ε(i)))",
				ByArith(
					finite,
					newCharges,
					int_sum.Congruence.At(
						I,
						arg.TermAs[Fun[A, Int]]("λi:A. «tariff»(i, G.size + 3)"),
						arg.TermAs[Fun[A, Int]]("λi:A. &(B * disk_low_shift(L * w, ε(i)))")),
					int_sum.IntOfNatSum.At(I, arg.TermAs[Fun[A, Nat]]("λi:A. B * disk_low_shift(L * w, ε(i))")),
					nat_sum.ScalarLeft.At(B, lowShift, I)))
			oldCoordinates := arg.Have(
				"below the size of G the extended gate is G",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < G.size"},
					Conclusion: "b * disk_clip_gate(G, N, L * w * N).slope(k) + Σ_{i∈I} «tariff»(i, k) ≤ " +
						"disk_clip_gate(G, N, L * w * N).limit(k) ⇔ " +
						"b * G.slope(k) + Σ_{i∈I} c(i, k) ≤ G.limit(k)",
				},
				Derive(func(p *Argument) {
					k := p.FixAs[Nat]("k")
					old := p.Assume()
					charges := p.Have(
						"the tariffs at an old coordinate are the old charges",
						"Σ_{i∈I} «tariff»(i, k) = Σ_{i∈I} c(i, k)",
						By(
							old,
							oldCharges,
							int_sum.Congruence.At(
								I,
								p.TermAs[Fun[A, Int]]("λi:A. «tariff»(i, k)"),
								p.TermAs[Fun[A, Int]]("λi:A. c(i, k)"))))
					p.Show(
						"its slope, limit and charges are the old ones",
						ByArith(old, charges, kept.At(k)))
				}))
			newSlopes := arg.Have(
				"at the four new coordinates the slopes are 1, 0, −1, 0 and the limits 0, N, L·w·N, N",
				"disk_clip_gate(G, N, L * w * N).slope(G.size) = &1 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size) = &0 ∧ "+
					"disk_clip_gate(G, N, L * w * N).slope(G.size + 1) = &0 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size + 1) = &N ∧ "+
					"disk_clip_gate(G, N, L * w * N).slope(G.size + 2) = -&1 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size + 2) = &(L * w * N) ∧ "+
					"disk_clip_gate(G, N, L * w * N).slope(G.size + 3) = &0 ∧ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size + 3) = &N",
				By(coordinates))
			newCoordinates := arg.Have(
				"the first three new coordinates read as their conditions",
				"(b * disk_clip_gate(G, N, L * w * N).slope(G.size) + Σ_{i∈I} «tariff»(i, G.size) ≤ "+
					"    disk_clip_gate(G, N, L * w * N).limit(G.size) ⇔ "+
					"    b + Σ_{i∈I} e(i) ≤ &0) ∧ "+
					"(b * disk_clip_gate(G, N, L * w * N).slope(G.size + 1) + Σ_{i∈I} «tariff»(i, G.size + 1) ≤ "+
					"    disk_clip_gate(G, N, L * w * N).limit(G.size + 1) ⇔ "+
					"    Σ_{i∈I} m(i) ≤ N) ∧ "+
					"(b * disk_clip_gate(G, N, L * w * N).slope(G.size + 2) + Σ_{i∈I} «tariff»(i, G.size + 2) ≤ "+
					"    disk_clip_gate(G, N, L * w * N).limit(G.size + 2) ⇔ "+
					"    -&(L * w * N) ≤ b + Σ_{i∈I} e(i))",
				ByArith(newSlopes, exponentCharge, volumeCharge, negatedCharge))
			lowCoordinate := arg.Have(
				"and the low-shift coordinate reads as the bound on the low shifts",
				"b * disk_clip_gate(G, N, L * w * N).slope(G.size + 3) + Σ_{i∈I} «tariff»(i, G.size + 3) ≤ "+
					"disk_clip_gate(G, N, L * w * N).limit(G.size + 3) ⇔ "+
					"B * Σ_{i∈I} disk_low_shift(L * w, ε(i)) ≤ N",
				Derive(func(p *Argument) {
					p.Iff()
					p.Forward(
						"an accepted low-shift coordinate bounds B times the low count",
						func(q *Argument, accepted Fact) {
							q.Show(
								"by its slope 0, limit N and charge",
								ByArith(accepted, newSlopes, lowCharge))
						})
					p.Backward(
						"a bounded low count is accepted there",
						func(q *Argument, bounded Fact) {
							q.Show(
								"by its slope 0, limit N and charge",
								ByArith(bounded, newSlopes, lowCharge))
						})
				}))
			arg.Show(
				"so the extended gate passes exactly what the theorem says",
				By(
					coordinates,
					oldCoordinates,
					newCoordinates,
					lowCoordinate,
					disk_knit.DiskGatePassesDef.At(
						arg.TermAs[disk_knit.DiskGate]("disk_clip_gate(G, N, L * w * N)"),
						b,
						arg.TermAs[Fun[Nat, Int]]("«tariffs»")),
					disk_knit.DiskGatePassesDef.At(G, b, arg.TermAs[Fun[Nat, Int]]("λk:num. Σ_{i∈I} c(i, k)")),
					At(
						extended,
						arg.TermAs[Fun[Nat, Bool]](
							"λk:num. "+
								"    b * disk_clip_gate(G, N, L * w * N).slope(k) + Σ_{i∈I} «tariff»(i, k) ≤ "+
								"    disk_clip_gate(G, N, L * w * N).limit(k)"),
						arg.TermAs[Fun[Nat, Bool]]("λk:num. b * G.slope(k) + Σ_{i∈I} c(i, k) ≤ G.limit(k)"),
						arg.TermAs[Nat]("G.size"),
						arg.TermAs[Bool]("b + Σ_{i∈I} e(i) ≤ &0"),
						arg.TermAs[Bool]("Σ_{i∈I} m(i) ≤ N"),
						arg.TermAs[Bool]("-&(L * w * N) ≤ b + Σ_{i∈I} e(i)"),
						arg.TermAs[Bool]("B * Σ_{i∈I} disk_low_shift(L * w, ε(i)) ≤ N"))))
		})
	}),
})}

// ClipGateBounds — the gate the clip extends stays bounded: if the slopes of G are at most 1 and
// its limits at most D in size, so are those of the extended gate, once the depth 2L·w·N is at most
// D: below the size of G they are those of G, and the four new ones have slopes 1, 0, −1, 0 and
// limits 0, N, L·w·N, N (ClipGateCoordinates) — L and w being positive, N ≤ L·w·N.
var ClipGateBounds = clipGateBoundsThm{family.Add(registry.ProofEntry{
	Name: "ClipGateBounds",
	Key:  "prop_11c685c10f3e592",
	Build: family.Theorem(Statement{
		Binders: "∀G:disk_gate. ∀D L w N:num.",
		Hypotheses: []string{
			"disk_gate_bounded(D, G)",
			"0 < L",
			"0 < w",
			"2 * L * w * N ≤ D",
		},
		Conclusion: "disk_gate_bounded(D, disk_clip_gate(G, N, L * w * N))",
	}, func(
		arg *Argument,
		G *Expr[disk_knit.DiskGate],
		D, L, w, N *Expr[Nat],
		bounded, positiveL, positiveW, depth Fact,
	) {
		old := arg.Have(
			"the slopes of G are at most 1 and its limits at most D in size",
			"∀j:num. j < G.size ⇒ |G.slope(j)| ≤ &1 ∧ |G.limit(j)| ≤ &D",
			By(bounded, disk_knit.DiskGateBoundedDef.At(D, G)))
		coordinates := arg.Have(
			"the extended gate keeps G below its size and adds four coordinates",
			"disk_clip_gate(G, N, L * w * N).size = G.size + 4 ∧ "+
				"(∀k:num. "+
				"    k < G.size ⇒ "+
				"    disk_clip_gate(G, N, L * w * N).slope(k) = G.slope(k) ∧ "+
				"    disk_clip_gate(G, N, L * w * N).limit(k) = G.limit(k)) ∧ "+
				"disk_clip_gate(G, N, L * w * N).slope(G.size) = &1 ∧ "+
				"disk_clip_gate(G, N, L * w * N).limit(G.size) = &0 ∧ "+
				"disk_clip_gate(G, N, L * w * N).slope(G.size + 1) = &0 ∧ "+
				"disk_clip_gate(G, N, L * w * N).limit(G.size + 1) = &N ∧ "+
				"disk_clip_gate(G, N, L * w * N).slope(G.size + 2) = -&1 ∧ "+
				"disk_clip_gate(G, N, L * w * N).limit(G.size + 2) = &(L * w * N) ∧ "+
				"disk_clip_gate(G, N, L * w * N).slope(G.size + 3) = &0 ∧ "+
				"disk_clip_gate(G, N, L * w * N).limit(G.size + 3) = &N",
			By(At(ClipGateCoordinates, G, N, arg.TermAs[Nat]("L * w * N"))))
		kept := arg.Have(
			"below the size of G its slopes and limits are those of G",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < G.size"},
				Conclusion: "disk_clip_gate(G, N, L * w * N).slope(k) = G.slope(k) ∧ " +
					"disk_clip_gate(G, N, L * w * N).limit(k) = G.limit(k)",
			},
			By(coordinates))
		size := arg.Have(
			"and it has four coordinates more",
			"disk_clip_gate(G, N, L * w * N).size = G.size + 4",
			By(coordinates))
		unit := arg.Have(
			"L·w is at least 1",
			"1 ≤ L * w",
			ByArith(positiveL, positiveW))
		scaled := arg.Have(
			"so N and L·w·N are at most the depth",
			"N ≤ D ∧ L * w * N ≤ D",
			ByArith(unit, depth))
		fresh := arg.Have(
			"the four new slopes are 1, 0, −1, 0 and their limits 0, N, L·w·N, N",
			"(|disk_clip_gate(G, N, L * w * N).slope(G.size)| ≤ &1 ∧ "+
				"    |disk_clip_gate(G, N, L * w * N).limit(G.size)| ≤ &D) ∧ "+
				"(|disk_clip_gate(G, N, L * w * N).slope(G.size + 1)| ≤ &1 ∧ "+
				"    |disk_clip_gate(G, N, L * w * N).limit(G.size + 1)| ≤ &D) ∧ "+
				"(|disk_clip_gate(G, N, L * w * N).slope(G.size + 2)| ≤ &1 ∧ "+
				"    |disk_clip_gate(G, N, L * w * N).limit(G.size + 2)| ≤ &D) ∧ "+
				"|disk_clip_gate(G, N, L * w * N).slope(G.size + 3)| ≤ &1 ∧ "+
				"|disk_clip_gate(G, N, L * w * N).limit(G.size + 3)| ≤ &D",
			ByArith(scaled, coordinates))
		each := arg.Have(
			"every coordinate of the extended gate is an old one or one of the four new ones",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < disk_clip_gate(G, N, L * w * N).size"},
				Conclusion: "|disk_clip_gate(G, N, L * w * N).slope(k)| ≤ &1 ∧ " +
					"|disk_clip_gate(G, N, L * w * N).limit(k)| ≤ &D",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				bound := b.Assume()
				b.Cases(b.TermAs[Bool]("k < G.size"))
				b.When(
					"below the size of G the coordinate is the old one",
					func(c *Argument, inside Fact) {
						c.Show(
							"whose slope and limit are bounded",
							ByArith(inside, kept.At(k), old.At(k)))
					})
				b.Otherwise(
					"from the size of G on it is one of the four new coordinates",
					func(c *Argument, outside Fact) {
						which := c.Have(
							"k is one of the four new coordinates",
							"k = G.size ∨ k = G.size + 1 ∨ k = G.size + 2 ∨ k = G.size + 3",
							ByArith(outside, bound, size))
						c.Show(
							"whose slopes and limits are bounded",
							By(which, fresh))
					})
			}))
		arg.Show(
			"so the extended gate is bounded",
			By(
				each,
				disk_knit.DiskGateBoundedDef.At(
					D, arg.TermAs[disk_knit.DiskGate]("disk_clip_gate(G, N, L * w * N)"))))
	}),
})}
