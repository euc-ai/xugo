// rectangle_supply.go — windows of one floor in a rescaled limit
// system: a window whose profile stays below a height is supplied once the tap
// at that height is; a window below a supplied window is supplied, and so is
// the greater of two supplied windows; rectangles on finitely many sets join to
// the rectangle on their union; and supplied rectangles of heights at least h,
// on bands whose union holds a section of the dilation by a power of p, supply
// the tap at h of a value whose letters are residues of labels.

package window_supply

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowFloorSupplied — a window whose profile stays at most h on the cone, at a
// floor below h, is supplied wherever the tap at h is: the floor rule puts the
// window below that tap, and supply passes down the order of window probes.
var WindowFloorSupplied = windowFloorSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowFloorSupplied",
	Key:  "prop_33021e939d8bb674",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀f:((num → real) → real). " +
			"∀x:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"a ≤ h",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) ≤ h",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"window_supplied(rescaled_system(V, Z), C, window_tap(rescaled_system(V, Z), I, depth_site(h)), x)",
		},
		Conclusion: "window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, f), x)",
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		C *Arrow[Prod[Nat, D], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Expr[Prod[Real, Real]],
		a, h *Expr[Real],
		f *Arrow[Fun[Nat, Real], Real],
		x *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		limitSystem, context, sector, window, floor, bounded, value, tapSupplied Fact,
	) {
		below := arg.Have(
			"by the floor rule the window lies below the tap at h",
			"window_below(rescaled_system(V, Z), "+
				"    window_probe(Z, I, a, f), "+
				"    window_tap(rescaled_system(V, Z), I, depth_site(h)))",
			By(limitSystem, sector, window, floor, bounded, momentum_profile.WindowFloorRule))
		system := arg.Have(
			"the rescaled system is a window system",
			"window_system_on(H, p, rescaled_system(V, Z))",
			By(limitSystem, tensor_window.RescaledSystemOn))
		tap := arg.Have(
			"the tap at h is a probe of it",
			"window_probe_on(rescaled_system(V, Z), I, window_tap(rescaled_system(V, Z), I, depth_site(h)))",
			By(system, sector, plane_sector.DepthSiteInPlane, tensor_window.WindowTapProbeOn))
		probe := arg.Have(
			"and so is the window",
			"window_probe_on(rescaled_system(V, Z), I, window_probe(Z, I, a, f))",
			By(limitSystem, sector, window, momentum_profile.WindowProbeOn))
		arg.Show(
			"supply passes down the order of window probes",
			By(system, context, value, tap, probe, below, tapSupplied, tensor_window.WindowOrderSupplied))
	}),
})}

// WindowBelowSupplied — of two windows at one floor, the one whose profile is
// below the other's is supplied wherever the other is: the window of the
// greater profile, here the other, is the join of the two, so the join lies
// below a supplied window and is supplied with it, and a supplied join has
// both its parts supplied.
var WindowBelowSupplied = windowBelowSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowBelowSupplied",
	Key:  "prop_cc2dc4739aed284",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real). " +
			"∀x:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"momentum_window(I, a, g)",
			"∀ξ:(num → real). f(ξ) ≤ g(ξ)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, g), x)",
		},
		Conclusion: "window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, f), x)",
		Abbrev: Abbrev{
			{Name: "join", Text: "window_join(rescaled_system(V, Z), " +
				"    window_probe(Z, I, a, f), " +
				"    window_probe(Z, I, a, g))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		C *Arrow[Prod[Nat, D], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		f, g *Arrow[Fun[Nat, Real], Real],
		x *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		limitSystem, context, sector, fWindow, gWindow, below, value, gSupplied Fact,
	) {
		lattice := arg.Have(
			"the window of the greater profile is the join of the two windows",
			"window_equal(rescaled_system(V, Z), "+
				"    window_probe(Z, I, a, λξ:(num → real). max(f(ξ), g(ξ))), "+
				"    «join»)",
			By(limitSystem, sector, fWindow, gWindow, momentum_profile.WindowLatticeRule))
		greater := arg.Have(
			"the greater of f and g is g",
			"(λξ:(num → real). max(f(ξ), g(ξ))) = g",
			Funext(),
			StripQuant(),
			ByArith(below, real_sup_inf.MaxLessEq, real_sup_inf.MaxUpperBound))
		joinBelow := arg.Have(
			"so the join lies below the window of g",
			"window_below(rescaled_system(V, Z), «join», window_probe(Z, I, a, g))",
			By(lattice, greater, tensor_window.WindowEqualDef))
		system := arg.Have(
			"the rescaled system is a window system",
			"window_system_on(H, p, rescaled_system(V, Z))",
			By(limitSystem, tensor_window.RescaledSystemOn))
		probes := arg.Have(
			"both windows are probes of it",
			"window_probe_on(rescaled_system(V, Z), I, window_probe(Z, I, a, f)) ∧ "+
				"window_probe_on(rescaled_system(V, Z), I, window_probe(Z, I, a, g))",
			By(limitSystem, sector, fWindow, gWindow, momentum_profile.WindowProbeOn))
		joinProbe := arg.Have(
			"and so is their join",
			"window_probe_on(rescaled_system(V, Z), I, «join»)",
			By(system, probes, tensor_window.WindowJoinProbeOn))
		joinSupplied := arg.Have(
			"the join is supplied, lying below the supplied window of g",
			"window_supplied(rescaled_system(V, Z), C, «join», x)",
			By(
				system,
				context,
				value,
				probes,
				joinProbe,
				joinBelow,
				gSupplied,
				tensor_window.WindowOrderSupplied))
		arg.Show(
			"a supplied join has both its parts supplied",
			By(system, context, value, probes, joinSupplied, tensor_window.WindowJoinSupplied))
	}),
})}

// WindowMaxSupplied — the greater of two supplied windows at one floor is a
// window at that floor and is supplied: its window lies below the join of the
// two, which is supplied as both its parts are.
var WindowMaxSupplied = windowMaxSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowMaxSupplied",
	Key:  "prop_c42bdd1f7b04bba2",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real). " +
			"∀x:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"momentum_window(I, a, f)",
			"momentum_window(I, a, g)",
			"window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, f), x)",
			"window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, g), x)",
		},
		Conclusion: "momentum_window(I, a, λξ:(num → real). max(f(ξ), g(ξ))) ∧ " +
			"window_supplied(rescaled_system(V, Z), " +
			"    C, " +
			"    window_probe(Z, I, a, λξ:(num → real). max(f(ξ), g(ξ))), " +
			"    x)",
		Abbrev: Abbrev{
			{Name: "join", Text: "window_join(rescaled_system(V, Z), " +
				"    window_probe(Z, I, a, f), " +
				"    window_probe(Z, I, a, g))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		C *Arrow[Prod[Nat, D], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		f, g *Arrow[Fun[Nat, Real], Real],
		x *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		limitSystem, context, sector, value, fWindow, gWindow, fSupplied, gSupplied Fact,
	) {
		greater := arg.Have(
			"the greater profile is a window at the floor",
			"momentum_window(I, a, λξ:(num → real). max(f(ξ), g(ξ)))",
			By(fWindow, gWindow, tensor_window.MomentumWindowMax))
		lattice := arg.Have(
			"its window is the join of the two windows",
			"window_equal(rescaled_system(V, Z), "+
				"    window_probe(Z, I, a, λξ:(num → real). max(f(ξ), g(ξ))), "+
				"    «join»)",
			By(limitSystem, sector, fWindow, gWindow, momentum_profile.WindowLatticeRule))
		below := arg.Have(
			"so it lies below the join",
			"window_below(rescaled_system(V, Z), "+
				"    window_probe(Z, I, a, λξ:(num → real). max(f(ξ), g(ξ))), "+
				"    «join»)",
			By(lattice, tensor_window.WindowEqualDef))
		system := arg.Have(
			"the rescaled system is a window system",
			"window_system_on(H, p, rescaled_system(V, Z))",
			By(limitSystem, tensor_window.RescaledSystemOn))
		probes := arg.Have(
			"the three windows are probes of it",
			"window_probe_on(rescaled_system(V, Z), I, window_probe(Z, I, a, f)) ∧ "+
				"window_probe_on(rescaled_system(V, Z), I, window_probe(Z, I, a, g)) ∧ "+
				"window_probe_on(rescaled_system(V, Z), "+
				"    I, "+
				"    window_probe(Z, I, a, λξ:(num → real). max(f(ξ), g(ξ))))",
			By(limitSystem, sector, fWindow, gWindow, greater, momentum_profile.WindowProbeOn))
		joinProbe := arg.Have(
			"and so is the join",
			"window_probe_on(rescaled_system(V, Z), I, «join»)",
			By(system, probes, tensor_window.WindowJoinProbeOn))
		joinSupplied := arg.Have(
			"the join of the two supplied windows is supplied",
			"window_supplied(rescaled_system(V, Z), C, «join», x)",
			By(system, context, value, probes, fSupplied, gSupplied, tensor_window.WindowJoinSupplied))
		arg.Show(
			"the window of the greater profile, below the join, is supplied with it",
			By(
				greater,
				system,
				context,
				value,
				probes,
				joinProbe,
				below,
				joinSupplied,
				tensor_window.WindowOrderSupplied))
	}),
})}

// WindowRectangleUnionSupplied — rectangles of one height on finitely many sets,
// each a supplied window at one floor, give the rectangle on the union of the
// sets, a supplied window too: by induction on the number of sets, the
// rectangle on one more set being the greater of the rectangle on the earlier
// union and the rectangle on that set.
var WindowRectangleUnionSupplied = windowRectangleUnionSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowRectangleUnionSupplied",
	Key:  "prop_eaf9a4406f8e84f4",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀B:(num → set(num → real)). " +
			"∀x:(prod(num, D) → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"a ≤ h",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"0 < n",
			"∀k:num. " +
				"    k < n ⇒ " +
				"    momentum_window(I, a, window_rectangle(a, h, B(k))) ∧ " +
				"    window_supplied(rescaled_system(V, Z), " +
				"        C, " +
				"        window_probe(Z, I, a, window_rectangle(a, h, B(k))), " +
				"        x)",
		},
		Conclusion: "momentum_window(I, a, window_rectangle(a, h, «union»(n))) ∧ " +
			"window_supplied(rescaled_system(V, Z), " +
			"    C, " +
			"    window_probe(Z, I, a, window_rectangle(a, h, «union»(n))), " +
			"    x)",
		Abbrev: Abbrev{
			{Name: "union", Text: "λm:num. {ξ:num → real | ∃k:num. k < m ∧ ξ ∈ B(k)}"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		C *Arrow[Prod[Nat, D], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Expr[Prod[Real, Real]],
		a, h *Expr[Real],
		B *Arrow2[Nat, Fun[Nat, Real], Bool],
		x *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		limitSystem, context, sector, floor, value Fact,
	) {
		arg.Induct("n")
		arg.Base(
			"no number of sets is both zero and positive",
			func(b *Argument) {
				none := b.Conjuncts(
					b.Assume(),
					"zero is positive",
					"the rectangles on the sets below zero are supplied windows")
				b.Show(
					"which it is not",
					ByArith(none[0]))
			})
		arg.Step(
			"one set more",
			func(b *Argument, ih Fact) {
				given := b.Conjuncts(
					b.Assume(),
					"suc(n) is positive",
					"the rectangles on the first suc(n) sets are supplied windows")
				sets := given[1]
				last := b.Have(
					"among them the rectangle on B(n)",
					"momentum_window(I, a, window_rectangle(a, h, B(n))) ∧ "+
						"window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, window_rectangle(a, h, B(n))), x)",
					ByArith(sets))
				b.Cases(b.TermAs[Bool]("n = 0"))
				b.When(
					"with one set the union is that set",
					func(c *Argument, zero Fact) {
						only := c.Have(
							"the one index below suc(n) is n",
							"∀k:num. k < suc(n) ⇔ k = n",
							ByArith(zero))
						oneSet := c.Have(
							"so the union is B(n)",
							"«union»(suc(n)) = B(n)",
							BySets(only))
						c.Show(
							"and its rectangle is the one on B(n)",
							By(oneSet, last))
					})
				b.Otherwise(
					"with more sets, the last joins the union of the others",
					func(c *Argument, nonzero Fact) {
						positive := c.Have(
							"n is positive",
							"0 < n",
							ByArith(nonzero))
						within := c.Have(
							"the first n indices are among the first suc(n)",
							"∀k:num. k < n ⇒ k < suc(n)",
							ByArith())
						earlier := c.Have(
							"so the rectangles on the first n sets are supplied windows",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k < n"},
								Conclusion: "momentum_window(I, a, window_rectangle(a, h, B(k))) ∧ " +
									"window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, window_rectangle(a, h, B(k))), x)",
							},
							By(sets, within))
						earlierUnion := c.Have(
							"by induction the rectangle on their union is a supplied window",
							"momentum_window(I, a, window_rectangle(a, h, «union»(n))) ∧ "+
								"window_supplied(rescaled_system(V, Z), "+
								"    C, "+
								"    window_probe(Z, I, a, window_rectangle(a, h, «union»(n))), "+
								"    x)",
							By(ih, positive, earlier))
						greater := c.Have(
							"so is the greater of it and the rectangle on B(n)",
							"momentum_window(I, "+
								"    a, "+
								"    λξ:(num → real). "+
								"        max(window_rectangle(a, h, «union»(n), ξ), window_rectangle(a, h, B(n), ξ))) ∧ "+
								"window_supplied(rescaled_system(V, Z), "+
								"    C, "+
								"    window_probe(Z, "+
								"        I, "+
								"        a, "+
								"        λξ:(num → real). "+
								"            max(window_rectangle(a, h, «union»(n), ξ), window_rectangle(a, h, B(n), ξ))), "+
								"    x)",
							By(limitSystem, context, sector, value, earlierUnion, last, WindowMaxSupplied))
						split := c.Have(
							"the indices below suc(n) are those below n and n",
							"∀k:num. k < suc(n) ⇔ k < n ∨ k = n",
							ByArith())
						unionSets := c.Have(
							"so the union of the first suc(n) sets is that of the first n and B(n)",
							"«union»(suc(n)) = «union»(n) ∪ B(n)",
							BySets(split))
						rectangle := c.Have(
							"the greater of the two rectangles is the rectangle on that union",
							"(λξ:(num → real). "+
								"    max(window_rectangle(a, h, «union»(n), ξ), window_rectangle(a, h, B(n), ξ))) = "+
								"window_rectangle(a, h, «union»(suc(n)))",
							Simp(Fwd(unionSets)),
							By(floor, tensor_window.WindowRectangleMax))
						c.Show(
							"which is the rectangle on the first suc(n) sets",
							By(rectangle, greater))
					})
			})
	}),
})}

// BandResidueTapSupplied — supplied rectangles at the floor a on finitely many
// bands of the cone, the one on the band B(k) at a height u(k) ≥ h, where
// a ≤ h, supply in a window context the tap at h of a value whose letters are
// residues of labels, once the union of the bands holds a section of the
// dilation by p^v: lowered to h each rectangle stays supplied, the rectangle on
// their union is supplied as their join, the rectangle on the section lies
// below it, and the saturation of residues turns that rectangle into the tap.
var BandResidueTapSupplied = bandResidueTapSuppliedThm{family.Add(registry.ProofEntry{
	Name: "BandResidueTapSupplied",
	Key:  "prop_dfdccab1112c7a41",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:num. " +
			"∀L:(num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀E:set(num → real). " +
			"∀J:num. " +
			"∀B:(num → set(num → real)). " +
			"∀u:(num → real). " +
			"∀x:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"0 < v",
			"{z:prod(num, D) | " +
				"    residue_labels(p, window_place(p, rescaled_system(V, Z).point(z)), p ^ v, L(fst(z)))} ∈ " +
				"rescaled_system(V, Z).filter",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"a ≤ h",
			"dilation_section(I, p ^ v, E)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"{z:prod(num, D) | " +
				"    ∀y:(num → num). " +
				"        y ∈ cone_assignments(C(z)) ⇒ " +
				"        x(z, y) ∈ window_letters(rescaled_system(V, Z), z, L(fst(z)))} ∈ " +
				"rescaled_system(V, Z).filter",
			"0 < J",
			"E ⊆ «bands»",
			"∀k:num. " +
				"    k < J ⇒ " +
				"    h ≤ u(k) ∧ " +
				"    B(k) ⊆ momentum_cone(I) ∧ " +
				"    B(k) ∈ borel_sets(euclidean_topology(2)) ∧ " +
				"    (∃l m:real. &0 < l ∧ (∀ξ:(num → real). ξ ∈ B(k) ⇒ l ≤ ξ(1) ∧ ξ(1) ≤ m)) ∧ " +
				"    window_supplied(rescaled_system(V, Z), " +
				"        C, " +
				"        window_probe(Z, I, a, window_rectangle(a, u(k), B(k))), " +
				"        x)",
		},
		Conclusion: "window_supplied(rescaled_system(V, Z), " +
			"    C, " +
			"    window_tap(rescaled_system(V, Z), I, depth_site(h)), " +
			"    x)",
		Abbrev: Abbrev{
			{Name: "bands", Text: "{ξ:num → real | ∃k:num. k < J ∧ ξ ∈ B(k)}"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		C *Arrow[Prod[Nat, D], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		v *Expr[Nat],
		L *Arrow2[Nat, Complex, Bool],
		I *Expr[Prod[Real, Real]],
		a, h *Expr[Real],
		E *Expr[Set[Fun[Nat, Real]]],
		J *Expr[Nat],
		B *Arrow2[Nat, Fun[Nat, Real], Bool],
		u *Arrow[Nat, Real],
		x *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		limitSystem, positiveV, labels, context, sector, floor, section, value, letters, positiveJ, covered, bands Fact,
	) {
		lowered := arg.Have(
			"lowered to h, the rectangle on each band is a window and stays supplied",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < J"},
				Conclusion: "momentum_window(I, a, window_rectangle(a, h, B(k))) ∧ " +
					"window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, window_rectangle(a, h, B(k))), x)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				band := b.Conjuncts(
					GroupPremises(b.Assume(), bands.At(k)),
					"the band's height is at least h",
					"the band lies in the cone",
					"it is a Borel set",
					"its radii lie between two positive bounds",
					"the rectangle at the band's height is supplied")
				higher, inCone, borel, radii, supplied := band[0], band[1], band[2], band[3], band[4]
				floorBelowBand := b.Have(
					"the floor lies below the band's height",
					"a ≤ u(k)",
					ByArith(floor, higher))
				lowerWindow := b.Have(
					"the rectangle at h is a window",
					"momentum_window(I, a, window_rectangle(a, h, B(k)))",
					By(floor, inCone, borel, radii, tensor_window.MomentumWindowRectangle))
				upperWindow := b.Have(
					"and so is the rectangle at the band's height",
					"momentum_window(I, a, window_rectangle(a, u(k), B(k)))",
					By(floorBelowBand, inCone, borel, radii, tensor_window.MomentumWindowRectangle))
				lower := b.Have(
					"at every momentum the rectangle at h is below the one at the band's height",
					"∀ξ:(num → real). window_rectangle(a, h, B(k), ξ) ≤ window_rectangle(a, u(k), B(k), ξ)",
					By(higher, tensor_window.WindowRectangleHeight))
				b.Show(
					"so it is supplied with the higher one",
					By(
						limitSystem,
						context,
						sector,
						lowerWindow,
						upperWindow,
						lower,
						value,
						supplied,
						WindowBelowSupplied))
			}))
		union := arg.Have(
			"so the rectangle at h on the union of the bands is a supplied window",
			"momentum_window(I, a, window_rectangle(a, h, «bands»)) ∧ "+
				"window_supplied(rescaled_system(V, Z), "+
				"    C, "+
				"    window_probe(Z, I, a, window_rectangle(a, h, «bands»)), "+
				"    x)",
			By(limitSystem, context, sector, floor, value, positiveJ, lowered, WindowRectangleUnionSupplied))
		sparse := arg.Conjuncts(
			arg.Unfolded(section, DilationSectionDef),
			"E meets almost every orbit at most once",
			"almost no orbit misses E")
		shape := arg.Conjuncts(
			arg.Unfolded(sparse[0], DilationSparseDef),
			"E lies in the cone",
			"E is a Borel set",
			"its radii lie between two positive bounds",
			"almost no orbit meets E twice")
		inCone, borel, radii := shape[0], shape[1], shape[2]
		sectionWindow := arg.Have(
			"the rectangle at h on the section is a window",
			"momentum_window(I, a, window_rectangle(a, h, E))",
			By(floor, inCone, borel, radii, tensor_window.MomentumWindowRectangle))
		inside := arg.Have(
			"it lies below the rectangle on the union of the bands, which holds the section",
			"∀ξ:(num → real). window_rectangle(a, h, E, ξ) ≤ window_rectangle(a, h, «bands», ξ)",
			By(floor, covered, tensor_window.WindowRectangleSubset))
		sectionSupplied := arg.Have(
			"so it is supplied",
			"window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, window_rectangle(a, h, E)), x)",
			By(limitSystem, context, sector, sectionWindow, union, inside, value, WindowBelowSupplied))
		arg.Show(
			"the saturation of residues turns the rectangle on the section into the tap at h",
			By(
				limitSystem,
				positiveV,
				labels,
				context,
				sector,
				floor,
				section,
				value,
				letters,
				sectionSupplied,
				ResidueSaturation))
	}),
})}
