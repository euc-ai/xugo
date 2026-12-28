// tap_function.go — functions of tapped values: the free reading of a
// determined function of tapped legs, in one context and all its extensions
// and, in the limit, for values whose taps the contexts supply; the image of
// one tapped value under a map is tapped at the same site; the taps of
// finite abelian groups at sites of the plane are a probe of the limit; a
// value tapped at a depth is tapped at every shallower depth; a reading
// supplied once another is attached costs at most that other; and the tap
// of a function of several tapped values and one more value is supplied
// once the tap of the last is attached, so it costs at most that tap.

package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

var ProbeTapFunctionFree = probeTapFunctionFreeThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapFunctionFree",
	Key:  "prop_690d87ccd226ae2b",
	Reading: "A determined function of tapped legs is tapped for free. Let finitely many legs of " +
		"a context carry determined labels, finitely many at each assignment and each of the sector " +
		"type I, and let a site lie in the rear cone of I from the site of each of those legs. Then " +
		"the context supplies at that site the tap of every value that is a function of those labels, " +
		"in any finite abelian group that holds its values: the reading costs nothing in the context " +
		"and in every extension of it, the quantifier of probe_supplied. The equality of cone values " +
		"in one context is ConeReadTapFree; the passage from the added tap to the tap probe is " +
		"ProbeExplicitTapSupplied with ProbeAttachTapSwap. With no leg the value is constant on the " +
		"assignments. At the indices of a large set it gives supply in the limit. Its hypotheses are " +
		"those of ConeReadTapFree and pass to every extension of the context, which is why the " +
		"reading is free there too. The group X is asked only to hold the values of f.",
	Deps: []registry.EntryLike{
		cone_tap_bound.ConeReadTapFree,
		cone_context.ConeExtensionPull,
		cone_context.ConeExtensionType,
		cone_tap.ConeTapContext,
		cone_tap.ConeTapMonotone,
		probe_lattice.ProbeExplicitTapSupplied,
		cone_probe.ProbeAttachTapSwap,
		cone_probe.ProbeArgumentTap,
		cone_probe.ProbeTapOn,
		probe_lattice.ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀J:set(num). " +
			"∀w:(num → num). " +
			"∀h:(num → (num → num) → num → num). " +
			"∀f:((num → num) → num). " +
			"∀d:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"d ∈ vec_plane",
			"finite(J)",
			"∀j:num. j ∈ J ⇒ w(j) < C.legs ∧ (λk:num. d(k) - C.site(w(j), k)) ∈ sector_rear_cone(I)",
			"∀j:num. ∀x:(num → num). ∀y:(num → num → num). " +
				"    j ∈ J ∧ x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(w(j)) = h(j, x)",
			"∀j:num. ∀x:(num → num). j ∈ J ∧ x ∈ cone_assignments(C) ⇒ finite(C.body(x).labels(w(j)))",
			"∀j:num. ∀x y:(num → num). " +
				"    j ∈ J ∧ " +
				"    x ∈ cone_assignments(C) ∧ " +
				"    y ∈ cone_assignments(C) ∧ " +
				"    (∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)) ⇒ " +
				"    h(j, x) = h(j, y)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ (∀j:num. j ∈ J ⇒ h(j, x) = h(j, y)) ⇒ " +
				"    f(x) = f(y)",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(x) ∈ X.carrier",
		},
		Conclusion: "probe_supplied(K, ν, p, C, probe_tap(K, X, I, d), f)",
	},
		"An extension keeps the legs of the context at their sites with their labels, a "+
			"coefficient of the extension that is not zero having an old factor that is not zero, and "+
			"it keeps the sector type of a value; so the hypotheses hold in every extension, for the "+
			"labels and the value read at the old part of the assignment. There ConeReadTapFree gives "+
			"the extension with a tap of the value added at the site the cone value of the extension. "+
			"The added tap is explicit, so the context with it supplies the tap probe of the value at "+
			"the site, of seed value zero; attaching that probe before or after the added tap gives "+
			"one cone value, and an added tap does not lower a cone value. So the extension with the "+
			"probe attached has at most the cone value of the extension, and a cost is at least zero."),
})}

var ProbeLimitTapFunctionSupplied = probeLimitTapFunctionSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapFunctionSupplied",
	Key:  "prop_c73c0264ee33ba91",
	Reading: "In the limit, a function of tapped values is tapped. Let contexts of a limit system " +
		"supply in the limit the taps of n values, each in a finite abelian group and of the sector " +
		"type I, at sites of the plane, and let a site lie in the rear cone of I from each of those " +
		"sites. Then the contexts supply in the limit the tap at that site of every value that is, at " +
		"each index of a large set, a function of those values, in any finite abelian group that holds " +
		"its values. So a tapped value has its image under any map tapped at the same site, in whatever " +
		"group the image is read, and a tuple is tapped where its coordinates are. The taps given need " +
		"not be legs of the contexts: only their supply in the limit is asked. With n = 0 the value is " +
		"constant on the assignments. The number n of the values is the same at every index, so the " +
		"finitely many costs of attaching their taps tend to zero together. The condition on the rear " +
		"cone allows the site d at or below each of the sites a(i, j) across the sector I.",
	Deps: []registry.EntryLike{
		ProbeTapFunctionFree,
		ProbeLimitSupplyExtension,
		cone_context.ConeExtensionCompose,
		cone_probe.ProbeAttachExtension,
		probe_lattice.ProbeListCostOrder,
		cone_probe.ProbeTapOn,
		probe_lattice.ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀n:num. " +
			"∀X:(D → num → group_ops(num)). " +
			"∀Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀a:(D → num → num → real). " +
			"∀d:(D → num → real). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < n ⇒ " +
				"        abelian_group_on(X(i, j)) ∧ " +
				"        finite(X(i, j).carrier) ∧ " +
				"        a(i, j) ∈ vec_plane ∧ " +
				"        (λk:num. d(i, k) - a(i, j, k)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ " +
				"        y ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < n ⇒ f(i, j, x) = f(i, j, y)) ⇒ " +
				"        g(i, x) = g(i, y))} ∈ " +
				"U",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), I, λi:D. f(i, j)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), X(i, j), I(i), a(i, j)), " +
				"        λi:D. f(i, j))",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Y(i), I(i), d(i)), g)",
	},
		"In a sequence of extensions attach the given taps one after another. Each is supplied "+
			"in the limit in the extension with the earlier ones attached, an extension of the "+
			"original contexts along the composite renumbering, so the joint cost of the list tends "+
			"to zero. With all of them attached their legs carry the values as determined labels, "+
			"finitely many and of the type I, and the tap of the function costs nothing there, by "+
			"ProbeTapFunctionFree at each index of a large set. The joint cost of a list does not "+
			"depend on its order and is at least the cost of its first reading, and a cost is at "+
			"least zero; so the cost of the tap of the function in the extension tends to zero."),
})}

// ProbeLimitTapImageSupplied — in the limit, a function of one tapped value
// is tapped at the same site. Let contexts of a limit system supply in the
// limit the tap at the sites a of a value f, an argument of the sector type
// I in finite abelian groups X, and let g be, at each index of a large set, a
// function of f with values in a finite abelian group Y. Then the contexts
// supply in the limit the tap of g at the sites a, in Y. It is the tap of a
// function of the one listed value f (ProbeLimitTapFunctionSupplied at
// n = 1), at the site of the tap of f: a site moved to itself lies in the
// rear cone of every sector (plane_sector.SectorRearConeSelf).
var ProbeLimitTapImageSupplied = probeLimitTapImageSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapImageSupplied",
	Key:  "prop_9a7e5925c8bc3481",
	Reading: "A tapped value has its image under any map tapped at the same site, in whatever " +
		"finite abelian group the image is read. No map between the groups is named: on a large " +
		"set of indices g takes one value at two assignments of the context where f does, so g is " +
		"a function of f on the assignments, and one that may change with the index. With g = f " +
		"the tap passes from one finite abelian group that holds the values to another. The tap " +
		"of f need not be a leg of the contexts: only its supply in the limit is asked.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀a:(D → num → real). " +
			"∀f g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «image»(i)} ∈ U",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), a(i)), f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Y(i), I(i), a(i)), g)",
		Abbrev: Abbrev{
			{Name: "image", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    a(i) ∈ vec_plane ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ f(i, x) = f(i, y) ⇒ " +
				"        g(i, x) = g(i, y))"},
			{Name: "listed", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    a(i) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < 1 ⇒ " +
				"        abelian_group_on(X(i)) ∧ " +
				"        finite(X(i).carrier) ∧ " +
				"        a(i) ∈ vec_plane ∧ " +
				"        (λk:num. a(i, k) - a(i, k)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ " +
				"        y ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < 1 ⇒ f(i, x) = f(i, y)) ⇒ " +
				"        g(i, x) = g(i, y))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		X, Y *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		a *Arrow2[D, Nat, Real],
		f, g *Arrow2[D, Fun[Nat, Nat], Nat],
		system, contexts, large, argument, supplied Fact,
	) {
		ultra := arg.Have(
			"the indices carry an ultrafilter",
			"ultra_on(U)",
			By(system, ProbeLimitSystemDef))
		pointwise := arg.Have(
			"at an index where g is such a function of f, the groups, the "+
				"site and g fit the tap of a function of the one listed value f",
			"∀i:D. «image»(i) ⇒ «listed»(i)",
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"the sector has positive length",
					"X is abelian",
					"X is finite",
					"Y is abelian",
					"Y is finite",
					"the site lies in the plane",
					"g reads in Y",
					"g is a function of f")
				sector, abelianX, finiteX, abelianY, finiteY := facts[0], facts[1], facts[2], facts[3], facts[4]
				plane, values, function := facts[5], facts[6], facts[7]
				single := b.Have(
					"g takes one value at two assignments where the listed value agrees",
					Statement{
						Binders: "∀x y:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(C(i))",
							"y ∈ cone_assignments(C(i))",
							"∀j:num. j < 1 ⇒ f(i, x) = f(i, y)",
						},
						Conclusion: "g(i, x) = g(i, y)",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						y := c.FixAs[Fun[Nat, Nat]]("y")
						agree := c.Conjuncts(
							c.Assume(),
							"x is an assignment",
							"y is an assignment",
							"the listed value agrees")
						c.Show(
							"the list has the one index 0, where its value is f",
							By(agree[0], agree[1], agree[2].At(c.TermAs[Nat]("0")), function.At(x, y)))
					}))
				b.Show(
					"and the site, moved to itself, lies in the rear cone of the sector",
					By(
						sector,
						abelianX,
						finiteX,
						abelianY,
						finiteY,
						plane,
						values,
						single,
						plane_sector.SectorRearConeSelf.At(
							b.TermAs[Prod[Real, Real]]("I(i)"),
							b.TermAs[Fun[Nat, Real]]("a(i)"))))
			}))
		inside := arg.Have(
			"so the indices where g is such a function of f are indices where the list fits",
			"{i:D | «image»(i)} ⊆ {i:D | «listed»(i)}",
			BySets(pointwise))
		fit := arg.Have(
			"which therefore form a large set",
			"{i:D | «listed»(i)} ∈ U",
			By(ultra, large, inside, ultrafilter.UltraOnDef))
		arg.Show(
			"the tap at the site of f of a function of the one tapped value f is supplied",
			By(
				system,
				contexts,
				fit,
				argument,
				supplied,
				ProbeLimitTapFunctionSupplied.At(
					U,
					K,
					ν,
					p,
					C,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. X(i)"),
					Y,
					I,
					arg.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. a(i)"),
					a,
					arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. f(i)"),
					g)))
	}),
})}

// ProbeLimitTapOn — the taps of finite abelian groups at sites of the plane
// are a probe of the limit. Let the indices at which the sector I(i) has
// positive length, the group X(i) is finite abelian and the site a(i) lies
// in the plane form a large set of a limit system. Then the taps of the
// groups X(i) at the sites a(i), with the port sectors I(i), are a probe of
// the limit: the price is a tensor functional on a large set, at an index
// of both sets the tap is a probe (cone_probe.ProbeTapOn), and two large
// sets meet in a large set.
var ProbeLimitTapOn = probeLimitTapOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapOn",
	Key:  "prop_ff6da8d23f348899",
	Reading: "The taps of finite abelian groups at sites of the plane are a probe of the limit. " +
		"Nothing is asked at an index off the large set: there the group may be infinite or the site off " +
		"the plane. A list of taps is a probe of the limit tap by tap, each at its own groups and sites.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀a:(D → num → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«fit» ∈ U",
		},
		Conclusion: "probe_limit_on(U, K, ν, X, I, «tap»)",
		Abbrev: Abbrev{
			{Name: "fit", Text: "{i:D | " +
				"    fst(I(i)) < snd(I(i)) ∧ abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ a(i) ∈ vec_plane}"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I(i), a(i))"},
			{Name: "functional", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "probes", Text: "{i:D | probe_on(K(i), ν(i), X(i), I(i), «tap»(i))}"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		a *Arrow2[D, Nat, Real],
		system, fitLarge Fact,
	) {
		limit := arg.Conjuncts(
			arg.Unfolded(system, ProbeLimitSystemDef),
			"the indices carry an ultrafilter",
			"a sequence of natural numbers tends to infinity along it",
			"the price is a tensor functional on a large set")
		ultra, functionalLarge := limit[0], limit[2]
		pointwise := arg.Have(
			"at an index with a tensor functional where the "+
				"sector, the group and the site fit, the tap is a probe",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(K(i), ν(i), p(i))",
					"fst(I(i)) < snd(I(i))",
					"abelian_group_on(X(i))",
					"finite(X(i).carrier)",
					"a(i) ∈ vec_plane",
				},
				Conclusion: "probe_on(K(i), ν(i), X(i), I(i), «tap»(i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				fits := b.Assume()
				b.Show(
					"the tap of a finite abelian group at a site of the plane is a probe",
					By(
						fits,
						cone_probe.ProbeTapOn.At(
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[GroupOps[Nat]]("X(i)"),
							b.TermAs[Prod[Real, Real]]("I(i)"),
							b.TermAs[Fun[Nat, Real]]("a(i)"))))
			}))
		inside := arg.Have(
			"so the indices with a tensor functional that fit carry the tap as a probe",
			"«functional» ∩ «fit» ⊆ «probes»",
			BySets(pointwise))
		meet := arg.Have(
			"and those indices form a large set, two large sets meeting in one",
			"«functional» ∩ «fit» ∈ U",
			By(ultra, functionalLarge, fitLarge, ultrafilter.UltraOnDef))
		probesLarge := arg.Have(
			"so the tap is a probe on a large set",
			"«probes» ∈ U",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
		arg.Show(
			"which is what a probe of the limit is",
			By(probesLarge, ProbeLimitOnDef))
	}),
})}

// ProbeLimitTapShallower — let contexts of a limit system supply in the limit
// the tap at the depth t of a value f in a finite abelian group X, an
// argument of the sector type I. Then they supply its tap at every depth
// s ≤ t. The point of the vertical axis of height s − t ≤ 0 has
// temperature s − t at every slope, so it lies in the rear cone of every
// sector, and the tap at the depth s is the tap of a function of one tapped
// value, f itself (ProbeLimitTapFunctionSupplied at n = 1).
var ProbeLimitTapShallower = probeLimitTapShallowerThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapShallower",
	Key:  "prop_741f05dc286afc6",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀f:(D → (num → num) → num). " +
			"∀s t:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"«sectorGroupIndices» ∈ U",
			"s ≤ t",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), depth_site(t)), f)",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    λi:D. probe_tap(K(i), X(i), I(i), depth_site(s)), " +
			"    f)",
		Abbrev: Abbrev{
			{Name: "sectorGroupIndices", Text: "{i:D | " +
				"    fst(I(i)) < snd(I(i)) ∧ abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "arguments", Text: "{i:D | probe_argument(C(i), X(i), I(i), f(i))}"},
			{Name: "fits", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    depth_site(s) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < 1 ⇒ " +
				"        abelian_group_on(X(i)) ∧ " +
				"        finite(X(i).carrier) ∧ " +
				"        depth_site(t) ∈ vec_plane ∧ " +
				"        (λk:num. depth_site(s, k) - depth_site(t, k)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ f(i, x) ∈ X(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ " +
				"        y ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < 1 ⇒ f(i, x) = f(i, y)) ⇒ " +
				"        f(i, x) = f(i, y))"},
			{Name: "fitIndices", Text: "{i:D | «fits»(i)}"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		X *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		s, t *Expr[Real],
		system, contexts, sectorGroupLarge, shallower, argument, supplied Fact,
	) {
		ultra := arg.Have(
			"the indices carry an ultrafilter",
			"ultra_on(U)",
			By(system, ProbeLimitSystemDef))
		drop := arg.Have(
			"the move from the deeper site to the shallower is the point of the vertical axis of height s − t",
			"(λk:num. depth_site(s, k) - depth_site(t, k)) = depth_site(s - t)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("k")
				b.Show(
					"the points of the vertical axis read their heights at the index 1 and zero elsewhere",
					ByArith(plane_sector.DepthSiteDef))
			}))
		temperature := arg.Have(
			"that point has temperature s − t at every slope",
			"∀σ:real. dot⟨2⟩(real_add, real_mul, depth_site(s - t), slope_direction(σ)) = s - t",
			Derive(func(b *Argument) {
				b.FixAs[Real]("σ")
				b.Show(
					"its first coordinate is zero and its second is s − t",
					Simp(
						Fwd(finite_polyhedra.PlaneDotCoordinates),
						Fwd(plane_sector.DepthSiteDef),
						Fwd(plane_sector.SlopeDirectionDef)),
					ByArith(Normalized))
			}))
		rear := arg.Have(
			"so, s being at most t, the move lies in the rear cone of every sector",
			"∀J:prod(real, real). (λk:num. depth_site(s, k) - depth_site(t, k)) ∈ sector_rear_cone(J)",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Real, Real]]("J")
				b.Do(drop.Rw())
				b.Do(Unfold(plane_sector.SectorRearConeDef))
				inside := b.Have(
					"the point lies in the plane with nonpositive temperature across the sector",
					"depth_site(s - t) ∈ vec_plane ∧ "+
						"(∀σ:real. "+
						"    fst(J) ≤ σ ∧ σ ≤ snd(J) ⇒ "+
						"    dot⟨2⟩(real_add, real_mul, depth_site(s - t), slope_direction(σ)) ≤ &0)",
					ByArith(shallower, temperature, At(plane_sector.DepthSiteInPlane, b.TermAs[Real]("s - t"))))
				b.Show(
					"which is what the rear cone collects",
					BySets(inside))
			}))
		arguments := arg.Have(
			"the value is an argument on a large set",
			"«arguments» ∈ U",
			By(argument, ProbeLimitArgumentDef))
		pointwise := arg.Have(
			"where the sector and the group admit a tap and the value is an argument, "+
				"the two sites and the value fit the tap of a function of one value",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"fst(I(i)) < snd(I(i))",
					"abelian_group_on(X(i))",
					"finite(X(i).carrier)",
					"probe_argument(C(i), X(i), I(i), f(i))",
				},
				Conclusion: "«fits»(i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"the sector has positive length",
					"X is abelian",
					"X is finite",
					"the value is an argument")
				sector, abelian, finite, isArgument := facts[0], facts[1], facts[2], facts[3]
				values := b.Have(
					"the value reads in the group",
					"∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ f(i, x) ∈ X(i).carrier",
					By(
						isArgument,
						At(
							cone_probe.ProbeArgumentDef.Inst[A](),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[GroupOps[Nat]]("X(i)"),
							b.TermAs[Prod[Real, Real]]("I(i)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)"))))
				function := b.Have(
					"and is a function of the one value in the list, itself",
					Statement{
						Binders: "∀x y:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(C(i))",
							"y ∈ cone_assignments(C(i))",
							"∀j:num. j < 1 ⇒ f(i, x) = f(i, y)",
						},
						Conclusion: "f(i, x) = f(i, y)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("x")
						c.FixAs[Fun[Nat, Nat]]("y")
						agree := c.Conjuncts(
							c.Assume(),
							"x is an assignment",
							"y is an assignment",
							"the listed values agree")
						c.Show(
							"the list has the one index 0",
							ByArith(agree[2].At(c.TermAs[Nat]("0"))))
					}))
				b.Show(
					"the sites lie in the plane and the move in the rear cone",
					By(
						sector,
						abelian,
						finite,
						values,
						function,
						rear.At(b.TermAs[Prod[Real, Real]]("I(i)")),
						At(plane_sector.DepthSiteInPlane, s),
						At(plane_sector.DepthSiteInPlane, t)))
			}))
		inside := arg.Have(
			"so the indices of such a sector and group where the value is an argument fit",
			"«sectorGroupIndices» ∩ «arguments» ⊆ «fitIndices»",
			BySets(pointwise))
		meet := arg.Have(
			"and those indices form a large set",
			"«sectorGroupIndices» ∩ «arguments» ∈ U",
			By(ultra, sectorGroupLarge, arguments, ultrafilter.UltraOnDef))
		fitLarge := arg.Have(
			"so the fit holds on a large set",
			"«fitIndices» ∈ U",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
		list := arg.Have(
			"the list of the one value is an argument whose tap at the depth t is supplied",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 1"},
				Conclusion: "probe_limit_argument(U, C, λi:D. X(i), I, λi:D. f(i)) ∧ " +
					"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), depth_site(t)), λi:D. f(i))",
			},
			By(argument, supplied))
		arg.Show(
			"the tap at the depth s of a function of one tapped value is supplied",
			By(
				system,
				contexts,
				fitLarge,
				list,
				At(
					ProbeLimitTapFunctionSupplied,
					U,
					K,
					ν,
					p,
					C,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. X(i)"),
					X,
					I,
					arg.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. depth_site(t)"),
					arg.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(s)"),
					arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. f(i)"),
					f)))
	}),
})}

// ProbeLimitCostAttached — in contexts of a limit system, if a reading G(g)
// is supplied in the limit once the reading F(f) is attached, the cost of
// G(g) is at most the cost of F(f), as classes. At each index of a large set
// the list of the two readings attached in the order F then G has a cone
// value at least that of G attached alone plus the seed of F
// (ProbeListAttachAfter), which is the pointwise bound cost(G) ≤ cost(F) +
// cost of G in the extended context, a cost being the joint cost of its list
// of one reading (probe_lattice.ProbeListCostOne); that last cost is the
// joint cost of a list of one reading the extended contexts supply, which
// tends to zero (ProbeLimitSuppliedBelow).
var ProbeLimitCostAttached = probeLimitCostAttachedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitCostAttached",
	Key:  "prop_b79d900623f6516e",
	Reading: "The chain rule of costs in the limit: a reading that costs nothing once " +
		"another is attached costs at most the other. The extended contexts are the contexts " +
		"with the list of the one reading F(f) attached, and the value g is read there on " +
		"the variables of the original contexts, as a supply in an extension reads it.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I J:(D → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀F G:(D → cone_probe(A)). " +
			"∀f g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, Y, J, G)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_argument(U, C, Y, J, g)",
			"probe_limit_supplied(U, K, ν, p, «extended», G, «carried»)",
		},
		Conclusion: "ultra_below(U, " +
			"    λi:D. probe_cost(K(i), p(i), C(i), G(i), g(i)), " +
			"    λi:D. probe_cost(K(i), p(i), C(i), F(i), f(i)))",
		Abbrev: Abbrev{
			{Name: "extended", Text: "λi:D. probe_list_attach(K(i), C(i), λj:num. F(i), λj:num. f(i), 1)"},
			{Name: "carried", Text: "probe_limit_carry(C, λi:D. λk:num. k, g)"},
			{Name: "bounded", Text: "λi:D. " +
				"    probe_cost(K(i), p(i), C(i), G(i), g(i)) ≤ " +
				"    probe_cost(K(i), p(i), C(i), F(i), f(i)) + " +
				"    probe_list_cost(K(i), p(i), «extended»(i), λj:num. G(i), λj:num. «carried»(i), 1)"},
			{Name: "good", Text: "λi:D. " +
				"    cone_context_on(K(i), ν(i), «extended»(i)) ∧ " +
				"    probe_argument(«extended»(i), Y(i), J(i), «carried»(i)) ∧ " +
				"    «bounded»(i)"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X, Y *Arrow[D, GroupOps[Nat]],
		I, J *Arrow[D, Prod[Real, Real]],
		C *Arrow[D, ConeContext[A]],
		F, G *Arrow[D, ConeProbe[A]],
		f, g *Arrow2[D, Fun[Nat, Nat], Nat],
		system, contexts, onF, onG, argumentF, argumentG, supplied Fact,
	) {
		ultra := a.Have(
			"the indices carry an ultrafilter",
			"ultra_on(U)",
			By(system, ProbeLimitSystemDef))
		large := a.Have(
			"on a large set of indices the system, the contexts, the "+
				"probes and the arguments are what the limit facts say",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ "+
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ "+
				"{i:D | probe_on(K(i), ν(i), Y(i), J(i), G(i))} ∩ "+
				"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∩ "+
				"{i:D | probe_argument(C(i), Y(i), J(i), g(i))} ∈ "+
				"U",
			By(
				ultra,
				system,
				contexts,
				onF,
				onG,
				argumentF,
				argumentG,
				ProbeLimitSystemDef,
				ProbeLimitContextDef,
				ProbeLimitOnDef,
				ProbeLimitArgumentDef,
				ultrafilter.UltraOnDef))
		pointwise := a.Have(
			"at such an index the extension is a context, the carried value "+
				"its argument, and G(g) costs at most F(f) plus the carried reading",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(K(i), ν(i), p(i))",
					"cone_context_on(K(i), ν(i), C(i))",
					"probe_on(K(i), ν(i), X(i), I(i), F(i))",
					"probe_on(K(i), ν(i), Y(i), J(i), G(i))",
					"probe_argument(C(i), X(i), I(i), f(i))",
					"probe_argument(C(i), Y(i), J(i), g(i))",
				},
				Conclusion: "«good»(i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"a tensor functional",
					"a context",
					"F a probe",
					"G a probe",
					"f an argument",
					"g an argument")
				functional, context, probeF, probeG, valueF, valueG :=
					facts[0], facts[1], facts[2], facts[3], facts[4], facts[5]
				ultrametric := b.Have(
					"the valuation is an ultrametric logarithmic absolute value",
					"ultrametric_log_abs(K(i), ν(i))",
					By(tensor_functional.TensorFunctionalValuation.Read(functional)))
				listF := b.Have(
					"the list of the one reading F(f) is probes on arguments",
					"∀j:num. j < 1 ⇒ probe_on(K(i), ν(i), X(i), I(i), F(i)) ∧ probe_argument(C(i), X(i), I(i), f(i))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Assume()
						c.Show(
							"the one reading is F(f)",
							By(probeF, valueF))
					}))
				listG := b.Have(
					"and so is the list of the one reading G(g)",
					"∀j:num. j < 1 ⇒ probe_on(K(i), ν(i), Y(i), J(i), G(i)) ∧ probe_argument(C(i), Y(i), J(i), g(i))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Assume()
						c.Show(
							"the one reading is G(g)",
							By(probeG, valueG))
					}))
				extension := b.Have(
					"the extended context extends C(i) along the identity",
					"cone_extension(K(i), ν(i), C(i), «extended»(i), λk:num. k)",
					By(
						ultrametric,
						context,
						listF,
						At(
							probe_lattice.ProbeListAttachExtension.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. F(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. f(i)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. X(i)"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("λj:num. I(i)"),
							b.TermAs[Nat]("1"))))
				extendedContext := b.Have(
					"so it is a context",
					"cone_context_on(K(i), ν(i), «extended»(i))",
					By(extension, cone_context.ConeExtensionDef))
				carriedArgument := b.Have(
					"and the value g read on the variables of C(i) is an argument of it",
					"probe_argument(«extended»(i), Y(i), J(i), «carried»(i))",
					By(
						extension,
						valueG,
						At(
							cone_probe.ProbeArgumentExtension.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[ConeContext[A]]("«extended»(i)"),
							b.TermAs[Fun[Nat, Nat]]("λk:num. k"),
							b.TermAs[GroupOps[Nat]]("Y(i)"),
							b.TermAs[Prod[Real, Real]]("J(i)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)")),
						At(
							ProbeLimitCarryDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
							C,
							b.TermAs[Fun2[D, Nat, Nat]]("λi:D. λk:num. k"),
							g)))
				after := b.Have(
					"G(g) attached after F(f) reaches at least the cone value of G(g) alone plus the seed of F",
					"cone_value(K(i), p(i), probe_list_attach(K(i), C(i), λj:num. G(i), λj:num. g(i), 1)) + "+
						"(Σ_{j<1} probe_seed_value(K(i), p(i), F(i))) ≤ "+
						"cone_value(K(i), "+
						"    p(i), "+
						"    probe_list_attach(K(i), «extended»(i), λj:num. G(i), λj:num. «carried»(i), 1))",
					By(
						functional,
						context,
						listF,
						listG,
						At(
							probe_lattice.ProbeListAttachAfter.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. F(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. G(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. f(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. g(i)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. X(i)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. Y(i)"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("λj:num. I(i)"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("λj:num. J(i)"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("1")),
						At(
							ProbeLimitCarryDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
							C,
							b.TermAs[Fun2[D, Nat, Nat]]("λi:D. λk:num. k"),
							g)))
				listCosts := b.Have(
					"each cost is the joint cost of its list of one reading",
					"probe_cost(K(i), p(i), C(i), G(i), g(i)) = "+
						"probe_list_cost(K(i), p(i), C(i), λj:num. G(i), λj:num. g(i), 1) ∧ "+
						"probe_cost(K(i), p(i), C(i), F(i), f(i)) = "+
						"probe_list_cost(K(i), p(i), C(i), λj:num. F(i), λj:num. f(i), 1)",
					By(
						functional,
						context,
						probeF,
						probeG,
						valueF,
						valueG,
						probe_lattice.ProbeListCostOne.At(
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[GroupOps[Nat]]("Y(i)"),
							b.TermAs[Prod[Real, Real]]("J(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[ConeProbe[A]]("G(i)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)")),
						probe_lattice.ProbeListCostOne.At(
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[GroupOps[Nat]]("X(i)"),
							b.TermAs[Prod[Real, Real]]("I(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[ConeProbe[A]]("F(i)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)"))))
				bound := b.Have(
					"the costs telescope: cost(G) ≤ cost(F) plus the cost of the carried reading in the extension",
					"«bounded»(i)",
					ByArith(
						after,
						listCosts,
						At(
							probe_lattice.ProbeListCostDef.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. G(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. g(i)"),
							b.TermAs[Nat]("1")),
						At(
							probe_lattice.ProbeListCostDef.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. F(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. f(i)"),
							b.TermAs[Nat]("1")),
						At(
							probe_lattice.ProbeListCostDef.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[ConeContext[A]]("«extended»(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. G(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. «carried»(i)"),
							b.TermAs[Nat]("1"))))
				b.Show(
					"so the extension is a context, the carried value an argument of it, and the bound holds",
					By(extendedContext, carriedArgument, bound))
			}))
		inside := a.Have(
			"so at every index of the large set the extension is a "+
				"context, the carried value its argument, and the bound holds",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ "+
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ "+
				"{i:D | probe_on(K(i), ν(i), Y(i), J(i), G(i))} ∩ "+
				"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∩ "+
				"{i:D | probe_argument(C(i), Y(i), J(i), g(i))} ⊆ "+
				"{i:D | «good»(i)}",
			BySets(pointwise))
		goodLarge := a.Have(
			"and the indices where these hold form a large set",
			"{i:D | «good»(i)} ∈ U",
			By(ultra, large, inside, ultrafilter.UltraOnDef))
		projections := a.Have(
			"an index where they hold together is one where each of them holds",
			"{i:D | «good»(i)} ⊆ {i:D | cone_context_on(K(i), ν(i), «extended»(i))} ∧ "+
				"{i:D | «good»(i)} ⊆ {i:D | probe_argument(«extended»(i), Y(i), J(i), «carried»(i))} ∧ "+
				"{i:D | «good»(i)} ⊆ {i:D | «bounded»(i)}",
			BySets())
		limitFacts := a.Have(
			"so the extended contexts are contexts of the limit, the carried "+
				"value is an argument of them, and the cost bound holds on a large set",
			"probe_limit_context(U, K, ν, «extended») ∧ "+
				"probe_limit_argument(U, «extended», Y, J, «carried») ∧ "+
				"{i:D | «bounded»(i)} ∈ U",
			By(
				ultra,
				goodLarge,
				projections,
				ProbeLimitContextDef,
				ProbeLimitArgumentDef,
				ultrafilter.UltraOnDef))
		oneReading := a.Have(
			"the list of the one reading G at the carried value is a probe "+
				"of the limit on an argument, supplied in the extended contexts",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 1"},
				Conclusion: "probe_limit_on(U, K, ν, Y, J, G) ∧ " +
					"probe_limit_argument(U, «extended», Y, J, «carried») ∧ " +
					"probe_limit_supplied(U, K, ν, p, «extended», G, «carried»)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"the one reading is G at the carried value",
					By(onG, limitFacts, supplied))
			}))
		a.Show(
			"a sequence at most another plus the joint cost of a supplied list is below it",
			By(
				system,
				limitFacts,
				oneReading,
				At(
					ProbeLimitSuppliedBelow.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
					U,
					K,
					ν,
					p,
					a.TermAs[Fun[D, ConeContext[A]]]("«extended»"),
					a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("λi:D. λj:num. G(i)"),
					a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. «carried»(i)"),
					a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. Y(i)"),
					a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. J(i)"),
					a.TermAs[Nat]("1"),
					a.TermAs[Fun[D, Real]]("λi:D. probe_cost(K(i), p(i), C(i), G(i), g(i))"),
					a.TermAs[Fun[D, Real]]("λi:D. probe_cost(K(i), p(i), C(i), F(i), f(i))"))))
	}),
})}

// ProbeLimitTapFunctionAttached — a function of suc(n) values is tapped once
// the tap of the last value is attached, where the contexts supply the taps
// of the first n. The contexts with that tap attached extend the originals
// along the identity (ProbeListAttachExtension), so the n supplies carry over
// (ProbeLimitSupplyExtension); the last tap occurs in the extended contexts
// (ProbeListAttachOccurs) and is supplied there (ProbeOccurrenceSupplied);
// and the tap of a function of suc(n) tapped values is supplied
// (ProbeLimitTapFunctionSupplied).
var ProbeLimitTapFunctionAttached = probeLimitTapFunctionAttachedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapFunctionAttached",
	Key:  "prop_ade6f0fb58240831",
	Reading: "The extended contexts attach the tap of the last value, the one of index " +
		"n, which is why that value is asked to be an argument and not to have its tap " +
		"supplied. The conclusion reads g in the extended contexts on the variables of the " +
		"original ones. With n = 0 the function of the one value is tapped once that value is.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀n:num. " +
			"∀X:(D → num → group_ops(num)). " +
			"∀Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀a:(D → num → num → real). " +
			"∀d:(D → num → real). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «fits»(i)} ∈ U",
			"∀j:num. j < suc(n) ⇒ probe_limit_argument(U, C, λi:D. X(i, j), I, λi:D. «value»(j, i))",
			"∀j:num. j < n ⇒ probe_limit_supplied(U, K, ν, p, C, λi:D. «tap»(j, i), λi:D. «value»(j, i))",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    «extended», " +
			"    λi:D. probe_tap(K(i), Y(i), I(i), d(i)), " +
			"    probe_limit_carry(C, λi:D. λk:num. k, g))",
		Abbrev: Abbrev{
			{Name: "fits", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < suc(n) ⇒ " +
				"        abelian_group_on(X(i, j)) ∧ " +
				"        finite(X(i, j).carrier) ∧ " +
				"        a(i, j) ∈ vec_plane ∧ " +
				"        (λk:num. d(i, k) - a(i, j, k)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ " +
				"        y ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < suc(n) ⇒ f(i, j, x) = f(i, j, y)) ⇒ " +
				"        g(i, x) = g(i, y))"},
			{Name: "tapFits", Text: "λj:num. λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(X(i, j)) ∧ " +
				"    finite(X(i, j).carrier) ∧ " +
				"    a(i, j) ∈ vec_plane"},
			{Name: "tap", Text: "λj:num. λi:D. probe_tap(K(i), X(i, j), I(i), a(i, j))"},
			{Name: "value", Text: "λj:num. λi:D. f(i, j)"},
			{Name: "extended", Text: "λi:D. " +
				"    probe_list_attach(K(i), " +
				"        C(i), " +
				"        λj:num. probe_tap(K(i), X(i, n), I(i), a(i, n)), " +
				"        λj:num. f(i, n), " +
				"        1)"},
			{Name: "carried", Text: "λj:num. λi:D. λx:(num → num). " +
				"    f(i, j, cone_assignment_pull(C(i).arity, λk:num. k, x))"},
			{Name: "readings", Text: "{i:D | " +
				"    tensor_functional(K(i), ν(i), p(i)) ∧ " +
				"    cone_context_on(K(i), ν(i), C(i)) ∧ " +
				"    (∀j:num. " +
				"        j < suc(n) ⇒ " +
				"        probe_on(K(i), ν(i), X(i, j), I(i), «tap»(j, i)) ∧ " +
				"        probe_argument(C(i), X(i, j), I(i), «value»(j, i)))}"},
			{Name: "extendedFitIndices", Text: "{i:D | " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < suc(n) ⇒ " +
				"        abelian_group_on(X(i, j)) ∧ " +
				"        finite(X(i, j).carrier) ∧ " +
				"        a(i, j) ∈ vec_plane ∧ " +
				"        (λk:num. d(i, k) - a(i, j, k)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀x:(num → num). " +
				"        x ∈ cone_assignments(«extended»(i)) ⇒ " +
				"        g(i, cone_assignment_pull(C(i).arity, λk:num. k, x)) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(«extended»(i)) ∧ " +
				"        y ∈ cone_assignments(«extended»(i)) ∧ " +
				"        (∀j:num. j < suc(n) ⇒ «carried»(j, i, x) = «carried»(j, i, y)) ⇒ " +
				"        g(i, cone_assignment_pull(C(i).arity, λk:num. k, x)) = " +
				"        g(i, cone_assignment_pull(C(i).arity, λk:num. k, y)))}"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		n *Expr[Nat],
		X *Arrow2[D, Nat, GroupOps[Nat]],
		Y *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		a *Expr[Fun3[D, Nat, Nat, Real]],
		d *Arrow2[D, Nat, Real],
		f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
		g *Arrow2[D, Fun[Nat, Nat], Nat],
		system, contexts, fitLarge, arguments, supplies Fact,
	) {
		ultra := arg.Have(
			"the indices carry an ultrafilter",
			"ultra_on(U)",
			By(system, ProbeLimitSystemDef))
		tapsOn := arg.Have(
			"each of the suc(n) taps is a probe of the limit",
			"∀j:num. j < suc(n) ⇒ probe_limit_on(U, K, ν, λi:D. X(i, j), I, λi:D. «tap»(j, i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				below := b.Assume()
				inside := b.Have(
					"at an index that fits, the sector, the group X(i, j) and the site a(i, j) fit a tap",
					"{i:D | «fits»(i)} ⊆ {i:D | «tapFits»(j, i)}",
					BySets(below))
				large := b.Have(
					"so they fit a tap on a large set",
					"{i:D | «tapFits»(j, i)} ∈ U",
					By(ultra, fitLarge, inside, ultrafilter.UltraOnDef))
				b.Show(
					"and the taps of finite abelian groups at sites of the plane are a probe of the limit",
					By(
						system,
						large,
						ProbeLimitTapOn.At(
							U,
							K,
							ν,
							p,
							b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(i, j)"),
							I,
							b.TermAs[Fun2[D, Nat, Real]]("λi:D. a(i, j)"))))
			}))
		listReadings := arg.Have(
			"the suc(n) taps are probes of the limit on arguments",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < suc(n)"},
				Conclusion: "probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i), λi:D. «tap»(j, i)) ∧ " +
					"probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i), λi:D. «value»(j, i))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"the tap is a probe of the limit and the value an argument",
					By(below, tapsOn.At(j), arguments.At(j)))
			}))
		readings := arg.Have(
			"the suc(n) readings hold together on a large set",
			"«readings» ∈ U",
			By(
				system,
				contexts,
				listReadings,
				At(
					ProbeLimitReadingsTogether.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
					U,
					K,
					ν,
					p,
					C,
					arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("λi:D. λj:num. «tap»(j, i)"),
					arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. «value»(j, i)"),
					X,
					arg.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I(i)"),
					arg.TermAs[Nat]("suc(n)"))))
		structure := arg.Have(
			"where the readings hold, the extension extends C(i) along the identity, "+
				"supplies the last tap, and has every carried value as an argument",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(K(i), ν(i), p(i))",
					"cone_context_on(K(i), ν(i), C(i))",
					"∀j:num. " +
						"    j < suc(n) ⇒ " +
						"    probe_on(K(i), ν(i), X(i, j), I(i), «tap»(j, i)) ∧ " +
						"    probe_argument(C(i), X(i, j), I(i), «value»(j, i))",
				},
				Conclusion: "cone_extension(K(i), ν(i), C(i), «extended»(i), λk:num. k) ∧ " +
					"cone_context_on(K(i), ν(i), «extended»(i)) ∧ " +
					"probe_supplied(K(i), ν(i), p(i), «extended»(i), «tap»(n, i), «carried»(n, i)) ∧ " +
					"(∀j:num. j < suc(n) ⇒ probe_argument(«extended»(i), X(i, j), I(i), «carried»(j, i)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"a tensor functional",
					"a context",
					"the taps are probes on arguments")
				functional, context, probes := facts[0], facts[1], facts[2]
				ultrametric := b.Have(
					"the valuation is an ultrametric logarithmic absolute value",
					"ultrametric_log_abs(K(i), ν(i))",
					By(tensor_functional.TensorFunctionalValuation.Read(functional)))
				last := b.Have(
					"the list of the one reading, the last tap at the last value, is probes on arguments",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 1"},
						Conclusion: "probe_on(K(i), ν(i), X(i, n), I(i), «tap»(n, i)) ∧ " +
							"probe_argument(C(i), X(i, n), I(i), «value»(n, i))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Assume()
						c.Show(
							"the last index is below suc(n)",
							ByArith(probes.At(n)))
					}))
				extension := b.Have(
					"the extended context extends C(i) along the identity",
					"cone_extension(K(i), ν(i), C(i), «extended»(i), λk:num. k)",
					By(
						ultrametric,
						context,
						last,
						At(
							probe_lattice.ProbeListAttachExtension.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. «tap»(n, i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. «value»(n, i)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. X(i, n)"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("λj:num. I(i)"),
							b.TermAs[Nat]("1"))))
				extendedContext := b.Have(
					"so it is a context",
					"cone_context_on(K(i), ν(i), «extended»(i))",
					By(extension, cone_context.ConeExtensionDef))
				occurs := b.Have(
					"the last tap occurs in it at the carried last value, which is an argument there",
					"probe_occurs(K(i), «extended»(i), «tap»(n, i), «carried»(n, i)) ∧ "+
						"probe_argument(«extended»(i), X(i, n), I(i), «carried»(n, i))",
					By(
						ultrametric,
						context,
						last,
						At(
							probe_lattice.ProbeListAttachOccurs.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. «tap»(n, i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. «value»(n, i)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. X(i, n)"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("λj:num. I(i)"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"))))
				suppliedLast := b.Have(
					"a reading that occurs is supplied",
					"probe_supplied(K(i), ν(i), p(i), «extended»(i), «tap»(n, i), «carried»(n, i))",
					ByArith(
						functional,
						occurs,
						probes.At(n),
						At(
							probe_lattice.ProbeOccurrenceSupplied.Inst[A](),
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							b.TermAs[GroupOps[Nat]]("X(i, n)"),
							b.TermAs[Prod[Real, Real]]("I(i)"),
							b.TermAs[ConeContext[A]]("«extended»(i)"),
							b.TermAs[ConeProbe[A]]("«tap»(n, i)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«carried»(n, i)"))))
				carriedArguments := b.Have(
					"every value carried into the extension is an argument there",
					"∀j:num. j < suc(n) ⇒ probe_argument(«extended»(i), X(i, j), I(i), «carried»(j, i))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						c.Show(
							"an argument of C(i) read on the variables of C(i) is an argument of the extension",
							By(
								extension,
								probes.At(j),
								below,
								At(
									cone_probe.ProbeArgumentExtension.Inst[A](),
									c.TermAs[FieldOps[A]]("K(i)"),
									c.TermAs[Fun[A, Real]]("ν(i)"),
									c.TermAs[ConeContext[A]]("C(i)"),
									c.TermAs[ConeContext[A]]("«extended»(i)"),
									c.TermAs[Fun[Nat, Nat]]("λk:num. k"),
									c.TermAs[GroupOps[Nat]]("X(i, j)"),
									c.TermAs[Prod[Real, Real]]("I(i)"),
									c.TermAs[Fun[Fun[Nat, Nat], Nat]]("«value»(j, i)"))))
					}))
				b.Show(
					"so the extension extends C(i), is a context, supplies "+
						"the last tap and has every carried value as an argument",
					By(extension, extendedContext, suppliedLast, carriedArguments))
			}))
		clauses := arg.Have(
			"where the groups fit and the extension stands, the carried "+
				"g takes values in Y and is a function of the carried values",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"«fits»(i)",
					"cone_extension(K(i), ν(i), C(i), «extended»(i), λk:num. k)",
				},
				Conclusion: "(∀x:(num → num). " +
					"    x ∈ cone_assignments(«extended»(i)) ⇒ " +
					"    g(i, cone_assignment_pull(C(i).arity, λk:num. k, x)) ∈ Y(i).carrier) ∧ " +
					"(∀x y:(num → num). " +
					"    x ∈ cone_assignments(«extended»(i)) ∧ " +
					"    y ∈ cone_assignments(«extended»(i)) ∧ " +
					"    (∀j:num. j < suc(n) ⇒ «carried»(j, i, x) = «carried»(j, i, y)) ⇒ " +
					"    g(i, cone_assignment_pull(C(i).arity, λk:num. k, x)) = " +
					"    g(i, cone_assignment_pull(C(i).arity, λk:num. k, y)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"the sector has positive length",
					"Y is abelian",
					"Y is finite",
					"d lies in the plane",
					"each group X(i, j) is finite abelian, its site a(i, j) in the plane, the site d at or below it",
					"g takes values in Y",
					"g is a function of the values",
					"the extended context extends C(i)")
				inY, function, extension := facts[5], facts[6], facts[7]
				pulled := b.Have(
					"an assignment of the extended context pulled along the identity is an assignment of C(i)",
					Statement{
						Binders:    "∀x:(num → num).",
						Hypotheses: []string{"x ∈ cone_assignments(«extended»(i))"},
						Conclusion: "cone_assignment_pull(C(i).arity, λk:num. k, x) ∈ cone_assignments(C(i))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						assigned := c.Assume()
						c.Show(
							"by the extension",
							By(
								extension,
								assigned,
								At(
									cone_context.ConeExtensionPull.Inst[A](),
									c.TermAs[FieldOps[A]]("K(i)"),
									c.TermAs[Fun[A, Real]]("ν(i)"),
									c.TermAs[ConeContext[A]]("C(i)"),
									c.TermAs[ConeContext[A]]("«extended»(i)"),
									c.TermAs[Fun[Nat, Nat]]("λk:num. k"),
									x)))
					}))
				b.Show(
					"the two clauses at the pulled assignments are the clauses that fit",
					By(pulled, inY, function))
			}))
		meet := arg.Have(
			"the indices that fit and carry the readings form a large set",
			"{i:D | «fits»(i)} ∩ «readings» ∈ U",
			By(ultra, fitLarge, readings, ultrafilter.UltraOnDef))
		inside := arg.Have(
			"on which the extension is a context extending C, the last tap is "+
				"supplied, every carried value is an argument, and the fit holds",
			"{i:D | «fits»(i)} ∩ «readings» ⊆ "+
				"{i:D | cone_extension(K(i), ν(i), C(i), «extended»(i), λk:num. k)} ∧ "+
				"{i:D | «fits»(i)} ∩ «readings» ⊆ {i:D | cone_context_on(K(i), ν(i), «extended»(i))} ∧ "+
				"{i:D | «fits»(i)} ∩ «readings» ⊆ "+
				"{i:D | probe_supplied(K(i), ν(i), p(i), «extended»(i), «tap»(n, i), «carried»(n, i))} ∧ "+
				"{i:D | «fits»(i)} ∩ «readings» ⊆ "+
				"{i:D | ∀j:num. j < suc(n) ⇒ probe_argument(«extended»(i), X(i, j), I(i), «carried»(j, i))} ∧ "+
				"{i:D | «fits»(i)} ∩ «readings» ⊆ «extendedFitIndices»",
			BySets(structure, clauses))
		largeSets := arg.Have(
			"so each of those five properties holds on a large set",
			"{i:D | cone_extension(K(i), ν(i), C(i), «extended»(i), λk:num. k)} ∈ U ∧ "+
				"{i:D | cone_context_on(K(i), ν(i), «extended»(i))} ∈ U ∧ "+
				"{i:D | probe_supplied(K(i), ν(i), p(i), «extended»(i), «tap»(n, i), «carried»(n, i))} ∈ U ∧ "+
				"{i:D | ∀j:num. j < suc(n) ⇒ probe_argument(«extended»(i), X(i, j), I(i), «carried»(j, i))} ∈ "+
				"U ∧ "+
				"«extendedFitIndices» ∈ U",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
		extended := arg.Have(
			"the extended contexts extend the contexts in the limit and are contexts of the limit",
			"probe_limit_extension(U, K, ν, C, «extended», λi:D. λk:num. k) ∧ "+
				"probe_limit_context(U, K, ν, «extended»)",
			By(largeSets, ProbeLimitExtensionDef, ProbeLimitContextDef))
		lastSupplied := arg.Have(
			"the last tap is supplied in the limit in the extended contexts at its carried value",
			"probe_limit_supplied(U, K, ν, p, «extended», λi:D. «tap»(n, i), λi:D. «carried»(n, i))",
			By(
				ultra,
				largeSets,
				At(
					ProbeLimitPointwiseSupplied.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
					U,
					K,
					ν,
					p,
					arg.TermAs[Fun[D, ConeContext[A]]]("«extended»"),
					arg.TermAs[Fun[D, ConeProbe[A]]]("λi:D. «tap»(n, i)"),
					arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «carried»(n, i)"))))
		carriedReadings := arg.Have(
			"every carried value is an argument of the extension with "+
				"its tap supplied there: the first n persist, the last occurs",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < suc(n)"},
				Conclusion: "probe_limit_argument(U, «extended», λi:D. X(i, j), I, λi:D. «carried»(j, i)) ∧ " +
					"probe_limit_supplied(U, K, ν, p, «extended», λi:D. «tap»(j, i), λi:D. «carried»(j, i))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				projected := b.Have(
					"the indices where every carried value is an argument are indices where the j-th is",
					"{i:D | ∀m:num. m < suc(n) ⇒ probe_argument(«extended»(i), X(i, m), I(i), «carried»(m, i))} ⊆ "+
						"{i:D | probe_argument(«extended»(i), X(i, j), I(i), «carried»(j, i))}",
					BySets(below))
				argument := b.Have(
					"so the carried j-th value is an argument of the extended contexts in the limit",
					"probe_limit_argument(U, «extended», λi:D. X(i, j), I, λi:D. «carried»(j, i))",
					By(ultra, largeSets, projected, ProbeLimitArgumentDef, ultrafilter.UltraOnDef))
				b.Cases(b.Term("j < n"))
				b.When(
					"a supplied tap carries into the extension",
					func(c *Argument, among Fact) {
						carried := c.Have(
							"the supply of the j-th tap persists in the extended contexts, at the carried value",
							"probe_limit_supplied(U, K, ν, p, «extended», λi:D. «tap»(j, i), λi:D. «carried»(j, i))",
							By(
								system,
								among,
								supplies.At(j),
								extended,
								At(
									ProbeLimitSupplyExtension.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
									U,
									K,
									ν,
									p,
									C,
									c.TermAs[Fun[D, ConeContext[A]]]("«extended»"),
									c.TermAs[Fun2[D, Nat, Nat]]("λi:D. λk:num. k"),
									c.TermAs[Fun[D, ConeProbe[A]]]("λi:D. «tap»(j, i)"),
									c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «value»(j, i)")),
								At(
									ProbeLimitCarryDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
									C,
									c.TermAs[Fun2[D, Nat, Nat]]("λi:D. λk:num. k"),
									c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «value»(j, i)"))))
						c.Show(
							"the argument and the carried supply",
							By(argument, carried))
					})
				b.Otherwise(
					"the remaining index is the last, whose tap occurs in the extension",
					func(c *Argument, beyond Fact) {
						last := c.Have(
							"an index below suc(n) and not below n is n",
							"j = n",
							ByArith(beyond, below))
						c.Show(
							"the argument and the supply of the last tap",
							By(argument, lastSupplied, last))
					})
			}))
		arg.Show(
			"a function of suc(n) tapped values is tapped in the extension, "+
				"the carried g being the value read on the original variables",
			Simp(Fwd(ProbeLimitCarryDef)),
			By(
				system,
				extended,
				largeSets,
				carriedReadings,
				At(
					ProbeLimitTapFunctionSupplied.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
					U,
					K,
					ν,
					p,
					arg.TermAs[Fun[D, ConeContext[A]]]("«extended»"),
					arg.TermAs[Nat]("suc(n)"),
					X,
					Y,
					I,
					a,
					d,
					arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. «carried»(j, i)"),
					arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]](
						"λi:D. λx:(num → num). g(i, cone_assignment_pull(C(i).arity, λk:num. k, x))"))))
	}),
})}

// ProbeLimitTapFunctionCost — the tap of a function of suc(n) values, the
// taps of the first n supplied, costs at most the tap of the last value, as
// classes. The taps are probes of the limit (ProbeLimitTapOn); g is an
// argument where every value is (cone_probe.ProbeArgumentFunction); the
// tap of g is supplied once the last tap is attached
// (ProbeLimitTapFunctionAttached); and a reading supplied after another is
// attached costs at most the other (ProbeLimitCostAttached).
var ProbeLimitTapFunctionCost = probeLimitTapFunctionCostThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapFunctionCost",
	Key:  "prop_cd4a676cac360f05",
	Reading: "The two costs are compared as classes of sequences along the limit. " +
		"The taps of the first n values, being supplied, pay nothing: the tap of the " +
		"last value, the one of index n, is what the tap of g costs at most. With n = " +
		"0 the tap of a function of one value costs at most the tap of that value.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀n:num. " +
			"∀X:(D → num → group_ops(num)). " +
			"∀Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀a:(D → num → num → real). " +
			"∀d:(D → num → real). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «fits»(i)} ∈ U",
			"∀j:num. j < suc(n) ⇒ probe_limit_argument(U, C, λi:D. X(i, j), I, λi:D. «value»(j, i))",
			"∀j:num. j < n ⇒ probe_limit_supplied(U, K, ν, p, C, λi:D. «tap»(j, i), λi:D. «value»(j, i))",
		},
		Conclusion: "ultra_below(U, " +
			"    λi:D. probe_cost(K(i), p(i), C(i), probe_tap(K(i), Y(i), I(i), d(i)), g(i)), " +
			"    λi:D. probe_cost(K(i), p(i), C(i), «tap»(n, i), «value»(n, i)))",
		Abbrev: Abbrev{
			{Name: "fits", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < suc(n) ⇒ " +
				"        abelian_group_on(X(i, j)) ∧ " +
				"        finite(X(i, j).carrier) ∧ " +
				"        a(i, j) ∈ vec_plane ∧ " +
				"        (λk:num. d(i, k) - a(i, j, k)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ " +
				"        y ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < suc(n) ⇒ f(i, j, x) = f(i, j, y)) ⇒ " +
				"        g(i, x) = g(i, y))"},
			{Name: "tapFits", Text: "λj:num. λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(X(i, j)) ∧ " +
				"    finite(X(i, j).carrier) ∧ " +
				"    a(i, j) ∈ vec_plane"},
			{Name: "tapOfGFits", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ abelian_group_on(Y(i)) ∧ finite(Y(i).carrier) ∧ d(i) ∈ vec_plane"},
			{Name: "tap", Text: "λj:num. λi:D. probe_tap(K(i), X(i, j), I(i), a(i, j))"},
			{Name: "value", Text: "λj:num. λi:D. f(i, j)"},
			{Name: "readings", Text: "{i:D | " +
				"    tensor_functional(K(i), ν(i), p(i)) ∧ " +
				"    cone_context_on(K(i), ν(i), C(i)) ∧ " +
				"    (∀j:num. " +
				"        j < suc(n) ⇒ " +
				"        probe_on(K(i), ν(i), X(i, j), I(i), «tap»(j, i)) ∧ " +
				"        probe_argument(C(i), X(i, j), I(i), «value»(j, i)))}"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		n *Expr[Nat],
		X *Arrow2[D, Nat, GroupOps[Nat]],
		Y *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		a *Expr[Fun3[D, Nat, Nat, Real]],
		d *Arrow2[D, Nat, Real],
		f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
		g *Arrow2[D, Fun[Nat, Nat], Nat],
		system, contexts, fitLarge, arguments, supplies Fact,
	) {
		ultra := arg.Have(
			"the indices carry an ultrafilter",
			"ultra_on(U)",
			By(system, ProbeLimitSystemDef))
		tapsOn := arg.Have(
			"each of the suc(n) taps is a probe of the limit",
			"∀j:num. j < suc(n) ⇒ probe_limit_on(U, K, ν, λi:D. X(i, j), I, λi:D. «tap»(j, i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				below := b.Assume()
				inside := b.Have(
					"at an index that fits, the sector, the group X(i, j) and the site a(i, j) fit a tap",
					"{i:D | «fits»(i)} ⊆ {i:D | «tapFits»(j, i)}",
					BySets(below))
				large := b.Have(
					"so they fit a tap on a large set",
					"{i:D | «tapFits»(j, i)} ∈ U",
					By(ultra, fitLarge, inside, ultrafilter.UltraOnDef))
				b.Show(
					"and the taps of finite abelian groups at sites of the plane are a probe of the limit",
					By(
						system,
						large,
						ProbeLimitTapOn.At(
							U,
							K,
							ν,
							p,
							b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(i, j)"),
							I,
							b.TermAs[Fun2[D, Nat, Real]]("λi:D. a(i, j)"))))
			}))
		listReadings := arg.Have(
			"the suc(n) taps are probes of the limit on arguments",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < suc(n)"},
				Conclusion: "probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i), λi:D. «tap»(j, i)) ∧ " +
					"probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i), λi:D. «value»(j, i))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"the tap is a probe of the limit and the value an argument",
					By(below, tapsOn.At(j), arguments.At(j)))
			}))
		readings := arg.Have(
			"the suc(n) readings hold together on a large set",
			"«readings» ∈ U",
			By(
				system,
				contexts,
				listReadings,
				At(
					ProbeLimitReadingsTogether.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
					U,
					K,
					ν,
					p,
					C,
					arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("λi:D. λj:num. «tap»(j, i)"),
					arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. «value»(j, i)"),
					X,
					arg.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I(i)"),
					arg.TermAs[Nat]("suc(n)"))))
		insideG := arg.Have(
			"at an index that fits, the sector, the group Y and the site d fit a tap",
			"{i:D | «fits»(i)} ⊆ {i:D | «tapOfGFits»(i)}",
			BySets())
		largeG := arg.Have(
			"so they fit a tap on a large set",
			"{i:D | «tapOfGFits»(i)} ∈ U",
			By(ultra, fitLarge, insideG, ultrafilter.UltraOnDef))
		tapOfGOn := arg.Have(
			"and the tap of g is a probe of the limit",
			"probe_limit_on(U, K, ν, Y, I, λi:D. probe_tap(K(i), Y(i), I(i), d(i)))",
			By(system, largeG, ProbeLimitTapOn.At(U, K, ν, p, Y, I, d)))
		argumentG := arg.Have(
			"where the groups fit and the readings hold, g, a function of arguments, is an argument",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"«fits»(i)",
					"∀j:num. " +
						"    j < suc(n) ⇒ " +
						"    probe_on(K(i), ν(i), X(i, j), I(i), «tap»(j, i)) ∧ " +
						"    probe_argument(C(i), X(i, j), I(i), «value»(j, i))",
				},
				Conclusion: "probe_argument(C(i), Y(i), I(i), g(i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"the sector has positive length",
					"Y is abelian",
					"Y is finite",
					"d lies in the plane",
					"each group X(i, j) is finite abelian, its site a(i, j) in the plane, the site d at or below it",
					"g takes values in Y",
					"g is a function of the values",
					"the taps are probes on arguments")
				inY, function, probes := facts[5], facts[6], facts[7]
				types := b.Have(
					"each of the suc(n) values, an argument, is of the sector type",
					"∀j:num. j < suc(n) ⇒ cone_type(C(i), I(i), f(i, j))",
					By(probes, cone_probe.ProbeArgumentDef))
				b.Show(
					"and a function of values of the sector type is an argument",
					By(
						inY,
						function,
						types,
						cone_probe.ProbeArgumentFunction.At(
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Nat]("suc(n)"),
							b.TermAs[GroupOps[Nat]]("Y(i)"),
							b.TermAs[Prod[Real, Real]]("I(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f(i)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)"))))
			}))
		insideArgument := arg.Have(
			"so the indices that fit and carry the readings have g as an argument",
			"{i:D | «fits»(i)} ∩ «readings» ⊆ {i:D | probe_argument(C(i), Y(i), I(i), g(i))}",
			BySets(argumentG))
		meetReadings := arg.Have(
			"and those indices form a large set",
			"{i:D | «fits»(i)} ∩ «readings» ∈ U",
			By(ultra, fitLarge, readings, ultrafilter.UltraOnDef))
		largeArgument := arg.Have(
			"so g is an argument on a large set",
			"{i:D | probe_argument(C(i), Y(i), I(i), g(i))} ∈ U",
			By(ultra, meetReadings, insideArgument, ultrafilter.UltraOnDef))
		argumentOfG := arg.Have(
			"which is what an argument of the limit is",
			"probe_limit_argument(U, C, Y, I, g)",
			By(largeArgument, ProbeLimitArgumentDef))
		attached := arg.Have(
			"once the last tap is attached to the contexts, the tap of g is supplied on the carried g",
			"probe_limit_supplied(U, "+
				"    K, "+
				"    ν, "+
				"    p, "+
				"    λi:D. probe_list_attach(K(i), C(i), λj:num. «tap»(n, i), λj:num. «value»(n, i), 1), "+
				"    λi:D. probe_tap(K(i), Y(i), I(i), d(i)), "+
				"    probe_limit_carry(C, λi:D. λk:num. k, g))",
			By(
				system,
				contexts,
				fitLarge,
				arguments,
				supplies,
				At(
					ProbeLimitTapFunctionAttached,
					U,
					K,
					ν,
					p,
					C,
					n,
					X,
					Y,
					I,
					a,
					d,
					f,
					g)))
		arg.Show(
			"a reading supplied once another is attached costs at most the other",
			ByArith(
				system,
				contexts,
				tapsOn.At(n),
				tapOfGOn,
				arguments.At(n),
				argumentOfG,
				attached,
				At(
					ProbeLimitCostAttached,
					U,
					K,
					ν,
					p,
					arg.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(i, n)"),
					Y,
					I,
					I,
					C,
					arg.TermAs[Fun[D, ConeProbe[A]]]("λi:D. «tap»(n, i)"),
					arg.TermAs[Fun[D, ConeProbe[A]]]("λi:D. probe_tap(K(i), Y(i), I(i), d(i))"),
					arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «value»(n, i)"),
					g)))
	}),
})}
