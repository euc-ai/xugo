// tap_cost.go — copies of an explicit tap of an argument, at sites whose difference from the tap's
// lies in the rear cone of its type's sector, cost nothing in a context and in the context with a
// reading attached.
//
// A reading whose argument is tapped explicitly at every site the probe's shifts act on costs what
// the constant reading costs.
//
// A reading costs nothing in a context with an explicit tap of its value high enough above the
// probe.
//
// A probe moved far enough down costs nothing.

package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeTapCopyFree — a copy at b of an explicit tap at a of an argument f of a probe F, with b − a in
// the rear cone of the port's sector, costs nothing in the context C and in C with the reading F(f)
// attached, and keeps the context and the argument. In C the copy is free by ConeTapCopyFree. Attaching
// to C with the copy is tapping C with the reading attached (cone_probe.ProbeAttachTapSwap), which extends C along
// the identity: there f read at the old part keeps its type (ConeExtensionType) and the explicit tap
// at a (ConeExtensionExplicitTap), so the copy is free there too.
var ProbeTapCopyFree = probeTapCopyFreeThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapCopyFree",
	Key:  "prop_f25e243bd63bbbd1",
	Reading: "A copy of an explicit tap of an argument, at a site whose " +
		"difference from the tap's lies in the rear cone of the port's sector, costs " +
		"nothing in a context and in the context with the probe's reading attached.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
			"(λk:num. b(k) - a(k)) ∈ sector_rear_cone(I)",
		},
		Conclusion: "cone_context_on(K, ν, «copied») ∧ " +
			"probe_argument(«copied», X, I, f) ∧ " +
			"cone_value(K, p, «copied») = cone_value(K, p, C) ∧ " +
			"cone_value(K, p, probe_attach(K, «copied», F, f)) = cone_value(K, p, probe_attach(K, C, F, f))",
		Abbrev: Abbrev{
			// C with the copy of the tap at b.
			{Name: "copied", Text: "cone_tap(K, C, f, b)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		a, b *Arrow[Nat, Real],
		functional, context, probe, argument, tapped, plane, rear Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		portSector := arg.Have(
			"the port's sector I, a sector of the probe's context, is a proper interval",
			"fst(I) < snd(I)",
			By(
				Normalized,
				cone_probe.ProbeHasPort.Read(probe),
				cone_probe.ProbePortSector.Read(probe),
				cone_context.ConeAlphabets.Read(cone_probe.ProbeContextOn.Read(probe)).At(arg.TermAs[Nat]("0"))))
		fParts := arg.Conjuncts(
			arg.Unfolded(argument, cone_probe.ProbeArgumentDef),
			"f has the type I",
			"f takes its values in X")
		tapping := arg.Conjuncts(
			GroupPremises(isField, context, plane, cone_tap.ConeTapContext.At(K, ν, C, f, b)),
			"the copy extends C along the identity",
			"and has an explicit tap of f at b")
		copiedContext := arg.Have(
			"so C with the copy is a context",
			"cone_context_on(K, ν, «copied»)",
			By(tapping[0], cone_context.ConeExtensionContext))
		copiedArgument := arg.Have(
			"a tap adds a leg and no variable, so f, an argument of F in C, is one in C with the copy",
			"probe_argument(«copied», X, I, f)",
			By(argument, At(cone_probe.ProbeArgumentTap, K, C, X, I, f, f, b)))
		freeInC := arg.Have(
			"in C the copy is free: its site less the tap's lies in the rear cone of I",
			"cone_value(K, p, «copied») = cone_value(K, p, C)",
			By(
				functional,
				context,
				portSector,
				fParts[0],
				tapped,
				rear,
				At(cone_tap_bound.ConeTapCopyFree, K, ν, p, C, I, f, a, b)))

		attached := arg.TermAs[ConeContext[A]]("probe_attach(K, C, F, f)")
		identity := arg.TermAs[Fun[Nat, Nat]]("λi:num. i")
		attaching := arg.Conjuncts(
			GroupPremises(
				valuation, context, probe, argument, cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, f)),
			"attaching F(f) extends C along the identity",
			"and the reading occurs there")
		attachedContext := arg.Have(
			"so C with F(f) attached is a context",
			"cone_context_on(K, ν, probe_attach(K, C, F, f))",
			By(attaching[0], cone_context.ConeExtensionContext))
		pulledType := arg.Have(
			"there f read at the old part has the type I",
			"cone_type(probe_attach(K, C, F, f), "+
				"    I, "+
				"    λx:(num → num). f(cone_assignment_pull(C.arity, λi:num. i, x)))",
			By(attaching[0], fParts[0], At(cone_context.ConeExtensionType, K, ν, C, attached, identity, I, f)))
		pulledTap := arg.Have(
			"and an explicit tap at a",
			"cone_explicit_tap(K, "+
				"    probe_attach(K, C, F, f), "+
				"    λx:(num → num). f(cone_assignment_pull(C.arity, λi:num. i, x)), "+
				"    a)",
			By(
				isField,
				attaching[0],
				tapped,
				At(cone_tap.ConeExtensionExplicitTap, K, ν, C, attached, identity, f, a)))
		swapped := arg.Have(
			"attaching F(f) to C with the copy is tapping C with F(f) attached at b",
			"cone_value(K, p, probe_attach(K, «copied», F, f)) = "+
				"cone_value(K, "+
				"    p, "+
				"    cone_tap(K, "+
				"        probe_attach(K, C, F, f), "+
				"        λx:(num → num). f(cone_assignment_pull(C.arity, λi:num. i, x)), "+
				"        b))",
			By(
				functional,
				context,
				probe,
				argument,
				plane,
				At(cone_probe.ProbeAttachTapSwap, K, ν, p, X, I, C, F, f, f, b)))
		freeAttached := arg.Have(
			"which is free in C with F(f) attached, by the same rear cone",
			"cone_value(K, "+
				"    p, "+
				"    cone_tap(K, "+
				"        probe_attach(K, C, F, f), "+
				"        λx:(num → num). f(cone_assignment_pull(C.arity, λi:num. i, x)), "+
				"        b)) = "+
				"cone_value(K, p, probe_attach(K, C, F, f))",
			By(
				functional,
				attachedContext,
				portSector,
				pulledType,
				pulledTap,
				rear,
				At(
					cone_tap_bound.ConeTapCopyFree,
					K,
					ν,
					p,
					attached,
					I,
					arg.TermAs[Fun[Fun[Nat, Nat], Nat]](
						"λx:(num → num). f(cone_assignment_pull(C.arity, λi:num. i, x))"),
					a,
					b)))
		arg.Show(
			"so the copy keeps the context and the argument and costs nothing on either side",
			By(copiedContext, copiedArgument, freeInC, swapped, freeAttached))
	}),
})}

// ProbeTapCopies — copies of an explicit tap at a of an argument f of a probe F, at the sites of a
// finite set Z of the plane each differing from a by a vector in the rear cone of the port's sector,
// cost nothing in the context C and in C with the reading F(f) attached. By induction on Z: with no
// site, C itself; one more site x is one more copy, free on both sides (ProbeTapCopyFree), which
// keeps the tap at a and the copies already made (ConeTapKeepsExplicitTap) and has one at x
// (ConeTapContext).
var ProbeTapCopies = probeTapCopiesThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapCopies",
	Key:  "prop_8ee6de0a0e81887e",
	Reading: "Copies of an explicit tap of an argument, at finitely many sites " +
		"whose differences from the tap's lie in the rear cone of the port's sector, " +
		"cost nothing in a context and in the context with the probe's reading attached.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀a:(num → real). " +
			"∀Z:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"cone_explicit_tap(K, C, f, a)",
			"finite(Z)",
			"Z ⊆ vec_plane",
			"∀b:(num → real). b ∈ Z ⇒ (λk:num. b(k) - a(k)) ∈ sector_rear_cone(I)",
		},
		Conclusion: "∃D:cone_context(A). " +
			"    cone_context_on(K, ν, D) ∧ " +
			"    probe_argument(D, X, I, f) ∧ " +
			"    cone_explicit_tap(K, D, f, a) ∧ " +
			"    (∀b:(num → real). b ∈ Z ⇒ cone_explicit_tap(K, D, f, b)) ∧ " +
			"    cone_value(K, p, D) = cone_value(K, p, C) ∧ " +
			"    cone_value(K, p, probe_attach(K, D, F, f)) = cone_value(K, p, probe_attach(K, C, F, f))",
		Abbrev: Abbrev{
			// D is C with copies of the tap at the sites of s: a context with the argument f, the tap
			// at a and one at each site of s, of C's cone value with and without F(f) attached.
			{Name: "copies", Text: "λs:set(num → real). λD:cone_context(A). " +
				"    cone_context_on(K, ν, D) ∧ " +
				"    probe_argument(D, X, I, f) ∧ " +
				"    cone_explicit_tap(K, D, f, a) ∧ " +
				"    (∀b:(num → real). b ∈ s ⇒ cone_explicit_tap(K, D, f, b)) ∧ " +
				"    cone_value(K, p, D) = cone_value(K, p, C) ∧ " +
				"    cone_value(K, p, probe_attach(K, D, F, f)) = cone_value(K, p, probe_attach(K, C, F, f))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		a *Arrow[Nat, Real],
		Z *Expr[Set[Fun[Nat, Real]]],
		functional, context, probe, argument, tapped, finite, plane, rear Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		arg.Show(
			"by induction on the finite set Z, one copy at a time",
			ByInduction(finite_set.FiniteInduct, finite, Generalizing(plane, rear),
				Case(
					"with no site to copy to, C itself",
					Derive(func(b *Argument) {
						b.Assume()
						b.Take(C)
						b.Show(
							"C is a context with the argument f and the tap at a",
							By(context, argument, tapped, set_basic.NotInEmpty))
					})),
				Case(
					"one more site x: one more copy, free on both sides, keeping the copies made",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						b.FixAs[Set[Fun[Nat, Real]]]("s")
						carried := b.Assume()
						given := b.Conjuncts(
							b.Assume(),
							"insert(x, s) lies in the plane",
							"and each of its sites differs from a by a vector of the rear cone")
						sites := b.Conjuncts(
							b.Have(
								"so do x and the sites of s",
								"x ∈ vec_plane ∧ "+
									"(λk:num. x(k) - a(k)) ∈ sector_rear_cone(I) ∧ "+
									"s ⊆ vec_plane ∧ "+
									"(∀c:(num → real). c ∈ s ⇒ (λk:num. c(k) - a(k)) ∈ sector_rear_cone(I))",
								By(given[0], given[1], set_basic.InInsert, set_basic.SubsetDef)),
							"x lies in the plane",
							"x differs from a by a vector of the rear cone",
							"s lies in the plane",
							"and so does each site of s")
						D, made := b.ObtainAs[ConeContext[A]](
							"by the induction hypothesis, copies at the sites of s make a context D",
							"∃D:cone_context(A). «copies»(s, D)",
							By(carried, sites[2], sites[3]))
						copies := b.Conjuncts(
							made,
							"D is a context",
							"f is an argument in D",
							"D has the tap at a",
							"and one at each site of s",
							"D has the cone value of C",
							"and so with F(f) attached")
						copied := b.Conjuncts(
							GroupPremises(
								functional,
								copies[0],
								probe,
								copies[1],
								copies[2],
								sites[0],
								sites[1],
								At(ProbeTapCopyFree, K, ν, p, X, I, D, F, f, a, x)),
							"D with a copy at x is a context",
							"where f is an argument",
							"the copy is free in D",
							"and in D with F(f) attached")
						tapAtX := b.Conjuncts(
							GroupPremises(isField, copies[0], sites[0], cone_tap.ConeTapContext.At(K, ν, D, f, x)),
							"D with the copy at x extends D",
							"and has an explicit tap of f at x")
						keepsA := b.Have(
							"the copy keeps the tap at a",
							"cone_explicit_tap(K, cone_tap(K, D, f, x), f, a)",
							By(
								isField,
								copies[0],
								sites[0],
								copies[2],
								At(cone_tap.ConeTapKeepsExplicitTap, K, ν, D, f, f, a, x)))
						keepsSites := b.Have(
							"and has a tap at each site of insert(x, s)",
							"∀c:(num → real). c ∈ insert(x, s) ⇒ cone_explicit_tap(K, cone_tap(K, D, f, x), f, c)",
							Derive(func(c *Argument) {
								site := c.FixAs[Fun[Nat, Real]]("c")
								member := c.Assume()
								c.Show(
									"c is x, where the copy is, or a site of s, whose tap the copy keeps",
									By(
										member,
										set_basic.InInsert,
										tapAtX[1],
										isField,
										copies[0],
										sites[0],
										copies[3].At(site),
										At(cone_tap.ConeTapKeepsExplicitTap, K, ν, D, f, f, site, x)))
							}))
						b.Take(b.TermAs[ConeContext[A]]("cone_tap(K, D, f, x)"))
						b.Show(
							"so D with the copy at x makes the copies at the sites of insert(x, s)",
							By(copied[0], copied[1], keepsA, keepsSites, copied[2], copied[3], copies[4], copies[5]))
					})),
			))
	}),
})}

// ProbeExplicitTapShift — where the probe's shifts by its assignments are symmetries of its context
// on the sites Z and the context taps the argument f explicitly at every site of Z, attaching the
// probe at f has the value of attaching it at the identity. Each letter c of X shifts the port by c,
// a symmetry on Z; at each site of Z the context's tap reads f, so on the members whose argument is c the shift by
// c can be run alone (TruncationRestrictionControlled), the probe's body carried as a factor of the
// attached body. That takes the attachment at the identity to the one at f, and the shifts by the
// inverses take it back, so the two values bound each other (ConeValueRestriction).
var ProbeExplicitTapShift = probeExplicitTapShiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeExplicitTapShift",
	Key:  "prop_b680d813d19e0e10",
	Reading: "Where the probe's shifts are symmetries of its context on a set Z of sites " +
		"of the plane and the context taps the argument explicitly at every site of Z, " +
		"attaching the probe at the argument has the value of attaching it at the identity.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀G:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀Z:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, G)",
			"probe_argument(C, X, I, f)",
			"Z ⊆ vec_plane",
			"∀d:(num → num). d ∈ cone_assignments(G.context) ⇒ «shift»(d)",
			"∀b:(num → real). b ∈ Z ⇒ cone_explicit_tap(K, C, f, b)",
		},
		Conclusion: "cone_value(K, p, probe_attach(K, C, G, f)) = " +
			"cone_value(K, p, probe_attach(K, C, G, λx:(num → num). X.one))",
		Abbrev: Abbrev{
			// The shift of G by the assignment d is a symmetry of G's context on the sites Z.
			{Name: "shift", Text: "λd:(num → num). " +
				"    cone_symmetry(K, ν, Z, G.context, λz:(num → num). probe_add(G, z, d))"},
			// The probe attached at the argument g, and the probe part of an assignment of it.
			{Name: "attach", Text: "λg:((num → num) → num). probe_attach(K, C, G, g)"},
			{Name: "argument", Text: "λg:((num → num) → num). λx:(num → num). λi:num. " +
				"    COND(i = 0, g(«old»(x)), x(C.arity + i - 1))"},
			// A leg of C at the site b that carries the value of f.
			{Name: "tapLeg", Text: "λb:(num → real). εj:num. " +
				"    j < C.legs ∧ " +
				"    C.site(j) = b ∧ " +
				"    (∀x:(num → num). ∀y:(num → num → num). " +
				"        x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = number_label(f(x)))"},
			// Z with the sites of the legs of C and of the probe.
			{Name: "sites", Text: "Z ∪ " +
				"image(C.site, {j:num | j < C.legs}) ∪ " +
				"image(G.context.site, {j:num | j < G.context.legs})"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		oneWay := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀G:cone_probe(A). " +
				"∀f g h:((num → num) → num). " +
				"∀δ:(num → num). " +
				"∀Z:set(num → real).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, G)",
				"probe_argument(C, X, I, f)",
				"probe_argument(C, X, I, g)",
				"probe_argument(C, X, I, h)",
				"∀c:num. c ∈ X.carrier ⇒ δ(c) ∈ X.carrier",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ X.mul(g(x), δ(f(x))) = h(x)",
				"Z ⊆ vec_plane",
				"∀d:(num → num). d ∈ cone_assignments(G.context) ⇒ «shift»(d)",
				"∀b:(num → real). b ∈ Z ⇒ cone_explicit_tap(K, C, f, b)",
			},
			Conclusion: "«sites» ⊆ vec_plane ∧ " +
				"truncation_restriction(K, " +
				"    ν, " +
				"    «sites», " +
				"    cone_assignments(«attach»(g)), " +
				"    λx:(num → num). «attach»(h).body(x), " +
				"    «attach»(h).site, " +
				"    λx:(num → num). «attach»(g).body(x), " +
				"    «attach»(g).site)",
			Abbrev: Abbrev{
				// The shift of the port by δ(c), the seeds held, and the factor of the attached body at g
				// off the probe's legs: C's body at the old part, where no label past the legs is set.
				{Name: "port", Text: "λc:num. λi:num. " +
					"    COND(i = 0, δ(c), COND(i < G.context.arity, G.group(i).one, 0))"},
				{Name: "cofactor", Text: "λx:(num → num). λy:(num → num → num). " +
					"    COND(x ∈ cone_assignments(«attach»(g)) ∧ " +
					"        (∀j:num. C.legs + G.context.legs ≤ j ⇒ y(j) = (λk:num. 0)), " +
					"        C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)), " +
					"        K.zero)"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
			G *Expr[ConeProbe[A]],
			probe Fact,
			f, g, h *Arrow[Fun[Nat, Nat], Nat],
			argumentF, argumentG, argumentH Fact,
			δ *Arrow[Nat, Nat],
			lettersδ, moves Fact,
			Z *Expr[Set[Fun[Nat, Real]]],
			inPlane, shifts, taps Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			oneIntegral := a.Have(
				"ν vanishes at one, so one is integral",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			attachedG := a.Have(
				"attached at g, the probe extends C, so the attachment is a context",
				"cone_context_on(K, ν, «attach»(g))",
				By(
					valuation,
					context,
					probe,
					argumentG,
					cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, G, g),
					cone_context.ConeExtensionContext))
			sameAssignments := a.Have(
				"the attachments at g and at h have the same variables",
				"cone_assignments(«attach»(h)) = cone_assignments(«attach»(g))",
				Simp(
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef)),
				Basic())
			sameSites := a.Have(
				"and the same sites: C's legs and then the probe's",
				"«attach»(h).site = «attach»(g).site ∧ "+
					"«attach»(g).site = (λj:num. COND(j < C.legs, C.site(j), G.context.site(j - C.legs))) ∧ "+
					"«attach»(g).legs = C.legs + G.context.legs",
				Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeSiteDef), Fwd(cone_context.ConeLegsDef)),
				Basic())
			partsG := a.Have(
				"an assignment of the attachment at g has its old part "+
					"an assignment of C and its probe part one of the probe",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attach»(g))"},
					Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ «argument»(g, x) ∈ cone_assignments(G.context)",
				},
				By(probe, argumentG, cone_probe.ProbeAttachParts))
			partsH := a.Have(
				"and at h its probe part with h",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attach»(g))"},
					Conclusion: "«argument»(h, x) ∈ cone_assignments(G.context)",
				},
				By(sameAssignments, probe, argumentH, cone_probe.ProbeAttachParts))
			assignments := a.Have(
				"the probe's assignments give each variable a letter of its alphabet and read zero past them",
				"cone_assignments(G.context) = "+
					"indexed_functions({j:num | j < G.context.arity}, λj:num. 0, G.context.alphabet)",
				Simp(Fwd(cone_context.ConeAssignmentsDef)),
				Refl())
			bodies := a.Have(
				"attached at g or h, the body is C's at the old part beside the probe's at the probe part",
				"∀k:((num → num) → num). ∀x:(num → num). "+
					"    «attach»(k).body(x) = "+
					"    site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), G.context.body(«argument»(k, x)))",
				Derive(func(b *Argument) {
					k := b.FixAs[Fun[Fun[Nat, Nat], Nat]]("k")
					b.Show(
						"the attached body read off its definition",
						By(cone_probe.AttachClauses(b, cone_probe.ProbeAttachData.At(K, C, G, k)).Body))
				}))
			portIn := a.Have(
				"the shift of the port by δ(c), the seeds held, is an assignment of the probe",
				"∀c:num. c ∈ X.carrier ⇒ «port»(c) ∈ cone_assignments(G.context)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("c")
					letter := b.Assume()
					lettersOf := b.Have(
						"it reads δ(c) at the port and the identity at a seed, letters of their alphabets",
						"∀i:num. i < G.context.arity ⇒ «port»(c, i) ∈ G.context.alphabet(i)",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							inside := d.Assume()
							d.Cases(d.TermAs[Bool]("i = 0"))
							d.When(
								"at the port, δ(c), a letter of X",
								func(e *Argument, isPort Fact) {
									e.Show(
										"X's letters are the port's alphabet",
										By(
											isPort,
											inside,
											letter,
											lettersδ,
											cone_probe.ProbePortGroup.Read(probe),
											cone_probe.ProbeGroupsAbelian.Read(probe).At(e.TermAs[Nat]("0"))))
								})
							d.Otherwise(
								"at a seed, the identity of the seed's group",
								func(e *Argument, isSeed Fact) {
									seedGroup := e.TermAs[GroupOps[Nat]]("G.group(i)")
									e.Show(
										"which lies in the seed's alphabet",
										By(
											Normalized,
											isSeed,
											inside,
											cone_probe.ProbeGroupsAbelian.Read(probe).At(i),
											abelian_group.GroupOn.At(seedGroup),
											group.OneIn.At(seedGroup)))
								})
						}))
					zeroBeyond := b.Have(
						"and zero past the probe's variables, the port being one of them",
						"∀i:num. ¬(i < G.context.arity) ⇒ «port»(c, i) = 0",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							beyond := d.Assume()
							notPort := d.Have(
								"i is not the port",
								"¬(i = 0)",
								ByArith(beyond, cone_probe.ProbeHasPort.Read(probe)))
							d.Show(
								"neither the port's letter nor a seed's identity",
								By(notPort, beyond))
						}))
					b.Show(
						"so the shift is an assignment of the probe",
						Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(lettersOf, zeroBeyond))
				}))
			restrictions := a.Have(
				"each letter c of X shifts the port by δ(c), a restriction on Z",
				Statement{
					Binders: "∀c:num.",
					Hypotheses: []string{
						"c ∈ X.carrier",
					},
					Conclusion: "truncation_restriction(K, " +
						"    ν, " +
						"    Z, " +
						"    cone_assignments(G.context), " +
						"    λz:(num → num). G.context.body(probe_add(G, z, «port»(c))), " +
						"    G.context.site, " +
						"    λz:(num → num). G.context.body(z), " +
						"    G.context.site)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Nat]("c")
					inX := b.Assume()
					b.Show(
						"the shift by δ(c), the seeds held, is a symmetry of the probe's context on Z",
						By(
							inX,
							portIn.At(c),
							shifts.At(b.TermAs[Fun[Nat, Nat]]("«port»(c)")),
							cone_restriction.ConeSymmetryDef.At(
								K,
								ν,
								Z,
								b.TermAs[ConeContext[A]]("G.context"),
								b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λz:(num → num). probe_add(G, z, «port»(c))"))))
				}))
			finiteX := a.Have(
				"X has finitely many letters, the alphabet of the port",
				"finite(X.carrier)",
				By(
					Normalized,
					cone_probe.ProbeHasPort.Read(probe),
					cone_probe.ProbePortGroup.Read(probe),
					cone_probe.ProbeGroupsAbelian.Read(probe),
					cone_context.ConeAlphabets.Read(cone_probe.ProbeContextOn.Read(probe)).At(a.TermAs[Nat]("0"))))
			shiftedFormat := a.Have(
				"the probe's body shifted by a letter carries the labels it carries unshifted",
				Statement{
					Binders: "∀c:num. ∀z:(num → num).",
					Hypotheses: []string{
						"c ∈ X.carrier",
						"z ∈ cone_assignments(G.context)",
					},
					Conclusion: "G.context.body(probe_add(G, z, «port»(c))).labels = G.context.body(z).labels",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("c")
					z := b.FixAs[Fun[Nat, Nat]]("z")
					given := b.Conjuncts(
						b.Assume(),
						"c is a letter",
						"z is an assignment of the probe")
					port := b.TermAs[Fun[Nat, Nat]]("«port»(c)")
					shifted := b.Have(
						"the shifted assignment is one of the probe",
						"probe_add(G, z, «port»(c)) ∈ cone_assignments(G.context)",
						By(given[1], portIn, given[0], At(cone_probe.ProbeAssignmentGroup, K, ν, X, I, G, z, port), probe))
					b.Show(
						"a context's body has one format",
						By(shifted, given[1], cone_context.ConeOneFormat.Read(cone_probe.ProbeContextOn.Read(probe))))
				}))
			membersOf := a.Have(
				"a member of the attachment at g reads an assignment of the probe and a letter",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
					},
					Conclusion: "«argument»(g, x) ∈ cone_assignments(G.context) ∧ f(«old»(x)) ∈ X.carrier",
				},
				By(partsG, argumentF, cone_probe.ProbeArgumentDef))
			attachedFormat := a.Have(
				"the attached bodies at g carry one format",
				Statement{
					Binders: "∀d e:(num → num).",
					Hypotheses: []string{
						"d ∈ cone_assignments(«attach»(g))",
						"e ∈ cone_assignments(«attach»(g))",
					},
					Conclusion: "«attach»(g).body(d).labels = «attach»(g).body(e).labels",
				},
				By(cone_context.ConeOneFormat.Read(attachedG)))
			probeOffLegs := a.Have(
				"the probe's body carries only the label of zero off its legs",
				Statement{
					Binders: "∀z:(num → num). ∀j:num.",
					Hypotheses: []string{
						"z ∈ cone_assignments(G.context)",
						"G.context.legs ≤ j",
					},
					Conclusion: "G.context.body(z).labels(j) = {λk:num. 0}",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("z")
					b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"z is an assignment of the probe",
						"j lies past the probe's legs")
					past := b.Have(
						"j is no leg of the probe",
						"¬(j < G.context.legs)",
						ByArith(given[1]))
					b.Show(
						"a context's body carries only the label of zero off its legs",
						By(given[0], past, cone_probe.ProbeContextOn.Read(probe), cone_context.ConeBodyOffLegs))
				}))
			probeInField := a.Have(
				"and its coefficients lie in K",
				Statement{
					Binders: "∀z:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"z ∈ cone_assignments(G.context)",
					},
					Conclusion: "G.context.body(z).coeff(y) ∈ K.carrier",
				},
				By(isField, cone_probe.ProbeContextOn.Read(probe), cone_context.ConeCoeffInField))
			injective := a.Have(
				"the probe's legs go one-to-one past C's",
				"injective_on({j:num | j < G.context.legs}, λj:num. C.legs + j)",
				Simp(Fwd(functions.InjectiveOnDef)),
				ByArith())
			legsPlaced := a.Have(
				"the probe's leg j is the leg C.legs + j of the attachment, at the probe's site",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < G.context.legs",
					},
					Conclusion: "C.legs + j < C.legs + G.context.legs ∧ " +
						"«attach»(g).site(C.legs + j) = G.context.site(j)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					below := b.Assume()
					inRange := b.Have(
						"C.legs + j is a leg of the attachment",
						"C.legs + j < C.legs + G.context.legs",
						ByArith(below))
					probePart := b.Have(
						"past C's legs, the j-th",
						"¬(C.legs + j < C.legs) ∧ C.legs + j - C.legs = j",
						ByArith())
					b.Show(
						"placed at the probe's j-th site",
						By(inRange, probePart, sameSites))
				}))
			attachedPastLegs := a.Have(
				"the attached body carries only the label of zero past all the legs",
				Statement{
					Binders: "∀x:(num → num). ∀k:num.",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
						"C.legs + G.context.legs ≤ k",
					},
					Conclusion: "«attach»(g).body(x).labels(k) = {λk:num. 0}",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Nat]("k")
					given := b.Conjuncts(
						b.Assume(),
						"x is a member of the attachment at g",
						"k lies past all the legs")
					past := b.Have(
						"k is no leg of the attachment",
						"¬(k < «attach»(g).legs)",
						ByArith(given[1], sameSites))
					b.Show(
						"a context's body carries only the label of zero off its legs",
						By(given[0], past, attachedG, cone_context.ConeBodyOffLegs))
				}))
			legLabels := a.Have(
				"at the leg C.legs + j the attached body carries the probe's labels at j",
				Statement{
					Binders: "∀x:(num → num). ∀j:num.",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
						"j < G.context.legs",
					},
					Conclusion: "«attach»(g).body(x).labels(C.legs + j) = G.context.body(«argument»(g, x)).labels(j)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Nat]("j")
					b.Assume()
					probePart := b.Have(
						"the leg C.legs + j is past C's, the j-th of the probe's",
						"¬(C.legs + j < C.legs) ∧ C.legs + j - C.legs = j",
						ByArith())
					b.Show(
						"the juxtaposition reads the probe's labels there",
						By(probePart, bodies, tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
				}))
			attachedFormatAtH := a.Have(
				"attached at h the body carries the labels it carries at g",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
					},
					Conclusion: "«attach»(h).body(x).labels = «attach»(g).body(x).labels",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					inP := b.Assume()
					probeLabels := b.Have(
						"the probe's bodies at the two probe parts carry the same labels",
						"G.context.body(«argument»(h, x)).labels = G.context.body(«argument»(g, x)).labels",
						By(inP, partsG, partsH, cone_context.ConeOneFormat.Read(cone_probe.ProbeContextOn.Read(probe))))
					b.Show(
						"C's part is the same, and the probe's carries the same labels",
						By(probeLabels, bodies, tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
				}))
			cofactorIn := a.Have(
				"the factor off the probe's legs lies in K",
				"∀x:(num → num). ∀y:(num → num → num). «cofactor»(x, y) ∈ K.carrier",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					zeroIn := b.Have(
						"zero lies in K",
						"K.zero ∈ K.carrier",
						By(comm_ring.ZeroIn.Read(field.RingOn.Read(isField))))
					b.Cases(b.TermAs[Bool]("x ∈ cone_assignments(«attach»(g))"))
					b.When(
						"on a member of the attachment the factor is C's coefficient at the old part, or zero",
						func(c *Argument, member Fact) {
							oldIn := c.Have(
								"C's coefficient at the old part lies in K",
								"C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ∈ K.carrier",
								By(
									GroupPremises(member, partsG.At(x)),
									isField,
									context,
									At(
										cone_context.ConeCoeffInField,
										K,
										ν,
										C,
										c.TermAs[Fun[Nat, Nat]]("«old»(x)"),
										c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)"))))
							c.Show(
								"either way it lies in K",
								By(oldIn, zeroIn))
						})
					b.Otherwise(
						"off the members it is zero",
						func(c *Argument, outside Fact) {
							c.Show(
								"which lies in K",
								By(outside, zeroIn))
						})
				}))
			cofactorReads := a.Have(
				"and reads only the legs off the probe's",
				Statement{
					Binders: "∀x:(num → num). ∀y z:(num → num → num).",
					Hypotheses: []string{
						"∀k:num. (∀j:num. j < G.context.legs ⇒ k ≠ C.legs + j) ⇒ y(k) = z(k)",
					},
					Conclusion: "«cofactor»(x, y) = «cofactor»(x, z)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					b.FixAs[Fun2[Nat, Nat, Nat]]("z")
					agree := b.Assume()
					oldPart := b.Have(
						"y and z agree on C's legs",
						"(λj:num. COND(j < C.legs, y(j), λk:num. 0)) = (λj:num. COND(j < C.legs, z(j), λk:num. 0))",
						Funext(),
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Cases(c.TermAs[Bool]("j < C.legs"))
							c.When(
								"a leg of C is no leg of the probe, where y and z agree",
								func(d *Argument, old Fact) {
									noProbeLeg := d.Have(
										"j is no leg C.legs + i of the probe",
										"∀i:num. i < G.context.legs ⇒ j ≠ C.legs + i",
										Derive(func(e *Argument) {
											e.FixAs[Nat]("i")
											e.Assume()
											e.Show(
												"j lies below C.legs",
												ByArith(old))
										}))
									d.Show(
										"y and z read the same label at j",
										By(old, noProbeLeg, agree.At(j)))
								})
							c.Otherwise(
								"past C's legs both read λk. 0",
								func(d *Argument, past Fact) {
									d.Show(
										"nothing is read there",
										By(past))
								})
						}))
					offProbe := b.Have(
						"past all the legs y and z agree, no leg of the probe lying there",
						"∀j:num. C.legs + G.context.legs ≤ j ⇒ y(j) = z(j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							past := c.Assume()
							noProbeLeg := c.Have(
								"j is no leg C.legs + i of the probe",
								"∀i:num. i < G.context.legs ⇒ j ≠ C.legs + i",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("i")
									below := d.Assume()
									d.Show(
										"j lies past them",
										ByArith(past, below))
								}))
							c.Show(
								"so y and z agree at j",
								By(noProbeLeg, agree.At(j)))
						}))
					pastLegs := b.Have(
						"so one sets a label past all the legs exactly where the other does",
						"(∀j:num. C.legs + G.context.legs ≤ j ⇒ y(j) = (λk:num. 0)) ⇔ "+
							"(∀j:num. C.legs + G.context.legs ≤ j ⇒ z(j) = (λk:num. 0))",
						By(offProbe))
					b.Show(
						"so the factor reads the same",
						By(oldPart, pastLegs))
				}))
			splitCoeff := a.Have(
				"the attached body's coefficient is the probe's at its legs times the factor",
				Statement{
					Binders: "∀q:((num → num) → num). ∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
						"«argument»(q, x) ∈ cone_assignments(G.context)",
					},
					Conclusion: "«attach»(q).body(x).coeff(y) = " +
						"K.mul(G.context.body(«argument»(q, x)).coeff( " +
						"        λj:num. COND(j < G.context.legs, y(C.legs + j), λk:num. 0)), " +
						"    «cofactor»(x, y))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Fun[Nat, Nat], Nat]]("q")
					b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					given := b.Conjuncts(
						b.Assume(),
						"x is a member of the attachment at g",
						"its probe part at q is an assignment of the probe")
					juxtaposed := b.Have(
						"the attached body juxtaposes C's body at the old part with the probe's at the probe part",
						"«attach»(q).body(x).coeff(y) = "+
							"K.mul(C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)), "+
							"    G.context.body(«argument»(q, x)).coeff(λi:num. y(C.legs + i)))",
						By(bodies, tensor_family.SiteJuxtaposeDef, site_tensor.SiteCoeffDef))
					shifted := b.Have(
						"read past C's legs, the probe's coefficient vanishes where a label past all the legs is set",
						"G.context.body(«argument»(q, x)).coeff(λi:num. y(C.legs + i)) = "+
							"COND(∀j:num. C.legs + G.context.legs ≤ j ⇒ y(j) = (λk:num. 0), "+
							"    G.context.body(«argument»(q, x)).coeff( "+
							"        λi:num. COND(i < G.context.legs, y(C.legs + i), λk:num. 0)), "+
							"    K.zero)",
						By(
							given[1],
							cone_probe.ProbeContextOn.Read(probe),
							At(
								cone_context.ConeCoeffShifted,
								K,
								ν,
								b.TermAs[ConeContext[A]]("G.context"),
								b.TermAs[Fun[Nat, Nat]]("«argument»(q, x)"),
								y,
								b.TermAs[Nat]("C.legs"))))
					oldIn := b.Have(
						"C's coefficient lies in K",
						"C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ∈ K.carrier",
						By(given[0], partsG, isField, context, cone_context.ConeCoeffInField))
					probeIn := b.Have(
						"and so does the probe's",
						"G.context.body(«argument»(q, x)).coeff( "+
							"    λi:num. COND(i < G.context.legs, y(C.legs + i), λk:num. 0)) ∈ "+
							"K.carrier",
						By(given[1], probeInField))
					ringK := field.RingOn.Read(isField)
					b.Show(
						"the two coefficients commute, and both sides vanish where a label past all the legs is set",
						By(
							juxtaposed,
							shifted,
							given[0],
							oldIn,
							probeIn,
							comm_ring.MulCommOn.Read(ringK),
							comm_ring.MulRightZeroOn.Read(ringK),
							comm_ring.MulLeftZeroOn.Read(ringK)))
				}))
			shiftedArgument := a.Have(
				"shifting the probe part at g by the letter of f gives the probe part at h",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attach»(g))"},
					Conclusion: "probe_add(G, «argument»(g, x), «port»(f(«old»(x)))) = «argument»(h, x)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inP := b.Assume()
					old := b.Have(
						"the old part is an assignment of C",
						"«old»(x) ∈ cone_assignments(C)",
						By(inP, partsG))
					assignedG := b.Have(
						"the probe parts at g and at h are assignments of the probe",
						"«argument»(g, x) ∈ "+
							"indexed_functions({j:num | j < G.context.arity}, λj:num. 0, G.context.alphabet)",
						assignments.RwRev(),
						By(GroupPremises(inP, partsG.At(x))))
					assignedH := b.Have(
						"and at h",
						"«argument»(h, x) ∈ "+
							"indexed_functions({j:num | j < G.context.arity}, λj:num. 0, G.context.alphabet)",
						assignments.RwRev(),
						By(GroupPremises(inP, partsH.At(x))))
					b.Do(Simp(Fwd(cone_probe.ProbeAddDef)), Funext())
					i := b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i = 0"))
					b.When(
						"at the port g's letter times δ of f's is h's",
						func(c *Argument, isPort Fact) {
							c.Show(
								"by the given relation of g, f and h",
								By(isPort, cone_probe.ProbeHasPort.Read(probe), cone_probe.ProbePortGroup.Read(probe), old, moves))
						})
					b.Otherwise(
						"at a seed the identity of the seed's group leaves x's letter",
						func(c *Argument, isSeed Fact) {
							seedGroup := c.TermAs[GroupOps[Nat]]("G.group(i)")
							c.Cases(c.TermAs[Bool]("i < G.context.arity"))
							c.When(
								"a seed of the probe",
								func(d *Argument, below Fact) {
									variable := d.Have(
										"i is a variable of the probe",
										"i ∈ {j:num | j < G.context.arity}",
										BySets(below))
									coordinate := d.Have(
										"so it reads at i a letter of the seed's alphabet",
										"«argument»(g, x, i) ∈ G.context.alphabet(i)",
										By(
											assignedG,
											variable,
											At(
												indexed_functions.IndexedFunctionsCoordinate,
												d.TermAs[Set[Nat]]("{j:num | j < G.context.arity}"),
												d.TermAs[Fun[Nat, Nat]]("λj:num. 0"),
												d.TermAs[Fun[Nat, Set[Nat]]]("G.context.alphabet"),
												i,
												d.TermAs[Fun[Nat, Nat]]("«argument»(g, x)"))))
									letter := d.Have(
										"which is x's letter, in the seed group's carrier",
										"x(C.arity + i - 1) ∈ G.group(i).carrier",
										By(coordinate, isSeed, below, cone_probe.ProbeGroupsAbelian.Read(probe).At(i)))
									d.Show(
										"the seed group's identity leaves it",
										By(
											isSeed,
											below,
											letter,
											cone_probe.ProbeGroupsAbelian.Read(probe).At(i),
											abelian_group.GroupOn.At(seedGroup),
											group.RightIdentityOn.At(seedGroup, d.TermAs[Nat]("x(C.arity + i - 1)"))))
								})
							c.Otherwise(
								"past the probe's variables both read zero",
								func(d *Argument, beyond Fact) {
									inactive := d.Have(
										"i is no variable of the probe",
										"i ∉ {j:num | j < G.context.arity}",
										BySets(beyond))
									zero := d.Have(
										"so the probe part at h reads zero there",
										"«argument»(h, x, i) = 0",
										By(
											assignedH,
											inactive,
											At(
												indexed_functions.IndexedFunctionsInactive,
												d.TermAs[Set[Nat]]("{j:num | j < G.context.arity}"),
												d.TermAs[Fun[Nat, Nat]]("λj:num. 0"),
												d.TermAs[Fun[Nat, Set[Nat]]]("G.context.alphabet"),
												i,
												d.TermAs[Fun[Nat, Nat]]("«argument»(h, x)"))))
									d.Show(
										"as the shift does past the probe's variables",
										By(isSeed, beyond, zero))
								})
						})
				}))
			factored := a.Have(
				"at g and at h the attached body is the probe's, shifted at h, times the factor",
				Statement{
					Binders: "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
					},
					Conclusion: "«attach»(g).body(x).coeff(y) = " +
						"K.mul(G.context.body(«argument»(g, x)).coeff( " +
						"        λj:num. COND(j < G.context.legs, y(C.legs + j), λk:num. 0)), " +
						"    «cofactor»(x, y)) ∧ " +
						"«attach»(h).body(x).coeff(y) = " +
						"K.mul(G.context.body(probe_add(G, «argument»(g, x), «port»(f(«old»(x))))).coeff( " +
						"        λj:num. COND(j < G.context.legs, y(C.legs + j), λk:num. 0)), " +
						"    «cofactor»(x, y))",
				},
				By(splitCoeff, partsG, partsH, shiftedArgument))
			tapLegs := a.Have(
				"at each site b of Z the leg «tapLeg»(b) of C carries the value of f",
				Statement{
					Binders: "∀b:(num → real).",
					Hypotheses: []string{
						"b ∈ Z",
					},
					Conclusion: "«tapLeg»(b) < C.legs ∧ " +
						"C.site(«tapLeg»(b)) = b ∧ " +
						"(∀x:(num → num). ∀y:(num → num → num). " +
						"    x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(«tapLeg»(b)) = number_label(f(x)))",
				},
				Derive(func(b *Argument) {
					site := b.FixAs[Fun[Nat, Real]]("b")
					inZ := b.Assume()
					tapped := b.Have(
						"C taps f explicitly at b",
						"cone_explicit_tap(K, C, f, b)",
						By(inZ, taps.At(site)))
					b.Show(
						"some leg at b carries the value of f, so the chosen one does",
						By(b.Unfolded(tapped, cone_tap.ConeExplicitTapDef)))
				}))
			controlLegs := a.Have(
				"those legs stand at their sites, before the probe's",
				Statement{
					Binders: "∀b:(num → real).",
					Hypotheses: []string{
						"b ∈ Z",
					},
					Conclusion: "«attach»(g).site(«tapLeg»(b)) = b ∧ " +
						"(∀j:num. j < G.context.legs ⇒ «tapLeg»(b) ≠ C.legs + j)",
				},
				Derive(func(b *Argument) {
					site := b.FixAs[Fun[Nat, Real]]("b")
					inZ := b.Assume()
					leg := b.Conjuncts(
						b.Have(
							"the chosen leg at b is a leg of C standing at b",
							"«tapLeg»(b) < C.legs ∧ C.site(«tapLeg»(b)) = b",
							By(inZ, tapLegs.At(site))),
						"it is a leg of C",
						"standing at b")
					placed := b.Have(
						"the attachment keeps C's legs where they stand",
						"«attach»(g).site(«tapLeg»(b)) = b",
						By(leg[0], leg[1], sameSites))
					before := b.Have(
						"and C's legs come before the probe's",
						"∀j:num. j < G.context.legs ⇒ «tapLeg»(b) ≠ C.legs + j",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							c.Assume()
							c.Show(
								"the chosen leg lies below C.legs",
								ByArith(leg[0]))
						}))
					b.Show(
						"so it stands at b, before the probe's legs",
						By(placed, before))
				}))
			controlRead := a.Have(
				"where the factor is not zero they read the value of f at the old part",
				Statement{
					Binders: "∀x:(num → num). ∀y:(num → num → num). ∀b:(num → real).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
						"b ∈ Z",
						"«cofactor»(x, y) ≠ K.zero",
					},
					Conclusion: "y(«tapLeg»(b)) = number_label(f(«old»(x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					site := b.FixAs[Fun[Nat, Real]]("b")
					given := b.Conjuncts(
						b.Assume(),
						"x is a member of the attachment at g",
						"b is a site of Z",
						"the factor is not zero")
					nonzero := b.Have(
						"so C's coefficient at the old part is not zero",
						"C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ≠ K.zero",
						By(given[2]))
					leg := b.Have(
						"the chosen leg at b is a leg of C, carrying the value of f",
						"«tapLeg»(b) < C.legs ∧ "+
							"(∀x:(num → num). ∀y:(num → num → num). "+
							"    x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(«tapLeg»(b)) = number_label(f(x)))",
						By(given[1], tapLegs.At(site)))
					read := b.Have(
						"so the old part's labels read the value of f there",
						"COND(«tapLeg»(b) < C.legs, y(«tapLeg»(b)), λk:num. 0) = number_label(f(«old»(x)))",
						By(nonzero, GroupPremises(given[0], partsG.At(x)), leg))
					b.Show(
						"a leg of C, where they are y's",
						By(read, leg))
				}))
			codes := a.Have(
				"a number label tells its number",
				"∀c d:num. c ∈ X.carrier ∧ d ∈ X.carrier ∧ number_label(c) = number_label(d) ⇒ c = d",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("c")
					b.FixAs[Nat]("d")
					given := b.Conjuncts(
						b.Assume(),
						"c is a letter",
						"so is d",
						"they have one number label")
					atZero := b.Have(
						"the labels agree at 0",
						"number_label(c, 0) = number_label(d, 0)",
						By(Normalized, given[2]))
					b.Show(
						"where a number label reads its number",
						By(Normalized, atZero, site_tensor.NumberLabelDef))
				}))
			d0, assignment := a.ObtainAs[Fun[Nat, Nat]](
				"the probe has an assignment",
				"∃d₀:(num → num). d₀ ∈ cone_assignments(G.context)",
				By(
					cone_context.ConeAssignmentsFinite.Read(cone_probe.ProbeContextOn.Read(probe)),
					set_basic.MemberNotEmpty))
			finiteZ := a.Have(
				"Z is finite, the sites of a symmetry of the probe's context",
				"finite(Z)",
				By(
					assignment,
					shifts.At(d0),
					cone_restriction.ConeSymmetryDef.At(
						K,
						ν,
						Z,
						a.TermAs[ConeContext[A]]("G.context"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λz:(num → num). probe_add(G, z, d₀)")),
					cone_context.ConeAssignmentsFinite.Read(cone_probe.ProbeContextOn.Read(probe)),
					truncation_restriction.TruncationRestrictionFiniteSites))
			legSites := a.Conjuncts(
				GroupPremises(
					context,
					cone_probe.ProbeContextOn.Read(probe),
					finiteZ,
					inPlane,
					At(cone_context.ContextLegSites, K, ν, C, a.TermAs[ConeContext[A]]("G.context"), Z)),
				"Z with the sites of the legs is finite",
				"it lies in the plane",
				"it holds Z",
				"the sites of C's legs",
				"and those of the probe's legs")
			finiteSites, sitesInPlane, inZ, placedC, placedProbe :=
				legSites[0], legSites[1], legSites[2], legSites[3], legSites[4]
			holds := a.Have(
				"Z lies among them, and so do the sites of all the legs of the attachment",
				"Z ⊆ «sites» ∧ (∀k:num. k < C.legs + G.context.legs ⇒ «attach»(g).site(k) ∈ «sites»)",
				Derive(func(b *Argument) {
					legs := b.Have(
						"so do the sites of the legs of the attachment",
						"∀k:num. k < C.legs + G.context.legs ⇒ «attach»(g).site(k) ∈ «sites»",
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]("k")
							leg := c.Assume()
							c.Cases(c.TermAs[Bool]("k < C.legs"))
							c.When(
								"a leg of C stands at C's site",
								func(d *Argument, old Fact) {
									d.Show(
										"one of C's sites",
										By(old, sameSites, placedC.At(k)))
								})
							c.Otherwise(
								"past them, the leg k - C.legs of the probe",
								func(d *Argument, past Fact) {
									probeLeg := d.Have(
										"k - C.legs is a leg of the probe",
										"k - C.legs < G.context.legs",
										ByArith(leg, past))
									d.Show(
										"one of the probe's sites",
										By(past, probeLeg, sameSites, placedProbe.At(d.TermAs[Nat]("k - C.legs"))))
								})
						}))
					b.Show(
						"both",
						By(inZ, legs))
				}))
			shiftedOffLegs := a.Have(
				"shifted by the letter of f, the probe's body still carries only the label of zero off its legs",
				Statement{
					Binders: "∀x:(num → num). ∀j:num.",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
						"G.context.legs ≤ j",
					},
					Conclusion: "G.context.body(probe_add(G, «argument»(g, x), «port»(f(«old»(x))))).labels(j) = " +
						"{λk:num. 0}",
				},
				By(probeOffLegs, shiftedFormat, membersOf))
			shiftedLegLabels := a.Have(
				"and at the leg C.legs + j the attached body at h carries its labels at j",
				Statement{
					Binders: "∀x:(num → num). ∀j:num.",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
						"j < G.context.legs",
					},
					Conclusion: "«attach»(h).body(x).labels(C.legs + j) = " +
						"G.context.body(probe_add(G, «argument»(g, x), «port»(f(«old»(x))))).labels(j)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					j := b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"x is a member of the attachment at g",
						"j is a leg of the probe")
					sameAtH := b.Have(
						"at h the attached body carries the labels it carries at g",
						"«attach»(h).body(x).labels = «attach»(g).body(x).labels",
						By(given[0], attachedFormatAtH.At(x)))
					shiftedSame := b.Have(
						"and the probe's body shifted by the letter of f those it carries unshifted",
						"G.context.body(probe_add(G, «argument»(g, x), «port»(f(«old»(x))))).labels = "+
							"G.context.body(«argument»(g, x)).labels",
						By(
							GroupPremises(given[0], membersOf.At(x)),
							shiftedFormat.At(
								b.TermAs[Nat]("f(«old»(x))"), b.TermAs[Fun[Nat, Nat]]("«argument»(g, x)"))))
					b.Show(
						"so at the leg C.legs + j it carries the probe's labels at j",
						sameAtH.Rw(),
						shiftedSame.Rw(),
						By(given[0], given[1], legLabels.At(x, j)))
				}))
			formAtG := a.Have(
				"attached at g, the body is of the factor form over the probe's body, on the legs past C's",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
					},
					Conclusion: "site_factor_form(field_ring(K), " +
						"    «attach»(g).body(x), " +
						"    G.context.body(«argument»(g, x)), " +
						"    λj:num. C.legs + j, " +
						"    G.context.legs, " +
						"    «cofactor»(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inP := b.Assume()
					b.Show(
						"the five clauses of the factor form",
						Unfold(index_placement.SiteFactorFormDef),
						By(
							inP,
							membersOf.At(x),
							injective,
							probeOffLegs.At(b.TermAs[Fun[Nat, Nat]]("«argument»(g, x)")),
							legLabels.At(x),
							cofactorReads.At(x),
							factored.At(x)))
				}))
			formAtH := a.Have(
				"and attached at h over the probe's body shifted by the letter of f, with the same factor",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
					},
					Conclusion: "site_factor_form(field_ring(K), " +
						"    «attach»(h).body(x), " +
						"    G.context.body(probe_add(G, «argument»(g, x), «port»(f(«old»(x))))), " +
						"    λj:num. C.legs + j, " +
						"    G.context.legs, " +
						"    «cofactor»(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inP := b.Assume()
					b.Show(
						"the five clauses of the factor form",
						Unfold(index_placement.SiteFactorFormDef),
						By(
							inP,
							injective,
							shiftedOffLegs.At(x),
							shiftedLegLabels.At(x),
							cofactorReads.At(x),
							factored.At(x)))
				}))
			sameOffLegs := a.Have(
				"off the probe's legs the attached body at h carries the labels it carries at g",
				Statement{
					Binders: "∀x:(num → num). ∀k:num.",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»(g))",
						"∀j:num. j < G.context.legs ⇒ k ≠ C.legs + j",
					},
					Conclusion: "«attach»(h).body(x).labels(k) = «attach»(g).body(x).labels(k)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Nat]("k")
					given := b.Assume()
					b.Show(
						"the attached bodies at h and at g carry the same labels everywhere",
						By(given, attachedFormatAtH.At(x)))
				}))
			restricted := a.Have(
				"run on the members whose argument is c, the shifts by the letters lift to the attachments",
				"truncation_restriction(K, "+
					"    ν, "+
					"    «sites», "+
					"    cone_assignments(«attach»(g)), "+
					"    λx:(num → num). «attach»(h).body(x), "+
					"    «attach»(g).site, "+
					"    λx:(num → num). «attach»(g).body(x), "+
					"    «attach»(g).site)",
				By(
					isField,
					oneIntegral,
					finiteX,
					restrictions,
					shiftedFormat,
					membersOf,
					formAtG,
					formAtH,
					attachedFormat,
					probeInField,
					legsPlaced,
					attachedPastLegs,
					sameOffLegs,
					cofactorIn,
					controlLegs,
					controlRead,
					codes,
					finiteSites,
					holds,
					At(
						truncation_restriction.TruncationRestrictionControlled,
						K,
						ν,
						Z,
						a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(G.context)"),
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«attach»(g))"),
						a.TermAs[Set[Nat]]("X.carrier"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). G.context.body(z)"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λc:num. λz:(num → num). G.context.body(probe_add(G, z, «port»(c)))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). «attach»(g).body(x)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). «attach»(h).body(x)"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("G.context.site"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«attach»(g).site"),
						a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«argument»(g)"),
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). f(«old»(x))"),
						a.TermAs[Fun[Nat, Nat]]("λj:num. C.legs + j"),
						a.TermAs[Nat]("G.context.legs"),
						a.TermAs[Nat]("C.legs + G.context.legs"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]]("«cofactor»"),
						a.TermAs[Fun[Fun[Nat, Real], Nat]]("«tapLeg»"),
						a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λc:num. number_label(c)"))))
			a.Show(
				"Z with the sites of the legs lies in the plane, and "+
					"the attachment at h restricts from the one at g there",
				By(sitesInPlane, restricted, sameSites))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			G *Expr[ConeProbe[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			Z *Expr[Set[Fun[Nat, Real]]],
			functional, context, probe, argument, inPlane, shifts, taps Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			groupX := a.Have(
				"X is a group, the port's",
				"group_on(X)",
				By(
					Normalized,
					cone_probe.ProbeHasPort.Read(probe),
					cone_probe.ProbePortGroup.Read(probe),
					cone_probe.ProbeGroupsAbelian.Read(probe),
					abelian_group.GroupOn))
			letters := a.Have(
				"f takes letters of X",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(x) ∈ X.carrier",
				By(argument, cone_probe.ProbeArgumentDef))
			identity := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). X.one")
			atIdentity := a.Have(
				"the constant reading at the identity is a reading",
				"probe_argument(C, X, I, λx:(num → num). X.one)",
				By(groupX, group.OneIn, cone_probe.ProbeArgumentDef, cone_context.ConeTypeDef))
			unmoved := a.Have(
				"the identity times f's letter is f's letter",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ X.mul(X.one, f(x)) = f(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assignment := b.Assume()
					b.Show(
						"X's identity leaves a letter",
						By(
							groupX,
							GroupPremises(assignment, letters.At(x)),
							group.LeftIdentityOn.At(X, b.TermAs[Nat]("f(x)"))))
				}))
			inverses := a.Have(
				"the inverse of a letter is a letter",
				"∀c:num. c ∈ X.carrier ⇒ X.inv(c) ∈ X.carrier",
				Derive(func(b *Argument) {
					c := b.FixAs[Nat]("c")
					letter := b.Assume()
					b.Show(
						"X is a group",
						By(groupX, letter, group.InvIn.At(X, c)))
				}))
			cancelled := a.Have(
				"and f's letter times its inverse is the identity",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ X.mul(f(x), X.inv(f(x))) = X.one",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assignment := b.Assume()
					b.Show(
						"a letter times its inverse",
						By(
							groupX,
							GroupPremises(assignment, letters.At(x)),
							group.RightInverseOn.At(X, b.TermAs[Nat]("f(x)"))))
				}))
			forth := a.Have(
				"the letters of f shift the attachment at the identity to the one at f",
				"«sites» ⊆ vec_plane ∧ "+
					"truncation_restriction(K, "+
					"    ν, "+
					"    «sites», "+
					"    cone_assignments(«attach»(λx:(num → num). X.one)), "+
					"    λx:(num → num). «attach»(f).body(x), "+
					"    «attach»(f).site, "+
					"    λx:(num → num). «attach»(λx:(num → num). X.one).body(x), "+
					"    «attach»(λx:(num → num). X.one).site)",
				By(
					valuation,
					context,
					probe,
					argument,
					atIdentity,
					unmoved,
					inPlane,
					shifts,
					taps,
					At(oneWay, K, ν, X, I, C, G, f, identity, f, a.TermAs[Fun[Nat, Nat]]("λc:num. c"), Z)))
			back := a.Have(
				"and their inverses shift it back",
				"«sites» ⊆ vec_plane ∧ "+
					"truncation_restriction(K, "+
					"    ν, "+
					"    «sites», "+
					"    cone_assignments(«attach»(f)), "+
					"    λx:(num → num). «attach»(λx:(num → num). X.one).body(x), "+
					"    «attach»(λx:(num → num). X.one).site, "+
					"    λx:(num → num). «attach»(f).body(x), "+
					"    «attach»(f).site)",
				By(
					valuation,
					context,
					probe,
					argument,
					atIdentity,
					inverses,
					cancelled,
					inPlane,
					shifts,
					taps,
					At(oneWay, K, ν, X, I, C, G, f, f, identity, a.TermAs[Fun[Nat, Nat]]("λc:num. X.inv(c)"), Z)))
			attachedF := a.Have(
				"attached at f the probe extends C, so the attachment is a context",
				"cone_context_on(K, ν, «attach»(f))",
				By(
					valuation,
					context,
					probe,
					argument,
					cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, G, f),
					cone_context.ConeExtensionContext))
			attachedOne := a.Have(
				"and so is the attachment at the identity",
				"cone_context_on(K, ν, «attach»(λx:(num → num). X.one))",
				By(
					valuation,
					context,
					probe,
					atIdentity,
					cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, G, identity),
					cone_context.ConeExtensionContext))
			atF := cone_probe.AttachClauses(a, cone_probe.ProbeAttachData.At(K, C, G, f))
			atOne := cone_probe.AttachClauses(a, cone_probe.ProbeAttachData.At(K, C, G, identity))
			sameShape := a.Have(
				"the two attachments have the same variables, alphabets and sectors",
				"«attach»(f).arity = «attach»(λx:(num → num). X.one).arity ∧ "+
					"(∀i:num. "+
					"    «attach»(f).alphabet(i) = «attach»(λx:(num → num). X.one).alphabet(i) ∧ "+
					"    «attach»(f).sector(i) = «attach»(λx:(num → num). X.one).sector(i))",
				By(atF.Arity, atF.Alphabet, atF.Sector, atOne.Arity, atOne.Alphabet, atOne.Sector))
			below := a.Have(
				"the value at f is at most the value at the identity",
				"cone_value(K, p, «attach»(f)) ≤ cone_value(K, p, «attach»(λx:(num → num). X.one))",
				By(functional, attachedF, attachedOne, sameShape, forth, cone_restriction.ConeValueRestriction))
			above := a.Have(
				"and the value at the identity at most the value at f",
				"cone_value(K, p, «attach»(λx:(num → num). X.one)) ≤ cone_value(K, p, «attach»(f))",
				By(functional, attachedF, attachedOne, sameShape, back, cone_restriction.ConeValueRestriction))
			a.Show(
				"so they are equal",
				ByArith(below, above))
		})
	}),
})}

// ProbeExplicitTapControls — a probe has a height b such that its reading costs nothing in any
// context tapping the argument explicitly on the vertical axis at least b above the probe's vertical
// shift. Take for b the larger of the two supports, in the directions of the slopes that bound the
// port's sector, of a finite set Z of sites on which the probe's shifts are restrictions
// (ProbeShiftSites). Translated by depth_site(t), the probe shifts on Z
// moved by depth_site(t) (ProbeTranslateShiftSites), and those moved sites lie in the rear cone of the
// sector seen from the tap (SectorRearDrop), so copies of the tap there cost nothing (ProbeTapCopies).
// With the argument tapped at every site the shifts act on, the reading at it has the value of the
// reading at the identity (ProbeExplicitTapShift), which costs nothing (cone_probe.ProbeConstantCost).
var ProbeExplicitTapControls = probeExplicitTapControlsThm{family.Add(registry.ProofEntry{
	Name: "ProbeExplicitTapControls",
	Key:  "prop_57717814ce261e6c",
	Reading: "For a probe there is a height b such that its reading " +
		"costs nothing in any context with an explicit tap of the argument " +
		"on the vertical axis at least b above the probe's vertical shift.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
		},
		Conclusion: "∃b:real. ∀C:cone_context(A). ∀f:((num → num) → num). ∀h t:real. " +
			"    cone_context_on(K, ν, C) ∧ " +
			"    probe_argument(C, X, I, f) ∧ " +
			"    cone_explicit_tap(K, C, f, depth_site(h)) ∧ " +
			"    t + b ≤ h ⇒ " +
			"    probe_cost(K, p, C, probe_translate(F, depth_site(t)), f) = &0",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		functional, probe Fact,
	) {
		Z, sites := a.ObtainAs[Set[Fun[Nat, Real]]](
			"the shifts of the probe are symmetries on one finite set Z of sites of the plane",
			"∃Z:set(num → real). "+
				"    finite(Z) ∧ "+
				"    Z ⊆ vec_plane ∧ "+
				"    (∀d:(num → num). "+
				"        d ∈ cone_assignments(F.context) ⇒ "+
				"        cone_symmetry(K, ν, Z, F.context, λz:(num → num). probe_add(F, z, d)))",
			By(probe, ProbeShiftSites))
		onZ := a.Conjuncts(
			sites,
			"Z is finite",
			"Z lies in the plane",
			"each shift is a symmetry on Z")
		a.Take(a.TermAs[Real](
			"max(plane_support(Z, slope_direction(fst(I))), plane_support(Z, slope_direction(snd(I))))"))
		C := a.FixAs[ConeContext[A]]("C")
		f := a.FixAs[Fun[Fun[Nat, Nat], Nat]]("f")
		h := a.FixAs[Real]("h")
		t := a.FixAs[Real]("t")
		given := a.Conjuncts(
			a.Assume(),
			"C is a context",
			"f is a reading of C",
			"C taps f explicitly at height h",
			"t lies b below h")
		depth := a.TermAs[Fun[Nat, Real]]("depth_site(t)")
		G := a.TermAs[ConeProbe[A]]("probe_translate(F, depth_site(t))")
		inPlane := a.Have(
			"a point of the vertical axis lies in the plane",
			"depth_site(t) ∈ vec_plane",
			By(plane_sector.DepthSiteInPlane))
		translated := a.Have(
			"translated by depth_site(t), the probe is a probe",
			"probe_on(K, ν, X, I, probe_translate(F, depth_site(t)))",
			By(probe, inPlane, At(cone_probe.ProbeTranslateOn, K, ν, X, I, F, depth)))
		movedSites := a.TermAs[Set[Fun[Nat, Real]]](
			"image(λz:(num → real). λk:num. z(k) + depth_site(t)(k), Z)")
		movedShifts := a.Have(
			"its shifts are symmetries on Z moved by depth_site(t)",
			Statement{
				Binders: "∀d:(num → num).",
				Hypotheses: []string{
					"d ∈ cone_assignments(probe_translate(F, depth_site(t)).context)",
				},
				Conclusion: "cone_symmetry(K, " +
					"    ν, " +
					"    image(λz:(num → real). λk:num. z(k) + depth_site(t)(k), Z), " +
					"    probe_translate(F, depth_site(t)).context, " +
					"    λz:(num → num). probe_add(probe_translate(F, depth_site(t)), z, d))",
			},
			By(onZ[2], ProbeTranslateShiftSites))
		movedFinite := a.Have(
			"the moved sites are finitely many",
			"finite(image(λz:(num → real). λk:num. z(k) + depth_site(t)(k), Z))",
			By(onZ[0], finite_set.FiniteImage))
		zero := a.TermAs[Real]("&0")
		two := a.TermAs[Nat]("2")
		movedInPlane := a.Have(
			"and lie in the plane, sites of Z moved by a point of the vertical axis",
			"image(λz:(num → real). λk:num. z(k) + depth_site(t)(k), Z) ⊆ vec_plane",
			Derive(func(b *Argument) {
				pointwise := b.Have(
					"each site of Z moved by depth_site(t) is a point of the plane",
					"∀z:(num → real). z ∈ Z ⇒ (λk:num. z(k) + depth_site(t)(k)) ∈ vec_plane",
					Derive(func(c *Argument) {
						z := c.FixAs[Fun[Nat, Real]]("z")
						inZ := c.Assume()
						zIn := c.Have(
							"z is a point of the plane",
							"z ∈ vec_plane",
							BySets(inZ, onZ[1]))
						vanishes := c.Have(
							"the moved site vanishes from the index two on, where z and depth_site(t) do",
							"∀k:num. 2 ≤ k ⇒ z(k) + depth_site(t)(k) = &0",
							ByArith(
								zIn,
								inPlane,
								euclidean.VecPlaneDef,
								At(vec_space.VecDef, zero, two, z),
								At(vec_space.VecDef, zero, two, depth)))
						c.Show(
							"so it is a point of the plane",
							By(vanishes, euclidean.VecPlaneDef, vec_space.VecDef))
					}))
				b.Show(
					"the image lies in the plane",
					BySets(pointwise))
			}))
		rear := a.Have(
			"each moved site lies in the rear cone of the port's sector, seen from the tap at height h",
			Statement{
				Binders: "∀b:(num → real).",
				Hypotheses: []string{
					"b ∈ image(λz:(num → real). λk:num. z(k) + depth_site(t)(k), Z)",
				},
				Conclusion: "(λk:num. b(k) - depth_site(h)(k)) ∈ sector_rear_cone(I)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("b")
				moved := b.Assume()
				z, from := b.ObtainAs[Fun[Nat, Real]](
					"b is a site z of Z moved by depth_site(t)",
					"∃z:(num → real). z ∈ Z ∧ b = (λk:num. z(k) + depth_site(t)(k))",
					BySets(moved))
				parts := b.Conjuncts(
					from,
					"z is a site of Z",
					"b is z moved by depth_site(t)")
				b.Show(
					"z moved down below the tap lies in the rear cone, t lying b below h",
					parts[1].Rw(),
					By(parts[0], onZ[0], onZ[1], given[3], At(plane_sector.SectorRearDrop, I, Z, z, t, h)))
			}))
		D, copies := a.ObtainAs[ConeContext[A]](
			"copies of the tap at the moved sites cost nothing",
			"∃D:cone_context(A). "+
				"    cone_context_on(K, ν, D) ∧ "+
				"    probe_argument(D, X, I, f) ∧ "+
				"    cone_explicit_tap(K, D, f, depth_site(h)) ∧ "+
				"    (∀b:(num → real). "+
				"        b ∈ image(λz:(num → real). λk:num. z(k) + depth_site(t)(k), Z) ⇒ "+
				"        cone_explicit_tap(K, D, f, b)) ∧ "+
				"    cone_value(K, p, D) = cone_value(K, p, C) ∧ "+
				"    cone_value(K, p, probe_attach(K, D, probe_translate(F, depth_site(t)), f)) = "+
				"    cone_value(K, p, probe_attach(K, C, probe_translate(F, depth_site(t)), f))",
			By(
				functional,
				given[0],
				translated,
				given[1],
				given[2],
				movedFinite,
				movedInPlane,
				rear,
				At(ProbeTapCopies, K, ν, p, X, I, C, G, f, a.TermAs[Fun[Nat, Real]]("depth_site(h)"), movedSites)))
		copied := a.Conjuncts(
			copies,
			"D is a context",
			"f is a reading of D",
			"D taps f at height h",
			"D taps f at every moved site",
			"D has C's value",
			"and so does the probe attached to it at f")
		tapped := a.Have(
			"the reading at f has the value of the reading at the identity in D",
			"cone_value(K, p, probe_attach(K, D, probe_translate(F, depth_site(t)), f)) = "+
				"cone_value(K, p, probe_attach(K, D, probe_translate(F, depth_site(t)), λx:(num → num). X.one))",
			By(
				functional,
				copied[0],
				translated,
				copied[1],
				movedInPlane,
				movedShifts,
				copied[3],
				At(ProbeExplicitTapShift, K, ν, p, X, I, D, G, f, movedSites)))
		identity := a.Have(
			"the identity of X is a letter, X being the port's group",
			"X.one ∈ X.carrier",
			By(
				Normalized,
				cone_probe.ProbeHasPort.Read(translated),
				cone_probe.ProbePortGroup.Read(translated),
				cone_probe.ProbeGroupsAbelian.Read(translated),
				abelian_group.GroupOn,
				group.OneIn))
		constant := a.Have(
			"which costs nothing",
			"cone_value(K, "+
				"    p, "+
				"    probe_attach(K, D, probe_translate(F, depth_site(t)), λx:(num → num). X.one)) - "+
				"cone_value(K, p, D) - "+
				"probe_seed_value(K, p, probe_translate(F, depth_site(t))) = "+
				"&0",
			By(
				functional,
				copied[0],
				translated,
				identity,
				cone_probe.ProbeCostDef,
				At(cone_probe.ProbeConstantCost, K, ν, p, X, I, D, G, a.TermAs[Nat]("X.one"))))
		a.Show(
			"so the reading at f costs nothing in C either",
			Unfold(cone_probe.ProbeCostDef),
			ByArith(copied[4], copied[5], tapped, constant))
	}),
})}

// ProbeLowCostZero — far enough down the vertical axis a probe's reading costs nothing. Below a
// height a a tap of f costs nothing, in C and in every extension of C (ConeLowTapFree), and an
// explicit tap of f at least b above the probe makes the reading free (ProbeExplicitTapControls).
// For t ≤ a − b, tap f at (0, a): the context C₁ so obtained extends C with an explicit tap of f
// and keeps its variables, so f is an argument there and the reading moved by t costs nothing in
// C₁. Tapping costs nothing, in C and in C with the reading attached, and attaching to C₁ is
// tapping the attached context (cone_probe.ProbeAttachTapSwap), so the cost in C is the cost in C₁.
var ProbeLowCostZero = probeLowCostZeroThm{family.Add(registry.ProofEntry{
	Name:    "ProbeLowCostZero",
	Key:     "prop_9a26c3a84183e93a",
	Reading: "Moved far enough down the vertical axis, a probe's reading costs nothing in a context.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "∃a:real. ∀t:real. " +
			"    t ≤ a ⇒ probe_cost(K, p, C, probe_translate(F, depth_site(t)), f) = &0",
		Abbrev: Abbrev{
			// C with one more tap of f, at the point (0, c) of the vertical axis.
			{Name: "tapped", Text: "λc:real. cone_tap(K, C, f, depth_site(c))"},
			// The probe moved by (0, s).
			{Name: "moved", Text: "λs:real. probe_translate(F, depth_site(s))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		functional, context, probe, argument Fact,
	) {
		a, low := arg.UnpackAs[Real](
			GroupPremises(functional, context, At(cone_tap_bound.ConeLowTapFree, K, ν, p, C, f)),
			"a")
		_, controls := arg.UnpackAs[Real](
			GroupPremises(functional, probe, At(ProbeExplicitTapControls, K, ν, p, X, I, F)),
			"b")
		arg.Take(arg.TermAs[Real]("a - b"))
		t := arg.FixAs[Real]("t")
		below := arg.Assume()

		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		depthA := arg.TermAs[Fun[Nat, Real]]("depth_site(a)")
		aOnAxis := At(plane_sector.DepthSiteInPlane, a)
		tappedC := arg.TermAs[ConeContext[A]]("«tapped»(a)")
		movedF := arg.TermAs[ConeProbe[A]]("«moved»(t)")
		tapped := arg.Conjuncts(
			GroupPremises(
				ultrametric_log_abs.LogAbsField.Read(valuation),
				context,
				aOnAxis,
				cone_tap.ConeTapContext.At(K, ν, C, f, depthA)),
			"C₁, C with f tapped at (0, a), extends C",
			"and has an explicit tap of f at (0, a)")
		tappedContext := arg.Have(
			"so C₁ is a context",
			"cone_context_on(K, ν, «tapped»(a))",
			By(tapped[0], cone_context.ConeExtensionContext))
		tappedArgument := arg.Have(
			"a tap adds a leg and no variable, so f, an argument of F in C, is one in C₁",
			"probe_argument(«tapped»(a), X, I, f)",
			By(argument, At(cone_probe.ProbeArgumentTap, K, C, X, I, f, f, depthA)))
		free := arg.Have(
			"in C₁ the reading moved by t costs nothing: the explicit tap at (0, a) stands b above t",
			"probe_cost(K, p, «tapped»(a), «moved»(t), f) = &0",
			ByArith(below, tappedContext, tappedArgument, tapped[1], controls.At(tappedC, f, a, t)))

		movedProbe := arg.Have(
			"the moved probe is a probe",
			"probe_on(K, ν, X, I, «moved»(t))",
			By(
				probe,
				At(plane_sector.DepthSiteInPlane, t),
				At(cone_probe.ProbeTranslateOn, K, ν, X, I, F, arg.TermAs[Fun[Nat, Real]]("depth_site(t)"))))
		attached := arg.TermAs[ConeContext[A]]("probe_attach(K, C, «moved»(t), f)")
		attachedExtension := arg.Have(
			"C with the moved reading attached extends C",
			"cone_extension(K, ν, C, probe_attach(K, C, «moved»(t), f), λi:num. i)",
			By(
				valuation,
				context,
				movedProbe,
				argument,
				cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, movedF, f)))
		lowTaps := arg.Conjuncts(
			GroupPremises(real_order_ring.LessEqRefl.At(a), low.At(a)),
			"tapping f at (0, a) leaves the cone value of C",
			"and that of every extension of C, f read on the old part")
		sameAttached := arg.Have(
			"attaching the moved reading to C₁ is tapping C with the reading attached, which costs nothing",
			"cone_value(K, p, probe_attach(K, «tapped»(a), «moved»(t), f)) = "+
				"cone_value(K, p, probe_attach(K, C, «moved»(t), f))",
			By(
				functional,
				context,
				movedProbe,
				argument,
				aOnAxis,
				At(cone_probe.ProbeAttachTapSwap, K, ν, p, X, I, C, movedF, f, f, depthA),
				attachedExtension,
				lowTaps[1].At(attached, arg.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
		arg.Show(
			"so the reading costs in C what it costs in C₁, nothing",
			ByArith(
				free,
				lowTaps[0],
				sameAttached,
				cone_probe.ProbeCostDef.At(K, p, C, movedF, f),
				cone_probe.ProbeCostDef.At(K, p, tappedC, movedF, f)))
	}),
})}
