package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPositiveListCost compares the truncated totals with their marked labels.
// For each list entry the other retained slots supply a correction at the
// marked depth. On every fiber of that correction the two readings distinguish
// the same assignments, so the lists have equal cost along the ultrafilter.
var RawPositiveListCost = rawPositiveListCostThm{family.Add(registry.ProofEntry{
	Name: "RawPositiveListCost",
	Key:  "prop_fbb7858b4e9b806c",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀q M h z e:real. " +
			"∀n:num. " +
			"∀L j:(num → num). " +
			"∀Q Y R:(num → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀H:(num → prod(num, num) → real). " +
			"∀f:(num → prod(num, num) → D → (num → num) → num). " +
			"∀τ ι:(num → num → num). " +
			"∀x c:(D → num → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"&0 ≤ z",
			"&2 * (q * M) * h ≤ z",
			"&2 * e * (q * M) ≤ &1",
			"∀k:num. " +
				"    k < n ⇒ " +
				"    abelian_group_on(Q(k)) ∧ " +
				"    finite(Q(k).carrier) ∧ " +
				"    abelian_group_on(Y(k)) ∧ " +
				"    finite(Y(k).carrier) ∧ " +
				"    fst(I) < snd(I) ∧ " +
				"    group_homomorphism(Q(k), Y(k), τ(k)) ∧ " +
				"    0 < L(k) ∧ " +
				"    &L(k) ≤ q * M ∧ " +
				"    (∀i:num. i < L(k) ⇒ (-(&i / &L(k)) - e) * z ≤ H(k, (i, 0))) ∧ " +
				"    (∀i:num. i ≤ L(k) ⇒ (&1 / (q * M) - &i / &L(k) - e) * z ≤ H(k, (i, 1))) ∧ " +
				"    (∀v:prod(num, num). v ∈ slot_positions(L(k)) ⇒ «reading»(k, v)) ∧ " +
				"    j(k) < L(k) ∧ " +
				"    abelian_group_on(R(k)) ∧ " +
				"    finite(R(k).carrier) ∧ " +
				"    injective_on(R(k).carrier, ι(k)) ∧ " +
				"    «values»(k) ∈ U ∧ " +
				"    «arguments»(k)",
		},
		Conclusion: "ultra_equal(U, «cost»(Y, x), «cost»(R, c))",
		Abbrev: Abbrev{
			{Name: "rest", Text: "λk:num. " +
				"    delete({v:prod(num, num) | v ∈ slot_positions(L(k)) ∧ fst(v) ≤ j(k)}, (j(k), 0))"},
			{Name: "correction", Text: "λi:D. λk:num. λu:(num → num). " +
				"    module_sum(Y(k).mul, Y(k).one, «rest»(k), λv:prod(num, num). τ(k, f(k, v, i, u)))"},
			{Name: "site", Text: "λk:num. depth_site(h - &j(k) / &L(k) * z)"},
			{Name: "reading", Text: "λk:num. λv:prod(num, num). " +
				"    probe_limit_argument(U, C, λi:D. Q(k), λi:D. I, f(k, v)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Q(k), I, depth_site(H(k, v))), " +
				"        f(k, v))"},
			{Name: "values", Text: "λk:num. " +
				"    {i:D | " +
				"        ∀a:(num → num). " +
				"            a ∈ cone_assignments(C(i)) ⇒ " +
				"            x(i, k, a) = " +
				"            τ(k, " +
				"                module_sum(Q(k).mul, " +
				"                    Q(k).one, " +
				"                    slot_positions(L(k)), " +
				"                    (λv:prod(num, num). f(k, v, i, a)))) ∧ " +
				"            c(i, k, a) ∈ R(k).carrier ∧ " +
				"            τ(k, f(k, (j(k), 0), i, a)) = ι(k, c(i, k, a)) ∧ " +
				"            (∀v:prod(num, num). " +
				"                v ∈ slot_positions(L(k)) ⇒ " +
				"                f(k, v, i, a) ∈ Q(k).carrier ∧ " +
				"                (j(k) < fst(v) ⇒ τ(k, f(k, v, i, a)) = Y(k).one))}"},
			{Name: "cost", Text: "λB:(num → group_ops(num)). λg:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), λk:num. probe_tap(K(i), B(k), I, «site»(k)), g(i), n)"},
			{Name: "fibers", Text: "λk:num. " +
				"    {i:D | " +
				"        fst(I) < snd(I) ∧ " +
				"        abelian_group_on(Y(k)) ∧ " +
				"        finite(Y(k).carrier) ∧ " +
				"        abelian_group_on(R(k)) ∧ " +
				"        finite(R(k).carrier) ∧ " +
				"        «site»(k) ∈ vec_plane ∧ " +
				"        (∀a b:(num → num). " +
				"            a ∈ cone_assignments(C(i)) ∧ " +
				"            b ∈ cone_assignments(C(i)) ∧ " +
				"            «correction»(i, k, a) = «correction»(i, k, b) ⇒ " +
				"            (x(i, k, a) = x(i, k, b) ⇔ c(i, k, a) = c(i, k, b)))}"},
			{Name: "supplied", Text: "λk:num. " +
				"    probe_limit_argument(U, C, λi:D. Y(k), λi:D. I, λi:D. «correction»(i, k)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Y(k), I, «site»(k)), " +
				"        λi:D. «correction»(i, k))"},
			{Name: "arguments", Text: "λk:num. " +
				"    probe_limit_argument(U, C, λi:D. Y(k), λi:D. I, λi:D. x(i, k)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. R(k), λi:D. I, λi:D. c(i, k))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			q, M, h, z, e *Expr[Real],
			n *Expr[Nat],
			L, j *Arrow[Nat, Nat],
			Q, Y, R *Arrow[Nat, GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			H *Arrow[Nat, Fun[Prod[Nat, Nat], Real]],
			f *Arrow[Nat, Fun3[Prod[Nat, Nat], D, Fun[Nat, Nat], Nat]],
			τ, ι *Arrow[Nat, Fun[Nat, Nat]],
			x, c *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			system, context, nonnegative, height, errorBound, entries Fact,
		) {
			readback := a.Have(
				"Each marked label can be read from the total and the supplied correction, and conversely",
				"∀k:num. k < n ⇒ «fibers»(k) ∈ U ∧ «supplied»(k) ∧ «arguments»(k)",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					inList := b.Assume()
					entry := entries.At(k)
					length, degree := L.Apply(k), j.Apply(k)
					source, target := Q.Apply(k), Y.Apply(k)
					slots, truncate := f.Apply(k), τ.Apply(k)
					supplied := b.Have(
						"The retained prefix supplies the correction at the marked depth",
						"«supplied»(k)",
						Derive(func(d *Argument) {
							readings := d.Have(
								"Both kinds of slot have readings at their prescribed depths",
								"∀v:prod(num, num). v ∈ slot_positions(L(k)) ⇒ «reading»(k, v)",
								By(Normalized, inList, entry))
							d.Show(
								"Sum the truncated readings after removing the marked lift",
								By(
									system,
									context,
									nonnegative,
									height,
									errorBound,
									inList,
									entry,
									readings,
									RawCorrectionTap.At(
										U, K, ν, p, C, length, degree, q, M, h, z, e, source, target, I, H.Apply(k), slots, truncate)))
						}))
					total := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. x(i, k)")
					label := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. c(i, k)")
					b.Show(
						"On a large set the total and the label have the same fibers at fixed correction",
						By(
							system,
							inList,
							entry,
							supplied,
							probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
							RawSlotFibers.At(
								U,
								C,
								length,
								degree,
								h,
								z,
								source,
								target,
								I,
								slots,
								truncate,
								R.Apply(k),
								ι.Apply(k),
								total,
								label)))
				}))
			truncations := a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. Y")
			labels := a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. R")
			intervals := a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λk:num. I")
			sites := a.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. «site»")
			corrections := a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«correction»")
			a.Show(
				"Apply list readback with corrections and totals in the same truncation groups",
				By(
					system,
					context,
					readback,
					probe_limit.ProbeLimitListTapReadback.At(
						U, K, ν, p, C, truncations, truncations, labels, intervals, sites, corrections, x, c, n)))
		}),
})}
