package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// TangentConeRays — the tangent cone at a point o of a segment from x to y, looking toward a third point
// w: in the pointed ultralimit H of the dilations of D about o, the segments from o to x, y and w, run at
// unit speed and stopped at their ends, lift to unit-speed rays; the rays toward x and y are opposite,
// each makes a homogeneous chord with the ray toward w, and at the original lengths the lifted
// distances are at most the original ones. Each lifted distance is the limit at 0 of a rescaled
// distance, which Busemann's inequality makes monotone.
var TangentConeRays = tangentConeRaysThm{family.Add(registry.ProofEntry{
	Name: "TangentConeRays",
	Key:  "prop_8a72a90cd9ed7782",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀D:(A → A → real). ∀o x y w:A.",
		Hypotheses: []string{
			"wire_family(W)",
			"∀n:num. ∀f:(num → A). W(n, λi:num. λj:num. D(f(i), f(j)))",
			"∀p q:A. ∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ ∃z:A. D(p, z) = t * D(p, q) ∧ D(z, q) = (&1 - t) * D(p, q)",
			"&0 < D(o, x)",
			"&0 < D(o, y)",
			"&0 < D(o, w)",
			"D(x, y) = D(o, x) + D(o, y)",
		},
		Conclusion: "∃H:(prod(real, num → A) → prod(real, num → A) → real). " +
			"∃a b c:(real → prod(real, num → A)). " +
			"    (∀n:num. ∀f:(num → prod(real, num → A)). W(n, λi:num. λj:num. H(f(i), f(j)))) ∧ " +
			"    (∀p q:prod(real, num → A). ∀t:real. " +
			"        &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        ∃z:prod(real, num → A). H(p, z) = t * H(p, q) ∧ H(z, q) = (&1 - t) * H(p, q)) ∧ " +
			"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(a(s), a(t)) = |s - t|) ∧ " +
			"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(b(s), b(t)) = |s - t|) ∧ " +
			"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(c(s), c(t)) = |s - t|) ∧ " +
			"    (∀k:real. &0 ≤ k ⇒ H(a(k), c(k)) = k * H(a(&1), c(&1))) ∧ " +
			"    (∀k:real. &0 ≤ k ⇒ H(b(k), c(k)) = k * H(b(&1), c(&1))) ∧ " +
			"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(a(s), b(t)) = s + t) ∧ " +
			"    H(c(D(o, w)), a(D(o, x))) ≤ D(w, x) ∧ " +
			"    H(c(D(o, w)), b(D(o, y))) ≤ D(w, y)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A segment from o to x, run at unit speed and stopped at x: u(s) = I(o, x, V(s)) with
			// V(s) = min(s, L)/L the fraction of the length L = D(o, x) covered by time s.
			cappedUnitSegment := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). ∀I:(A → A → real → A). ∀o x:A.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀x y:A. ∀t:real. " +
						"    &0 ≤ t ∧ t ≤ &1 ⇒ D(x, I(x, y, t)) = t * D(x, y) ∧ D(I(x, y, t), y) = (&1 - t) * D(x, y)",
					"&0 < D(o, x)",
				},
				Conclusion: "∃u:(real → A). " +
					"    (∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, D(o, x)) ∧ D(u(s), x) = D(o, x) - min(s, D(o, x))) ∧ " +
					"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, D(o, x)) - min(t, D(o, x))|)",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					I *Expr[Fun3[A, A, Real, A]],
					o, x *Expr[A],
					pseudometric, convex, interpolation, positive Fact,
				) {
					speed := a.Have(
						"I moves at speed D(o, x) along the segment from o to x",
						"∀p q:real. &0 ≤ p ∧ p ≤ q ∧ q ≤ &1 ⇒ D(I(o, x, p), I(o, x, q)) = (q - p) * D(o, x)",
						By(
							pseudometric,
							convex,
							interpolation,
							At(ctx.AtTypeVars(metric_space.BusemannInterpolationLaws, TypeBinder.BindA[A]()), D, I)),
					)
					L, lengthDef := a.LetAs[Real]("L", "D(o, x)")
					_, fractionDef := a.LetAs[Fun[Real, Real]]("V", "λs:real. min(s, L) / L")
					fraction := a.Have(
						"V(s) is a fraction in [0, 1] with V(s)·L = min(s, L)",
						"∀s:real. &0 ≤ s ⇒ &0 ≤ V(s) ∧ V(s) ≤ &1 ∧ V(s) * L = min(s, L)",
						Derive(func(b *Argument) {
							s := b.FixAs[Real]()
							nonneg := b.Assume()
							b.Show(
								"min(s, L) lies in [0, L]",
								ByArith(fractionDef, lengthDef, nonneg, positive, real_sup_inf.RealMinDef.At(s, L)),
							)
						}),
					)
					a.Take(a.TermAs[Fun[Real, A]]("λs:real. I(o, x, V(s))"))
					a.Show(
						"u(s) = I(o, x, V(s)) runs along the segment at unit speed and stops at x",
						SplitConj(
							Case(
								"u(s) lies min(s, L) from o and the rest of L from x",
								Derive(func(b *Argument) {
									s := b.FixAs[Real]()
									nonneg := b.Assume()
									b.Show(
										"I places u(s) a fraction V(s) of the way from o to x",
										ByArith(interpolation.At(o, x, b.TermAs[Real]("V(s)")), fraction.At(s), lengthDef, nonneg),
									)
								}),
							),
							Case(
								"u(s) and u(t) are |min(s, L) − min(t, L)| apart",
								Derive(func(b *Argument) {
									s := b.FixAs[Real]()
									t := b.FixAs[Real]()
									nonneg := b.Assume()
									early := b.TermAs[Real]("V(s)")
									late := b.TermAs[Real]("V(t)")
									swap := b.Have(
										"D is symmetric between u(s) and u(t)",
										"D(I(o, x, V(s)), I(o, x, V(t))) = D(I(o, x, V(t)), I(o, x, V(s)))",
										By(set_basic.InUniv, Read(metric_space.PseudometricDistSym, pseudometric)),
									)
									b.Cases(b.TermAs[Bool]("V(s) ≤ V(t)"))
									b.When(
										"u(s) comes first",
										func(c *Argument, ordered Fact) {
											c.Show(
												"the distance is (V(t) − V(s))·L = min(t, L) − min(s, L)",
												ByArith(
													speed.At(early, late),
													fraction.At(s),
													fraction.At(t),
													lengthDef,
													swap,
													ordered,
													positive,
													nonneg),
											)
										})
									b.Otherwise(
										"u(t) comes first",
										func(c *Argument, reversed Fact) {
											c.Show(
												"the distance is (V(s) − V(t))·L = min(s, L) − min(t, L)",
												ByArith(
													speed.At(late, early),
													fraction.At(s),
													fraction.At(t),
													reversed,
													lengthDef,
													swap,
													positive,
													nonneg),
											)
										})
								}),
							),
						),
					)
				})
			// Two unit-speed rays from o, stopped at L and M: by Busemann's inequality for the
			// segments from o to u(b·s) and v(b·t), the rescaled distance D(u(h·s), v(h·t))/h grows
			// with h while both rays still run.
			rescaledRayDistanceMonotone := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). ∀o:A. ∀u v:(real → A). ∀L M s t a b:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, L)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, L) - min(t, L)|",
					"∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, M)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(v(s), v(t)) = |min(s, M) - min(t, M)|",
					"&0 ≤ s",
					"&0 ≤ t",
					"&0 < a",
					"a ≤ b",
					"b * s ≤ L",
					"b * t ≤ M",
				},
				Conclusion: "D(u(a * s), v(a * t)) / a ≤ D(u(b * s), v(b * t)) / b",
			},
				func(
					arg *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					u, v *Arrow[Real, A],
					L, M *Expr[Real],
					pseudometric, convex, uRadial, uSpeed, vRadial, vSpeed Fact,
					s, t, a, b *Expr[Real],
					sNonneg, tNonneg, aPositive, aAtMostB, bsCapped, btCapped Fact,
				) {
					as := arg.TermAs[Real]("a * s")
					bs := arg.TermAs[Real]("b * s")
					at := arg.TermAs[Real]("a * t")
					bt := arg.TermAs[Real]("b * t")
					ratios := arg.Have(
						"a/b lies in [0, 1], and the times a·s, a·t precede b·s, b·t",
						"&0 < b ∧ &0 ≤ a / b ∧ a / b ≤ &1 ∧ &0 ≤ a * s ∧ a * s ≤ b * s ∧ &0 ≤ a * t ∧ a * t ≤ b * t",
						ByArith(sNonneg, tNonneg, aPositive, aAtMostB),
					)
					firstRay := arg.Have(
						"u(a·s) divides the segment from o to u(b·s) in the ratio a/b",
						"D(o, u(a * s)) = a / b * D(o, u(b * s)) ∧ D(u(a * s), u(b * s)) = (&1 - a / b) * D(o, u(b * s))",
						ByArith(
							uRadial.At(as),
							uRadial.At(bs),
							uSpeed.At(as, bs),
							bsCapped,
							ratios,
							real_sup_inf.RealMinDef.At(as, L),
							real_sup_inf.RealMinDef.At(bs, L)),
					)
					secondRay := arg.Have(
						"and v(a·t) the segment from o to v(b·t)",
						"D(o, v(a * t)) = a / b * D(o, v(b * t)) ∧ D(v(a * t), v(b * t)) = (&1 - a / b) * D(o, v(b * t))",
						ByArith(
							vRadial.At(at),
							vRadial.At(bt),
							vSpeed.At(at, bt),
							btCapped,
							ratios,
							real_sup_inf.RealMinDef.At(at, M),
							real_sup_inf.RealMinDef.At(bt, M)),
					)
					arg.Show(
						"Busemann's inequality for the two segments gives D(u(a·s), v(a·t)) ≤ (a/b)·D(u(b·s), v(b·t))",
						ByArith(
							set_basic.InUniv,
							Read(metric_space.BusemannInequality, convex).At(
								o,
								arg.TermAs[A]("u(b * s)"),
								arg.TermAs[A]("u(a * s)"),
								o,
								arg.TermAs[A]("v(b * t)"),
								arg.TermAs[A]("v(a * t)"),
								arg.TermAs[Real]("a / b")),
							Read(metric_space.PseudometricDistSelf, pseudometric).At(o),
							firstRay,
							secondRay,
							aPositive,
							ratios),
					)
				})
			// The rescaled distance G(h) = D(u(h·s), v(h·t))/h of two capped unit-speed rays has a
			// limit l at 0 from the right, the infimum of its values: G increases and is
			// nonnegative on (0, R] for a scale R below both caps.
			rescaledRayDistanceLimit := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). ∀o:A. ∀u v:(real → A). ∀L M s t:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, L)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, L) - min(t, L)|",
					"∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, M)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(v(s), v(t)) = |min(s, M) - min(t, M)|",
					"&0 < L",
					"&0 < M",
					"&0 ≤ s",
					"&0 ≤ t",
				},
				Conclusion: "∃l:real. " +
					"    (∀h:real. &0 < h ∧ h * s ≤ L ∧ h * t ≤ M ⇒ l ≤ D(u(h * s), v(h * t)) / h) ∧ " +
					"    (∀e:real. " +
					"        &0 < e ⇒ " +
					"        ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |D(u(h * s), v(h * t)) / h - l| < e))",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					u, v *Arrow[Real, A],
					L, M *Expr[Real],
					pseudometric, convex, uRadial, uSpeed, vRadial, vSpeed, lPositive, mPositive Fact,
					s, t *Expr[Real],
					sNonneg, tNonneg Fact,
				) {
					monotone := ctx.AtTypeVars(rescaledRayDistanceMonotone, TypeBinder.BindA[A]())
					R, radiusDef := a.LetAs[Real]("R", "min(L, M) / (&1 + s + t)")
					G, quotientDef := a.LetAs[Fun[Real, Real]]("G", "λh:real. D(u(h * s), v(h * t)) / h")
					small := a.Have(
						"R is a positive scale keeping R·s ≤ L and R·t ≤ M",
						"&0 < R ∧ R * s ≤ L ∧ R * t ≤ M",
						ByArith(radiusDef, lPositive, mPositive, sNonneg, tNonneg, real_sup_inf.RealMinDef.At(L, M)),
					)
					increasing := a.Have(
						"G increases on (0, R]",
						"∀a b:real. &0 < a ∧ a ≤ b ∧ b ≤ R ⇒ G(a) ≤ G(b)",
						Derive(func(b *Argument) {
							lower := b.FixAs[Real]()
							upper := b.FixAs[Real]()
							ordered := b.Assume()
							capped := b.Have(
								"both rays still run at time b",
								"b * s ≤ L ∧ b * t ≤ M",
								ByArith(sNonneg, tNonneg, small, ordered),
							)
							b.Show(
								"the rescaled distance grows with the scale",
								By(
									pseudometric,
									convex,
									uSpeed,
									vSpeed,
									uRadial,
									vRadial,
									quotientDef,
									sNonneg,
									tNonneg,
									capped,
									ordered,
									At(monotone, D, o, u, v, L, M, s, t, lower, upper)),
							)
						}),
					)
					nonneg := a.Have(
						"G is nonnegative on (0, R]",
						"∀h:real. &0 < h ∧ h ≤ R ⇒ &0 ≤ G(h)",
						Derive(func(b *Argument) {
							b.FixAs[Real]()
							inRange := b.Assume()
							b.Show(
								"a distance over a positive scale",
								ByArith(
									set_basic.InUniv,
									Read(metric_space.PseudometricDistNonneg, pseudometric).At(
										b.TermAs[A]("u(h * s)"), b.TermAs[A]("v(h * t)")),
									quotientDef,
									inRange),
							)
						}),
					)
					l, limit := a.ObtainAs[Real](
						"G has a limit l at 0 from the right, the infimum of its values",
						"∃l:real. "+
							"    (∀h:real. &0 < h ∧ h ≤ R ⇒ l ≤ G(h)) ∧ "+
							"    (∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ δ ≤ R ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |G(h) - l| < e))",
						By(increasing, nonneg, small, MonotoneRightLimit.At(G, R)),
					)
					a.Take(l)
					lowerBound := a.Have(
						"l is below the rescaled distance at every scale within the caps",
						"∀h:real. &0 < h ∧ h * s ≤ L ∧ h * t ≤ M ⇒ l ≤ G(h)",
						Derive(func(b *Argument) {
							h := b.FixAs[Real]()
							capped := b.Assume()
							k, kDef := b.LetAs[Real]("k", "min(h, R)")
							kRange := b.Have(
								"k = min(h, R) lies in (0, R] and below h",
								"&0 < k ∧ k ≤ R ∧ k ≤ h",
								ByArith(kDef, small, capped, real_sup_inf.RealMinDef.At(h, R)),
							)
							grows := b.Have(
								"the rescaled distance at k is at most the one at h",
								"D(u(k * s), v(k * t)) / k ≤ D(u(h * s), v(h * t)) / h",
								By(
									pseudometric,
									convex,
									uSpeed,
									vSpeed,
									uRadial,
									vRadial,
									sNonneg,
									tNonneg,
									capped,
									kRange,
									At(monotone, D, o, u, v, L, M, s, t, k, h)),
							)
							b.Show(
								"l ≤ G(k), which is at most the rescaled distance at h",
								By(
									quotientDef,
									grows,
									limit,
									kRange,
									real_construction.LessEqTrans.At(
										l,
										b.TermAs[Real]("D(u(k * s), v(k * t)) / k"),
										b.TermAs[Real]("D(u(h * s), v(h * t)) / h"))),
							)
						}),
					)
					approach := a.Have(
						"and the rescaled distance tends to l",
						"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |G(h) - l| < e)",
						By(limit),
					)
					a.Show(
						"l is the limit sought",
						By(lowerBound, approach),
					)
				})
			// In the pointed ultralimit H of the dilations (n + 1)·D, the lifted points of two rays
			// at s and t are at the limit l of the rescaled distance: at h = 1/(n + 1) the clipping
			// keeps them, and from an n with n·δ > 1 on they are within e of l.
			liftedRayProfile := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). " +
					"∀o:A. " +
					"∀U:set(set(num)). " +
					"∀C:(num → prod(real, num → A) → A). " +
					"∀H:(prod(real, num → A) → prod(real, num → A) → real). " +
					"∀f g:(real → A). " +
					"∀s t l:real.",
				Hypotheses: []string{
					"ultra_on(U)",
					"∀k:num. {i:num | k ≤ i} ∈ U",
					"∀n:num. ∀p:prod(real, num → A). " +
						"    &(n + 1) * D(o, snd(p, n)) ≤ max(&0, fst(p)) ⇒ C(n, p) = snd(p, n)",
					"∀p q:prod(real, num → A). " +
						"    ultra_limit(U, real_topology, λn:num. &(n + 1) * D(C(n, p), C(n, q)), H(p, q))",
					"∀r:real. &0 ≤ r ⇒ D(o, f(r)) ≤ r ∧ D(o, g(r)) ≤ r",
					"&0 ≤ s",
					"&0 ≤ t",
					"∀e:real. " +
						"    &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |D(f(h * s), g(h * t)) / h - l| < e)",
				},
				Conclusion: "H((s, λn:num. f(s / &(n + 1))), (t, λn:num. g(t / &(n + 1)))) = l",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					U *Expr[Set[Set[Nat]]],
					C *Arrow2[Nat, Prod[Real, Fun[Nat, A]], A],
					H *Arrow2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
					f, g *Arrow[Real, A],
					s, t, l *Expr[Real],
					ultra, tails, clipped, limits, radial, sNonneg, tNonneg, slope Fact,
				) {
					zero := a.TermAs[Real]("&0")
					P, firstDef := a.LetAs[Prod[Real, Fun[Nat, A]]]("P", "(s, λn:num. f(s / &(n + 1)))")
					Q, secondDef := a.LetAs[Prod[Real, Fun[Nat, A]]]("Q", "(t, λn:num. g(t / &(n + 1)))")
					firstKept := a.Have(
						"C keeps the points f(s/(n + 1)) of P",
						"∀n:num. C(n, P) = f(s / &(n + 1))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]()
							label := b.Have(
								"P carries the radius s and the points f(s/(n + 1))",
								"fst(P) = s ∧ snd(P, n) = f(s / &(n + 1))",
								By(
									firstDef,
									pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, A]]()),
									pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, A]]())),
							)
							within := b.Have(
								"f(s/(n + 1)) lies within s/(n + 1) of o",
								"&(n + 1) * D(o, snd(P, n)) ≤ max(&0, fst(P))",
								ByArith(
									radial.At(b.TermAs[Real]("s / &(n + 1)")),
									sNonneg,
									label,
									real_sup_inf.RealMaxDef.At(zero, b.TermAs[Real]("fst(P)"))),
							)
							b.Show(
								"so C keeps it",
								By(clipped.At(n, P), within, label),
							)
						}),
					)
					secondKept := a.Have(
						"and the points g(t/(n + 1)) of Q",
						"∀n:num. C(n, Q) = g(t / &(n + 1))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]()
							label := b.Have(
								"Q carries the radius t and the points g(t/(n + 1))",
								"fst(Q) = t ∧ snd(Q, n) = g(t / &(n + 1))",
								By(
									secondDef,
									pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, A]]()),
									pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, A]]())),
							)
							within := b.Have(
								"g(t/(n + 1)) lies within t/(n + 1) of o",
								"&(n + 1) * D(o, snd(Q, n)) ≤ max(&0, fst(Q))",
								ByArith(
									radial.At(b.TermAs[Real]("t / &(n + 1)")),
									tNonneg,
									label,
									real_sup_inf.RealMaxDef.At(zero, b.TermAs[Real]("fst(Q)"))),
							)
							b.Show(
								"so C keeps it",
								By(clipped.At(n, Q), within, label),
							)
						}),
					)
					limit := a.Have(
						"H(P, Q) is the ultralimit of the dilated distances of the kept points",
						"ultra_limit(U, real_topology, λn:num. &(n + 1) * D(C(n, P), C(n, Q)), H(P, Q))",
						By(limits.At(P, Q)),
					)
					approach := a.Have(
						"the dilated distances come within every e > 0 of l on a tail",
						"∀e:real. &0 < e ⇒ {n:num | |&(n + 1) * D(C(n, P), C(n, Q)) - l| < e} ∈ U",
						Derive(func(b *Argument) {
							e := b.FixAs[Real]()
							ePositive := b.Assume()
							δ, near := b.ObtainAs[Real](
								"the rescaled distance is within e of l on some (0, δ]",
								"∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |D(f(h * s), g(h * t)) / h - l| < e)",
								By(slope.At(e), ePositive),
							)
							window := b.Conjuncts(
								near,
								"δ is positive",
								"on (0, δ] the rescaled distance is within e of l")
							k, large := b.ObtainAs[Nat](
								"take k with k·δ > 1",
								"∃k:num. &1 < &k * δ",
								By(window[0], real_archimedean.Archimedean.At(δ, b.TermAs[Real]("&1"))),
							)
							late := b.Have(
								"from k on, the dilated distance of the kept points is within e of l",
								"∀n:num. k ≤ n ⇒ |&(n + 1) * D(C(n, P), C(n, Q)) - l| < e",
								Derive(func(c *Argument) {
									n := c.FixAs[Nat]()
									beyond := c.Assume()
									scale := c.Have(
										"h = 1/(n + 1) lies in (0, δ]",
										"real_of_num(0) < real_of_num(1) / real_of_num(n + 1) ∧ real_of_num(1) / real_of_num(n + 1) ≤ δ",
										ByArith(beyond, window[0], large),
									)
									c.Show(
										"at h = 1/(n + 1) the kept points are f(h·s) and g(h·t)",
										ByArith(window[1].At(c.TermAs[Real]("&1 / &(n + 1)")), scale, firstKept.At(n), secondKept.At(n)),
									)
								}),
							)
							tail := b.Have(
								"so the tail from k lies in the set",
								"{n:num | k ≤ n} ⊆ {n:num | |&(n + 1) * D(C(n, P), C(n, Q)) - l| < e}",
								BySets(late),
							)
							b.Show(
								"which is therefore in U",
								By(ultra, tails.At(k), tail, At(ultrafilter.UltraOnDef.Inst[Nat](), U)),
							)
						}),
					)
					a.Show(
						"an ultralimit is the value approached, so H(P, Q) = l",
						By(
							ultra,
							approach,
							limit,
							At(
								ctx.AtTypeVars(RealUltralimitUnique, TypeBinder.BindI[Nat]()),
								U,
								a.TermAs[Fun[Nat, Real]]("λn:num. &(n + 1) * D(C(n, P), C(n, Q))"),
								a.TermAs[Real]("H(P, Q)"),
								l)),
					)
				})
			// In the tangent cone, the lifted rays of two capped unit-speed rays at s and t are at
			// the limit of the rescaled distance, which lies below every rescaled distance within
			// the caps.
			liftedRayDistanceAndUpperBound := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). " +
					"∀o:A. " +
					"∀u v:(real → A). " +
					"∀L M:real. " +
					"∀U:set(set(num)). " +
					"∀C:(num → prod(real, num → A) → A). " +
					"∀H:(prod(real, num → A) → prod(real, num → A) → real). " +
					"∀s t:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, L)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, L) - min(t, L)|",
					"∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, M)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(v(s), v(t)) = |min(s, M) - min(t, M)|",
					"&0 < L",
					"&0 < M",
					"ultra_on(U)",
					"∀k:num. {i:num | k ≤ i} ∈ U",
					"∀n:num. ∀p:prod(real, num → A). " +
						"    &(n + 1) * D(o, snd(p, n)) ≤ max(&0, fst(p)) ⇒ C(n, p) = snd(p, n)",
					"∀p q:prod(real, num → A). " +
						"    ultra_limit(U, real_topology, λn:num. &(n + 1) * D(C(n, p), C(n, q)), H(p, q))",
					"&0 ≤ s",
					"&0 ≤ t",
				},
				Conclusion: "(∀h:real. " +
					"    &0 < h ∧ h * s ≤ L ∧ h * t ≤ M ⇒ " +
					"    H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1)))) ≤ " +
					"    D(u(h * s), v(h * t)) / h) ∧ " +
					"(∀e:real. " +
					"    &0 < e ⇒ " +
					"    ∃δ:real. " +
					"        &0 < δ ∧ " +
					"        (∀h:real. " +
					"            &0 < h ∧ h ≤ δ ⇒ " +
					"            |D(u(h * s), v(h * t)) / h - " +
					"                H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1))))| < " +
					"            e))",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					u, v *Arrow[Real, A],
					L, M *Expr[Real],
					U *Expr[Set[Set[Nat]]],
					C *Arrow2[Nat, Prod[Real, Fun[Nat, A]], A],
					H *Arrow2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
					pseudometric, convex, uRadial, uSpeed, vRadial, vSpeed, lPositive, mPositive, ultra, tails, clipped, limits Fact,
					s, t *Expr[Real],
					sNonneg, tNonneg Fact,
				) {
					l, profile := a.ObtainAs[Real](
						"the rescaled distance has a limit l at 0 from the right, below its values within the caps",
						"∃l:real. "+
							"    (∀h:real. &0 < h ∧ h * s ≤ L ∧ h * t ≤ M ⇒ l ≤ D(u(h * s), v(h * t)) / h) ∧ "+
							"    (∀e:real. "+
							"        &0 < e ⇒ "+
							"        ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |D(u(h * s), v(h * t)) / h - l| < e))",
						By(
							pseudometric,
							convex,
							uSpeed,
							vSpeed,
							uRadial,
							vRadial,
							lPositive,
							mPositive,
							sNonneg,
							tNonneg,
							At(
								ctx.AtTypeVars(rescaledRayDistanceLimit, TypeBinder.BindA[A]()),
								D,
								o,
								u,
								v,
								L,
								M,
								s,
								t)),
					)
					radial := a.Have(
						"u(r) and v(r) lie within r of o",
						"∀r:real. &0 ≤ r ⇒ D(o, u(r)) ≤ r ∧ D(o, v(r)) ≤ r",
						Derive(func(b *Argument) {
							r := b.FixAs[Real]()
							nonneg := b.Assume()
							b.Show(
								"min(r, L) and min(r, M) are at most r",
								ByArith(
									uRadial.At(r),
									vRadial.At(r),
									nonneg,
									real_sup_inf.RealMinDef.At(r, L),
									real_sup_inf.RealMinDef.At(r, M)),
							)
						}),
					)
					lifted := a.Have(
						"the lifted rays at s and t are at distance l in H",
						"H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1)))) = l",
						By(
							ultra,
							clipped,
							tails,
							limits,
							radial,
							profile,
							sNonneg,
							tNonneg,
							At(ctx.AtTypeVars(liftedRayProfile, TypeBinder.BindA[A]()), D, o, U, C, H, u, v, s, t, l)),
					)
					a.Show(
						"so H at the lifted rays is that limit",
						By(Normalized, lifted, profile),
					)
				})
			// On equal radii the lifted cross distance is homogeneous: the profile at s = t = k is
			// the slope at 0 of q(h) = D(u(h), v(h)) dilated by k, so it is k times the profile at
			// s = t = 1.
			liftedEqualRadiusHomogeneity := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). " +
					"∀o:A. " +
					"∀u v:(real → A). " +
					"∀L M:real. " +
					"∀U:set(set(num)). " +
					"∀C:(num → prod(real, num → A) → A). " +
					"∀H:(prod(real, num → A) → prod(real, num → A) → real). " +
					"∀k:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, L)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, L) - min(t, L)|",
					"∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, M)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(v(s), v(t)) = |min(s, M) - min(t, M)|",
					"&0 < L",
					"&0 < M",
					"ultra_on(U)",
					"∀k:num. {i:num | k ≤ i} ∈ U",
					"∀n:num. ∀p:prod(real, num → A). " +
						"    &(n + 1) * D(o, snd(p, n)) ≤ max(&0, fst(p)) ⇒ C(n, p) = snd(p, n)",
					"∀p q:prod(real, num → A). " +
						"    ultra_limit(U, real_topology, λn:num. &(n + 1) * D(C(n, p), C(n, q)), H(p, q))",
					"&0 ≤ k",
				},
				Conclusion: "H((k, λn:num. u(k / &(n + 1))), (k, λn:num. v(k / &(n + 1)))) = " +
					"k * H((&1, λn:num. u(&1 / &(n + 1))), (&1, λn:num. v(&1 / &(n + 1))))",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					u, v *Arrow[Real, A],
					L, M *Expr[Real],
					U *Expr[Set[Set[Nat]]],
					C *Arrow2[Nat, Prod[Real, Fun[Nat, A]], A],
					H *Arrow2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
					pseudometric, convex, uRadial, uSpeed, vRadial, vSpeed, lPositive, mPositive, ultra, tails, clipped, limits Fact,
					k *Expr[Real],
					kNonneg Fact,
				) {
					zero := a.TermAs[Real]("&0")
					one := a.TermAs[Real]("&1")
					profile := a.Have(
						"at every s, t ≥ 0 the lifted rays are at the limit of the rescaled distance, below its values",
						Statement{
							Binders: "∀s t:real.",
							Hypotheses: []string{
								"&0 ≤ s",
								"&0 ≤ t",
							},
							Conclusion: "(∀h:real. " +
								"    &0 < h ∧ h * s ≤ L ∧ h * t ≤ M ⇒ " +
								"    H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1)))) ≤ " +
								"    D(u(h * s), v(h * t)) / h) ∧ " +
								"(∀e:real. " +
								"    &0 < e ⇒ " +
								"    ∃δ:real. " +
								"        &0 < δ ∧ " +
								"        (∀h:real. " +
								"            &0 < h ∧ h ≤ δ ⇒ " +
								"            |D(u(h * s), v(h * t)) / h - " +
								"                H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1))))| < " +
								"            e))",
						},
						By(
							ultra,
							pseudometric,
							convex,
							limits,
							tails,
							clipped,
							uSpeed,
							vSpeed,
							uRadial,
							vRadial,
							lPositive,
							mPositive,
							At(
								ctx.AtTypeVars(liftedRayDistanceAndUpperBound, TypeBinder.BindA[A]()),
								D,
								o,
								u,
								v,
								L,
								M,
								U,
								C,
								H)),
					)
					c, unitDef := a.LetAs[Real](
						"c", "H((&1, λn:num. u(&1 / &(n + 1))), (&1, λn:num. v(&1 / &(n + 1))))")
					K, scaledDef := a.LetAs[Real]("K", "H((k, λn:num. u(k / &(n + 1))), (k, λn:num. v(k / &(n + 1))))")
					q, crossDef := a.LetAs[Fun[Real, Real]]("q", "λh:real. D(u(h), v(h))")
					F, slopeDef := a.LetAs[Fun[Real, Real]]("F", "λh:real. D(u(h * k), v(h * k)) / h")
					u0 := a.TermAs[A]("u(&0)")
					v0 := a.TermAs[A]("v(&0)")
					start := a.Have(
						"q(0) = 0: both rays start at o",
						"q(&0) = &0",
						ByArith(
							crossDef,
							lPositive,
							mPositive,
							uRadial.At(zero),
							vRadial.At(zero),
							set_basic.InUniv,
							Read(metric_space.PseudometricDistTriangle, pseudometric).At(u0, o, v0),
							Read(metric_space.PseudometricDistSym, pseudometric).At(u0, o),
							Read(metric_space.PseudometricDistNonneg, pseudometric).At(u0, v0),
							real_sup_inf.RealMinDef.At(zero, L),
							real_sup_inf.RealMinDef.At(zero, M)),
					)
					unitSlope := a.Have(
						"q(h)/h tends to c at 0 from the right, the profile at s = t = 1",
						"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |q(h) / h - c| < e)",
						Derive(func(b *Argument) {
							unitNonneg := b.Have(
								"1 is nonnegative",
								"real_of_num(0) ≤ real_of_num(1)",
								ByArith(),
							)
							atOne := b.Have(
								"at s = t = 1 the rescaled distance is q(h)/h",
								"∀h:real. D(u(h * &1), v(h * &1)) / h = q(h) / h",
								b.ForEach(func(h *Expr[Real]) Action { return ByArith(crossDef) }),
							)
							b.Show(
								"by the profile at s = t = 1",
								By(Normalized, profile.At(one, one), atOne, unitDef, unitNonneg),
							)
						}),
					)
					dilatedSlope := a.Have(
						"F(h) tends to K, the profile at s = t = k",
						"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |F(h) - K| < e)",
						By(Normalized, profile.At(k, k), slopeDef, scaledDef, kNonneg),
					)
					scaledSlope := a.Have(
						"q(k·h)/h tends to k·c, the slope dilating with its argument",
						"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |q(k * h) / h - k * c| < e)",
						By(unitSlope, start, kNonneg, At(RightDerivativeDilation, q, k, c)),
					)
					same := a.Have(
						"q(k·h)/h is F(h)",
						"∀h:real. q(k * h) / h = F(h)",
						a.ForEach(func(h *Expr[Real]) Action { return ByArith(slopeDef, crossDef) }),
					)
					towardsScaled := a.Have(
						"so F(h) tends to k·c",
						"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |F(h) - k * c| < e)",
						By(Normalized, same, scaledSlope),
					)
					a.Show(
						"a right limit is unique, so K = k·c",
						By(dilatedSlope, towardsScaled, At(RightLimitUnique, F, K, a.TermAs[Real]("k * c"))),
					)
				})
			// A cross distance D(u(x), v(y)) = F(x, y) homogeneous within the caps lifts to the
			// tangent cone unchanged: the rescaled distance is constantly F(s, t) near 0, so its
			// limit, the lifted cross distance, is F(s, t).
			liftHomogeneousCrossDistance := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). " +
					"∀o:A. " +
					"∀u v:(real → A). " +
					"∀L M:real. " +
					"∀U:set(set(num)). " +
					"∀C:(num → prod(real, num → A) → A). " +
					"∀H:(prod(real, num → A) → prod(real, num → A) → real). " +
					"∀F:(real → real → real). " +
					"∀s t:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, L)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, L) - min(t, L)|",
					"∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, M)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(v(s), v(t)) = |min(s, M) - min(t, M)|",
					"&0 < L",
					"&0 < M",
					"ultra_on(U)",
					"∀k:num. {i:num | k ≤ i} ∈ U",
					"∀n:num. ∀p:prod(real, num → A). " +
						"    &(n + 1) * D(o, snd(p, n)) ≤ max(&0, fst(p)) ⇒ C(n, p) = snd(p, n)",
					"∀p q:prod(real, num → A). " +
						"    ultra_limit(U, real_topology, λn:num. &(n + 1) * D(C(n, p), C(n, q)), H(p, q))",
					"∀x y:real. &0 ≤ x ∧ x ≤ L ∧ &0 ≤ y ∧ y ≤ M ⇒ D(u(x), v(y)) = F(x, y)",
					"∀x y k:real. &0 ≤ x ∧ &0 ≤ y ∧ &0 < k ⇒ F(k * x, k * y) = k * F(x, y)",
					"&0 ≤ s",
					"&0 ≤ t",
				},
				Conclusion: "H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1)))) = F(s, t)",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					u, v *Arrow[Real, A],
					L, M *Expr[Real],
					U *Expr[Set[Set[Nat]]],
					C *Arrow2[Nat, Prod[Real, Fun[Nat, A]], A],
					H *Arrow2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
					F *Arrow2[Real, Real, Real],
					pseudometric, convex, uRadial, uSpeed, vRadial, vSpeed, lPositive, mPositive, ultra, tails, clipped, limits Fact,
					cross, homogeneous Fact,
					s, t *Expr[Real],
					sNonneg, tNonneg Fact,
				) {
					K, liftedDef := a.LetAs[Real]("K", "H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1))))")
					G, quotientDef := a.LetAs[Fun[Real, Real]]("G", "λh:real. D(u(h * s), v(h * t)) / h")
					R, radiusDef := a.LetAs[Real]("R", "min(L, M) / (&1 + s + t)")
					towardsLifted := a.Have(
						"G(h) tends to K, the lifted cross distance",
						"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |G(h) - K| < e)",
						By(
							Normalized,
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							uSpeed,
							vSpeed,
							uRadial,
							vRadial,
							quotientDef,
							liftedDef,
							lPositive,
							mPositive,
							sNonneg,
							tNonneg,
							At(
								ctx.AtTypeVars(liftedRayDistanceAndUpperBound, TypeBinder.BindA[A]()),
								D,
								o,
								u,
								v,
								L,
								M,
								U,
								C,
								H,
								s,
								t)),
					)
					small := a.Have(
						"R is a positive scale keeping R·s ≤ L and R·t ≤ M",
						"&0 < R ∧ R * s ≤ L ∧ R * t ≤ M",
						ByArith(radiusDef, lPositive, mPositive, sNonneg, tNonneg, real_sup_inf.RealMinDef.At(L, M)),
					)
					constant := a.Have(
						"on (0, R], G(h) = F(h·s, h·t)/h = F(s, t)",
						"∀h:real. &0 < h ∧ h ≤ R ⇒ G(h) = F(s, t)",
						Derive(func(b *Argument) {
							h := b.FixAs[Real]()
							inRange := b.Assume()
							capped := b.Have(
								"h·s and h·t lie within the caps",
								"&0 ≤ h * s ∧ h * s ≤ L ∧ &0 ≤ h * t ∧ h * t ≤ M",
								ByArith(sNonneg, tNonneg, inRange, small),
							)
							b.Show(
								"F is homogeneous",
								ByArith(
									cross.At(b.TermAs[Real]("h * s"), b.TermAs[Real]("h * t")),
									homogeneous.At(s, t, h),
									quotientDef,
									sNonneg,
									tNonneg,
									inRange,
									capped),
							)
						}),
					)
					towardsHomogeneous := a.Have(
						"so G(h) tends to F(s, t)",
						"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |G(h) - F(s, t)| < e)",
						Derive(func(b *Argument) {
							b.FixAs[Real]()
							ePositive := b.Assume()
							b.Take(R)
							within := b.Have(
								"on (0, R] G is F(s, t) exactly",
								"∀h:real. &0 < h ∧ h ≤ R ⇒ |G(h) - F(s, t)| < e",
								Derive(func(c *Argument) {
									h := c.FixAs[Real]()
									inRange := c.Assume()
									c.Show(
										"|F(s, t) − F(s, t)| = 0 < e",
										ByArith(constant.At(h), ePositive, inRange),
									)
								}),
							)
							b.Show(
								"R is a radius for every e",
								By(small, within),
							)
						}),
					)
					a.Show(
						"a right limit is unique, so K = F(s, t)",
						By(towardsLifted, towardsHomogeneous, At(RightLimitUnique, G, K, a.TermAs[Real]("F(s, t)"))),
					)
				})
			// When o lies on the segment from x to y, at L from x and M from y, points of the two
			// sides of o at distances s and t from it are s + t apart: the triangle inequality
			// through o and its reverse through x and y pin the distance.
			oppositeOriginalSegments := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). ∀o x y:A. ∀u v:(real → A). ∀L M s t:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"D(x, y) = L + M",
					"∀s:real. &0 ≤ s ∧ s ≤ L ⇒ D(o, u(s)) = s ∧ D(u(s), x) = L - s",
					"∀t:real. &0 ≤ t ∧ t ≤ M ⇒ D(o, v(t)) = t ∧ D(v(t), y) = M - t",
					"&0 ≤ s",
					"s ≤ L",
					"&0 ≤ t",
					"t ≤ M",
				},
				Conclusion: "D(u(s), v(t)) = s + t",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o, x, y *Expr[A],
					u, v *Arrow[Real, A],
					L, M *Expr[Real],
					pseudometric, total, firstSide, secondSide Fact,
					s, t *Expr[Real],
					sNonneg, sAtMostL, tNonneg, tAtMostM Fact,
				) {
					triangle := Read(metric_space.PseudometricDistTriangle, pseudometric)
					symmetric := Read(metric_space.PseudometricDistSym, pseudometric)
					us := a.TermAs[A]("u(s)")
					vt := a.TermAs[A]("v(t)")
					a.Show(
						"D(u(s), v(t)) ≤ s + t through o, and L + M ≤ (L − s) + D(u(s), v(t)) + (M − t) through x and y",
						ByArith(
							firstSide.At(s),
							secondSide.At(t),
							total,
							sNonneg,
							sAtMostL,
							tNonneg,
							tAtMostM,
							set_basic.InUniv,
							triangle.At(us, o, vt),
							symmetric.At(us, o),
							triangle.At(x, us, y),
							symmetric.At(x, us),
							triangle.At(us, vt, y)),
					)
				})
			// A capped unit-speed ray lifts to a unit-speed ray of the tangent cone: within the cap
			// D(u(x), u(y)) = |x − y|, which is homogeneous, so the lifted distance is |s − t|.
			liftedUnitSpeed := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). " +
					"∀o:A. " +
					"∀u:(real → A). " +
					"∀L:real. " +
					"∀U:set(set(num)). " +
					"∀C:(num → prod(real, num → A) → A). " +
					"∀H:(prod(real, num → A) → prod(real, num → A) → real). " +
					"∀s t:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, L)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, L) - min(t, L)|",
					"&0 < L",
					"ultra_on(U)",
					"∀k:num. {i:num | k ≤ i} ∈ U",
					"∀n:num. ∀p:prod(real, num → A). " +
						"    &(n + 1) * D(o, snd(p, n)) ≤ max(&0, fst(p)) ⇒ C(n, p) = snd(p, n)",
					"∀p q:prod(real, num → A). " +
						"    ultra_limit(U, real_topology, λn:num. &(n + 1) * D(C(n, p), C(n, q)), H(p, q))",
					"&0 ≤ s",
					"&0 ≤ t",
				},
				Conclusion: "H((s, λn:num. u(s / &(n + 1))), (t, λn:num. u(t / &(n + 1)))) = |s - t|",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					u *Arrow[Real, A],
					L *Expr[Real],
					U *Expr[Set[Set[Nat]]],
					C *Arrow2[Nat, Prod[Real, Fun[Nat, A]], A],
					H *Arrow2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
					pseudometric, convex, radial, speed, lPositive, ultra, tails, clipped, limits Fact,
					s, t *Expr[Real],
					sNonneg, tNonneg Fact,
				) {
					withinCap := a.Have(
						"within the cap the ray runs at unit speed",
						"∀x y:real. &0 ≤ x ∧ x ≤ L ∧ &0 ≤ y ∧ y ≤ L ⇒ D(u(x), u(y)) = |x - y|",
						Derive(func(b *Argument) {
							x := b.FixAs[Real]()
							y := b.FixAs[Real]()
							inCap := b.Assume()
							b.Show(
								"there min(x, L) = x and min(y, L) = y",
								ByArith(speed.At(x, y), inCap, real_sup_inf.RealMinDef.At(x, L), real_sup_inf.RealMinDef.At(y, L)),
							)
						}),
					)
					homogeneous := a.Have(
						"the distance |x − y| scales with every positive factor",
						"∀x y k:real. &0 ≤ x ∧ &0 ≤ y ∧ &0 < k ⇒ |k * x - k * y| = k * |x - y|",
						Derive(func(b *Argument) {
							b.FixAs[Real]()
							b.FixAs[Real]()
							k := b.FixAs[Real]()
							positive := b.Assume()
							b.Show(
								"|k·x − k·y| = |k|·|x − y|",
								ByArith(positive, real_sgn_abs.AbsMul.At(k, b.TermAs[Real]("x - y"))),
							)
						}),
					)
					a.Show(
						"so the lifted distance is |s − t|, the in-cap distance being homogeneous",
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							homogeneous,
							speed,
							withinCap,
							radial,
							lPositive,
							sNonneg,
							tNonneg,
							At(
								ctx.AtTypeVars(liftHomogeneousCrossDistance, TypeBinder.BindA[A]()),
								D,
								o,
								u,
								u,
								L,
								L,
								U,
								C,
								H,
								a.TermAs[Op[Real]]("λx:real. λy:real. |x - y|"),
								s,
								t)),
					)
				})
			// The lifted rays reach the original endpoints: when u(L) is at distance 0 from x and v(M)
			// from y, the lifted distance at the caps is at most D(x, y), being below the rescaled
			// distance D(u(h·L), v(h·M))/h at h = 1.
			tangentDistanceAtOriginalEndpoints := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). " +
					"∀o:A. " +
					"∀u v:(real → A). " +
					"∀L M:real. " +
					"∀U:set(set(num)). " +
					"∀C:(num → prod(real, num → A) → A). " +
					"∀H:(prod(real, num → A) → prod(real, num → A) → real). " +
					"∀x y:A.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, L)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, L) - min(t, L)|",
					"∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, M)",
					"∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(v(s), v(t)) = |min(s, M) - min(t, M)|",
					"&0 < L",
					"&0 < M",
					"ultra_on(U)",
					"∀k:num. {i:num | k ≤ i} ∈ U",
					"∀n:num. ∀p:prod(real, num → A). " +
						"    &(n + 1) * D(o, snd(p, n)) ≤ max(&0, fst(p)) ⇒ C(n, p) = snd(p, n)",
					"∀p q:prod(real, num → A). " +
						"    ultra_limit(U, real_topology, λn:num. &(n + 1) * D(C(n, p), C(n, q)), H(p, q))",
					"D(u(L), x) = &0",
					"D(v(M), y) = &0",
				},
				Conclusion: "H((L, λn:num. u(L / &(n + 1))), (M, λn:num. v(M / &(n + 1)))) ≤ D(x, y)",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					o *Expr[A],
					u, v *Arrow[Real, A],
					L, M *Expr[Real],
					U *Expr[Set[Set[Nat]]],
					C *Arrow2[Nat, Prod[Real, Fun[Nat, A]], A],
					H *Arrow2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
					x, y *Expr[A],
					pseudometric, convex, uRadial, uSpeed, vRadial, vSpeed, lPositive, mPositive, ultra, tails, clipped, limits Fact,
					uReachesX, vReachesY Fact,
				) {
					uL := a.TermAs[A]("u(L)")
					vM := a.TermAs[A]("v(M)")
					endpoints := a.Have(
						"u(L) and v(M) are no farther apart than x and y, being at distance 0 from them",
						"D(u(L), v(M)) ≤ D(x, y)",
						ByArith(
							set_basic.InUniv,
							uReachesX,
							vReachesY,
							Read(metric_space.PseudometricDistTriangle, pseudometric).At(uL, x, vM),
							Read(metric_space.PseudometricDistTriangle, pseudometric).At(x, y, vM),
							Read(metric_space.PseudometricDistSym, pseudometric).At(y, vM)),
					)
					capsNonneg := a.Have(
						"the caps are nonnegative",
						"&0 ≤ L ∧ &0 ≤ M",
						ByArith(lPositive, mPositive),
					)
					belowRescaled := a.Have(
						"the lifted distance at the caps is below the rescaled distance at every h ≤ 1",
						Statement{
							Binders: "∀h:real.",
							Hypotheses: []string{
								"&0 < h",
								"h * L ≤ L",
								"h * M ≤ M",
							},
							Conclusion: "H((L, λn:num. u(L / &(n + 1))), (M, λn:num. v(M / &(n + 1)))) ≤ " +
								"D(u(h * L), v(h * M)) / h",
						},
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							uSpeed,
							vSpeed,
							uRadial,
							vRadial,
							lPositive,
							mPositive,
							capsNonneg,
							At(
								ctx.AtTypeVars(liftedRayDistanceAndUpperBound, TypeBinder.BindA[A]()),
								D,
								o,
								u,
								v,
								L,
								M,
								U,
								C,
								H,
								L,
								M)),
					)
					a.Show(
						"at h = 1 the rescaled distance is D(u(L), v(M))",
						ByArith(belowRescaled.At(a.TermAs[Real]("&1")), endpoints),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					D *Arrow2[A, A, Real],
					o, x, y, w *Expr[A],
					wire, tables, geodesic, toX, toY, toW, segment Fact,
				) {
					I, interpolation := a.ObtainAs[Fun3[A, A, Real, A]](
						"choose a point I(x, y, t) dividing each segment at each fraction t",
						"∃I:(A → A → real → A). ∀p q:A. ∀t:real. "+
							"    &0 ≤ t ∧ t ≤ &1 ⇒ D(p, I(p, q, t)) = t * D(p, q) ∧ D(I(p, q, t), q) = (&1 - t) * D(p, q)",
						By(geodesic),
					)
					U, cone := a.ObtainAs[Set[Set[Nat]]](
						"take an ultrafilter U containing the tails along which "+
							"the dilations of D about o have a pointed ultralimit H",
						"∃U:set(set(num)). "+
							"    ultra_on(U) ∧ "+
							"    (∀k:num. {i:num | k ≤ i} ∈ U) ∧ "+
							"    (∃C:(num → prod(real, num → A) → A). ∃H:(prod(real, num → A) → prod(real, num → A) → real). "+
							"        (∀h:num. ∀p:prod(real, num → A). "+
							"            &(h + 1) * D(o, snd(p, h)) ≤ max(&0, fst(p)) ⇒ C(h, p) = snd(p, h)) ∧ "+
							"        (∀p q:prod(real, num → A). "+
							"            ultra_limit(U, real_topology, λh:num. &(h + 1) * D(C(h, p), C(h, q)), H(p, q))) ∧ "+
							"        (∀n:num. ∀f:(num → prod(real, num → A)). W(n, λi:num. λj:num. H(f(i), f(j)))) ∧ "+
							"        (∀p q:prod(real, num → A). ∀t:real. "+
							"            &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"            ∃z:prod(real, num → A). H(p, z) = t * H(p, q) ∧ H(z, q) = (&1 - t) * H(p, q)))",
						By(
							wire,
							geodesic,
							tables,
							At(ctx.AtTypeVars(TangentConeUltralimit, TypeBinder.BindA[A]()), W, D, o)),
					)
					coneParts := a.Conjuncts(
						cone,
						"U is an ultrafilter",
						"U contains every tail",
						"the dilations have a pointed ultralimit")
					ultra, tails := coneParts[0], coneParts[1]
					C, H, limit := a.Unpack2As[Fun2[Nat, Prod[Real, Fun[Nat, A]], A], Fun2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real]](
						coneParts[2], "C", "H")
					limitParts := a.Conjuncts(
						limit,
						"C(h, p) keeps the point snd(p, h) of a label within its radius",
						"H(p, q) is the ultralimit of the dilated distances of the kept points",
						"the tables of H belong to W",
						"H is geodesic")
					clipped, limits := limitParts[0], limitParts[1]
					laws := a.Conjuncts(
						GroupPremises(
							wire,
							tables,
							At(ctx.AtTypeVars(AdmissibleBusemannPseudometric, TypeBinder.BindA[A]()), W, D)),
						"D is a pseudometric",
						"D is convex in Busemann's sense")
					pseudometric, convex := laws[0], laws[1]
					lengthX := a.TermAs[Real]("D(o, x)")
					lengthY := a.TermAs[Real]("D(o, y)")
					lengthW := a.TermAs[Real]("D(o, w)")
					u, uSegment := a.ObtainAs[Fun[Real, A]](
						"run the segment from o to x at unit speed, stopped at x",
						"∃u:(real → A). "+
							"    (∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, D(o, x)) ∧ D(u(s), x) = D(o, x) - min(s, D(o, x))) ∧ "+
							"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(u(s), u(t)) = |min(s, D(o, x)) - min(t, D(o, x))|)",
						By(
							pseudometric,
							convex,
							interpolation,
							toX,
							At(ctx.AtTypeVars(cappedUnitSegment, TypeBinder.BindA[A]()), D, I, o, x)),
					)
					v, vSegment := a.ObtainAs[Fun[Real, A]](
						"the segment from o to y likewise",
						"∃v:(real → A). "+
							"    (∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, D(o, y)) ∧ D(v(s), y) = D(o, y) - min(s, D(o, y))) ∧ "+
							"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(v(s), v(t)) = |min(s, D(o, y)) - min(t, D(o, y))|)",
						By(
							pseudometric,
							convex,
							interpolation,
							toY,
							At(ctx.AtTypeVars(cappedUnitSegment, TypeBinder.BindA[A]()), D, I, o, y)),
					)
					j, jSegment := a.ObtainAs[Fun[Real, A]](
						"and the segment from o to w",
						"∃j:(real → A). "+
							"    (∀s:real. &0 ≤ s ⇒ D(o, j(s)) = min(s, D(o, w)) ∧ D(j(s), w) = D(o, w) - min(s, D(o, w))) ∧ "+
							"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ D(j(s), j(t)) = |min(s, D(o, w)) - min(t, D(o, w))|)",
						By(
							pseudometric,
							convex,
							interpolation,
							toW,
							At(ctx.AtTypeVars(cappedUnitSegment, TypeBinder.BindA[A]()), D, I, o, w)),
					)
					uParts := a.Conjuncts(
						uSegment,
						"u(s) is min(s, D(o, x)) from o and the rest of the way from x",
						"u runs at unit speed until it stops")
					vParts := a.Conjuncts(
						vSegment,
						"v(s) is min(s, D(o, y)) from o and the rest of the way from y",
						"v runs at unit speed until it stops")
					jParts := a.Conjuncts(
						jSegment,
						"j(s) is min(s, D(o, w)) from o and the rest of the way from w",
						"j runs at unit speed until it stops")
					uRadius := a.Have(
						"u(s) is min(s, D(o, x)) from o",
						"∀s:real. &0 ≤ s ⇒ D(o, u(s)) = min(s, D(o, x))",
						By(uParts[0]),
					)
					vRadius := a.Have(
						"v(s) is min(s, D(o, y)) from o",
						"∀s:real. &0 ≤ s ⇒ D(o, v(s)) = min(s, D(o, y))",
						By(vParts[0]),
					)
					jRadius := a.Have(
						"j(s) is min(s, D(o, w)) from o",
						"∀s:real. &0 ≤ s ⇒ D(o, j(s)) = min(s, D(o, w))",
						By(jParts[0]),
					)
					liftedU := a.Have(
						"u lifts to a unit-speed ray of the cone",
						Statement{
							Binders: "∀s t:real.",
							Hypotheses: []string{
								"&0 ≤ s",
								"&0 ≤ t",
							},
							Conclusion: "H((s, λn:num. u(s / &(n + 1))), (t, λn:num. u(t / &(n + 1)))) = |s - t|",
						},
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							uParts[1],
							uRadius,
							toX,
							At(ctx.AtTypeVars(liftedUnitSpeed, TypeBinder.BindA[A]()), D, o, u, lengthX, U, C, H)),
					)
					liftedV := a.Have(
						"so does v",
						Statement{
							Binders: "∀s t:real.",
							Hypotheses: []string{
								"&0 ≤ s",
								"&0 ≤ t",
							},
							Conclusion: "H((s, λn:num. v(s / &(n + 1))), (t, λn:num. v(t / &(n + 1)))) = |s - t|",
						},
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							vParts[1],
							vRadius,
							toY,
							At(ctx.AtTypeVars(liftedUnitSpeed, TypeBinder.BindA[A]()), D, o, v, lengthY, U, C, H)),
					)
					liftedJ := a.Have(
						"and so does j",
						Statement{
							Binders: "∀s t:real.",
							Hypotheses: []string{
								"&0 ≤ s",
								"&0 ≤ t",
							},
							Conclusion: "H((s, λn:num. j(s / &(n + 1))), (t, λn:num. j(t / &(n + 1)))) = |s - t|",
						},
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							jParts[1],
							jRadius,
							toW,
							At(ctx.AtTypeVars(liftedUnitSpeed, TypeBinder.BindA[A]()), D, o, j, lengthW, U, C, H)),
					)
					uHomogeneous := a.Have(
						"the lifted chord between u and j grows linearly with the radius",
						Statement{
							Binders: "∀k:real.",
							Hypotheses: []string{
								"&0 ≤ k",
							},
							Conclusion: "H((k, λn:num. u(k / &(n + 1))), (k, λn:num. j(k / &(n + 1)))) = " +
								"k * H((&1, λn:num. u(&1 / &(n + 1))), (&1, λn:num. j(&1 / &(n + 1))))",
						},
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							jParts[1],
							uParts[1],
							jRadius,
							uRadius,
							toW,
							toX,
							At(
								ctx.AtTypeVars(liftedEqualRadiusHomogeneity, TypeBinder.BindA[A]()),
								D,
								o,
								u,
								j,
								lengthX,
								lengthW,
								U,
								C,
								H)),
					)
					vHomogeneous := a.Have(
						"and so does the lifted chord between v and j",
						Statement{
							Binders: "∀k:real.",
							Hypotheses: []string{
								"&0 ≤ k",
							},
							Conclusion: "H((k, λn:num. v(k / &(n + 1))), (k, λn:num. j(k / &(n + 1)))) = " +
								"k * H((&1, λn:num. v(&1 / &(n + 1))), (&1, λn:num. j(&1 / &(n + 1))))",
						},
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							jParts[1],
							vParts[1],
							jRadius,
							vRadius,
							toW,
							toY,
							At(
								ctx.AtTypeVars(liftedEqualRadiusHomogeneity, TypeBinder.BindA[A]()),
								D,
								o,
								v,
								j,
								lengthY,
								lengthW,
								U,
								C,
								H)),
					)
					uExact := a.Have(
						"before its cap, u(s) is s from o and D(o, x) − s from x",
						"∀s:real. &0 ≤ s ∧ s ≤ D(o, x) ⇒ D(o, u(s)) = s ∧ D(u(s), x) = D(o, x) - s",
						Derive(func(b *Argument) {
							s := b.FixAs[Real]()
							inRange := b.Assume()
							b.Show(
								"there min(s, D(o, x)) = s",
								ByArith(uParts[0].At(s), inRange),
							)
						}),
					)
					vExact := a.Have(
						"before its cap, v(s) is s from o and D(o, y) − s from y",
						"∀s:real. &0 ≤ s ∧ s ≤ D(o, y) ⇒ D(o, v(s)) = s ∧ D(v(s), y) = D(o, y) - s",
						Derive(func(b *Argument) {
							s := b.FixAs[Real]()
							inRange := b.Assume()
							b.Show(
								"there min(s, D(o, y)) = s",
								ByArith(vParts[0].At(s), inRange),
							)
						}),
					)
					uReachesX := a.Have(
						"u reaches x at its cap",
						"D(u(D(o, x)), x) = &0",
						ByArith(uParts[0].At(lengthX), toX),
					)
					vReachesY := a.Have(
						"v reaches y at its cap",
						"D(v(D(o, y)), y) = &0",
						ByArith(vParts[0].At(lengthY), toY),
					)
					jReachesW := a.Have(
						"j reaches w at its cap",
						"D(j(D(o, w)), w) = &0",
						ByArith(jParts[0].At(lengthW), toW),
					)
					sumHomogeneous := a.Have(
						"the sum of two radii is homogeneous",
						"∀x y k:real. &0 ≤ x ∧ &0 ≤ y ∧ &0 < k ⇒ k * x + k * y = k * (x + y)",
						ByArith(),
					)
					opposite := a.Have(
						"the segments from o to x and to y run in opposite directions: their points are s + t apart",
						"∀s t:real. &0 ≤ s ∧ s ≤ D(o, x) ∧ &0 ≤ t ∧ t ≤ D(o, y) ⇒ D(u(s), v(t)) = s + t",
						By(
							pseudometric,
							uExact,
							vExact,
							segment,
							At(
								ctx.AtTypeVars(oppositeOriginalSegments, TypeBinder.BindA[A]()),
								D,
								o,
								x,
								y,
								u,
								v,
								lengthX,
								lengthY)),
					)
					liftedOpposite := a.Have(
						"so do the lifted rays of u and v",
						Statement{
							Binders: "∀s t:real.",
							Hypotheses: []string{
								"&0 ≤ s",
								"&0 ≤ t",
							},
							Conclusion: "H((s, λn:num. u(s / &(n + 1))), (t, λn:num. v(t / &(n + 1)))) = s + t",
						},
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							sumHomogeneous,
							uParts[1],
							vParts[1],
							opposite,
							uRadius,
							vRadius,
							toX,
							toY,
							At(
								ctx.AtTypeVars(liftHomogeneousCrossDistance, TypeBinder.BindA[A]()),
								D,
								o,
								u,
								v,
								lengthX,
								lengthY,
								U,
								C,
								H,
								a.TermAs[Op[Real]]("λs:real. λt:real. s + t"))),
					)
					towardX := a.Have(
						"at the original lengths the lifted rays of j and u are at most D(w, x) apart",
						"H((D(o, w), λn:num. j(D(o, w) / &(n + 1))), (D(o, x), λn:num. u(D(o, x) / &(n + 1)))) ≤ D(w, x)",
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							jParts[1],
							uParts[1],
							jRadius,
							uRadius,
							jReachesW,
							uReachesX,
							toW,
							toX,
							At(
								ctx.AtTypeVars(tangentDistanceAtOriginalEndpoints, TypeBinder.BindA[A]()),
								D,
								o,
								j,
								u,
								lengthW,
								lengthX,
								U,
								C,
								H,
								w,
								x)),
					)
					towardY := a.Have(
						"and those of j and v at most D(w, y) apart",
						"H((D(o, w), λn:num. j(D(o, w) / &(n + 1))), (D(o, y), λn:num. v(D(o, y) / &(n + 1)))) ≤ D(w, y)",
						By(
							ultra,
							pseudometric,
							convex,
							clipped,
							tails,
							limits,
							jParts[1],
							vParts[1],
							jRadius,
							vRadius,
							jReachesW,
							vReachesY,
							toW,
							toY,
							At(
								ctx.AtTypeVars(tangentDistanceAtOriginalEndpoints, TypeBinder.BindA[A]()),
								D,
								o,
								j,
								v,
								lengthW,
								lengthY,
								U,
								C,
								H,
								w,
								y)),
					)
					a.Take(H)
					a.Take(a.TermAs[Fun[Real, Prod[Real, Fun[Nat, A]]]]("λs:real. (s, λn:num. u(s / &(n + 1)))"))
					a.Take(a.TermAs[Fun[Real, Prod[Real, Fun[Nat, A]]]]("λs:real. (s, λn:num. v(s / &(n + 1)))"))
					a.Take(a.TermAs[Fun[Real, Prod[Real, Fun[Nat, A]]]]("λs:real. (s, λn:num. j(s / &(n + 1)))"))
					a.Show(
						"H with the lifted rays of u, v and j",
						By(
							limitParts[2],
							limitParts[3],
							liftedJ,
							liftedU,
							liftedOpposite,
							liftedV,
							uHomogeneous,
							vHomogeneous,
							towardX,
							towardY),
					)
				})
		}),
})}

// AdmissibleQuadrantSector — two unit-speed rays u and v whose chords grow linearly, D(u(r), v(r)) = r·L,
// span an admissible sector on the quadrant: the point F(a, b) of the chord at radius a + b, b·L from u and
// a·L from v, gives the distance K(a, b, c, e) = D(F(a, b), F(c, e)), whose tables are tables of D; it is
// a pseudometric that scales along rays and contracts under dilations, F following affine interpolation
// of its coordinates by Busemann's inequality, and its axes are the two rays.
var AdmissibleQuadrantSector = admissibleQuadrantSectorThm{family.Add(registry.ProofEntry{
	Name: "AdmissibleQuadrantSector",
	Key:  "prop_a805755913185179",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). " +
			"∀D:(A → A → real). " +
			"∀I:(A → A → real → A). " +
			"∀u v:(real → A). " +
			"∀L:real.",
		Hypotheses: []string{
			"wire_family(W)",
			"∀n:num. ∀f:(num → A). W(n, λi:num. λj:num. D(f(i), f(j)))",
			"∀x y:A. ∀t:real. " +
				"    &0 ≤ t ∧ t ≤ &1 ⇒ D(x, I(x, y, t)) = t * D(x, y) ∧ D(I(x, y, t), y) = (&1 - t) * D(x, y)",
			"∀a b:real. &0 ≤ a ∧ &0 ≤ b ⇒ D(u(a), u(b)) = |a - b| ∧ D(v(a), v(b)) = |a - b|",
			"∀r:real. &0 ≤ r ⇒ D(u(r), v(r)) = r * L",
		},
		Conclusion: "∃K:(real → real → real → real → real). " +
			"    (∀n:num. ∀p q:(num → real). " +
			"        (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ " +
			"        W(n, λi:num. λj:num. K(p(i), q(i), p(j), q(j)))) ∧ " +
			"    (∀a b c e:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ " +
			"        &0 ≤ K(a, b, c, e) ∧ K(a, b, c, e) = K(c, e, a, b)) ∧ " +
			"    (∀a b c e p q:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ " +
			"        K(a, b, p, q) ≤ K(a, b, c, e) + K(c, e, p, q)) ∧ " +
			"    (∀a b c e t:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        K(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * K(a, b, c, e)) ∧ " +
			"    (∀a b c e x y t:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ x ∧ &0 ≤ y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        K((&1 - t) * x + t * a, " +
			"            (&1 - t) * y + t * b, " +
			"            (&1 - t) * x + t * c, " +
			"            (&1 - t) * y + t * e) ≤ " +
			"        t * K(a, b, c, e)) ∧ " +
			"    (∀a b:real. &0 ≤ a ∧ &0 ≤ b ⇒ K(&0, b, a, &0) = D(v(b), u(a))) ∧ " +
			"    K(&0, &0, &1, &0) = &1 ∧ " +
			"    K(&0, &0, &0, &1) = &1",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A unit-speed ray carries affine interpolation of its parameters to division of the
			// segment: m = (1 − t)·a + t·b is t·|a − b| from a and (1 − t)·|a − b| from b.
			unitRayAffineInterpolation := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). ∀u:(real → A). ∀a b t:real.",
				Hypotheses: []string{
					"∀a b:real. &0 ≤ a ∧ &0 ≤ b ⇒ D(u(a), u(b)) = |a - b|",
					"&0 ≤ a",
					"&0 ≤ b",
					"&0 ≤ t",
					"t ≤ &1",
				},
				Conclusion: "D(u(a), u((&1 - t) * a + t * b)) = t * D(u(a), u(b)) ∧ " +
					"D(u((&1 - t) * a + t * b), u(b)) = (&1 - t) * D(u(a), u(b))",
			},
				func(
					arg *Argument,
					D *Arrow2[A, A, Real],
					u *Arrow[Real, A],
					speed Fact,
					a, b, t *Expr[Real],
					aNonneg, bNonneg, tNonneg, tAtMostOne Fact,
				) {
					m := arg.TermAs[Real]("(&1 - t) * a + t * b")
					arg.Show(
						"|a − m| = t·|a − b| and |m − b| = (1 − t)·|a − b|",
						ByArith(speed.At(a, b), speed.At(a, m), speed.At(m, b), aNonneg, bNonneg, tNonneg, tAtMostOne),
					)
				})
			// Two nonnegative coordinates a and b are the shares of a + b at some fraction t ∈ [0, 1]:
			// t = b/(a + b), or any t when both vanish.
			chordFraction := ctx.Lemma(Statement{
				Binders: "∀a b:real.",
				Hypotheses: []string{
					"&0 ≤ a",
					"&0 ≤ b",
				},
				Conclusion: "∃t:real. &0 ≤ t ∧ t ≤ &1 ∧ t * (a + b) = b ∧ (&1 - t) * (a + b) = a",
			},
				func(arg *Argument, a, b *Expr[Real], aNonneg, bNonneg Fact) {
					arg.Cases(arg.TermAs[Bool]("a + b = &0"))
					arg.When(
						"when a + b = 0 both coordinates vanish and t = 0 serves",
						func(c *Argument, vanishing Fact) {
							c.Take(c.TermAs[Real]("&0"))
							c.Show(
								"a = b = 0",
								ByArith(vanishing, aNonneg, bNonneg),
							)
						})
					arg.Otherwise(
						"otherwise a + b > 0 and t = b/(a + b)",
						func(c *Argument, positive Fact) {
							c.Take(c.TermAs[Real]("b / (a + b)"))
							c.Show(
								"b/(a + b) lies in [0, 1], and its complement is a/(a + b)",
								ByArith(positive, aNonneg, bNonneg),
							)
						})
				})
			// The chord points F(a, b) — on the chord between u(a + b) and v(a + b), b·L from u and a·L
			// from v — follow affine interpolation of their coordinates: Busemann's inequality bounds
			// the distances from the interpolant Z of F(a, b) and F(c, e) to the two rays, the chord
			// through Z leaves no slack, and Z and F((1 − t)·(a, b) + t·(c, e)) divide one chord at
			// one fraction.
			chordsPreserveAffineInterpolation := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). " +
					"∀I:(A → A → real → A). " +
					"∀u v:(real → A). " +
					"∀F:(real → real → A). " +
					"∀L a b c e t:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"busemann_convex(𝕌, D)",
					"∀x y:A. ∀t:real. " +
						"    &0 ≤ t ∧ t ≤ &1 ⇒ D(x, I(x, y, t)) = t * D(x, y) ∧ D(I(x, y, t), y) = (&1 - t) * D(x, y)",
					"∀a b:real. &0 ≤ a ∧ &0 ≤ b ⇒ D(u(a), u(b)) = |a - b| ∧ D(v(a), v(b)) = |a - b|",
					"∀a b:real. " +
						"    &0 ≤ a ∧ &0 ≤ b ⇒ " +
						"    D(u(a + b), v(a + b)) = (a + b) * L ∧ " +
						"    D(u(a + b), F(a, b)) = b * L ∧ " +
						"    D(F(a, b), v(a + b)) = a * L",
					"&0 ≤ a",
					"&0 ≤ b",
					"&0 ≤ c",
					"&0 ≤ e",
					"&0 ≤ t",
					"t ≤ &1",
				},
				Conclusion: "D(I(F(a, b), F(c, e), t), F((&1 - t) * a + t * c, (&1 - t) * b + t * e)) = &0",
			},
				func(
					arg *Argument,
					D *Arrow2[A, A, Real],
					I *Expr[Fun3[A, A, Real, A]],
					u, v *Arrow[Real, A],
					F *Arrow2[Real, Real, A],
					L, a, b, c, e, t *Expr[Real],
					pseudometric, convex, interpolation, speeds, chords, aNonneg, bNonneg, cNonneg, eNonneg, tNonneg, tAtMostOne Fact,
				) {
					P, pDef := arg.LetAs[A]("P", "F(a, b)")
					Q, qDef := arg.LetAs[A]("Q", "F(c, e)")
					Z, zDef := arg.LetAs[A]("Z", "I(P, Q, t)")
					p, pCoordinate := arg.LetAs[Real]("p", "(&1 - t) * a + t * c")
					q, qCoordinate := arg.LetAs[Real]("q", "(&1 - t) * b + t * e")
					_, mDef := arg.LetAs[Real]("M", "p + q")
					R, rDef := arg.LetAs[Real]("R", "a + b")
					S, sDef := arg.LetAs[Real]("S", "c + e")
					weights := arg.Have(
						"p, q and the radii R = a + b, S = c + e are nonnegative, and M = (1 − t)·R + t·S",
						"&0 ≤ p ∧ &0 ≤ q ∧ &0 ≤ R ∧ &0 ≤ S ∧ M = (&1 - t) * R + t * S",
						ByArith(
							mDef,
							rDef,
							sDef,
							pCoordinate,
							qCoordinate,
							aNonneg,
							bNonneg,
							cNonneg,
							eNonneg,
							tNonneg,
							tAtMostOne),
					)
					firstChord := arg.Have(
						"P is b·L from u(R) and a·L from v(R)",
						"D(u(R), P) = b * L ∧ D(P, v(R)) = a * L",
						ByArith(chords.At(a, b), pDef, rDef, weights, aNonneg, bNonneg),
					)
					secondChord := arg.Have(
						"Q is e·L from u(S) and c·L from v(S)",
						"D(u(S), Q) = e * L ∧ D(Q, v(S)) = c * L",
						ByArith(chords.At(c, e), qDef, sDef, weights, cNonneg, eNonneg),
					)
					interpolatedChord := arg.Have(
						"F(p, q) is q·L from u(M) and p·L from v(M), which are M·L apart",
						"D(u(M), F(p, q)) = q * L ∧ D(F(p, q), v(M)) = p * L ∧ D(u(M), v(M)) = M * L",
						ByArith(chords.At(p, q), mDef, weights),
					)
					firstRay := arg.Have(
						"u(M) divides the segment from u(R) to u(S) at t",
						"D(u(R), u(M)) = t * D(u(R), u(S)) ∧ D(u(M), u(S)) = (&1 - t) * D(u(R), u(S))",
						By(
							Normalized,
							speeds,
							weights,
							tNonneg,
							tAtMostOne,
							At(ctx.AtTypeVars(unitRayAffineInterpolation, TypeBinder.BindA[A]()), D, u, R, S, t)),
					)
					secondRay := arg.Have(
						"v(M) divides the segment from v(R) to v(S) at t",
						"D(v(R), v(M)) = t * D(v(R), v(S)) ∧ D(v(M), v(S)) = (&1 - t) * D(v(R), v(S))",
						By(
							Normalized,
							speeds,
							weights,
							tNonneg,
							tAtMostOne,
							At(ctx.AtTypeVars(unitRayAffineInterpolation, TypeBinder.BindA[A]()), D, v, R, S, t)),
					)
					busemann := Read(metric_space.BusemannInequality, convex)
					onSegment := arg.Have(
						"Z divides the segment from P to Q at t",
						"D(P, Z) = t * D(P, Q) ∧ D(Z, Q) = (&1 - t) * D(P, Q)",
						By(Normalized, interpolation.At(P, Q, t), zDef, tNonneg, tAtMostOne),
					)
					uR := arg.TermAs[A]("u(R)")
					uS := arg.TermAs[A]("u(S)")
					uM := arg.TermAs[A]("u(M)")
					vR := arg.TermAs[A]("v(R)")
					vS := arg.TermAs[A]("v(S)")
					vM := arg.TermAs[A]("v(M)")
					chordPoint := arg.TermAs[A]("F(p, q)")
					towardsU := arg.Have(
						"by Busemann's inequality for the segments u(R)u(S) and PQ, Z is within q·L of u(M)",
						"D(u(M), Z) ≤ q * L",
						ByArith(
							set_basic.InUniv,
							busemann.At(uR, uS, uM, P, Q, Z, t),
							Scaled(L, qCoordinate),
							onSegment,
							firstChord,
							firstRay,
							secondChord,
							tNonneg,
							tAtMostOne),
					)
					towardsV := arg.Have(
						"and by Busemann's inequality for PQ and v(R)v(S), within p·L of v(M)",
						"D(Z, v(M)) ≤ p * L",
						ByArith(
							set_basic.InUniv,
							busemann.At(P, Q, Z, vR, vS, vM, t),
							Scaled(L, pCoordinate),
							onSegment,
							firstChord,
							secondChord,
							secondRay,
							tNonneg,
							tAtMostOne),
					)
					chordLength := arg.Have(
						"the chord from u(M) to v(M) has length (p + q)·L",
						"D(u(M), v(M)) = (p + q) * L",
						ByArith(mDef, interpolatedChord),
					)
					tight := arg.Have(
						"the triangle through Z leaves no slack, so both bounds are equalities",
						"D(u(M), Z) = q * L ∧ D(Z, v(M)) = p * L",
						ByArith(
							set_basic.InUniv,
							Read(metric_space.PseudometricDistTriangle, pseudometric).At(uM, Z, vM),
							chordLength,
							towardsV,
							towardsU),
					)
					r, fraction := arg.ObtainAs[Real](
						"take the fraction r of p + q that q is",
						"∃r:real. &0 ≤ r ∧ r ≤ &1 ∧ r * (p + q) = q ∧ (&1 - r) * (p + q) = p",
						By(weights, At(chordFraction, p, q)),
					)
					share := arg.Conjuncts(
						fraction,
						"r is nonnegative",
						"r is at most 1",
						"q is the share r of p + q",
						"p is the share 1 − r of p + q")
					onChord := arg.Have(
						"so Z and F(p, q) both divide the chord from u(M) to v(M) at r",
						"r * D(u(M), v(M)) = q * L ∧ (&1 - r) * D(u(M), v(M)) = p * L",
						ByArith(chordLength, Scaled(L, share[2]), Scaled(L, share[3])),
					)
					arg.Show(
						"Busemann's inequality for the chord and itself puts Z and F(p, q) at distance 0",
						ByArith(
							set_basic.InUniv,
							busemann.At(uM, vM, Z, uM, vM, chordPoint, r),
							Read(metric_space.PseudometricDistSelf, pseudometric).At(uM),
							Read(metric_space.PseudometricDistSelf, pseudometric).At(vM),
							Read(metric_space.PseudometricDistNonneg, pseudometric).At(Z, chordPoint),
							tight,
							onChord,
							interpolatedChord,
							share[0],
							share[1]),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					D *Arrow2[A, A, Real],
					I *Expr[Fun3[A, A, Real, A]],
					u, v *Arrow[Real, A],
					L *Expr[Real],
					wire, tables, interpolation, speeds, chordLengths Fact,
				) {
					zero := arg.TermAs[Real]("&0")
					one := arg.TermAs[Real]("&1")
					chordPoint := arg.Have(
						"every pair of nonnegative coordinates (a, b) has a point "+
							"on the chord at radius a + b, b·L from u and a·L from v",
						Statement{
							Binders: "∀a b:real.",
							Hypotheses: []string{
								"&0 ≤ a",
								"&0 ≤ b",
							},
							Conclusion: "∃P:A. " +
								"    D(u(a + b), v(a + b)) = (a + b) * L ∧ D(u(a + b), P) = b * L ∧ D(P, v(a + b)) = a * L",
						},
						Derive(func(b *Argument) {
							first := b.FixAs[Real]()
							second := b.FixAs[Real]()
							signs := b.Assume()
							r, fraction := b.ObtainAs[Real](
								"take the fraction r of a + b that b is",
								"∃r:real. &0 ≤ r ∧ r ≤ &1 ∧ r * (a + b) = b ∧ (&1 - r) * (a + b) = a",
								By(signs, At(chordFraction, first, second)),
							)
							share := b.Conjuncts(
								fraction,
								"r is nonnegative",
								"r is at most 1",
								"b is the share r of a + b",
								"a is the share 1 − r of a + b")
							ends := b.TermAs[A]("u(a + b)")
							otherEnd := b.TermAs[A]("v(a + b)")
							b.Take(b.TermAs[A]("I(u(a + b), v(a + b), r)"))
							length := b.Have(
								"the chord at radius a + b has length (a + b)·L",
								"D(u(a + b), v(a + b)) = (a + b) * L",
								ByArith(chordLengths.At(b.TermAs[Real]("a + b")), signs),
							)
							divides := b.Have(
								"I(u(a + b), v(a + b), r) divides that chord at r",
								"D(u(a + b), I(u(a + b), v(a + b), r)) = r * D(u(a + b), v(a + b)) ∧ "+
									"D(I(u(a + b), v(a + b), r), v(a + b)) = (&1 - r) * D(u(a + b), v(a + b))",
								By(interpolation.At(ends, otherEnd, r), fraction),
							)
							b.Show(
								"so it is r·(a + b)·L = b·L from u(a + b) and (1 − r)·(a + b)·L = a·L from v(a + b)",
								ByArith(length, divides, Scaled(L, share[2]), Scaled(L, share[3])),
							)
						}),
					)
					F, chords := arg.ObtainAs[Fun2[Real, Real, A]](
						"choose such a point F(a, b) for every (a, b)",
						"∃F:(real → real → A). ∀a b:real. "+
							"    &0 ≤ a ∧ &0 ≤ b ⇒ "+
							"    D(u(a + b), v(a + b)) = (a + b) * L ∧ "+
							"    D(u(a + b), F(a, b)) = b * L ∧ "+
							"    D(F(a, b), v(a + b)) = a * L",
						By(chordPoint),
					)
					laws := arg.Conjuncts(
						GroupPremises(
							wire,
							tables,
							At(ctx.AtTypeVars(AdmissibleBusemannPseudometric, TypeBinder.BindA[A]()), W, D)),
						"D is a pseudometric",
						"D is convex in Busemann's sense")
					pseudometric, convex := laws[0], laws[1]
					self := Read(metric_space.PseudometricDistSelf, pseudometric)
					along := arg.Conjuncts(
						GroupPremises(
							pseudometric,
							convex,
							interpolation,
							At(ctx.AtTypeVars(metric_space.BusemannInterpolationLaws, TypeBinder.BindA[A]()), D, I)),
						"I moves at unit fractional speed",
						"I obeys Busemann's inequality",
						"points at distance 0 have the same distances")
					affine := arg.Have(
						"the chord points follow affine interpolation of their coordinates, up to distance 0",
						Statement{
							Binders: "∀a b c e t:real.",
							Hypotheses: []string{
								"&0 ≤ a",
								"&0 ≤ b",
								"&0 ≤ c",
								"&0 ≤ e",
								"&0 ≤ t",
								"t ≤ &1",
							},
							Conclusion: "D(I(F(a, b), F(c, e), t), F((&1 - t) * a + t * c, (&1 - t) * b + t * e)) = &0",
						},
						By(
							pseudometric,
							convex,
							interpolation,
							speeds,
							chords,
							At(ctx.AtTypeVars(chordsPreserveAffineInterpolation, TypeBinder.BindA[A]()), D, I, u, v, F, L)),
					)
					axes := arg.Have(
						"the axes of the quadrant are the two rays, up to distance 0",
						"∀a:real. &0 ≤ a ⇒ D(F(a, &0), u(a)) = &0 ∧ D(F(&0, a), v(a)) = &0",
						Derive(func(b *Argument) {
							radius := b.FixAs[Real]()
							nonneg := b.Assume()
							onAxis := b.TermAs[A]("F(a, &0)")
							b.Show(
								"F(a, 0) is 0·L from u(a), and F(0, a) is 0·L from v(a)",
								ByArith(
									chords.At(radius, zero),
									chords.At(zero, radius),
									set_basic.InUniv,
									Read(metric_space.PseudometricDistSym, pseudometric).At(onAxis, b.TermAs[A]("u(a)")),
									nonneg),
							)
						}),
					)
					arg.Take(arg.Term("λa:real. λb:real. λc:real. λe:real. D(F(a, b), F(c, e))"))
					arg.Show(
						"K(a, b, c, e) = D(F(a, b), F(c, e)) is such a sector",
						SplitConjAll(
							Case(
								"its tables are the tables of D at the chord points",
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]()
									b.FixAs[Fun[Nat, Real]]()
									b.FixAs[Fun[Nat, Real]]()
									b.Assume()
									b.Show(
										"the table of D at the points F(p(i), q(i))",
										By(tables.At(n, b.TermAs[Fun[Nat, A]]("λi:num. F(p(i), q(i))"))),
									)
								}),
							),
							Case(
								"K is nonnegative and symmetric, D being a pseudometric",
								Derive(func(b *Argument) {
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.Assume()
									first := b.TermAs[A]("F(a, b)")
									b.Show(
										"D is nonnegative and symmetric at F(a, b) and F(c, e)",
										By(
											set_basic.InUniv,
											Read(metric_space.PseudometricDistNonneg, pseudometric).At(first, b.TermAs[A]("F(c, e)")),
											Read(metric_space.PseudometricDistSym, pseudometric).At(first, b.TermAs[A]("F(c, e)"))),
									)
								}),
							),
							Case(
								"K obeys the triangle inequality",
								Derive(func(b *Argument) {
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.FixAs[Real]()
									b.Assume()
									b.Show(
										"D obeys it through F(c, e)",
										By(
											set_basic.InUniv,
											Read(metric_space.PseudometricDistTriangle, pseudometric).At(
												b.TermAs[A]("F(a, b)"), b.TermAs[A]("F(c, e)"), b.TermAs[A]("F(p, q)"))),
									)
								}),
							),
							Case(
								"K scales along rays: the interpolant of two chord "+
									"points is the chord point of the interpolated coordinates",
								Derive(func(b *Argument) {
									first := b.FixAs[Real]()
									second := b.FixAs[Real]()
									third := b.FixAs[Real]()
									fourth := b.FixAs[Real]()
									t := b.FixAs[Real]()
									signs := b.Assume()
									start := b.TermAs[A]("F(a, b)")
									end := b.TermAs[A]("F(c, e)")
									b.Show(
										"D(F(a, b), I(F(a, b), F(c, e), t)) = t·D(F(a, b), F(c, e))",
										By(
											along[2].At(
												start,
												start,
												b.TermAs[A]("I(F(a, b), F(c, e), t)"),
												b.TermAs[A]("F((&1 - t) * a + t * c, (&1 - t) * b + t * e)")),
											set_basic.InUniv,
											self.At(start),
											affine.At(first, second, third, fourth, t),
											interpolation.At(start, end, t),
											signs),
									)
								}),
							),
							Case(
								"K contracts under dilations toward (x, y), I obeying Busemann's inequality",
								Derive(func(b *Argument) {
									first := b.FixAs[Real]()
									second := b.FixAs[Real]()
									third := b.FixAs[Real]()
									fourth := b.FixAs[Real]()
									x := b.FixAs[Real]()
									y := b.FixAs[Real]()
									t := b.FixAs[Real]()
									signs := b.Assume()
									centre := b.TermAs[A]("F(x, y)")
									b.Show(
										"D(I(F(x, y), F(a, b), t), I(F(x, y), F(c, e), t)) ≤ t·D(F(a, b), F(c, e))",
										ByArith(
											along[2].At(
												b.TermAs[A]("I(F(x, y), F(a, b), t)"),
												b.TermAs[A]("F((&1 - t) * x + t * a, (&1 - t) * y + t * b)"),
												b.TermAs[A]("I(F(x, y), F(c, e), t)"),
												b.TermAs[A]("F((&1 - t) * x + t * c, (&1 - t) * y + t * e)")),
											affine.At(x, y, first, second, t),
											affine.At(x, y, third, fourth, t),
											set_basic.InUniv,
											self.At(centre),
											along[1].At(centre, b.TermAs[A]("F(a, b)"), centre, b.TermAs[A]("F(c, e)"), t),
											signs),
									)
								}),
							),
							Case(
								"its axes are the two rays",
								Derive(func(b *Argument) {
									first := b.FixAs[Real]()
									second := b.FixAs[Real]()
									signs := b.Assume()
									b.Show(
										"F(a, 0) and F(0, b) are at distance 0 from u(a) and v(b)",
										By(
											axes.At(first),
											axes.At(second),
											along[2].At(
												b.TermAs[A]("F(&0, b)"),
												b.TermAs[A]("v(b)"),
												b.TermAs[A]("F(a, &0)"),
												b.TermAs[A]("u(a)")),
											signs),
									)
								}),
							),
							Case(
								"K is 1 from the origin to (1, 0), u running at unit speed",
								ByArith(
									axes.At(zero),
									axes.At(one),
									along[2].At(
										arg.TermAs[A]("F(&0, &0)"),
										arg.TermAs[A]("u(&0)"),
										arg.TermAs[A]("F(&1, &0)"),
										arg.TermAs[A]("u(&1)")),
									speeds.At(zero, one)),
							),
							Case(
								"and from the origin to (0, 1), v running at unit speed",
								ByArith(
									axes.At(zero),
									axes.At(one),
									along[2].At(
										arg.TermAs[A]("F(&0, &0)"),
										arg.TermAs[A]("v(&0)"),
										arg.TermAs[A]("F(&0, &1)"),
										arg.TermAs[A]("v(&1)")),
									speeds.At(zero, one)),
							),
						),
					)
				})
		}),
})}

// SegmentTangentSectors — at a point o of a segment from x to y, looking toward w, an admissible geodesic
// pseudometric has two tangent sectors: admissible distances K and J on the quadrant with unit axes, the
// sectors the tangent cone's rays toward x and w and toward y and w span; the rays toward x and y being
// opposite, K and J reach at least 2 together between their first axes, and at the original lengths
// they are at most the original sides.
var SegmentTangentSectors = segmentTangentSectorsThm{family.Add(registry.ProofEntry{
	Name: "SegmentTangentSectors",
	Key:  "prop_3614b00f575fc8e4",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀G:(A → A → real). ∀o x y w:A.",
		Hypotheses: []string{
			"wire_family(W)",
			"∀n:num. ∀f:(num → A). W(n, λi:num. λj:num. G(f(i), f(j)))",
			"∀p q:A. ∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ ∃z:A. G(p, z) = t * G(p, q) ∧ G(z, q) = (&1 - t) * G(p, q)",
			"&0 < G(o, x)",
			"&0 < G(o, y)",
			"&0 < G(o, w)",
			"G(x, y) = G(o, x) + G(o, y)",
		},
		Conclusion: "∃D E:(real → real → real → real → real). " +
			"    (∀n:num. ∀p q:(num → real). " +
			"        (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ " +
			"        W(n, λi:num. λj:num. D(p(i), q(i), p(j), q(j)))) ∧ " +
			"    (∀a b c e:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ " +
			"        &0 ≤ D(a, b, c, e) ∧ D(a, b, c, e) = D(c, e, a, b)) ∧ " +
			"    (∀a b c e p q:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ " +
			"        D(a, b, p, q) ≤ D(a, b, c, e) + D(c, e, p, q)) ∧ " +
			"    (∀a b c e t:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)) ∧ " +
			"    (∀a b c e p q t:real. " +
			"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        D((&1 - t) * p + t * a, " +
			"            (&1 - t) * q + t * b, " +
			"            (&1 - t) * p + t * c, " +
			"            (&1 - t) * q + t * e) ≤ " +
			"        t * D(a, b, c, e)) ∧ " +
			"    ((∀n:num. ∀p q:(num → real). " +
			"            (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ " +
			"            W(n, λi:num. λj:num. E(p(i), q(i), p(j), q(j)))) ∧ " +
			"        (∀a b c e:real. " +
			"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ " +
			"            &0 ≤ E(a, b, c, e) ∧ E(a, b, c, e) = E(c, e, a, b)) ∧ " +
			"        (∀a b c e p q:real. " +
			"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ " +
			"            E(a, b, p, q) ≤ E(a, b, c, e) + E(c, e, p, q)) ∧ " +
			"        (∀a b c e t:real. " +
			"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"            E(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * E(a, b, c, e)) ∧ " +
			"        (∀a b c e p q t:real. " +
			"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"            E((&1 - t) * p + t * a, " +
			"                (&1 - t) * q + t * b, " +
			"                (&1 - t) * p + t * c, " +
			"                (&1 - t) * q + t * e) ≤ " +
			"            t * E(a, b, c, e))) ∧ " +
			"    D(&0, &0, &1, &0) = &1 ∧ " +
			"    D(&0, &0, &0, &1) = &1 ∧ " +
			"    E(&0, &0, &1, &0) = &1 ∧ " +
			"    E(&0, &0, &0, &1) = &1 ∧ " +
			"    (∀h:real. &0 < h ⇒ &2 ≤ D(&0, h, &1, &0) + E(&0, h, &1, &0)) ∧ " +
			"    D(&0, G(o, w), G(o, x), &0) ≤ G(w, x) ∧ " +
			"    E(&0, G(o, w), G(o, y), &0) ≤ G(w, y)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					G *Arrow2[A, A, Real],
					o, x, y, w *Expr[A],
					wire, tables, geodesic, toX, toY, toW, segment Fact,
				) {
					H, towardX, towardY, towardW, rays := arg.Obtain4As[
						Fun2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
						Fun[Real, Prod[Real, Fun[Nat, A]]],
						Fun[Real, Prod[Real, Fun[Nat, A]]],
						Fun[Real, Prod[Real, Fun[Nat, A]]]](
						"take the tangent cone H at o with its unit rays rayX, rayY and rayW toward x, y and w",
						"∃H:(prod(real, num → A) → prod(real, num → A) → real). "+
							"∃rayX rayY rayW:(real → prod(real, num → A)). "+
							"    (∀n:num. ∀f:(num → prod(real, num → A)). W(n, λi:num. λj:num. H(f(i), f(j)))) ∧ "+
							"    (∀p q:prod(real, num → A). ∀t:real. "+
							"        &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        ∃z:prod(real, num → A). H(p, z) = t * H(p, q) ∧ H(z, q) = (&1 - t) * H(p, q)) ∧ "+
							"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(rayX(s), rayX(t)) = |s - t|) ∧ "+
							"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(rayY(s), rayY(t)) = |s - t|) ∧ "+
							"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(rayW(s), rayW(t)) = |s - t|) ∧ "+
							"    (∀k:real. &0 ≤ k ⇒ H(rayX(k), rayW(k)) = k * H(rayX(&1), rayW(&1))) ∧ "+
							"    (∀k:real. &0 ≤ k ⇒ H(rayY(k), rayW(k)) = k * H(rayY(&1), rayW(&1))) ∧ "+
							"    (∀s t:real. &0 ≤ s ∧ &0 ≤ t ⇒ H(rayX(s), rayY(t)) = s + t) ∧ "+
							"    H(rayW(G(o, w)), rayX(G(o, x))) ≤ G(w, x) ∧ "+
							"    H(rayW(G(o, w)), rayY(G(o, y))) ≤ G(w, y)",
						By(
							wire,
							tables,
							geodesic,
							toX,
							toY,
							toW,
							segment,
							At(ctx.AtTypeVars(TangentConeRays, TypeBinder.BindA[A]()), W, G, o, x, y, w)),
					)
					cone := arg.Conjuncts(
						rays,
						"the tables of H belong to W",
						"H is geodesic",
						"the ray toward x runs at unit speed",
						"the ray toward y runs at unit speed",
						"the ray toward w runs at unit speed",
						"the chord between the rays toward x and w grows linearly",
						"the chord between the rays toward y and w grows linearly",
						"the rays toward x and y are opposite",
						"at the original lengths the rays toward w and x are at most G(w, x) apart",
						"and those toward w and y at most G(w, y)")
					I, interpolation := arg.ObtainAs[Fun3[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real, Prod[Real, Fun[Nat, A]]]](
						"choose a point I(p, q, t) of the cone dividing each segment at each fraction t",
						"∃I:(prod(real, num → A) → prod(real, num → A) → real → prod(real, num → A)). "+
							"∀p q:prod(real, num → A). "+
							"∀t:real. "+
							"    &0 ≤ t ∧ t ≤ &1 ⇒ H(p, I(p, q, t)) = t * H(p, q) ∧ H(I(p, q, t), q) = (&1 - t) * H(p, q)",
						By(cone[1]),
					)
					pseudometric := arg.Have(
						"H is a pseudometric, its tables belonging to W",
						"pseudometric(𝕌, H)",
						By(
							wire,
							cone[0],
							At(
								ctx.AtTypeVars(AdmissibleBusemannPseudometric, TypeBinder.BindA[Prod[Real, Fun[Nat, A]]]()), W, H)),
					)
					K, first := arg.ObtainAs[Fun[Real, Fun3[Real, Real, Real, Real]]](
						"the rays toward x and w span an admissible sector K",
						"∃K:(real → real → real → real → real). "+
							"    (∀n:num. ∀p q:(num → real). "+
							"        (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ "+
							"        W(n, λi:num. λj:num. K(p(i), q(i), p(j), q(j)))) ∧ "+
							"    (∀a b c e:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ "+
							"        &0 ≤ K(a, b, c, e) ∧ K(a, b, c, e) = K(c, e, a, b)) ∧ "+
							"    (∀a b c e p q:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ "+
							"        K(a, b, p, q) ≤ K(a, b, c, e) + K(c, e, p, q)) ∧ "+
							"    (∀a b c e t:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        K(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * K(a, b, c, e)) ∧ "+
							"    (∀a b c e x y t:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ x ∧ &0 ≤ y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        K((&1 - t) * x + t * a, "+
							"            (&1 - t) * y + t * b, "+
							"            (&1 - t) * x + t * c, "+
							"            (&1 - t) * y + t * e) ≤ "+
							"        t * K(a, b, c, e)) ∧ "+
							"    (∀a b:real. &0 ≤ a ∧ &0 ≤ b ⇒ K(&0, b, a, &0) = H(rayW(b), rayX(a))) ∧ "+
							"    K(&0, &0, &1, &0) = &1 ∧ "+
							"    K(&0, &0, &0, &1) = &1",
						By(
							wire,
							cone[0],
							interpolation,
							cone[2],
							cone[4],
							cone[5],
							At(
								ctx.AtTypeVars(AdmissibleQuadrantSector, TypeBinder.BindA[Prod[Real, Fun[Nat, A]]]()),
								W,
								H,
								I,
								towardX,
								towardW,
								arg.TermAs[Real]("H(rayX(&1), rayW(&1))"))),
					)
					kParts := arg.Conjuncts(
						first,
						"the tables of K belong to W",
						"K is nonnegative and symmetric",
						"K obeys the triangle inequality",
						"K scales along rays",
						"K contracts under dilations",
						"the axes of K are the rays toward w and x",
						"K is 1 from the origin to (1, 0)",
						"K is 1 from the origin to (0, 1)")
					J, second := arg.ObtainAs[Fun[Real, Fun3[Real, Real, Real, Real]]](
						"and the rays toward y and w span an admissible sector J",
						"∃J:(real → real → real → real → real). "+
							"    (∀n:num. ∀p q:(num → real). "+
							"        (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ "+
							"        W(n, λi:num. λj:num. J(p(i), q(i), p(j), q(j)))) ∧ "+
							"    (∀a b c e:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ "+
							"        &0 ≤ J(a, b, c, e) ∧ J(a, b, c, e) = J(c, e, a, b)) ∧ "+
							"    (∀a b c e p q:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ "+
							"        J(a, b, p, q) ≤ J(a, b, c, e) + J(c, e, p, q)) ∧ "+
							"    (∀a b c e t:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        J(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * J(a, b, c, e)) ∧ "+
							"    (∀a b c e x y t:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ x ∧ &0 ≤ y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        J((&1 - t) * x + t * a, "+
							"            (&1 - t) * y + t * b, "+
							"            (&1 - t) * x + t * c, "+
							"            (&1 - t) * y + t * e) ≤ "+
							"        t * J(a, b, c, e)) ∧ "+
							"    (∀a b:real. &0 ≤ a ∧ &0 ≤ b ⇒ J(&0, b, a, &0) = H(rayW(b), rayY(a))) ∧ "+
							"    J(&0, &0, &1, &0) = &1 ∧ "+
							"    J(&0, &0, &0, &1) = &1",
						By(
							wire,
							cone[0],
							interpolation,
							cone[3],
							cone[4],
							cone[6],
							At(
								ctx.AtTypeVars(AdmissibleQuadrantSector, TypeBinder.BindA[Prod[Real, Fun[Nat, A]]]()),
								W,
								H,
								I,
								towardY,
								towardW,
								arg.TermAs[Real]("H(rayY(&1), rayW(&1))"))),
					)
					jParts := arg.Conjuncts(
						second,
						"the tables of J belong to W",
						"J is nonnegative and symmetric",
						"J obeys the triangle inequality",
						"J scales along rays",
						"J contracts under dilations",
						"the axes of J are the rays toward w and y",
						"J is 1 from the origin to (1, 0)",
						"J is 1 from the origin to (0, 1)")
					radialLength := arg.TermAs[Real]("G(o, w)")
					firstSide := arg.Have(
						"at the original lengths K is at most G(w, x), its axes being the rays toward w and x",
						"K(&0, G(o, w), G(o, x), &0) ≤ G(w, x)",
						ByArith(kParts[5].At(arg.TermAs[Real]("G(o, x)"), radialLength), cone[8], toX, toW),
					)
					secondSide := arg.Have(
						"and J is at most G(w, y), its axes being the rays toward w and y",
						"J(&0, G(o, w), G(o, y), &0) ≤ G(w, y)",
						ByArith(jParts[5].At(arg.TermAs[Real]("G(o, y)"), radialLength), cone[9], toY, toW),
					)
					opposite := arg.Have(
						"the first axes of K and J reach at least 2 together, the rays toward x and y being opposite",
						"∀h:real. &0 < h ⇒ &2 ≤ K(&0, h, &1, &0) + J(&0, h, &1, &0)",
						Derive(func(b *Argument) {
							h := b.FixAs[Real]()
							positive := b.Assume()
							one := b.TermAs[Real]("&1")
							onX := b.TermAs[Prod[Real, Fun[Nat, A]]]("rayX(&1)")
							onW := b.TermAs[Prod[Real, Fun[Nat, A]]]("rayW(h)")
							onY := b.TermAs[Prod[Real, Fun[Nat, A]]]("rayY(&1)")
							b.Show(
								"H(rayX(1), rayY(1)) = 2 is at most H(rayX(1), rayW(h)) + H(rayW(h), rayY(1))",
								ByArith(
									set_basic.InUniv,
									Read(metric_space.PseudometricDistTriangle, pseudometric).At(onX, onW, onY),
									Read(metric_space.PseudometricDistSym, pseudometric).At(onX, onW),
									cone[7].At(one, one),
									kParts[5].At(one, h),
									jParts[5].At(one, h),
									positive),
							)
						}),
					)
					arg.Take(K)
					arg.Take(J)
					arg.Show(
						"K and J are the two sectors",
						By(
							jParts[0],
							kParts[0],
							jParts[4],
							kParts[4],
							jParts[2],
							kParts[2],
							jParts[3],
							kParts[3],
							jParts[1],
							kParts[1],
							opposite,
							jParts[7],
							jParts[6],
							kParts[7],
							kParts[6],
							secondSide,
							firstSide),
					)
				})
		}),
})}
