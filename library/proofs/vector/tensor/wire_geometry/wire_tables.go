package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// AdmissibleTableAgreement — whether a table belongs to a wire family depends only on its
// entries below the size: a table agreeing with an admissible one there is within every
// e > 0 of it, and the family is closed under approximation.
var AdmissibleTableAgreement = admissibleTableAgreementThm{family.Add(registry.ProofEntry{
	Name: "AdmissibleTableAgreement",
	Key:  "prop_b0a5bfac96a819b7",
	Build: family.Theorem(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀n:num. ∀d E:(num → num → real).",
		Hypotheses: []string{
			"wire_family(W)",
			"W(n, d)",
			"∀i j:num. i < n ∧ j < n ⇒ E(i, j) = d(i, j)",
		},
		Conclusion: "W(n, E)",
	}, func(
		a *Argument,
		W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
		n *Expr[Nat],
		d, E *Arrow2[Nat, Nat, Real],
		wire, admissible, agree Fact,
	) {
		approximants := a.Have(
			"d itself is an admissible table within every e > 0 of E",
			Statement{
				Binders: "∀e:real.",
				Hypotheses: []string{
					"&0 < e",
				},
				Conclusion: "∃D:(num → num → real). W(n, D) ∧ (∀i j:num. i < n ∧ j < n ⇒ |E(i, j) - D(i, j)| < e)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Real]()
				positive := b.Assume()
				b.Take(d)
				nearEntries := b.Have(
					"below n the entries of E and d agree",
					"∀i j:num. i < n ∧ j < n ⇒ |E(i, j) - d(i, j)| < e",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]()
						j := c.FixAs[Nat]()
						below := c.Assume()
						c.Show(
							"the difference of equal entries is 0 < e",
							ByArith(agree.At(i, j), positive, below),
						)
					}),
				)
				b.Show(
					"d is admissible and close to E",
					By(admissible, nearEntries),
				)
			}),
		)
		laws := a.Conjuncts(
			a.Unfolded(wire, WireFamilyDef),
			"admissible tables carry the metric and extension laws",
			"the family is closed under approximation")
		a.Show(
			"the family is closed under approximation, so E is admissible",
			By(laws[1].At(n, E), approximants),
		)
	}),
})}

// AdmissibleUltralimit — a bounded family of distance functions whose finite tables are
// admissible on a set of an ultrafilter has an admissible ultralimit: each entry converges,
// a bounded real family having an ultralimit, and the limit tables are admissible since the
// family is closed under approximation.
var AdmissibleUltralimit = admissibleUltralimitThm{family.Add(registry.ProofEntry{
	Name: "AdmissibleUltralimit",
	Key:  "prop_51757cbc4147b501",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀U:set(set(I)). ∀X:(I → A → A → real).",
		Hypotheses: []string{
			"wire_family(W)",
			"ultra_on(U)",
			"∀x y:A. ∃a b:real. ∀i:I. X(i, x, y) ∈ ⟦a, b⟧",
			"∀n:num. ∀f:(num → A). {i:I | W(n, λj:num. λk:num. X(i, f(j), f(k)))} ∈ U",
		},
		Conclusion: "∃D:(A → A → real). " +
			"    (∀x y:A. ultra_limit(U, real_topology, λi:I. X(i, x, y), D(x, y))) ∧ " +
			"    (∀n:num. ∀f:(num → A). W(n, λj:num. λk:num. D(f(j), f(k))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A table approached entrywise, on sets of an ultrafilter, by tables that are
			// admissible on a set of it is admissible.
			coordinateLimit := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀U:set(set(I)). " +
					"∀n:num. " +
					"∀d:(num → num → real). " +
					"∀F:(I → num → num → real).",
				Hypotheses: []string{
					"wire_family(W)",
					"ultra_on(U)",
					"{k:I | W(n, F(k))} ∈ U",
					"∀i j:num. ∀e:real. i < n ∧ j < n ∧ &0 < e ⇒ {k:I | |d(i, j) - F(k, i, j)| < e} ∈ U",
				},
				Conclusion: "W(n, d)",
			},
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					U Term,
					n *Expr[Nat],
					d *Arrow2[Nat, Nat, Real],
					F Term,
					wire, ultra, admissible, near Fact,
				) {
					approximants := a.Have(
						"within every e > 0 of d below n lies an admissible table",
						Statement{
							Binders: "∀e:real.",
							Hypotheses: []string{
								"&0 < e",
							},
							Conclusion: "∃E:(num → num → real). W(n, E) ∧ (∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - E(i, j)| < e)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Real]()
							positive := b.Assume()
							indices := b.Have(
								"the indices below n are finitely many",
								"finite({j:num | j < n})",
								By(num_segment.FiniteBelowStrict.At(n)),
							)
							rows := b.Have(
								"for each row i < n, the tables within e of d along the row form a set of U",
								"∀i:num. i < n ⇒ {k:I | ∀j:num. j < n ⇒ |d(i, j) - F(k, i, j)| < e} ∈ U",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]()
									row := c.Assume()
									entries := c.Have(
										"each entry of the row is within e on a set of U",
										"∀j:num. j ∈ {j:num | j < n} ⇒ {k:I | |d(i, j) - F(k, i, j)| < e} ∈ U",
										BySets(near.At(i), row, positive),
									)
									c.Show(
										"finitely many sets of U meet in a set of U",
										BySets(
											indices,
											ultra,
											entries,
											At(
												ctx.AtTypes(ctx.Dep(ultrafilter.UltraFiniteMeet), MakeVarType("I"), NumType),
												U,
												c.TermAs[Set[Nat]]("{j:num | j < n}"),
												c.Term("λj:num. {k:I | |d(i, j) - F(k, i, j)| < e}"))),
									)
								}),
							)
							square := b.Have(
								"so do the tables within e of d on the whole square below n",
								"{k:I | ∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - F(k, i, j)| < e} ∈ U",
								BySets(
									indices,
									ultra,
									rows,
									At(
										ctx.AtTypes(ctx.Dep(ultrafilter.UltraFiniteMeet), MakeVarType("I"), NumType),
										U,
										b.TermAs[Set[Nat]]("{i:num | i < n}"),
										b.Term("λi:num. {k:I | ∀j:num. j < n ⇒ |d(i, j) - F(k, i, j)| < e}"))),
							)
							both := b.Have(
								"and those that are moreover admissible",
								"{k:I | W(n, F(k))} ∩ {k:I | ∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - F(k, i, j)| < e} ∈ U",
								By(
									ultra,
									square,
									admissible,
									At(ctx.AtTypes(ctx.Dep(ultrafilter.UltraOnDef), MakeVarType("I")), U)),
							)
							nonempty := b.Have(
								"a set of an ultrafilter is not empty",
								"{k:I | W(n, F(k))} ∩ {k:I | ∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - F(k, i, j)| < e} ≠ ∅",
								By(ultra, both, At(ctx.AtTypes(ctx.Dep(ultrafilter.UltraOnDef), MakeVarType("I")), U)),
							)
							_, good := b.Obtain(
								"take an index k in it",
								"∃k:I. k ∈ {k:I | W(n, F(k))} ∩ {k:I | ∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - F(k, i, j)| < e}",
								By(
									nonempty,
									At(
										ctx.AtTypes(ctx.Dep(set_basic.MemberNotEmpty), MakeVarType("I")),
										b.Term("{k:I | W(n, F(k))} ∩ {k:I | ∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - F(k, i, j)| < e}"))),
							)
							b.Take(b.TermAs[Fun2[Nat, Nat, Real]]("F(k)"))
							b.Show(
								"the table F(k) is admissible and within e of d",
								BySets(good),
							)
						}),
					)
					laws := a.Conjuncts(
						a.Unfolded(wire, WireFamilyDef),
						"admissible tables carry the metric and extension laws",
						"the family is closed under approximation")
					a.Show(
						"the family is closed under approximation, so d is admissible",
						By(laws[1].At(n, d), approximants),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					U, X Term,
					wire, ultra, bounded, eventually Fact,
				) {
					converges := a.Have(
						"each entry has an ultralimit",
						"∀x y:A. ∃v:real. ultra_limit(U, real_topology, λi:I. X(i, x, y), v)",
						Derive(func(b *Argument) {
							x := b.FixAs[A]()
							y := b.FixAs[A]()
							lower, upper, inInterval := b.Unpack2(bounded.At(x, y), "a", "b")
							b.Show(
								"a family of reals in a closed interval has an ultralimit",
								By(
									ultra,
									inInterval,
									At(
										ctx.AtTypes(ctx.Dep(RealUltralimitInInterval), MakeVarType("I")),
										U,
										b.Term("λi:I. X(i, x, y)"),
										lower,
										upper)),
							)
						}),
					)
					D, limit := a.ObtainAs[Fun2[A, A, Real]](
						"choose the limit D(x, y) of every entry",
						"∃D:(A → A → real). ∀x y:A. ultra_limit(U, real_topology, λi:I. X(i, x, y), D(x, y))",
						By(converges),
					)
					tables := a.Have(
						"every finite table of D is admissible",
						"∀n:num. ∀f:(num → A). W(n, λj:num. λk:num. D(f(j), f(k)))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]()
							f := b.FixAs[Fun[Nat, A]]()
							entries := b.Have(
								"each entry of the table is approached within every e > 0 on a set of U",
								"∀j k:num. ∀e:real. j < n ∧ k < n ∧ &0 < e ⇒ {i:I | |D(f(j), f(k)) - X(i, f(j), f(k))| < e} ∈ U",
								Derive(func(c *Argument) {
									c.FixAs[Nat]()
									c.FixAs[Nat]()
									e := c.FixAs[Real]()
									bounds := c.Assume()
									fj := c.TermAs[A]("f(j)")
									fk := c.TermAs[A]("f(k)")
									c.Show(
										"the entry is the ultralimit of the entries of X",
										By(
											limit.At(fj, fk),
											bounds,
											At(
												ctx.AtTypes(ctx.Dep(UltralimitNeighborhood), MakeVarType("I")),
												U,
												c.Term("λi:I. X(i, f(j), f(k))"),
												c.TermAs[Real]("D(f(j), f(k))"),
												e)),
									)
								}),
							)
							b.Show(
								"the limit of the admissible tables of X is admissible",
								By(
									ultra,
									wire,
									entries,
									eventually.At(n, f),
									At(
										ctx.AtTypes(coordinateLimit, MakeVarType("I")),
										W,
										U,
										n,
										b.Term("λj:num. λk:num. D(f(j), f(k))"),
										b.Term("λi:I. λj:num. λk:num. X(i, f(j), f(k))"))),
							)
						}),
					)
					a.Take(D)
					a.Show(
						"D is the admissible ultralimit",
						By(limit, tables),
					)
				})
		}),
})}

// AdmissibleBusemannPseudometric — a distance whose finite tables all belong to a wire
// family is a pseudometric, convex in Busemann's sense: a table lists any three or any six
// points, and every table of the family obeys the metric and the convexity laws.
var AdmissibleBusemannPseudometric = admissibleBusemannPseudometricThm{family.Add(registry.ProofEntry{
	Name: "AdmissibleBusemannPseudometric",
	Key:  "prop_a567ebbed94d8ee4",
	Build: family.Theorem(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀D:(A → A → real).",
		Hypotheses: []string{
			"wire_family(W)",
			"∀n:num. ∀f:(num → A). W(n, λi:num. λj:num. D(f(i), f(j)))",
		},
		Conclusion: "pseudometric(𝕌, D) ∧ busemann_convex(𝕌, D)",
	}, func(
		a *Argument,
		W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
		D *Arrow2[A, A, Real],
		wire, tables Fact,
	) {
		laws := a.Conjuncts(
			a.Unfolded(wire, WireFamilyDef),
			"admissible tables carry the metric and extension laws",
			"the family is closed under approximation")
		metric := a.Have(
			"D obeys the laws of a pseudometric",
			"∀x y z:A. &0 ≤ D(x, y) ∧ D(x, x) = &0 ∧ D(x, y) = D(y, x) ∧ D(x, z) ≤ D(x, y) + D(y, z)",
			Derive(func(b *Argument) {
				b.FixAs[A]()
				b.FixAs[A]()
				b.FixAs[A]()
				F, listing := b.LetAs[Fun[Nat, A]]("F", "λi:num. COND(i = 0, x, COND(i = 1, y, z))")
				points := b.Have(
					"F lists x, y and z at 0, 1 and 2",
					"F(0) = x ∧ F(1) = y ∧ F(2) = z",
					ByArith(listing),
				)
				three := b.TermAs[Nat]("3")
				tableLaws := b.Have(
					"the table of D on F is admissible, so it obeys the metric laws",
					Statement{
						Binders: "∀i j k:num.",
						Hypotheses: []string{
							"i < 3",
							"j < 3",
							"k < 3",
						},
						Conclusion: "&0 ≤ D(F(i), F(j)) ∧ " +
							"D(F(i), F(i)) = &0 ∧ " +
							"D(F(i), F(j)) = D(F(j), F(i)) ∧ " +
							"D(F(i), F(k)) ≤ D(F(i), F(j)) + D(F(j), F(k))",
					},
					By(
						Normalized,
						laws[0].At(three, b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. D(F(i), F(j))")),
						tables.At(three, F)),
				)
				indices := b.Have(
					"the indices 0, 1 and 2 are below 3",
					"0 < 3 ∧ 1 < 3 ∧ 2 < 3",
					ByArith(),
				)
				b.Show(
					"read at the indices 0, 1, 2 the laws are those of x, y, z",
					By(
						Normalized,
						tableLaws.At(b.TermAs[Nat]("0"), b.TermAs[Nat]("1"), b.TermAs[Nat]("2")),
						indices,
						points),
				)
			}),
		)
		convex := a.Have(
			"D is convex in Busemann's sense",
			Statement{
				Binders: "∀x y z u v w:A. ∀t:real.",
				Hypotheses: []string{
					"&0 ≤ t",
					"t ≤ &1",
					"D(x, z) = t * D(x, y)",
					"D(z, y) = (&1 - t) * D(x, y)",
					"D(u, w) = t * D(u, v)",
					"D(w, v) = (&1 - t) * D(u, v)",
				},
				Conclusion: "D(z, w) ≤ (&1 - t) * D(x, u) + t * D(y, v)",
			},
			Derive(func(b *Argument) {
				for range 6 {
					b.FixAs[A]()
				}
				t := b.FixAs[Real]()
				segments := b.Assume()
				F, listing := b.LetAs[Fun[Nat, A]](
					"F",
					"λi:num. COND(i = 0, x, COND(i = 1, y, COND(i = 2, z, COND(i = 3, u, COND(i = 4, v, w)))))")
				points := b.Have(
					"F lists x, y, z, u, v and w at 0, …, 5",
					"F(0) = x ∧ F(1) = y ∧ F(2) = z ∧ F(3) = u ∧ F(4) = v ∧ F(5) = w",
					ByArith(listing),
				)
				six := b.TermAs[Nat]("6")
				tableLaw := b.Have(
					"the table of D on F is admissible, so it obeys the convexity law",
					Statement{
						Binders: "∀i j k l m p:num. ∀s:real.",
						Hypotheses: []string{
							"i < 6",
							"j < 6",
							"k < 6",
							"l < 6",
							"m < 6",
							"p < 6",
							"&0 ≤ s",
							"s ≤ &1",
							"D(F(i), F(k)) = s * D(F(i), F(j))",
							"D(F(k), F(j)) = (&1 - s) * D(F(i), F(j))",
							"D(F(l), F(p)) = s * D(F(l), F(m))",
							"D(F(p), F(m)) = (&1 - s) * D(F(l), F(m))",
						},
						Conclusion: "D(F(k), F(p)) ≤ (&1 - s) * D(F(i), F(l)) + s * D(F(j), F(m))",
					},
					By(
						laws[0].At(six, b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. D(F(i), F(j))")),
						tables.At(six, F)),
				)
				indices := b.Have(
					"the indices 0, …, 5 are below 6",
					"0 < 6 ∧ 1 < 6 ∧ 2 < 6 ∧ 3 < 6 ∧ 4 < 6 ∧ 5 < 6",
					ByArith(),
				)
				b.Show(
					"read at the indices 0, …, 5 the law is Busemann's inequality at x, y, z, u, v, w",
					By(
						tableLaw.At(
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("3"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("5"),
							t),
						indices,
						points,
						segments),
				)
			}),
		)
		a.Show(
			"D is a Busemann-convex pseudometric on the whole type",
			Simp(
				Fwd(metric_space.PseudometricDef),
				Fwd(metric_space.BusemannConvexDef),
				Fwd(metric_space.MetricBetweenDef),
				Fwd(set_basic.InUniv)),
			By(metric, convex),
		)
	}),
})}

// GeodesicUltralimit — the admissible ultralimit of distances with approximate interpolants
// is geodesic: a point z dividing the segment from x to y in the ratio t up to every e > 0
// on sets of U divides it exactly in the limit, the ultralimits keeping the proportions t
// and 1 − t.
var GeodesicUltralimit = geodesicUltralimitThm{family.Add(registry.ProofEntry{
	Name: "GeodesicUltralimit",
	Key:  "prop_406d8a593da94705",
	Build: family.Theorem(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀U:set(set(I)). ∀X:(I → A → A → real).",
		Hypotheses: []string{
			"wire_family(W)",
			"ultra_on(U)",
			"∀x y:A. ∃a b:real. ∀i:I. X(i, x, y) ∈ ⟦a, b⟧",
			"∀n:num. ∀f:(num → A). {i:I | W(n, λj:num. λk:num. X(i, f(j), f(k)))} ∈ U",
			"∀x y:A. ∀t:real. " +
				"    &0 ≤ t ∧ t ≤ &1 ⇒ " +
				"    ∃z:A. ∀e:real. " +
				"        &0 < e ⇒ " +
				"        {i:I | |X(i, x, z) - t * X(i, x, y)| < e} ∈ U ∧ " +
				"        {i:I | |X(i, z, y) - (&1 - t) * X(i, x, y)| < e} ∈ U",
		},
		Conclusion: "∃D:(A → A → real). " +
			"    (∀x y:A. ultra_limit(U, real_topology, λi:I. X(i, x, y), D(x, y))) ∧ " +
			"    (∀n:num. ∀f:(num → A). W(n, λj:num. λk:num. D(f(j), f(k)))) ∧ " +
			"    (∀x y:A. ∀t:real. " +
			"        &0 ≤ t ∧ t ≤ &1 ⇒ ∃z:A. D(x, z) = t * D(x, y) ∧ D(z, y) = (&1 - t) * D(x, y))",
	}, func(
		a *Argument,
		W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
		U *Expr[Set[Set[I]]],
		X *Expr[Fun3[I, A, A, Real]],
		wire, ultra, bounded, eventually, interpolants Fact,
	) {
		D, limit := a.ObtainAs[Fun2[A, A, Real]](
			"the entries have an admissible ultralimit D",
			"∃D:(A → A → real). "+
				"    (∀x y:A. ultra_limit(U, real_topology, λi:I. X(i, x, y), D(x, y))) ∧ "+
				"    (∀n:num. ∀f:(num → A). W(n, λj:num. λk:num. D(f(j), f(k))))",
			By(ultra, wire, bounded, eventually, AdmissibleUltralimit.At(W, U, X)),
		)
		laws := a.Conjuncts(
			limit,
			"each entry of X has the ultralimit D",
			"every finite table of D is admissible")
		proportion := a.Ctx().AtSoleType(UltralimitProportion, MakeVarType("I"))
		geodesic := a.Have(
			"D has exact interpolants",
			"∀x y:A. ∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ ∃z:A. D(x, z) = t * D(x, y) ∧ D(z, y) = (&1 - t) * D(x, y)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]()
				y := b.FixAs[A]()
				t := b.FixAs[Real]()
				ratio := b.Assume()
				z, approximate := b.ObtainAs[A](
					"take z dividing the segment from x to y in the ratio t up to every e > 0 on sets of U",
					"∃z:A. ∀e:real. "+
						"    &0 < e ⇒ "+
						"    {i:I | |X(i, x, z) - t * X(i, x, y)| < e} ∈ U ∧ "+
						"    {i:I | |X(i, z, y) - (&1 - t) * X(i, x, y)| < e} ∈ U",
					By(interpolants.At(x, y, t), ratio),
				)
				b.Take(z)
				nearFromX := b.Have(
					"X(i, x, z) is t·X(i, x, y) up to every e > 0 on sets of U",
					"∀e:real. &0 < e ⇒ {i:I | |X(i, x, z) - t * X(i, x, y)| < e} ∈ U",
					By(approximate),
				)
				nearToY := b.Have(
					"X(i, z, y) is (1 − t)·X(i, x, y) up to every e > 0 on sets of U",
					"∀e:real. &0 < e ⇒ {i:I | |X(i, z, y) - (&1 - t) * X(i, x, y)| < e} ∈ U",
					By(approximate),
				)
				complement := b.Have(
					"1 − t lies in [0, 1] too",
					"&0 ≤ &1 - t ∧ &1 - t ≤ &1",
					ByArith(ratio),
				)
				whole := b.Term("λi:I. X(i, x, y)")
				fromX := b.Have(
					"in the limit, z is t·D(x, y) from x",
					"D(x, z) = t * D(x, y)",
					By(
						ultra,
						nearFromX,
						ratio,
						laws[0].At(x, y),
						laws[0].At(x, z),
						At(
							proportion,
							U,
							b.Term("λi:I. X(i, x, z)"),
							whole,
							b.TermAs[Real]("D(x, z)"),
							b.TermAs[Real]("D(x, y)"),
							t)),
				)
				toY := b.Have(
					"and (1 − t)·D(x, y) from y",
					"D(z, y) = (&1 - t) * D(x, y)",
					By(
						ultra,
						nearToY,
						complement,
						laws[0].At(x, y),
						laws[0].At(z, y),
						At(
							proportion,
							U,
							b.Term("λi:I. X(i, z, y)"),
							whole,
							b.TermAs[Real]("D(z, y)"),
							b.TermAs[Real]("D(x, y)"),
							b.TermAs[Real]("&1 - t"))),
				)
				b.Show(
					"z divides the segment from x to y in the ratio t",
					By(fromX, toY),
				)
			}),
		)
		a.Take(D)
		a.Show(
			"D is the geodesic admissible ultralimit",
			By(laws[0], laws[1], geodesic),
		)
	}),
})}

// AdmissiblePointedUltralimit — a sequence of admissible distances X(h) whose approximate
// interpolants stay within the radius of their endpoints about base points O(h) has a
// geodesic admissible ultralimit on labels (r, S): the label stands for the points S(h),
// moved to O(h) where they leave the radius max(0, r), and the distances of the moved
// points are bounded and keep approximate interpolants, the tolerance 1/(h + 1) falling
// below every e > 0 on a tail of U.
var AdmissiblePointedUltralimit = admissiblePointedUltralimitThm{family.Add(registry.ProofEntry{
	Name: "AdmissiblePointedUltralimit",
	Key:  "prop_80827d8234d011c3",
	Build: family.Theorem(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). " +
			"∀U:set(set(num)). " +
			"∀X:(num → A → A → real). " +
			"∀O:(num → A).",
		Hypotheses: []string{
			"wire_family(W)",
			"ultra_on(U)",
			"∀k:num. {i:num | k ≤ i} ∈ U",
			"∀h n:num. ∀f:(num → A). W(n, λi:num. λj:num. X(h, f(i), f(j)))",
			"∀h:num. ∀x y:A. ∀t e:real. " +
				"    &0 ≤ t ∧ t ≤ &1 ∧ &0 < e ⇒ " +
				"    ∃z:A. " +
				"        |X(h, x, z) - t * X(h, x, y)| < e ∧ " +
				"        |X(h, z, y) - (&1 - t) * X(h, x, y)| < e ∧ " +
				"        X(h, O(h), z) ≤ max(X(h, O(h), x), X(h, O(h), y))",
		},
		Conclusion: "∃C:(num → prod(real, num → A) → A). " +
			"∃D:(prod(real, num → A) → prod(real, num → A) → real). " +
			"    (∀h:num. ∀p:prod(real, num → A). " +
			"        X(h, O(h), snd(p, h)) ≤ max(&0, fst(p)) ⇒ C(h, p) = snd(p, h)) ∧ " +
			"    (∀p q:prod(real, num → A). " +
			"        ultra_limit(U, real_topology, λh:num. X(h, C(h, p), C(h, q)), D(p, q))) ∧ " +
			"    (∀n:num. ∀f:(num → prod(real, num → A)). W(n, λi:num. λj:num. D(f(i), f(j)))) ∧ " +
			"    (∀p q:prod(real, num → A). ∀t:real. " +
			"        &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        ∃z:prod(real, num → A). D(p, z) = t * D(p, q) ∧ D(z, q) = (&1 - t) * D(p, q))",
	}, func(
		arg *Argument,
		W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
		U *Expr[Set[Set[Nat]]],
		X *Expr[Fun3[Nat, A, A, Real]],
		O *Arrow[Nat, A],
		wire, ultra, tails, tables, interpolants Fact,
	) {
		zero := arg.TermAs[Real]("&0")
		C, clipDef := arg.LetAs[Fun2[Nat, Prod[Real, Fun[Nat, A]], A]](
			"C",
			"λh:num. λp:prod(real, num → A). COND(X(h, O(h), snd(p, h)) ≤ max(&0, fst(p)), snd(p, h), O(h))")
		arg.Take(C)
		clipped := arg.Have(
			"C(h, p) is S(h) itself where S(h) lies within the radius of the label p = (r, S)",
			"∀h:num. ∀p:prod(real, num → A). X(h, O(h), snd(p, h)) ≤ max(&0, fst(p)) ⇒ C(h, p) = snd(p, h)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				b.FixAs[Prod[Real, Fun[Nat, A]]]()
				within := b.Assume()
				b.Show(
					"the test of C passes",
					ByArith(clipDef, within),
				)
			}),
		)
		metric := arg.Have(
			"each X(h) is a pseudometric",
			"∀h:num. ∀x y z:A. "+
				"    &0 ≤ X(h, x, y) ∧ "+
				"    X(h, x, x) = &0 ∧ "+
				"    X(h, x, y) = X(h, y, x) ∧ "+
				"    X(h, x, z) ≤ X(h, x, y) + X(h, y, z)",
			Derive(func(b *Argument) {
				h := b.FixAs[Nat]()
				x := b.FixAs[A]()
				y := b.FixAs[A]()
				z := b.FixAs[A]()
				pseudometric := b.Have(
					"X(h) is a pseudometric, its finite tables being admissible",
					"pseudometric(𝕌, X(h))",
					By(
						wire,
						tables.At(h),
						At(
							b.Ctx().AtTypeVars(AdmissibleBusemannPseudometric, TypeBinder.BindA[A]()),
							W,
							b.TermAs[Fun2[A, A, Real]]("X(h)"))),
				)
				b.Show(
					"so it obeys the laws of a pseudometric",
					By(
						set_basic.InUniv,
						Read(metric_space.PseudometricDistNonneg, pseudometric).At(x, y),
						Read(metric_space.PseudometricDistSelf, pseudometric).At(x),
						Read(metric_space.PseudometricDistSym, pseudometric).At(x, y),
						Read(metric_space.PseudometricDistTriangle, pseudometric).At(x, y, z)),
				)
			}),
		)
		withinRadius := arg.Have(
			"C(h, p) lies within the radius of p about O(h)",
			"∀h:num. ∀p:prod(real, num → A). X(h, O(h), C(h, p)) ≤ max(&0, fst(p))",
			Derive(func(b *Argument) {
				h := b.FixAs[Nat]()
				b.FixAs[Prod[Real, Fun[Nat, A]]]()
				base := b.TermAs[A]("O(h)")
				radius := real_sup_inf.RealMaxDef.At(zero, b.TermAs[Real]("fst(p)"))
				b.Cases(b.TermAs[Bool]("X(h, O(h), snd(p, h)) ≤ max(&0, fst(p))"))
				b.When(
					"S(h) lies within the radius, and C keeps it",
					func(c *Argument, within Fact) {
						c.Show(
							"C(h, p) = S(h)",
							ByArith(metric.At(h, base, base, base), clipDef, within, radius),
						)
					})
				b.Otherwise(
					"S(h) leaves the radius, and C moves it to O(h), at distance 0",
					func(c *Argument, outside Fact) {
						c.Show(
							"C(h, p) = O(h)",
							ByArith(outside, metric.At(h, base, base, base), clipDef, radius),
						)
					})
			}),
		)
		Y, distDef := arg.LetAs[Fun3[Nat, Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real]](
			"Y",
			"λh:num. λp:prod(real, num → A). λq:prod(real, num → A). X(h, C(h, p), C(h, q))")
		bounded := arg.Have(
			"the distances Y(h, p, q) of the moved points are bounded",
			"∀p q:prod(real, num → A). ∃a b:real. ∀h:num. Y(h, p, q) ∈ ⟦a, b⟧",
			Derive(func(b *Argument) {
				p := b.FixAs[Prod[Real, Fun[Nat, A]]]()
				q := b.FixAs[Prod[Real, Fun[Nat, A]]]()
				b.Take(zero)
				b.Take(b.TermAs[Real]("max(&0, fst(p)) + max(&0, fst(q))"))
				h := b.FixAs[Nat]()
				first := b.TermAs[A]("C(h, p)")
				second := b.TermAs[A]("C(h, q)")
				b.Show(
					"Y(h, p, q) is nonnegative, and through O(h) at most the sum of the two radii",
					ByArith(
						distDef,
						metric.At(h, first, b.TermAs[A]("O(h)"), second),
						metric.At(h, first, second, second),
						withinRadius.At(h, p),
						withinRadius.At(h, q),
						real_topology.ClosedIntervalMembership),
				)
			}),
		)
		admissible := arg.Have(
			"every finite table of each Y(h) is a table of X(h), so it is admissible",
			"∀h n:num. ∀f:(num → prod(real, num → A)). W(n, λi:num. λj:num. Y(h, f(i), f(j)))",
			Derive(func(b *Argument) {
				h := b.FixAs[Nat]()
				n := b.FixAs[Nat]()
				b.FixAs[Fun[Nat, Prod[Real, Fun[Nat, A]]]]()
				b.Show(
					"the table of Y(h) on f is the table of X(h) on the moved points C(h, f(i))",
					By(tables.At(h, n, b.TermAs[Fun[Nat, A]]("λi:num. C(h, f(i))")), distDef),
				)
			}),
		)
		upward := arg.Have(
			"U is closed upward",
			"∀S T:set(num). S ∈ U ∧ S ⊆ T ⇒ T ∈ U",
			By(ultra, At(ultrafilter.UltraOnDef.Inst[Nat](), U)),
		)
		eventually := arg.Have(
			"so the indices where a table of Y(h) is admissible form a set of U",
			"∀n:num. ∀f:(num → prod(real, num → A)). {h:num | W(n, λi:num. λj:num. Y(h, f(i), f(j)))} ∈ U",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				b.FixAs[Fun[Nat, Prod[Real, Fun[Nat, A]]]]()
				everywhere := b.TermAs[Set[Nat]]("{h:num | 0 ≤ h}")
				admissibleSet := b.TermAs[Set[Nat]]("{h:num | W(n, λi:num. λj:num. Y(h, f(i), f(j)))}")
				all := b.Have(
					"every index lies in it",
					"{h:num | 0 ≤ h} ⊆ {h:num | W(n, λi:num. λj:num. Y(h, f(i), f(j)))}",
					BySets(admissible),
				)
				b.Show(
					"it contains the tail from 0",
					By(upward.At(everywhere, admissibleSet), tails.At(b.TermAs[Nat]("0")), all),
				)
			}),
		)
		approximate := arg.Have(
			"Y has approximate interpolants on sets of U",
			Statement{
				Binders: "∀p q:prod(real, num → A). ∀t:real.",
				Hypotheses: []string{
					"&0 ≤ t",
					"t ≤ &1",
				},
				Conclusion: "∃z:prod(real, num → A). ∀e:real. " +
					"    &0 < e ⇒ " +
					"    {h:num | |Y(h, p, z) - t * Y(h, p, q)| < e} ∈ U ∧ " +
					"    {h:num | |Y(h, z, q) - (&1 - t) * Y(h, p, q)| < e} ∈ U",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Prod[Real, Fun[Nat, A]]]()
				q := b.FixAs[Prod[Real, Fun[Nat, A]]]()
				t := b.FixAs[Real]()
				ratio := b.Assume()
				pointwise := b.Have(
					"at each h a point divides the segment from C(h, p) "+
						"to C(h, q) up to 1/(h + 1), within the larger radius",
					"∀h:num. ∃z:A. "+
						"    |X(h, C(h, p), z) - t * X(h, C(h, p), C(h, q))| < &1 / &(h + 1) ∧ "+
						"    |X(h, z, C(h, q)) - (&1 - t) * X(h, C(h, p), C(h, q))| < &1 / &(h + 1) ∧ "+
						"    X(h, O(h), z) ≤ max(max(&0, fst(p)), max(&0, fst(q)))",
					Derive(func(c *Argument) {
						h := c.FixAs[Nat]()
						tolerance := c.Have(
							"the tolerance 1/(h + 1) is positive",
							"real_of_num(0) < real_of_num(1) / real_of_num(h + 1)",
							ByArith(),
						)
						z, near := c.ObtainAs[A](
							"take an approximate interpolant z for that tolerance",
							"∃z:A. "+
								"    |X(h, C(h, p), z) - t * X(h, C(h, p), C(h, q))| < &1 / &(h + 1) ∧ "+
								"    |X(h, z, C(h, q)) - (&1 - t) * X(h, C(h, p), C(h, q))| < &1 / &(h + 1) ∧ "+
								"    X(h, O(h), z) ≤ max(X(h, O(h), C(h, p)), X(h, O(h), C(h, q)))",
							By(
								interpolants.At(
									h,
									c.TermAs[A]("C(h, p)"),
									c.TermAs[A]("C(h, q)"),
									t,
									c.TermAs[Real]("&1 / &(h + 1)")),
								tolerance,
								ratio),
						)
						c.Take(z)
						c.Show(
							"z lies within the larger radius, as C(h, p) and C(h, q) do",
							ByArith(
								withinRadius.At(h, p),
								withinRadius.At(h, q),
								near,
								real_sup_inf.RealMaxDef.At(
									c.TermAs[Real]("X(h, O(h), C(h, p))"),
									c.TermAs[Real]("X(h, O(h), C(h, q))")),
								real_sup_inf.RealMaxDef.At(
									c.TermAs[Real]("max(&0, fst(p))"),
									c.TermAs[Real]("max(&0, fst(q))"))),
						)
					}),
				)
				_, chosen := b.ObtainAs[Fun[Nat, A]](
					"choose such a point S(h) at every index h",
					"∃S:(num → A). ∀h:num. "+
						"    |X(h, C(h, p), S(h)) - t * X(h, C(h, p), C(h, q))| < &1 / &(h + 1) ∧ "+
						"    |X(h, S(h), C(h, q)) - (&1 - t) * X(h, C(h, p), C(h, q))| < &1 / &(h + 1) ∧ "+
						"    X(h, O(h), S(h)) ≤ max(max(&0, fst(p)), max(&0, fst(q)))",
					By(pointwise),
				)
				P, labelDef := b.LetAs[Prod[Real, Fun[Nat, A]]]("P", "(max(max(&0, fst(p)), max(&0, fst(q))), S)")
				b.Take(P)
				label := b.Have(
					"the label P carries the larger radius and the sequence S",
					"fst(P) = max(max(&0, fst(p)), max(&0, fst(q))) ∧ snd(P) = S",
					By(
						labelDef,
						pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, A]]()),
						pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, A]]())),
				)
				radius := b.Have(
					"its radius max(0, fst(P)) is the larger radius",
					"max(&0, fst(P)) = max(max(&0, fst(p)), max(&0, fst(q)))",
					ByArith(
						label,
						real_sup_inf.RealMaxDef.At(zero, b.TermAs[Real]("fst(P)")),
						real_sup_inf.RealMaxDef.At(b.TermAs[Real]("max(&0, fst(p))"), b.TermAs[Real]("max(&0, fst(q))")),
						real_sup_inf.RealMaxDef.At(zero, b.TermAs[Real]("fst(p)")),
						real_sup_inf.RealMaxDef.At(zero, b.TermAs[Real]("fst(q)"))),
				)
				kept := b.Have(
					"C keeps every S(h), which lies within that radius",
					"∀h:num. C(h, P) = S(h)",
					Derive(func(c *Argument) {
						h := c.FixAs[Nat]()
						c.Show(
							"S(h) passes the test of C at the label P",
							By(clipped.At(h, P), chosen.At(h), radius, label),
						)
					}),
				)
				rates := b.Have(
					"so P divides the segment from p to q in Y(h) up to 1/(h + 1)",
					"∀h:num. "+
						"    |Y(h, p, P) - t * Y(h, p, q)| < &1 / &(h + 1) ∧ "+
						"    |Y(h, P, q) - (&1 - t) * Y(h, p, q)| < &1 / &(h + 1)",
					By(kept, chosen, distDef),
				)
				b.Show(
					"past an n with n·e > 1 the tolerance is below e, and the tails belong to U",
					Derive(func(c *Argument) {
						e := c.FixAs[Real]()
						ePositive := c.Assume()
						_, large := c.ObtainAs[Nat](
							"take n with n·e > 1",
							"∃n:num. &1 < &n * e",
							By(ePositive, real_archimedean.Archimedean.At(e, c.TermAs[Real]("&1"))),
						)
						late := c.Have(
							"from n on, P divides the segment up to e",
							"∀h:num. n ≤ h ⇒ |Y(h, p, P) - t * Y(h, p, q)| < e ∧ |Y(h, P, q) - (&1 - t) * Y(h, p, q)| < e",
							Derive(func(d *Argument) {
								h := d.FixAs[Nat]()
								beyond := d.Assume()
								small := d.Have(
									"1/(h + 1) < e, as h ≥ n and n·e > 1",
									"&1 / &(h + 1) < e",
									ByArith(beyond, ePositive, large),
								)
								d.Show(
									"the tolerance 1/(h + 1) is below e",
									ByArith(small, rates.At(h)),
								)
							}),
						)
						tail := c.TermAs[Set[Nat]]("{h:num | n ≤ h}")
						firstSet := c.TermAs[Set[Nat]]("{h:num | |Y(h, p, P) - t * Y(h, p, q)| < e}")
						secondSet := c.TermAs[Set[Nat]]("{h:num | |Y(h, P, q) - (&1 - t) * Y(h, p, q)| < e}")
						firstTail := c.Have(
							"the tail from n lies in the first set",
							"{h:num | n ≤ h} ⊆ {h:num | |Y(h, p, P) - t * Y(h, p, q)| < e}",
							BySets(late),
						)
						secondTail := c.Have(
							"and in the second",
							"{h:num | n ≤ h} ⊆ {h:num | |Y(h, P, q) - (&1 - t) * Y(h, p, q)| < e}",
							BySets(late),
						)
						firstIn := c.Have(
							"so the first set belongs to U",
							"{h:num | |Y(h, p, P) - t * Y(h, p, q)| < e} ∈ U",
							By(upward.At(tail, firstSet), tails.At(c.TermAs[Nat]("n")), firstTail),
						)
						secondIn := c.Have(
							"and so does the second",
							"{h:num | |Y(h, P, q) - (&1 - t) * Y(h, p, q)| < e} ∈ U",
							By(upward.At(tail, secondSet), tails.At(c.TermAs[Nat]("n")), secondTail),
						)
						c.Show(
							"both sets belong to U",
							By(firstIn, secondIn),
						)
					}),
				)
			}),
		)
		D, limit := arg.ObtainAs[Fun2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real]](
			"Y has a geodesic admissible ultralimit D",
			"∃D:(prod(real, num → A) → prod(real, num → A) → real). "+
				"    (∀x y:prod(real, num → A). ultra_limit(U, real_topology, λi:num. Y(i, x, y), D(x, y))) ∧ "+
				"    (∀n:num. ∀f:(num → prod(real, num → A)). W(n, λj:num. λk:num. D(f(j), f(k)))) ∧ "+
				"    (∀x y:prod(real, num → A). ∀t:real. "+
				"        &0 ≤ t ∧ t ≤ &1 ⇒ "+
				"        ∃z:prod(real, num → A). D(x, z) = t * D(x, y) ∧ D(z, y) = (&1 - t) * D(x, y))",
			By(
				ultra,
				wire,
				eventually,
				approximate,
				bounded,
				At(
					arg.Ctx().AtTypeVars(
						GeodesicUltralimit,
						TypeBinder.BindA[Prod[Real, Fun[Nat, A]]](),
						TypeBinder.BindI[Nat]()),
					W,
					U,
					Y)),
		)
		arg.Take(D)
		arg.Show(
			"C and D are the pointed ultralimit",
			By(clipped, distDef, limit),
		)
	}),
})}
