package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// GeodesicRealization — a table of a wire family is realized inside a geodesic pseudometric
// whose every finite table belongs to the family: inserting, one request at a time, a point
// at every fraction of a dense sequence along every segment builds a countable admissible
// table with exact interpolants at those fractions and approximate ones everywhere, and its
// pointed ultralimit along an ultrafilter containing the tails makes them exact.
var GeodesicRealization = geodesicRealizationThm{family.Add(registry.ProofEntry{
	Name: "GeodesicRealization",
	Key:  "prop_82dbefd8f3eaaaec",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀n:num. ∀d:(num → num → real).",
		Hypotheses: []string{
			"wire_family(W)",
			"W(n, d)",
			"0 < n",
		},
		Conclusion: "∃D:(prod(real, num → num) → prod(real, num → num) → real). " +
			"∃E:(num → prod(real, num → num)). " +
			"    (∀m:num. ∀f:(num → prod(real, num → num)). W(m, λi:num. λj:num. D(f(i), f(j)))) ∧ " +
			"    (∀x y:prod(real, num → num). ∀t:real. " +
			"        &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        ∃z:prod(real, num → num). D(x, z) = t * D(x, y) ∧ D(z, y) = (&1 - t) * D(x, y)) ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ D(E(i), E(j)) = d(i, j))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A schedule of interpolation requests: every pair of labels x, y and every fraction
			// r(k) is requested at some step i, its labels below n + i, through the pairing of
			// numbers.
			schedule := ctx.Lemma(Statement{
				Binders: "∀n:num. ∀r:(num → real).",
				Hypotheses: []string{
					"0 < n",
					"∀k:num. &0 ≤ r(k) ∧ r(k) ≤ &1",
				},
				Conclusion: "∃X Y:(num → num). ∃T:(num → real). " +
					"    (∀k:num. X(k) < n + k ∧ Y(k) < n + k ∧ &0 ≤ T(k) ∧ T(k) ≤ &1) ∧ " +
					"    (∀x y k:num. ∃i:num. X(i) = x ∧ Y(i) = y ∧ T(i) = r(k))",
			},
				func(a *Argument, n *Expr[Nat], r *Arrow[Nat, Real], positive, fractions Fact) {
					a.Take(a.TermAs[Fun[Nat, Nat]]("λi:num. COND(num_pair_fst(i) < n + i, num_pair_fst(i), 0)"))
					a.Take(a.TermAs[Fun[Nat, Nat]](
						"λi:num. COND(num_pair_fst(num_pair_snd(i)) < n + i, num_pair_fst(num_pair_snd(i)), 0)"))
					a.Take(a.TermAs[Fun[Nat, Real]]("λi:num. r(num_pair_snd(num_pair_snd(i)))"))
					a.Show(
						"step i requests the labels and the fraction its index encodes",
						SplitConj(
							Case(
								"the labels of step i are below n + i, and its fraction lies in [0, 1]",
								Derive(func(b *Argument) {
									b.FixAs[Nat]()
									b.Show(
										"a label is kept only below n + i, and is 0 < n + i otherwise",
										ByArith(positive, fractions),
									)
								}),
							),
							Case(
								"the request (x, y, r(k)) is made at the step num_pair(x, num_pair(y, k))",
								Derive(func(b *Argument) {
									x := b.FixAs[Nat]()
									y := b.FixAs[Nat]()
									k := b.FixAs[Nat]()
									inner := b.TermAs[Nat]("num_pair(y, k)")
									below := b.Have(
										"a pair is at least each of its components",
										"x < n + num_pair(x, num_pair(y, k)) ∧ y < n + num_pair(x, num_pair(y, k))",
										ByArith(datatype_universe.NumPairBounds.At(x, inner), datatype_universe.NumPairBounds.At(y, k)),
									)
									b.Take(b.TermAs[Nat]("num_pair(x, num_pair(y, k))"))
									b.Show(
										"the projections of the step recover x, y and k",
										ByArith(
											below,
											datatype_universe.NumPairProjections.At(x, inner),
											datatype_universe.NumPairProjections.At(y, k)),
									)
								}),
							),
						),
					)
				})
			// Inserting the requests one at a time: by dependent choice, admissible tables F(m) on
			// n + m labels, each extending the last by the point a fraction T(m) along the segment
			// from X(m) to Y(m).
			nestedTables := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀n:num. " +
					"∀d:(num → num → real). " +
					"∀X Y:(num → num). " +
					"∀T:(num → real).",
				Hypotheses: []string{
					"wire_family(W)",
					"W(n, d)",
					"∀i:num. X(i) < n + i ∧ Y(i) < n + i ∧ &0 ≤ T(i) ∧ T(i) ≤ &1",
				},
				Conclusion: "∃F:(num → num → num → real). " +
					"    F(0) = d ∧ " +
					"    (∀m:num. " +
					"        W(n + m, F(m)) ∧ " +
					"        (∀i j:num. i < n + m ∧ j < n + m ⇒ F(m + 1, i, j) = F(m, i, j)) ∧ " +
					"        F(m + 1, X(m), n + m) = T(m) * F(m, X(m), Y(m)) ∧ " +
					"        F(m + 1, n + m, Y(m)) = (&1 - T(m)) * F(m, X(m), Y(m)))",
			},
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					n *Expr[Nat],
					d *Arrow2[Nat, Nat, Real],
					X, Y *Arrow[Nat, Nat],
					T *Arrow[Nat, Real],
					wire, admissible, requests Fact,
				) {
					laws := a.Conjuncts(
						a.Unfolded(wire, WireFamilyDef),
						"admissible tables carry the metric and extension laws",
						"the family is closed under approximation")
					extend := a.Have(
						"an admissible table on n + m labels extends by the request of step m",
						Statement{
							Binders: "∀m:num. ∀h:(num → num → real).",
							Hypotheses: []string{
								"W(n + m, h)",
							},
							Conclusion: "∃k:(num → num → real). " +
								"    W(n + (m + 1), k) ∧ " +
								"    ((∀i j:num. i < n + m ∧ j < n + m ⇒ k(i, j) = h(i, j)) ∧ " +
								"        k(X(m), n + m) = T(m) * h(X(m), Y(m)) ∧ " +
								"        k(n + m, Y(m)) = (&1 - T(m)) * h(X(m), Y(m)))",
						},
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]()
							h := b.FixAs[Fun2[Nat, Nat, Real]]()
							table := b.Assume()
							insertion := b.Have(
								"the family inserts a point anywhere on a segment of h",
								Statement{
									Binders: "∀x y:num. ∀t:real.",
									Hypotheses: []string{
										"x < n + m",
										"y < n + m",
										"&0 ≤ t",
										"t ≤ &1",
									},
									Conclusion: "∃k:(num → num → real). " +
										"    W(n + m + 1, k) ∧ " +
										"    (∀i j:num. i < n + m ∧ j < n + m ⇒ k(i, j) = h(i, j)) ∧ " +
										"    k(x, n + m) = t * h(x, y) ∧ " +
										"    k(n + m, y) = (&1 - t) * h(x, y)",
								},
								By(laws[0].At(b.TermAs[Nat]("n + m"), h), table),
							)
							size := b.Have(
								"the extended table has n + (m + 1) labels",
								"n + m + 1 = n + (m + 1)",
								ByArith(),
							)
							b.Show(
								"insert the point a fraction T(m) along the segment from X(m) to Y(m)",
								By(
									insertion.At(b.TermAs[Nat]("X(m)"), b.TermAs[Nat]("Y(m)"), b.TermAs[Real]("T(m)")),
									requests.At(m),
									size),
							)
						}),
					)
					start := a.Have(
						"d is admissible on n + 0 labels",
						"W(n + 0, d)",
						ByArith(admissible),
					)
					chosen := a.Have(
						"dependent choice builds tables F(m) from d, each extending the last by its request",
						"∃F:(num → num → num → real). "+
							"    F(0) = d ∧ "+
							"    (∀m:num. "+
							"        W(n + m, F(m)) ∧ "+
							"        ((∀i j:num. i < n + m ∧ j < n + m ⇒ F(m + 1, i, j) = F(m, i, j)) ∧ "+
							"            F(m + 1, X(m), n + m) = T(m) * F(m, X(m), Y(m)) ∧ "+
							"            F(m + 1, n + m, Y(m)) = (&1 - T(m)) * F(m, X(m), Y(m))))",
						By(
							extend,
							start,
							At(
								nat_arith.DependentChoice.Inst[Fun2[Nat, Nat, Real]](),
								a.TermAs[Fun2[Nat, Fun2[Nat, Nat, Real], Bool]]("λm:num. λh:(num → num → real). W(n + m, h)"),
								a.TermAs[Fun3[Nat, Fun2[Nat, Nat, Real], Fun2[Nat, Nat, Real], Bool]](
									"λm:num. λh:(num → num → real). λk:(num → num → real). "+
										"    (∀i j:num. i < n + m ∧ j < n + m ⇒ k(i, j) = h(i, j)) ∧ "+
										"    k(X(m), n + m) = T(m) * h(X(m), Y(m)) ∧ "+
										"    k(n + m, Y(m)) = (&1 - T(m)) * h(X(m), Y(m))"),
								d)),
					)
					a.Show(
						"these are the nested tables",
						By(chosen),
					)
				})
			// Tables that agree with their predecessors below their sizes agree from the first one
			// that holds both labels onward.
			nestedAgree := ctx.Lemma(Statement{
				Binders: "∀F:(num → num → num → real). ∀n m l i j:num.",
				Hypotheses: []string{
					"∀m i j:num. i < n + m ∧ j < n + m ⇒ F(m + 1, i, j) = F(m, i, j)",
					"m ≤ l",
					"i < n + m",
					"j < n + m",
				},
				Conclusion: "F(l, i, j) = F(m, i, j)",
			},
				func(
					a *Argument,
					F *Expr[Fun3[Nat, Nat, Nat, Real]],
					n *Expr[Nat],
					nested Fact,
					m, l, i, j *Expr[Nat],
					later, iBelow, jBelow Fact,
				) {
					onward := a.Have(
						"the entry at (i, j) is the same in every table after F(m)",
						"∀b:num. F(m + b, i, j) = F(m, i, j)",
						Derive(func(b *Argument) {
							after := b.FixAs[Nat]()
							b.Induct(after)
							b.Base(
								"F(m + 0) is F(m)",
								ByArith(),
							)
							b.Step(
								"F(m + b + 1) agrees with F(m + b) below n + m + b, which holds i and j",
								func(c *Argument, previous Fact) {
									c.Show(
										"F(m + b + 1, i, j) = F(m + b, i, j) = F(m, i, j)",
										ByArith(nested.At(c.TermAs[Nat]("m + b"), i, j), previous, iBelow, jBelow),
									)
								})
						}),
					)
					excess, gap := a.ObtainAs[Nat](
						"l is m + b for some b",
						"∃b:num. l = m + b",
						By(later, nat_order.LessEqExists.At(l, m)),
					)
					a.Show(
						"so F(l) agrees with F(m) at (i, j)",
						By(Normalized, onward.At(excess), gap),
					)
				})
			// Finitely many labels f(0), …, f(n − 1) lie below a common bound.
			labelsBounded := ctx.Lemma("∀f:(num → num). ∀n:num. ∃m:num. ∀i:num. i < n ⇒ f(i) < m",
				func(a *Argument, f *Arrow[Nat, Nat], n *Expr[Nat]) {
					a.Induct(n)
					a.Base(
						"no label lies below 0",
						func(b *Argument) {
							b.Take(b.TermAs[Nat]("0"))
							b.Show(
								"no i is below 0",
								ByArith(),
							)
						})
					a.Step(
						"a bound m for the labels below n, raised past f(n), bounds those below n + 1",
						func(b *Argument, previous Fact) {
							_, bound := b.UnpackAs[Nat](previous, "m")
							b.Take(b.TermAs[Nat]("m + f(n) + 1"))
							b.FixAs[Nat]()
							below := b.Assume()
							b.Cases(b.TermAs[Bool]("i = n"))
							b.When(
								"the new label f(n) is below m + f(n) + 1",
								func(c *Argument, last Fact) {
									c.Show(
										"f(n) < m + f(n) + 1",
										ByArith(bound, below, last),
									)
								})
							b.Otherwise(
								"an earlier label is below m",
								func(c *Argument, earlier Fact) {
									c.Show(
										"f(i) < m ≤ m + f(n) + 1",
										ByArith(earlier, bound, below),
									)
								})
						})
				})
			// The diagonal D(i, j) = F(i + j + 1, i, j) of nested tables is stable: it agrees with
			// every table holding both labels, so it is admissible, extends d, and realizes every
			// scheduled request exactly.
			diagonal := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀n:num. " +
					"∀d:(num → num → real). " +
					"∀X Y:(num → num). " +
					"∀T r:(num → real). " +
					"∀F:(num → num → num → real).",
				Hypotheses: []string{
					"wire_family(W)",
					"∀i:num. X(i) < n + i ∧ Y(i) < n + i ∧ &0 ≤ T(i) ∧ T(i) ≤ &1",
					"∀x y k:num. ∃i:num. X(i) = x ∧ Y(i) = y ∧ T(i) = r(k)",
					"F(0) = d",
					"∀m:num. " +
						"    W(n + m, F(m)) ∧ " +
						"    (∀i j:num. i < n + m ∧ j < n + m ⇒ F(m + 1, i, j) = F(m, i, j)) ∧ " +
						"    F(m + 1, X(m), n + m) = T(m) * F(m, X(m), Y(m)) ∧ " +
						"    F(m + 1, n + m, Y(m)) = (&1 - T(m)) * F(m, X(m), Y(m))",
				},
				Conclusion: "∃D:(num → num → real). " +
					"    (∀m:num. ∀f:(num → num). W(m, λi:num. λj:num. D(f(i), f(j)))) ∧ " +
					"    (∀i j:num. i < n ∧ j < n ⇒ D(i, j) = d(i, j)) ∧ " +
					"    (∀x y k:num. ∃z:num. D(x, z) = r(k) * D(x, y) ∧ D(z, y) = (&1 - r(k)) * D(x, y))",
			},
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					n *Expr[Nat],
					d *Arrow2[Nat, Nat, Real],
					X, Y *Arrow[Nat, Nat],
					T, r *Arrow[Nat, Real],
					F *Expr[Fun3[Nat, Nat, Nat, Real]],
					wire, requests, covered, start, nested Fact,
				) {
					D, diagonalDef := a.LetAs[Fun2[Nat, Nat, Real]]("D", "λi:num. λj:num. F(i + j + 1, i, j)")
					agree := a.Have(
						"successive tables agree below their sizes",
						"∀m i j:num. i < n + m ∧ j < n + m ⇒ F(m + 1, i, j) = F(m, i, j)",
						By(nested),
					)
					stable := a.Have(
						"D(i, j) is the entry of every table F(l) that holds both labels",
						"∀l i j:num. i < n + l ∧ j < n + l ⇒ D(i, j) = F(l, i, j)",
						Derive(func(b *Argument) {
							l := b.FixAs[Nat]()
							i := b.FixAs[Nat]()
							j := b.FixAs[Nat]()
							labelled := b.Assume()
							diagonalStep := b.TermAs[Nat]("i + j + 1")
							b.Cases(b.TermAs[Bool]("i + j + 1 ≤ l"))
							b.When(
								"F(l) comes after F(i + j + 1)",
								func(c *Argument, after Fact) {
									order := c.Have(
										"F(i + j + 1) holds both labels and comes first",
										"i + j + 1 ≤ l ∧ i < n + (i + j + 1) ∧ j < n + (i + j + 1)",
										ByArith(after, labelled),
									)
									c.Show(
										"so F(l) agrees with F(i + j + 1) at (i, j)",
										By(agree, diagonalDef, order, At(nestedAgree, F, n, diagonalStep, l, i, j)),
									)
								})
							b.Otherwise(
								"F(i + j + 1) comes after F(l)",
								func(c *Argument, before Fact) {
									order := c.Have(
										"F(l) holds both labels and comes first",
										"l ≤ i + j + 1 ∧ i < n + l ∧ j < n + l",
										ByArith(before, labelled),
									)
									c.Show(
										"so F(i + j + 1) agrees with F(l) at (i, j)",
										By(Normalized, agree, diagonalDef, order, At(nestedAgree, F, n, l, diagonalStep, i, j)),
									)
								})
						}),
					)
					laws := a.Conjuncts(
						a.Unfolded(wire, WireFamilyDef),
						"admissible tables carry the metric and extension laws",
						"the family is closed under approximation")
					admissible := a.Have(
						"every finite table of D is admissible",
						"∀m:num. ∀f:(num → num). W(m, λi:num. λj:num. D(f(i), f(j)))",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]()
							f := b.FixAs[Fun[Nat, Nat]]()
							bound, bounded := b.ObtainAs[Nat](
								"the labels f(i), i < m, lie below some b",
								"∃b:num. ∀i:num. i < m ⇒ f(i) < b",
								By(At(labelsBounded, f, m)),
							)
							rescaled := b.Have(
								"positive rescalings of restrictions of F(b) are admissible",
								Statement{
									Binders: "∀k:num. ∀g:(num → num). ∀s:real.",
									Hypotheses: []string{
										"&0 < s",
										"∀i:num. i < k ⇒ g(i) < n + b",
									},
									Conclusion: "W(k, λi:num. λj:num. s * F(b, g(i), g(j)))",
								},
								By(laws[0].At(b.TermAs[Nat]("n + b"), b.TermAs[Fun2[Nat, Nat, Real]]("F(b)")), nested.At(bound)),
							)
							inside := b.Have(
								"the labels f(i), i < m, are among the n + b labels of F(b)",
								"∀i:num. i < m ⇒ f(i) < n + b",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]()
									below := c.Assume()
									c.Show(
										"f(i) < b ≤ n + b",
										ByArith(bounded.At(i), below),
									)
								}),
							)
							restricted := b.Have(
								"so the table of F(b) on f is admissible",
								"W(m, λi:num. λj:num. &1 * F(b, f(i), f(j)))",
								ByArith(rescaled.At(m, f, b.TermAs[Real]("&1")), inside),
							)
							same := b.Have(
								"and it is the table of D on f",
								"∀i j:num. i < m ∧ j < m ⇒ D(f(i), f(j)) = &1 * F(b, f(i), f(j))",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]()
									j := c.FixAs[Nat]()
									below := c.Assume()
									c.Show(
										"F(b) holds the labels f(i) and f(j)",
										ByArith(
											below,
											inside.At(i),
											inside.At(j),
											stable.At(bound, c.TermAs[Nat]("f(i)"), c.TermAs[Nat]("f(j)"))),
									)
								}),
							)
							b.Show(
								"a table agreeing with an admissible one below its size is admissible",
								By(
									wire,
									same,
									restricted,
									AdmissibleTableAgreement.At(
										W,
										m,
										b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. &1 * F(b, f(i), f(j))"),
										b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. D(f(i), f(j))"))),
							)
						}),
					)
					extends := a.Have(
						"D extends d",
						"∀i j:num. i < n ∧ j < n ⇒ D(i, j) = d(i, j)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]()
							j := b.FixAs[Nat]()
							below := b.Assume()
							b.Show(
								"F(0) = d holds both labels",
								ByArith(stable.At(b.TermAs[Nat]("0"), i, j), start, below),
							)
						}),
					)
					interpolants := a.Have(
						"D realizes every requested interpolation",
						"∀x y k:num. ∃z:num. D(x, z) = r(k) * D(x, y) ∧ D(z, y) = (&1 - r(k)) * D(x, y)",
						Derive(func(b *Argument) {
							x := b.FixAs[Nat]()
							y := b.FixAs[Nat]()
							k := b.FixAs[Nat]()
							i, request := b.ObtainAs[Nat](
								"the request (x, y, r(k)) is made at some step i",
								"∃i:num. X(i) = x ∧ Y(i) = y ∧ T(i) = r(k)",
								By(covered.At(x, y, k)),
							)
							b.Take(b.TermAs[Nat]("n + i"))
							next := b.TermAs[Nat]("i + 1")
							firstSide := b.Have(
								"D(X(i), n + i) is read in F(i + 1)",
								"D(X(i), n + i) = F(i + 1, X(i), n + i)",
								ByArith(stable.At(next, b.TermAs[Nat]("X(i)"), b.TermAs[Nat]("n + i")), requests.At(i)),
							)
							secondSide := b.Have(
								"D(n + i, Y(i)) is read in F(i + 1)",
								"D(n + i, Y(i)) = F(i + 1, n + i, Y(i))",
								ByArith(stable.At(next, b.TermAs[Nat]("n + i"), b.TermAs[Nat]("Y(i)")), requests.At(i)),
							)
							whole := b.Have(
								"D(X(i), Y(i)) is read in F(i)",
								"D(X(i), Y(i)) = F(i, X(i), Y(i))",
								ByArith(stable.At(i, b.TermAs[Nat]("X(i)"), b.TermAs[Nat]("Y(i)")), requests.At(i)),
							)
							b.Show(
								"the label n + i inserted at step i divides the segment as requested",
								By(nested.At(i), whole, firstSide, secondSide, request),
							)
						}),
					)
					a.Take(D)
					a.Show(
						"the diagonal D is the stable table",
						By(admissible, extends, interpolants),
					)
				})
			// The requests at the fractions r(k) give a countable admissible table extending d with
			// exact interpolants at every fraction r(k).
			countable := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). ∀n:num. ∀d:(num → num → real). ∀r:(num → real).",
				Hypotheses: []string{
					"wire_family(W)",
					"W(n, d)",
					"0 < n",
					"∀k:num. &0 ≤ r(k) ∧ r(k) ≤ &1",
				},
				Conclusion: "∃D:(num → num → real). " +
					"    (∀m:num. ∀f:(num → num). W(m, λi:num. λj:num. D(f(i), f(j)))) ∧ " +
					"    (∀i j:num. i < n ∧ j < n ⇒ D(i, j) = d(i, j)) ∧ " +
					"    (∀x y k:num. ∃z:num. D(x, z) = r(k) * D(x, y) ∧ D(z, y) = (&1 - r(k)) * D(x, y))",
			},
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					n *Expr[Nat],
					d *Arrow2[Nat, Nat, Real],
					r *Arrow[Nat, Real],
					wire, admissible, positive, fractions Fact,
				) {
					X, Y, T, scheduled := a.Obtain3As[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Real]](
						"schedule the requests",
						"∃X Y:(num → num). ∃T:(num → real). "+
							"    (∀k:num. X(k) < n + k ∧ Y(k) < n + k ∧ &0 ≤ T(k) ∧ T(k) ≤ &1) ∧ "+
							"    (∀x y k:num. ∃i:num. X(i) = x ∧ Y(i) = y ∧ T(i) = r(k))",
						By(positive, fractions, At(schedule, n, r)),
					)
					F, tables := a.ObtainAs[Fun3[Nat, Nat, Nat, Real]](
						"insert them one at a time into nested tables F(m)",
						"∃F:(num → num → num → real). "+
							"    F(0) = d ∧ "+
							"    (∀m:num. "+
							"        W(n + m, F(m)) ∧ "+
							"        (∀i j:num. i < n + m ∧ j < n + m ⇒ F(m + 1, i, j) = F(m, i, j)) ∧ "+
							"        F(m + 1, X(m), n + m) = T(m) * F(m, X(m), Y(m)) ∧ "+
							"        F(m + 1, n + m, Y(m)) = (&1 - T(m)) * F(m, X(m), Y(m)))",
						By(wire, admissible, scheduled, At(nestedTables, W, n, d, X, Y, T)),
					)
					a.Show(
						"the diagonal of the nested tables is the countable table",
						By(wire, scheduled, tables, At(diagonal, W, n, d, X, Y, T, r, F)),
					)
				})
			// Exact interpolants at a dense set of fractions give approximate interpolants at every
			// fraction t, no farther from o than the farther endpoint.
			approximateInterpolants := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀D:(A → A → real). " +
					"∀r:(num → real). " +
					"∀o x y:A. " +
					"∀t e:real.",
				Hypotheses: []string{
					"wire_family(W)",
					"∀n:num. ∀f:(num → A). W(n, λi:num. λj:num. D(f(i), f(j)))",
					"∀i:num. &0 ≤ r(i) ∧ r(i) ≤ &1",
					"∀t e:real. &0 ≤ t ∧ t ≤ &1 ∧ &0 < e ⇒ ∃i:num. |r(i) - t| < e",
					"∀x y:A. ∀i:num. ∃z:A. D(x, z) = r(i) * D(x, y) ∧ D(z, y) = (&1 - r(i)) * D(x, y)",
					"&0 ≤ t",
					"t ≤ &1",
					"&0 < e",
				},
				Conclusion: "∃z:A. " +
					"    |D(x, z) - t * D(x, y)| < e ∧ " +
					"    |D(z, y) - (&1 - t) * D(x, y)| < e ∧ " +
					"    D(o, z) ≤ max(D(o, x), D(o, y))",
			},
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					D *Arrow2[A, A, Real],
					r *Arrow[Nat, Real],
					wire, tables, fractions, dense, exact Fact,
					o, x, y *Expr[A],
					t, e *Expr[Real],
					tNonneg, tAtMostOne, ePositive Fact,
				) {
					laws := a.Conjuncts(
						GroupPremises(
							wire,
							tables,
							At(ctx.AtTypeVars(AdmissibleBusemannPseudometric, TypeBinder.BindA[A]()), W, D)),
						"D is a pseudometric",
						"D is convex in Busemann's sense")
					nonneg := a.Have(
						"D(x, y) is nonnegative",
						"&0 ≤ D(x, y)",
						By(set_basic.InUniv, Read(metric_space.PseudometricDistNonneg, laws[0]).At(x, y)),
					)
					E, EDef := a.LetAs[Real]("E", "e / (&1 + D(x, y))")
					scale := a.Have(
						"E is positive, and E·D(x, y) < e",
						"&0 < E ∧ E * D(x, y) < e",
						ByArith(EDef, nonneg, ePositive),
					)
					i, near := a.ObtainAs[Nat](
						"a fraction r(i) lies within E of t",
						"∃i:num. |r(i) - t| < E",
						By(dense.At(t, E), scale, tNonneg, tAtMostOne, ePositive),
					)
					z, divides := a.ObtainAs[A](
						"a point z divides the segment from x to y in the ratio r(i)",
						"∃z:A. D(x, z) = r(i) * D(x, y) ∧ D(z, y) = (&1 - r(i)) * D(x, y)",
						By(exact.At(x, y, i)),
					)
					a.Take(z)
					gaps := a.Have(
						"both sides of z are off by |r(i) − t|·D(x, y)",
						"|D(x, z) - t * D(x, y)| = |r(i) - t| * D(x, y) ∧ "+
							"|D(z, y) - (&1 - t) * D(x, y)| = |r(i) - t| * D(x, y)",
						ByArith(
							nonneg,
							divides,
							real_sgn_abs.AbsMul.At(a.TermAs[Real]("r(i) - t"), a.TermAs[Real]("D(x, y)")),
							real_sgn_abs.AbsMul.At(a.TermAs[Real]("t - r(i)"), a.TermAs[Real]("D(x, y)"))),
					)
					radius := a.Have(
						"z is no farther from o than the farther of x and y",
						"D(o, z) ≤ max(D(o, x), D(o, y))",
						By(
							laws[0],
							laws[1],
							fractions.At(i),
							divides,
							At(
								ctx.AtTypeVars(metric_space.InterpolantRadiusBound, TypeBinder.BindA[A]()),
								D,
								o,
								x,
								y,
								z,
								a.TermAs[Real]("r(i)"))),
					)
					a.Show(
						"|r(i) − t|·D(x, y) ≤ E·D(x, y) < e",
						ByArith(nonneg, radius, near, gaps, scale),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					n *Expr[Nat],
					d *Arrow2[Nat, Nat, Real],
					wire, admissible, positive Fact,
				) {
					r, dense := a.ObtainAs[Fun[Nat, Real]](
						"take a sequence r of fractions dense in [0, 1]",
						"∃r:(num → real). "+
							"    (∀k:num. &0 ≤ r(k) ∧ r(k) ≤ &1) ∧ "+
							"    (∀t e:real. &0 ≤ t ∧ t ≤ &1 ∧ &0 < e ⇒ ∃k:num. |r(k) - t| < e)",
						By(DenseSequenceInUnitInterval),
					)
					K, countableTable := a.ObtainAs[Fun2[Nat, Nat, Real]](
						"extend d to a countable admissible table K with exact interpolants at every r(k)",
						"∃K:(num → num → real). "+
							"    (∀m:num. ∀f:(num → num). W(m, λi:num. λj:num. K(f(i), f(j)))) ∧ "+
							"    (∀i j:num. i < n ∧ j < n ⇒ K(i, j) = d(i, j)) ∧ "+
							"    (∀x y k:num. ∃z:num. K(x, z) = r(k) * K(x, y) ∧ K(z, y) = (&1 - r(k)) * K(x, y))",
						By(wire, admissible, positive, dense, At(countable, W, n, d, r)),
					)
					approximate := a.Have(
						"so K has approximate interpolants at every fraction, no farther from 0 than their endpoints",
						Statement{
							Binders: "∀o x y:num. ∀t e:real.",
							Hypotheses: []string{
								"&0 ≤ t",
								"t ≤ &1",
								"&0 < e",
							},
							Conclusion: "∃z:num. " +
								"    |K(x, z) - t * K(x, y)| < e ∧ " +
								"    |K(z, y) - (&1 - t) * K(x, y)| < e ∧ " +
								"    K(o, z) ≤ max(K(o, x), K(o, y))",
						},
						By(
							wire,
							dense,
							countableTable,
							At(ctx.AtTypeVars(approximateInterpolants, TypeBinder.BindA[Nat]()), W, K, r)),
					)
					emptyFamily := a.Have(
						"the empty family has the finite intersection property",
						"∀G:set(set(num)). finite(G) ∧ G ⊆ ∅ ⇒ ∃i:num. ∀S:set(num). S ∈ G ⇒ i ∈ S",
						BySets(),
					)
					U, tails := a.ObtainAs[Set[Set[Nat]]](
						"take an ultrafilter U on the indices containing every tail",
						"∃U:set(set(num)). ultra_on(U) ∧ (∀k:num. {i:num | k ≤ i} ∈ U)",
						By(emptyFamily, ultrafilter.FilterExtension.At(a.TermAs[Set[Set[Nat]]]("∅"))),
					)
					_, D, completion := a.Obtain2As[
						Fun2[Nat, Prod[Real, Fun[Nat, Nat]], Nat],
						Fun2[Prod[Real, Fun[Nat, Nat]], Prod[Real, Fun[Nat, Nat]], Real],
					](
						"the constant sequence of copies of K has a pointed ultralimit "+
							"D along U, its labels moved to 0 by C beyond their radius",
						"∃C:(num → prod(real, num → num) → num). "+
							"∃D:(prod(real, num → num) → prod(real, num → num) → real). "+
							"    (∀h:num. ∀p:prod(real, num → num). "+
							"        K(0, snd(p, h)) ≤ max(&0, fst(p)) ⇒ C(h, p) = snd(p, h)) ∧ "+
							"    (∀p q:prod(real, num → num). "+
							"        ultra_limit(U, real_topology, λh:num. K(C(h, p), C(h, q)), D(p, q))) ∧ "+
							"    (∀n:num. ∀f:(num → prod(real, num → num)). W(n, λi:num. λj:num. D(f(i), f(j)))) ∧ "+
							"    (∀p q:prod(real, num → num). ∀t:real. "+
							"        &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        ∃z:prod(real, num → num). D(p, z) = t * D(p, q) ∧ D(z, q) = (&1 - t) * D(p, q))",
						By(
							wire,
							approximate,
							tails,
							countableTable,
							At(
								ctx.AtTypeVars(AdmissiblePointedUltralimit, TypeBinder.BindA[Nat]()),
								W,
								U,
								a.TermAs[Fun3[Nat, Nat, Nat, Real]]("λh:num. K"),
								a.TermAs[Fun[Nat, Nat]]("λh:num. 0"))),
					)
					E, embeddingDef := a.LetAs[Fun[Nat, Prod[Real, Fun[Nat, Nat]]]]("E", "λi:num. (K(0, i), λh:num. i)")
					kept := a.Have(
						"C keeps the constant sequence of every label i",
						"∀h i:num. C(h, E(i)) = i",
						Derive(func(b *Argument) {
							b.FixAs[Nat]()
							b.FixAs[Nat]()
							label := b.Have(
								"E(i) carries the radius K(0, i) and the constant sequence i",
								"fst(E(i)) = K(0, i) ∧ snd(E(i), h) = i",
								By(
									Normalized,
									embeddingDef,
									pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, Nat]]()),
									pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, Nat]]())),
							)
							within := b.Have(
								"i lies within that radius of 0",
								"K(0, snd(E(i), h)) ≤ max(&0, fst(E(i)))",
								ByArith(label, real_sup_inf.RealMaxDef.At(b.TermAs[Real]("&0"), b.TermAs[Real]("fst(E(i))"))),
							)
							b.Show(
								"so C keeps it",
								By(within, label, completion),
							)
						}),
					)
					extends := a.Have(
						"D extends d through E",
						"∀i j:num. i < n ∧ j < n ⇒ D(E(i), E(j)) = d(i, j)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]()
							j := b.FixAs[Nat]()
							below := b.Assume()
							constant := b.Have(
								"the distances of the kept copies of i and j are constant",
								"(λh:num. K(C(h, E(i)), C(h, E(j)))) = λh:num. K(i, j)",
								Funext(),
								b.ForEach(func(h *Expr[Nat]) Action {
									return By(Normalized, kept.At(h, i), kept.At(h, j))
								}),
							)
							limitOfKept := b.Have(
								"D(E(i), E(j)) is the ultralimit of the distances of the kept copies",
								"ultra_limit(U, real_topology, λh:num. K(C(h, E(i)), C(h, E(j))), D(E(i), E(j)))",
								By(completion),
							)
							constantLimit := b.Have(
								"so it is the ultralimit of the constant K(i, j)",
								"ultra_limit(U, real_topology, λh:num. K(i, j), D(E(i), E(j)))",
								By(constant, limitOfKept),
							)
							approaches := b.Have(
								"the constant K(i, j) is within every e > 0 of itself on every index",
								"∀e:real. &0 < e ⇒ {h:num | |K(i, j) - K(i, j)| < e} ∈ U",
								Derive(func(c *Argument) {
									c.FixAs[Real]()
									ePositive := c.Assume()
									vanishing := c.Have(
										"|K(i, j) − K(i, j)| = 0 < e",
										"|K(i, j) - K(i, j)| < e",
										ByArith(ePositive),
									)
									everyIndex := c.Have(
										"so the set holds every index",
										"{h:num | |K(i, j) - K(i, j)| < e} = {h:num | 0 ≤ h}",
										BySets(vanishing, nat_order.ZeroLessEq),
									)
									c.Show(
										"it is the tail from 0, a set of U",
										By(everyIndex, tails),
									)
								}),
							)
							same := b.Have(
								"an ultralimit is the value approached, so D(E(i), E(j)) = K(i, j)",
								"D(E(i), E(j)) = K(i, j)",
								By(
									approaches,
									tails,
									constantLimit,
									At(
										ctx.AtTypeVars(RealUltralimitUnique, TypeBinder.BindI[Nat]()),
										U,
										b.TermAs[Fun[Nat, Real]]("λh:num. K(i, j)"),
										b.TermAs[Real]("D(E(i), E(j))"),
										b.TermAs[Real]("K(i, j)"))),
							)
							b.Show(
								"which is d(i, j), K extending d",
								By(same, below, countableTable),
							)
						}),
					)
					a.Take(D)
					a.Take(E)
					a.Show(
						"D and E realize d in a geodesic admissible pseudometric",
						By(completion, extends),
					)
				})
		}),
})}

// TangentConeUltralimit — an admissible geodesic pseudometric has a tangent cone at every
// point o: along an ultrafilter containing the tails, the dilations (h + 1)·D about o have a
// pointed ultralimit H, admissible and geodesic, since each dilation is admissible and the
// exact interpolants of D interpolate it within the radius of their endpoints.
var TangentConeUltralimit = tangentConeUltralimitThm{family.Add(registry.ProofEntry{
	Name: "TangentConeUltralimit",
	Key:  "prop_6cf6749f0a5358b4",
	Build: family.Theorem(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀D:(A → A → real). ∀o:A.",
		Hypotheses: []string{
			"wire_family(W)",
			"∀n:num. ∀f:(num → A). W(n, λi:num. λj:num. D(f(i), f(j)))",
			"∀x y:A. ∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ ∃z:A. D(x, z) = t * D(x, y) ∧ D(z, y) = (&1 - t) * D(x, y)",
		},
		Conclusion: "∃U:set(set(num)). " +
			"    ultra_on(U) ∧ " +
			"    (∀k:num. {i:num | k ≤ i} ∈ U) ∧ " +
			"    (∃C:(num → prod(real, num → A) → A). ∃H:(prod(real, num → A) → prod(real, num → A) → real). " +
			"        (∀h:num. ∀p:prod(real, num → A). " +
			"            &(h + 1) * D(o, snd(p, h)) ≤ max(&0, fst(p)) ⇒ C(h, p) = snd(p, h)) ∧ " +
			"        (∀p q:prod(real, num → A). " +
			"            ultra_limit(U, real_topology, λh:num. &(h + 1) * D(C(h, p), C(h, q)), H(p, q))) ∧ " +
			"        (∀n:num. ∀f:(num → prod(real, num → A)). W(n, λi:num. λj:num. H(f(i), f(j)))) ∧ " +
			"        (∀p q:prod(real, num → A). ∀t:real. " +
			"            &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"            ∃z:prod(real, num → A). H(p, z) = t * H(p, q) ∧ H(z, q) = (&1 - t) * H(p, q)))",
	}, func(
		a *Argument,
		W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
		D *Arrow2[A, A, Real],
		o *Expr[A],
		wire, tables, geodesic Fact,
	) {
		X, dilationDef := a.LetAs[Fun3[Nat, A, A, Real]]("X", "λh:num. λx:A. λy:A. &(h + 1) * D(x, y)")
		emptyFamily := a.Have(
			"the empty family has the finite intersection property",
			"∀G:set(set(num)). finite(G) ∧ G ⊆ ∅ ⇒ ∃i:num. ∀S:set(num). S ∈ G ⇒ i ∈ S",
			BySets(),
		)
		U, tails := a.ObtainAs[Set[Set[Nat]]](
			"take an ultrafilter U on the indices containing every tail",
			"∃U:set(set(num)). ultra_on(U) ∧ (∀k:num. {i:num | k ≤ i} ∈ U)",
			By(emptyFamily, ultrafilter.FilterExtension.At(a.TermAs[Set[Set[Nat]]]("∅"))),
		)
		a.Take(U)
		laws := a.Conjuncts(
			a.Unfolded(wire, WireFamilyDef),
			"admissible tables carry the metric and extension laws",
			"the family is closed under approximation")
		dilated := a.Have(
			"every dilation X(h) = (h + 1)·D is admissible",
			"∀h n:num. ∀f:(num → A). W(n, λi:num. λj:num. X(h, f(i), f(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				n := b.FixAs[Nat]()
				f := b.FixAs[Fun[Nat, A]]()
				factor := b.Have(
					"h + 1 is positive",
					"&0 < &(h + 1)",
					ByArith(),
				)
				rescale := b.Have(
					"the family rescales and restricts the table of D on f",
					Statement{
						Binders: "∀m:num. ∀g:(num → num). ∀s:real.",
						Hypotheses: []string{
							"&0 < s",
							"∀i:num. i < m ⇒ g(i) < n",
						},
						Conclusion: "W(m, λi:num. λj:num. s * D(f(g(i)), f(g(j))))",
					},
					By(laws[0].At(n, b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. D(f(i), f(j))")), tables.At(n, f)),
				)
				rescaled := b.Have(
					"so the table of D on f, rescaled by h + 1, is admissible",
					"W(n, λi:num. λj:num. &(h + 1) * D(f(i), f(j)))",
					By(rescale.At(n, b.TermAs[Fun[Nat, Nat]]("λi:num. i"), b.TermAs[Real]("&(h + 1)")), factor),
				)
				b.Show(
					"it is the table of X(h) on f",
					By(rescaled, dilationDef),
				)
			}),
		)
		interpolants := a.Have(
			"the exact interpolants of D interpolate every dilation within the larger radius about o",
			Statement{
				Binders: "∀h:num. ∀x y:A. ∀t e:real.",
				Hypotheses: []string{
					"&0 ≤ t",
					"t ≤ &1",
					"&0 < e",
				},
				Conclusion: "∃z:A. " +
					"    |X(h, x, z) - t * X(h, x, y)| < e ∧ " +
					"    |X(h, z, y) - (&1 - t) * X(h, x, y)| < e ∧ " +
					"    X(h, o, z) ≤ max(X(h, o, x), X(h, o, y))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				x := b.FixAs[A]()
				y := b.FixAs[A]()
				t := b.FixAs[Real]()
				b.FixAs[Real]()
				bounds := b.Assume()
				z, divides := b.ObtainAs[A](
					"take z dividing the segment from x to y in the ratio t",
					"∃z:A. D(x, z) = t * D(x, y) ∧ D(z, y) = (&1 - t) * D(x, y)",
					By(geodesic.At(x, y, t), bounds),
				)
				b.Take(z)
				radius := b.Have(
					"z is no farther from o than the farther of x and y",
					"D(o, z) ≤ max(D(o, x), D(o, y))",
					By(
						wire,
						tables,
						At(b.Ctx().AtTypeVars(AdmissibleBusemannPseudometric, TypeBinder.BindA[A]()), W, D),
						divides,
						bounds,
						At(
							b.Ctx().AtTypeVars(metric_space.InterpolantRadiusBound, TypeBinder.BindA[A]()), D, o, x, y, z, t)),
				)
				factor := b.Have(
					"h + 1 is positive",
					"real_of_num(0) < real_of_num(h + 1)",
					ByArith(),
				)
				fromX := b.Have(
					"X(h, x, z) is exactly t·X(h, x, y)",
					"|X(h, x, z) - t * X(h, x, y)| < e",
					ByArith(dilationDef, divides, bounds),
				)
				toY := b.Have(
					"X(h, z, y) is exactly (1 − t)·X(h, x, y)",
					"|X(h, z, y) - (&1 - t) * X(h, x, y)| < e",
					ByArith(dilationDef, divides, bounds),
				)
				within := b.Have(
					"dilating by h + 1 keeps z within the larger radius",
					"X(h, o, z) ≤ max(X(h, o, x), X(h, o, y))",
					ByArith(
						dilationDef,
						radius,
						factor,
						real_sup_inf.RealMaxDef.At(b.TermAs[Real]("D(o, x)"), b.TermAs[Real]("D(o, y)")),
						real_sup_inf.RealMaxDef.At(
							b.TermAs[Real]("&(h + 1) * D(o, x)"),
							b.TermAs[Real]("&(h + 1) * D(o, y)"))),
				)
				b.Show(
					"z interpolates the dilation",
					By(fromX, toY, within),
				)
			}),
		)
		C, H, completion := a.Obtain2As[
			Fun2[Nat, Prod[Real, Fun[Nat, A]], A],
			Fun2[Prod[Real, Fun[Nat, A]], Prod[Real, Fun[Nat, A]], Real],
		](
			"the dilations have a pointed ultralimit H along U about o",
			"∃C:(num → prod(real, num → A) → A). ∃H:(prod(real, num → A) → prod(real, num → A) → real). "+
				"    (∀h:num. ∀p:prod(real, num → A). "+
				"        X(h, o, snd(p, h)) ≤ max(&0, fst(p)) ⇒ C(h, p) = snd(p, h)) ∧ "+
				"    (∀p q:prod(real, num → A). "+
				"        ultra_limit(U, real_topology, λh:num. X(h, C(h, p), C(h, q)), H(p, q))) ∧ "+
				"    (∀n:num. ∀f:(num → prod(real, num → A)). W(n, λi:num. λj:num. H(f(i), f(j)))) ∧ "+
				"    (∀p q:prod(real, num → A). ∀t:real. "+
				"        &0 ≤ t ∧ t ≤ &1 ⇒ "+
				"        ∃z:prod(real, num → A). H(p, z) = t * H(p, q) ∧ H(z, q) = (&1 - t) * H(p, q))",
			By(
				wire,
				interpolants,
				dilated,
				tails,
				At(
					a.Ctx().AtTypeVars(AdmissiblePointedUltralimit, TypeBinder.BindA[A]()),
					W,
					U,
					X,
					a.TermAs[Fun[Nat, A]]("λh:num. o"))),
		)
		a.Show(
			"U, C and H make the tangent cone at o",
			SplitConjAll(
				Case(
					"U is an ultrafilter",
					By(tails),
				),
				Case(
					"containing every tail",
					By(tails),
				),
				Case(
					"along which the dilations converge to H",
					Derive(func(b *Argument) {
						b.Take(C)
						b.Take(H)
						b.Show(
							"X(h) is the dilation (h + 1)·D",
							By(dilationDef, completion),
						)
					}),
				),
			),
		)
	}),
})}
