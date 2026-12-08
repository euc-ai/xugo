package curve_point_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	rf "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula_combinators"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	rp "github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	card "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	fs "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	ns "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartPointSignatureFormula — on one signature of points of the first chart,
// whose legal parameters are the zeros of finitely many polynomials and whose
// two chart ideals and residues are polynomial in the parameters, the
// comparison of the classes of the two point products along i and j, with the
// coordinates in J pinned to the evaluations ξ at the point, is a ring formula
// over the constants in the coordinate values of the point: the comparison is
// an extension test definable over k (ParametricClassEqualityDefinable), its
// projection with the pins is one formula (GuardedPinnedProjection), and that
// formula reads on the chart (PinnedFormulaOnChart).
var ChartPointSignatureFormula = chartPointSignatureFormulaThm{family.Add(registry.ProofEntry{
	Name: "ChartPointSignatureFormula",
	Key:  "prop_86c6e09854294c69",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k U V W:set(A). " +
			"∀t:A. " +
			"∀I:set(B). " +
			"∀n:num. " +
			"∀i j:list(B). " +
			"∀N:((num → A) → B → prod(set(A), set(A))). " +
			"∀valid:((num → A) → bool). " +
			"∀J:set(num). " +
			"∀ξ:(num → A).",
		Hypotheses: []string{
			"curve_over_line(L, k, t, U, V, W)",
			"∀P:prod(set(A), set(A)). «closed»(P) ⇒ biaffine_regular_point(field_ring(L), k, U, V, W, P)",
			"list_length(i) = list_length(j)",
			"∀b:B. list_member(b, list_append(i, j)) ⇒ b ∈ I",
			"∀l:num. l < n ⇒ ξ(l) ∈ U",
			"∀l:num. l ∈ J ⇒ l < n",
			"∃Z:set((num → num) → A). " +
				"∃J₀ J₁:(B → set(A)). " +
				"∃H₀ H₁:(B → A → (num → num) → A). " +
				"∃c d:(B → (num → num) → A). " +
				"    «chartsAt»(n, Z, J₀, J₁, H₀, H₁, c, d, valid, N)",
		},
		Conclusion: "∃ζ:(num → A). ∃ψ:fo_formula((num → num) → int). " +
			"    (∀l:num. ζ(l) ∈ U) ∧ " +
			"    polynomial_formula_wf(ψ) ∧ " +
			"    (∀P:prod(set(A), set(A)). «affine»(P) ⇒ («cond»(P) ⇔ «proj»(ζ, ψ, P)))",
		Abbrev: Abbrev{
			{Name: "seg", Text: "{l:num | l < n}"},
			{Name: "ev", Text: "regular_point_evaluation(field_ring(L), k, U, V)"},
			{Name: "env", Text: "λw:(num → A). λP:prod(set(A), set(A)). λl:num. «ev»(P, w(l))"},
			{Name: "pinnedTo", Text: "λu:(num → A). λv:(num → A). ∀l:num. l ∈ J ⇒ u(l) = v(l)"},
			// The product of the points along a word, at the parameters u, and the comparison of
			// the classes of the products along i and j.
			{Name: "product", Text: "λu:(num → A). λw:list(B). " +
				"    list_monoid_product(lattice_pair_mul(field_ring(L), U, V), (U, V), list_map(N(u), w))"},
			{Name: "classEq", Text: "λu:(num → A). " +
				"    curve_pair_class(field_ring(L), «product»(u, i)) = " +
				"    curve_pair_class(field_ring(L), «product»(u, j))"},
			// A point P passes when some legal parameters, pinned at J to the evaluations ξ at P,
			// compare the classes.
			{Name: "cond", Text: "λP:prod(set(A), set(A)). ∃u:(num → A). " +
				"    «total»(u) ∧ valid(u) ∧ «pinnedTo»(u, «env»(ξ, P)) ∧ «classEq»(u)"},
			{Name: "proj", Text: "λζ:(num → A). λψ:fo_formula((num → num) → int). λP:prod(set(A), set(A)). " +
				"    ring_formula_eval(restrict_field(L, k), «env»(ζ, P), ψ)"},
			{Name: "typed0", Text: "∀b:B. " +
				"    b ∈ I ⇒ finite(J₀(b)) ∧ (∀z:A. z ∈ J₀(b) ⇒ H₀(b, z) ∈ polynomial_algebra(«C0», «seg»))"},
			{Name: "typed1", Text: "∀b:B. " +
				"    b ∈ I ⇒ finite(J₁(b)) ∧ (∀z:A. z ∈ J₁(b) ⇒ H₁(b, z) ∈ polynomial_algebra(«C1», «seg»))"},
			{Name: "residues", Text: "∀u:(num → A). ∀b:B. " +
				"    «total»(u) ∧ valid(u) ∧ b ∈ I ⇒ " +
				"    biaffine_regular_point(field_ring(L), k, U, V, W, N(u, b)) ∧ " +
				"    «val»(u, c(b)) ∈ k ∧ " +
				"    «val»(u, d(b)) ∈ k ∧ " +
				"    L.sub(t, «val»(u, c(b))) ∈ fst(N(u, b)) ∧ " +
				"    L.sub(L.inv(t), «val»(u, d(b))) ∈ snd(N(u, b)) ∧ " +
				"    fst(N(u, b)) = «span»(«C0», H₀(b), J₀(b), u) ∧ " +
				"    snd(N(u, b)) = «span»(«C1», H₁(b), J₁(b), u)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, U, V, W *Expr[Set[A]],
		t *Expr[A],
		I *Expr[Set[B]],
		n *Expr[Nat],
		i, j *Expr[list.List[B]],
		N *Expr[Fun[Fun[Nat, A], Fun[B, Prod[Set[A], Set[A]]]]],
		valid *Expr[Fun[Fun[Nat, A], Bool]],
		J *Expr[Set[Nat]],
		ξ *Expr[Fun[Nat, A]],
		curve, regular, length, labels, lookup, bounds, charts Fact,
	) {
		type poly = pointParameterPolynomial
		each := a.Have(
			"each choice of chart data for the signature gives the formula",
			Statement{
				Binders: "∀Z:set((num → num) → A). " +
					"∀J₀ J₁:(B → set(A)). " +
					"∀H₀ H₁:(B → A → (num → num) → A). " +
					"∀c d:(B → (num → num) → A).",
				Hypotheses: []string{
					"«chartsAt»(n, Z, J₀, J₁, H₀, H₁, c, d, valid, N)",
				},
				Conclusion: "∃ζ:(num → A). ∃ψ:fo_formula((num → num) → int). " +
					"    (∀l:num. ζ(l) ∈ U) ∧ " +
					"    polynomial_formula_wf(ψ) ∧ " +
					"    (∀P:prod(set(A), set(A)). «affine»(P) ⇒ («cond»(P) ⇔ «proj»(ζ, ψ, P)))",
			},
			Derive(func(y *Argument) {
				Z := y.FixAs[Set[poly]]("Z")
				J0 := y.FixAs[Fun[B, Set[A]]]("J₀")
				J1 := y.FixAs[Fun[B, Set[A]]]("J₁")
				H0 := y.FixAs[Fun[B, Fun[A, poly]]]("H₀")
				H1 := y.FixAs[Fun[B, Fun[A, poly]]]("H₁")
				c := y.FixAs[Fun[B, poly]]("c")
				d := y.FixAs[Fun[B, poly]]("d")
				presentation := y.Assume()
				type vals = Fun[Nat, A]
				type point = Prod[Set[A], Set[A]]
				type form = fo.Formula[IntegerPolynomial]
				LL := y.TermAs[field.FieldOps[A]]("L")
				FF := y.TermAs[field.FieldOps[A]]("restrict_field(L, k)")
				S := y.TermAs[Set[Nat]]("«seg»")
				id := y.TermAs[Fun[Nat, Nat]]("λi:num. i")
				class := y.TermAs[Fun[vals, Bool]]("«classEq»")
				h := y.Conjuncts(
					presentation,
					"the legality equations are finite",
					"their polynomials use the first parameter block",
					"both chart index sets are finite",
					"the first generators use this parameter block",
					"the second generators use this parameter block",
					"both scalar residues use the parameter block",
					"the scalar equations test legality",
					"the decoded point has the indicated components",
					"the two linear forms belong to the respective ideals",
					"legality depends on the initial block",
					"the decoded point depends on the initial block")
				typ0 := y.Have(
					"the first chart has its finite family of polynomial generators",
					"«typed0»",
					Derive(func(z *Argument) {
						b := z.FixAs[B]("b")
						in := z.Assume()
						family := z.Have(
							"every active first-chart generator is a polynomial",
							"∀g:A. g ∈ J₀(b) ⇒ H₀(b, g) ∈ polynomial_algebra(«C0», «seg»)",
							z.ForEach(func(g *Expr[A]) Action { return By(in, h[3].At(b, g)) }))
						z.Show(
							"collect its finite index and its polynomial family",
							By(in, h[2].At(b), family))
					}))
				typ1 := y.Have(
					"the second chart has its finite family of polynomial generators",
					"«typed1»",
					Derive(func(z *Argument) {
						b := z.FixAs[B]("b")
						in := z.Assume()
						family := z.Have(
							"every active second-chart generator is a polynomial",
							"∀g:A. g ∈ J₁(b) ⇒ H₁(b, g) ∈ polynomial_algebra(«C1», «seg»)",
							z.ForEach(func(g *Expr[A]) Action { return By(in, h[4].At(b, g)) }))
						z.Show(
							"collect its finite index and its polynomial family",
							By(in, h[2].At(b), family))
					}))
				R := y.TermAs[RingOps[A]]("field_ring(L)")
				K := y.TermAs[RingOps[A]]("«K»")
				sf := y.Have(
					"the constant field is a subfield",
					"subfield(L, k)",
					By(curve, L, algebraic_curve.CurveOverItsLine.Read(L).At(k, U, V, W, t)))
				ring := y.Have(
					"the constants form a commutative ring",
					"comm_ring_on(«K»)",
					By(sf, L, field.SubfieldSubring.At(LL, k), field.RingOn.Read(L), cr.SubringRingOn.At(R, k)))
				car := y.Have(
					"whose carrier is k",
					"«K».carrier = k",
					Simp(Fwd(mr.RestrictRingDef)),
					Basic())
				pts := y.Have(
					"legal points have the required residues and the two chart presentations",
					"«residues»",
					Derive(func(z *Argument) {
						u := z.FixAs[vals]("u")
						b := z.FixAs[B]("b")
						req := z.Conjuncts(
							z.Assume(),
							"the tuple is scalar-valued",
							"the signature is legal",
							"the label is active")
						factors := z.Conjuncts(
							GroupPremises(req[0], req[1], req[2], h[8].At(u, b)),
							"the decoded point is closed",
							"the first linear factor belongs to its first ideal",
							"the second linear factor belongs to its second ideal")
						P := z.TermAs[point]("N(u, b)")
						cc := z.TermAs[poly]("c(b)")
						dd := z.TermAs[poly]("d(b)")
						ok := z.Simplified(GroupPremises(req[2], h[5].At(b)))
						onSegment := z.Have(
							"the tuple takes constant values on the parameter segment",
							"∀i:num. i ∈ «seg» ⇒ u(i) ∈ «K».carrier",
							By(req[0], car))
						values := z.Have(
							"so both residue polynomials take values in the constants",
							"«val»(u, c(b)) ∈ k ∧ «val»(u, d(b)) ∈ k",
							By(
								ring,
								car,
								ok,
								onSegment,
								pe.PolynomialValueIn.At(K, u, S, cc),
								pe.PolynomialValueIn.At(K, u, S, dd)))
						p := z.TermAs[Set[A]]("«span»(«C0», H₀(b), J₀(b), u)")
						q := z.TermAs[Set[A]]("«span»(«C1», H₁(b), J₁(b), u)")
						components := z.Have(
							"projecting the decoded pair gives the two generator ideals",
							"fst(N(u, b)) = «span»(«C0», H₀(b), J₀(b), u) ∧ snd(N(u, b)) = «span»(«C1», H₁(b), J₁(b), u)",
							By(req[0], req[2], h[7].At(u, b), pairs.Fst.At(p, q), pairs.Snd.At(p, q)))
						z.Show(
							"combine regularity, the residues with their differences, and the two components",
							By(factors[0], regular.At(P), values, factors[1], factors[2], components))
					}))
				m, D, compared := y.Unpack2As[Nat, Fun[vals, Bool]](
					GroupPremises(
						curve,
						length,
						labels,
						typ0,
						typ1,
						h[5],
						pts,
						h[9],
						At(Read(curve_degree.ParametricClassEqualityDefinable, L),
							k, U, V, W, t, I, n, n, i, j, J0, J1, H0, H1, N, c, d, valid)),
					"m",
					"D")
				rep := y.Conjuncts(
					compared,
					"the witness block includes the initial slots",
					"a legal list comparison is the projected extension test",
					"the extended test is local to the enlarged block",
					"the test is definable over the constants on the decoded tuple")
				constants := y.Have(
					"an environment of constants is one with a constant at every slot",
					"∀ρ:(num → A). fo_env_ok(k, 𝕌, ρ) ⇔ «total»(ρ)",
					By(fo.EnvOKUniverse))
				fk := y.Have(
					"restriction to the constants is a field",
					"field_on(restrict_field(L, k))",
					By(sf, L, field.SubfieldFieldOn.Read(L).At(k)))
				fields := y.Have(
					"the restricted field has the given scalar ring, zero and carrier",
					"field_ring(restrict_field(L, k)) = «K» ∧ "+
						"restrict_field(L, k).zero = L.zero ∧ "+
						"restrict_field(L, k).carrier = k",
					By(field.RestrictFieldRing.At(LL, k), field.RestrictFieldDef.At(LL, k)))
				op := y.Conjuncts(
					fields,
					"the restricted field ring is the scalar ring",
					"the scalar zero is the ambient zero",
					"the field carrier consists of the constants")
				subset := y.Have(
					"the pins lie in the finite initial segment",
					"J ⊆ «seg»",
					BySets(bounds))
				fin := y.Have(
					"the selected pin set is finite",
					"finite(J)",
					By(subset, ns.HasSizeBelowStrict.At(n), card.HasSizeDef.At(S, n), fs.FiniteSubset.At(J, S)))
				address := y.Have(
					"the free address of each pin and its witness address fit their blocks",
					"∀l:num. l ∈ J ⇒ l < n ∧ l < m",
					Derive(func(z *Argument) {
						x := z.FixAs[Nat]("l")
						in := z.Assume()
						z.Show(
							"the witness cutoff is at least the free cutoff",
							ByArith(in, bounds.At(x), rep[0]))
					}))
				van := y.Have(
					"the scalar equations recognize precisely the legal assignments",
					"∀u:(num → A). «total»(u) ⇒ (valid(u) ⇔ «van»(Z, u))",
					y.ForEach(func(u *Expr[vals]) Action { return By(h[6].At(u)) }))
				polys := y.Have(
					"the legality equations are polynomials over the restricted field",
					"Z ⊆ polynomial_algebra(field_ring(restrict_field(L, k)), «seg»)",
					Simp(Fwd(op[0])),
					By(h[1]))
				legalF := y.Have(
					"the zero set over the restricted field is the legal domain",
					Statement{
						Binders: "∀u:(num → A).",
						Hypotheses: []string{
							"fo_env_ok(k, 𝕌, u)",
						},
						Conclusion: "valid(u) ⇔ " +
							"∀p:((num → num) → A). " +
							"    p ∈ Z ⇒ polynomial_value(field_ring(restrict_field(L, k)), p, u) = restrict_field(L, k).zero",
					},
					Simp(Fwd(op[0]), Fwd(op[1])),
					By(van, constants))
				localF := y.Have(
					"the combined test reads only the first witness coordinates",
					Statement{
						Binders: "∀u v:(num → A).",
						Hypotheses: []string{
							"fo_env_ok(k, 𝕌, u)",
							"fo_env_ok(k, 𝕌, v)",
							"«agreeAt»(m, u, v)",
						},
						Conclusion: "valid(u) ∧ D(u) ⇔ valid(v) ∧ D(v)",
					},
					By(rep[2], constants))
				test := y.Have(
					"the test is definable over the restricted field, its ring spelled as the field's",
					"ring_definable(restrict_field(L, k), "+
						"    n + m, "+
						"    λρ:(num → A). valid(decode_tuple(field_ring(restrict_field(L, k)), m, n, ρ)), "+
						"    λρ:(num → A). D(decode_tuple(field_ring(restrict_field(L, k)), m, n, ρ)))",
					Simp(Fwd(op[0])),
					By(rep[3]))
				projection := y.Unfolded(
					GroupPremises(
						fk,
						rep[0],
						h[0],
						polys,
						legalF,
						fin,
						address,
						localF,
						test,
						At(rf.GuardedPinnedProjection, FF, n, m, n, Z, valid, D, J, id, id)),
					rf.RingDefinableDef)
				start := y.TermAs[Nat]("n + m")
				here := y.Have(
					"the private block may start right after the witness block",
					"n + m ≤ n + m",
					ByArith())
				b, sigma, psi, pinned := y.Unpack3As[Nat, vals, form](
					GroupPremises(here, projection.At(start)),
					"b",
					"σ",
					"ψ")
				pr := y.Conjuncts(
					pinned,
					"the private coefficient block is above the witnesses",
					"the private coefficients are scalar-valued",
					"the pinned formula is well formed",
					"the formula projects the extended test with all required pins")
				values := y.Simplified(pr[1], Fwd(constants))
				tests := y.Have(
					"on environments of constants carrying the private "+
						"block from n on, the formula is the pinned extended test",
					Statement{
						Binders: "∀η:(num → A).",
						Hypotheses: []string{
							"«total»(η)",
							"∀i:num. n ≤ i ∧ i < b ⇒ η(i) = σ(i)",
						},
						Conclusion: "ring_formula_eval(restrict_field(L, k), η, ψ) ⇔ " +
							"∃u:(num → A). «total»(u) ∧ «pinnedTo»(u, η) ∧ (valid(u) ∧ D(u))",
					},
					Derive(func(z *Argument) {
						eta := z.FixAs[vals]("η")
						held := z.Conjuncts(
							z.Assume(),
							"the environment takes constant values",
							"it carries the private block from n on")
						past := z.Have(
							"so it carries the block from n + m on, past the witnesses",
							"∀i:num. n + m ≤ i ∧ i < b ⇒ η(i) = σ(i)",
							Derive(func(x *Argument) {
								r := x.FixAs[Nat]("r")
								active := x.Assume()
								after := x.Have(
									"the index follows the free prefix",
									"n ≤ r",
									ByArith(active))
								x.Show(
									"read its private coefficient",
									By(after, active, held[1].At(r)))
							}))
						z.Show(
							"the projected formula reads the pinned extended test there",
							Simp(Rev(constants)),
							By(held[0], constants.At(eta), past, pr[3].At(eta)))
					}))
				wlocal := y.Have(
					"the legal domain is unchanged by an extension with the same prefix",
					"∀u v:(num → A). «total»(u) ∧ «total»(v) ∧ «agreeAt»(n, v, u) ⇒ (valid(u) ⇔ valid(v))",
					Derive(func(z *Argument) {
						u := z.FixAs[vals]("u")
						v := z.FixAs[vals]("v")
						in := z.Assume()
						z.Show(
							"read locality with the second tuple first",
							By(in, h[9].At(v, u)))
					}))
				zeta, model := y.UnpackAs[vals](
					GroupPremises(
						L,
						curve,
						lookup,
						values,
						bounds,
						wlocal,
						rep[1],
						tests,
						At(rp.PinnedFormulaOnChart, LL, k, U, V, W, t, n, b, J, ξ, sigma, psi, valid, class, D)),
					"ζ")
				row := y.Conjuncts(
					model,
					"all coordinate functions lie on the first chart",
					"at regular affine points the pinned comparison is exactly this formula")
				y.Take(zeta)
				y.Take(psi)
				answer := y.Have(
					"the formula tests the comparison on every closed point of the first chart",
					"∀P:prod(set(A), set(A)). «affine»(P) ⇒ («cond»(P) ⇔ «proj»(ζ, ψ, P))",
					Derive(func(z *Argument) {
						P := z.FixAs[point]("P")
						in := z.Assume()
						z.Show(
							"use regularity of the closed point and its chart membership",
							By(in, regular.At(P), row[1].At(P)))
					}))
				y.Show(
					"use the projected chart data and its well-formed formula",
					By(row[0], pr[2], answer))
			}))
		type chartData = Fun[Set[poly], Fun[Fun[B, Set[A]], Fun[Fun[B, Set[A]], Fun[Fun[B, Fun[A, poly]], Fun[Fun[B, Fun[A, poly]], Fun[Fun[B, poly], Fun[Fun[B, poly], Bool]]]]]]]
		elimination := a.Have(
			"a conclusion drawn from every choice of seven witnesses follows from their existence",
			Statement{
				Binders: "∀P:(set((num → num) → A) → " +
					"        (B → set(A)) → " +
					"        (B → set(A)) → " +
					"        (B → A → (num → num) → A) → " +
					"        (B → A → (num → num) → A) → " +
					"        (B → (num → num) → A) → " +
					"        (B → (num → num) → A) → " +
					"        bool). " +
					"∀q:bool.",
				Hypotheses: []string{
					"∃z:set((num → num) → A). " +
						"∃s₀ s₁:(B → set(A)). " +
						"∃f g:(B → A → (num → num) → A). " +
						"∃v w:(B → (num → num) → A). " +
						"    P(z, s₀, s₁, f, g, v, w)",
					"∀z:set((num → num) → A). " +
						"∀s₀ s₁:(B → set(A)). " +
						"∀f g:(B → A → (num → num) → A). " +
						"∀v w:(B → (num → num) → A). " +
						"    P(z, s₀, s₁, f, g, v, w) ⇒ q",
				},
				Conclusion: "q",
			},
			Derive(func(z *Argument) {
				z.FixAs[chartData]("P")
				z.FixAs[Bool]("q")
				given := z.Assume()
				z.Show(
					"take the witnesses and apply the conclusion drawn from them",
					By(Normalized, given))
			}))
		presented := a.TermAs[chartData](
			"λZ:set((num → num) → A). " +
				"λJ₀:(B → set(A)). " +
				"λJ₁:(B → set(A)). " +
				"λH₀:(B → A → (num → num) → A). " +
				"λH₁:(B → A → (num → num) → A). " +
				"λc:(B → (num → num) → A). " +
				"λd:(B → (num → num) → A). " +
				"    «chartsAt»(n, Z, J₀, J₁, H₀, H₁, c, d, valid, N)")
		a.Show(
			"read the formula off the chart data the signature has",
			By(charts, each, elimination.At(presented)))
	}),
})}
