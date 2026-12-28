// convolution_integral_errors.go — the letters at the origin of the input
// list of a block and the integral corrections of its output coefficients:
// a label of the origin basis carries a residue on every tap, and each
// lifted convolution coefficient of such a label has an integral
// discrepancy whose power series evaluates the output query.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// OriginTapLabel — a label of the origin basis of the input list
// carries a residue on each of its 2k taps: attaching the input queries to
// the fresh context keeps the tap legs, their site at the origin and their
// alphabet of residue labels, and a packed label at the origin reads a
// residue label on each such leg.
var OriginTapLabel = originTapLabelThm{family.Add(registry.ProofEntry{
	Name: "OriginTapLabel",
	Key:  "prop_449f7152d42e74de",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀l:num. " +
			"∀Lz:set(num → num). " +
			"∀u:(num → num). " +
			"∀i:num.",
		Hypotheses: []string{
			"Lz = " +
				"cone_term(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «inputs»), " +
				"    εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))",
			"u ∈ Lz",
			"i < 2 * k",
		},
		Conclusion: "u(num_pair(i, 0)) ∈ S.ring(z).carrier",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			{Name: "fresh", Text: "fresh_context(window_field(S, z), " +
				"    2 * k, " +
				"    λx:num. window_group(S, z).carrier, " +
				"    conv_sector(k, I₁, I₂))"},
			{Name: "probe", Text: "λq:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(q, s + 1)), " +
				"        S.lift(z), " +
				"        U(rem(q, s + 1), z), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        depth_site(&(rem(q, s + 1) + 1) * g))"},
			{Name: "chosen", Text: "εx:(num → num). x ∈ cone_assignments(«inputs»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Attaching queries keeps a leg of the context, its site and its
		// labels.
		retainInputLeg := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀C:cone_context(rational_function(complex)). " +
				"∀F:(num → cone_probe(rational_function(complex))). " +
				"∀f:(num → (num → num) → num). " +
				"∀i n:num. " +
				"∀Q:set(num → num).",
			Hypotheses: []string{
				"i < C.legs",
				"C.site(i) = depth_site(&0)",
				"∀x:(num → num). C.body(x).labels(i) = Q",
			},
			Conclusion: "i < probe_list_attach(K, C, F, f, n).legs ∧ " +
				"probe_list_attach(K, C, F, f, n).site(i) = depth_site(&0) ∧ " +
				"(∀x:(num → num). probe_list_attach(K, C, F, f, n).body(x).labels(i) = Q)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			C *Expr[ConeContext[blockScalar]],
			F *Arrow[Nat, ConeProbe[blockScalar]],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			i, n *Expr[Nat],
			Q *Expr[Set[Fun[Nat, Nat]]],
			leg, site, labels Fact,
		) {
			initial := a.Have(
				"With no query attached the context is unchanged",
				"i < probe_list_attach(K, C, F, f, 0).legs ∧ "+
					"probe_list_attach(K, C, F, f, 0).site(i) = depth_site(&0) ∧ "+
					"(∀x:(num → num). probe_list_attach(K, C, F, f, 0).body(x).labels(i) = Q)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(probe_lattice.ProbeListAttachDef)))
					b.Show(
						"The leg, its site and its labels are those of the context",
						By(leg, site, labels))
				}))
			step := a.Have(
				"Each attachment keeps the earlier leg, its site and its labels",
				Statement{
					Binders: "∀m:num.",
					Hypotheses: []string{
						"i < probe_list_attach(K, C, F, f, m).legs",
						"probe_list_attach(K, C, F, f, m).site(i) = depth_site(&0)",
						"∀x:(num → num). probe_list_attach(K, C, F, f, m).body(x).labels(i) = Q",
					},
					Conclusion: "i < probe_list_attach(K, C, F, f, suc(m)).legs ∧ " +
						"probe_list_attach(K, C, F, f, suc(m)).site(i) = depth_site(&0) ∧ " +
						"(∀x:(num → num). probe_list_attach(K, C, F, f, suc(m)).body(x).labels(i) = Q)",
				},
				Derive(func(b *Argument) {
					b.Fix()
					retained := b.Assume()
					b.Do(Simp(
						Fwd(probe_lattice.ProbeListAttachDef),
						Fwd(cone_probe.ProbeAttachDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(tensor_family.SiteJuxtaposeDef),
						Fwd(site_tensor.SiteLabelsDef)))
					b.Show(
						"The new legs come after the old ones",
						ByArith(retained))
				}))
			a.Show(
				"Induct on the number of attached queries",
				By(
					initial,
					step,
					At(
						peano.Induction,
						a.Term(
							"λm:num. "+
								"    i < probe_list_attach(K, C, F, f, m).legs ∧ "+
								"    probe_list_attach(K, C, F, f, m).site(i) = depth_site(&0) ∧ "+
								"    (∀x:(num → num). probe_list_attach(K, C, F, f, m).body(x).labels(i) = Q)"),
						n)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			l *Expr[Nat],
			Lz *Expr[Set[Fun[Nat, Nat]]],
			u *Arrow[Nat, Nat],
			i *Expr[Nat],
			originBasis, label, input Fact,
		) {
			fresh := a.Have(
				"The tap is a leg of the fresh context at the origin with the residue labels",
				"i < «fresh».legs ∧ "+
					"«fresh».site(i) = depth_site(&0) ∧ "+
					"(∀x:(num → num). «fresh».body(x).labels(i) = «residues»)",
				Derive(func(b *Argument) {
					b.Do(Simp(
						Fwd(FreshContextDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(site_tensor.SiteWordDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(plane_sector.DepthSiteDef)))
					zero := b.Have(
						"The origin has every coordinate zero",
						"∀j:num. COND(j = 1, &0, &0) = &0",
						ByArith())
					b.Show(
						"The tap of an input is at the origin",
						By(zero, input))
				}))
			queries := a.Have(
				"The input list attaches the input queries to the fresh context",
				"«inputs» = "+
					"probe_list_attach(window_field(S, z), "+
					"    «fresh», "+
					"    «probe», "+
					"    λq:num. λx:(num → num). x(div(q, s + 1)), "+
					"    2 * k * (s + 1))",
				By(ConvInputsDef, FreshQueriesDef))
			tap := a.Have(
				"Attaching the input queries keeps the tap, its site at the origin and its residue labels",
				"i < «inputs».legs ∧ "+
					"«inputs».site(i) = depth_site(&0) ∧ "+
					"(∀x:(num → num). «inputs».body(x).labels(i) = «residues»)",
				By(
					fresh,
					queries,
					At(
						retainInputLeg,
						a.Term("window_field(S, z)"),
						a.Term("«fresh»"),
						a.Term("«probe»"),
						a.Term("λq:num. λx:(num → num). x(div(q, s + 1))"),
						i,
						a.Term("2 * k * (s + 1)"),
						a.Term("«residues»"))))
			leg := a.Conjuncts(
				tap,
				"The tap is a leg of the input list",
				"Its site is the origin",
				"Its labels are the residue labels")
			grouped := a.Have(
				"The origin basis groups the legs of the truncated input term at the origin",
				"Lz = "+
					"site_group(field_ring(window_field(S, z)), "+
					"    site_truncate(field_ring(window_field(S, z)), l, «inputs».body(«chosen»)), "+
					"    «inputs».site).labels(depth_site(&0))",
				Derive(func(b *Argument) {
					b.Do(Simp(
						Fwd(originBasis),
						Fwd(cone_context.ConeTermDef),
						Fwd(cone_context.ConeTruncateDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(cone_context.ConeSiteDef)))
					b.Fix()
					b.Do(Refl())
				}))
			choice := a.Have(
				"The label packs a word on the legs at the origin",
				"∃y:(num → num → num). "+
					"    y ∈ "+
					"    indexed_functions({j:num | «inputs».site(j) = depth_site(&0)}, "+
					"        λj:num. λc:num. 0, "+
					"        site_truncate(field_ring(window_field(S, z)), l, «inputs».body(«chosen»)).labels) ∧ "+
					"    u = label_pack(y)",
				Derive(func(b *Argument) {
					packed := b.Have(
						"The label lies in the grouped label set at the origin",
						"u ∈ "+
							"site_group(field_ring(window_field(S, z)), "+
							"    site_truncate(field_ring(window_field(S, z)), l, «inputs».body(«chosen»)), "+
							"    «inputs».site).labels(depth_site(&0))",
						By(grouped, label))
					unpacked := b.Simplified(packed, Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef))
					b.Show(
						"Unpack the grouped label",
						BySets(unpacked))
				}))
			y, packing := a.UnpackAs[Fun2[Nat, Nat, Nat]](choice, "y")
			parts := a.Conjuncts(
				packing,
				"The word is an indexed family over the legs at the origin",
				"The label packs the word")
			family := a.Simplified(parts[0], Fwd(indexed_functions.IndexedFunctionsDef))
			local := a.Have(
				"The letter of the word at the tap is a label of the truncated input term",
				"y(i) ∈ site_truncate(field_ring(window_field(S, z)), l, «inputs».body(«chosen»)).labels(i)",
				BySets(family, leg[1]))
			number := a.Have(
				"The letter is a residue label",
				"y(i) ∈ «residues»",
				Derive(func(b *Argument) {
					truncated := b.Simplified(local, Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef))
					b.Cases(b.TermAs[Bool]("finite(«inputs».body(«chosen»).labels(i))"))
					b.When(
						"Truncation keeps a finite label set",
						func(c *Argument, finite Fact) {
							c.Show(
								"The residue labels at the tap are kept",
								BySets(finite, leg[2].At(a.Term("«chosen»")), truncated))
						})
					b.Otherwise(
						"An infinite label set is truncated to the level",
						func(c *Argument, infinite Fact) {
							c.Show(
								"The letter is still a residue label",
								BySets(infinite, leg[2].At(a.Term("«chosen»")), truncated))
						})
				}))
			decode := a.Have(
				"The letter encodes a residue",
				"∃c:num. c ∈ S.ring(z).carrier ∧ y(i) = number_label(c)",
				BySets(number))
			letter, isLetter := a.UnpackAs[Nat](decode, "c")
			a.Show(
				"The number at the tap is that residue",
				By(
					isLetter,
					parts[1],
					At(index_placement.LabelPackEval, y, i, a.TermAs[Nat]("0")),
					At(site_tensor.NumberLabelDef, letter, a.TermAs[Nat]("0"))))
		})
	}),
})}

// IntegralErrors — every label of the origin basis and every
// output query have an integral discrepancy: the lifted convolution
// coefficient of the label's tap letters is congruent to the convolution
// of their lifts, so the power series of the discrepancy at the entries of
// the query evaluates the power of the output multiplier times that
// convolution.
var IntegralErrors = integralErrorsThm{family.Add(registry.ProofEntry{
	Name: "IntegralErrors",
	Key:  "prop_498047387ff5b58b",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀l:num. " +
			"∀Lz:set(num → num).",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"0 < s",
			"∀j:num. j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
			"Lz = " +
				"cone_term(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «inputs»), " +
				"    εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))",
		},
		Conclusion: "∃Δ:((num → num) → num → rational_function(complex)). ∀u:(num → num). ∀j:num. " +
			"    u ∈ Lz ∧ j < conv_output_count(k, s) ⇒ " +
			"    (Δ(u, j) ∈ window_field(S, z).carrier ∧ " +
			"        (Δ(u, j) = window_field(S, z).zero ∨ window_valuation(S, z)(Δ(u, j)) ≤ &0)) ∧ " +
			"    (∀b₁ r₁:num. " +
			"        r₁ < b₁ ⇒ " +
			"        module_sum(window_field(S, z).add, " +
			"            window_field(S, z).zero, " +
			"            {i:num | i < b₁}, " +
			"            λi:num. " +
			"                window_field(S, z).mul( " +
			"                    monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, j), i), " +
			"                    power_query_entry(window_field(S, z), " +
			"                        W(rem(j, s), z), " +
			"                        S.modulus(z), " +
			"                        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u))), " +
			"                        r₁, " +
			"                        i))) = " +
			"        monoid_pow(window_field(S, z).mul, " +
			"            window_field(S, z).one, " +
			"            window_field(S, z).mul(W(rem(j, s), z), «liftedSum»(u, j)), " +
			"            r₁))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			// The tap letters of an origin label.
			{Name: "letters", Text: "λu:(num → num). λa:num. u(num_pair(a, 0))"},
			// The convolution of the lifted tap letters at the coefficient of
			// the output query j.
			{Name: "liftedSum", Text: "λu:(num → num). λj:num. " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        conv_diag(k, div(j, s)), " +
				"        λi:num. " +
				"            window_field(S, z).mul(S.lift(z, u(num_pair(i, 0))), " +
				"                S.lift(z, u(num_pair(k + (div(j, s) - i), 0)))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A congruence reads in either order: the reversed difference has
		// the same valuation.
		reverseCongruence := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀x y:rational_function(complex).",
			Hypotheses: []string{
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				"x ∈ window_field(S, z).carrier",
				"y ∈ window_field(S, z).carrier",
				"window_congruent(S, z, x, y)",
			},
			Conclusion: "window_field(S, z).sub(y, x) = window_field(S, z).zero ∨ " +
				"window_valuation(S, z)(window_field(S, z).sub(y, x)) ≤ window_valuation(S, z)(S.modulus(z))",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			x, y *Expr[blockScalar],
			absolute, xIn, yIn, congruent Fact,
		) {
			scalarField := a.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			forward := a.Have(
				"The difference lies in the field",
				"window_field(S, z).sub(x, y) ∈ window_field(S, z).carrier",
				By(xIn, yIn, At(comm_ring.SubIn.Read(field.RingOn.Read(scalarField)), x, y)))
			backward := a.Have(
				"The reversed difference lies in the field",
				"window_field(S, z).sub(y, x) ∈ window_field(S, z).carrier",
				By(xIn, yIn, At(comm_ring.SubIn.Read(field.RingOn.Read(scalarField)), y, x)))
			small := a.Have(
				"The difference vanishes or is divisible by the modulus",
				"window_field(S, z).sub(x, y) = window_field(S, z).zero ∨ "+
					"window_valuation(S, z)(window_field(S, z).sub(x, y)) ≤ window_valuation(S, z)(S.modulus(z))",
				By(congruent, At(tensor_window.WindowCongruentDef, S, z, x, y)))
			a.Cases(a.TermAs[Bool]("window_field(S, z).sub(y, x) = window_field(S, z).zero"))
			a.When(
				"A vanishing reversed difference is divisible",
				func(b *Argument, vanishes Fact) {
					b.Show(
						"The first alternative holds",
						By(vanishes))
				})
			a.Otherwise(
				"A nonzero reversed difference has the valuation of the difference",
				func(b *Argument, nonzero Fact) {
					forwardNonzero := b.Have(
						"The difference is nonzero as well",
						"window_field(S, z).sub(x, y) ≠ window_field(S, z).zero",
						ByArith(xIn, yIn, nonzero, scalarField))
					squares := b.Have(
						"The two differences have the same square",
						"window_field(S, z).mul(window_field(S, z).sub(x, y), window_field(S, z).sub(x, y)) = "+
							"window_field(S, z).mul(window_field(S, z).sub(y, x), window_field(S, z).sub(y, x))",
						ByArith(xIn, yIn, scalarField))
					b.Show(
						"Equal squares have equal valuations",
						ByArith(
							forwardNonzero,
							nonzero,
							small,
							forward,
							backward,
							squares,
							At(
								ultrametric_log_abs.LogAbsProduct.Read(absolute),
								a.Term("window_field(S, z).sub(x, y)"),
								a.Term("window_field(S, z).sub(x, y)")),
							At(
								ultrametric_log_abs.LogAbsProduct.Read(absolute),
								a.Term("window_field(S, z).sub(y, x)"),
								a.Term("window_field(S, z).sub(y, x)"))))
				})
		})
		// The lift of the zero letter is congruent to zero.
		liftZero := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D.",
			Hypotheses: []string{
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				"window_ring_on(S, z)",
			},
			Conclusion: "S.ring(z).zero ∈ S.ring(z).carrier ∧ " +
				"window_field(S, z).zero ∈ window_field(S, z).carrier ∧ " +
				"window_congruent(S, z, S.lift(z, S.ring(z).zero), window_field(S, z).zero)",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			absolute, ringOn Fact,
		) {
			scalarField := a.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			ring := a.Have(
				"The letters form a commutative ring",
				"comm_ring_on(S.ring(z))",
				By(ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			ringZero := a.Have(
				"Zero is a letter",
				"S.ring(z).zero ∈ S.ring(z).carrier",
				By(comm_ring.ZeroIn.Read(ring)))
			zero := a.Have(
				"The field contains its zero",
				"window_field(S, z).zero ∈ window_field(S, z).carrier",
				By(comm_ring.ZeroIn.Read(field.RingOn.Read(scalarField))))
			sumZero := a.Have(
				"Zero plus zero is zero among the letters",
				"S.ring(z).add(S.ring(z).zero, S.ring(z).zero) = S.ring(z).zero",
				By(
					ringZero,
					comm_ring.AddMonoidOn.Read(ring),
					At(
						comm_monoid.CommMonoidOn,
						a.Term("S.ring(z).carrier"),
						a.Term("S.ring(z).add"),
						a.Term("S.ring(z).zero"))))
			lift := a.Have(
				"The lift of zero is a scalar congruent to twice itself",
				"S.lift(z, S.ring(z).zero) ∈ window_field(S, z).carrier ∧ "+
					"window_congruent(S, "+
					"    z, "+
					"    S.lift(z, S.ring(z).zero), "+
					"    window_field(S, z).add(S.lift(z, S.ring(z).zero), S.lift(z, S.ring(z).zero)))",
				By(ringOn, ringZero, sumZero, At(tensor_window.WindowRingOnDef, S, z)))
			doubled := a.Have(
				"Twice the lift of zero is a scalar",
				"window_field(S, z).add(S.lift(z, S.ring(z).zero), S.lift(z, S.ring(z).zero)) ∈ "+
					"window_field(S, z).carrier",
				By(
					lift,
					At(
						comm_ring.AddIn.Read(field.RingOn.Read(scalarField)),
						a.Term("S.lift(z, S.ring(z).zero)"),
						a.Term("S.lift(z, S.ring(z).zero)"))))
			small := a.Have(
				"Twice the lift of zero less the lift of zero is divisible by the modulus",
				"window_field(S, z).sub( "+
					"    window_field(S, z).add(S.lift(z, S.ring(z).zero), S.lift(z, S.ring(z).zero)), "+
					"    S.lift(z, S.ring(z).zero)) = "+
					"window_field(S, z).zero ∨ "+
					"window_valuation(S, z)(window_field(S, z).sub( "+
					"        window_field(S, z).add(S.lift(z, S.ring(z).zero), S.lift(z, S.ring(z).zero)), "+
					"        S.lift(z, S.ring(z).zero))) ≤ "+
					"window_valuation(S, z)(S.modulus(z))",
				By(
					At(
						reverseCongruence,
						S,
						z,
						a.Term("S.lift(z, S.ring(z).zero)"),
						a.Term("window_field(S, z).add(S.lift(z, S.ring(z).zero), S.lift(z, S.ring(z).zero))")),
					absolute,
					lift,
					doubled))
			cancel := a.Have(
				"Cancelling one copy of the lift leaves the lift less zero",
				"window_field(S, z).sub( "+
					"    window_field(S, z).add(S.lift(z, S.ring(z).zero), S.lift(z, S.ring(z).zero)), "+
					"    S.lift(z, S.ring(z).zero)) = "+
					"window_field(S, z).sub(S.lift(z, S.ring(z).zero), window_field(S, z).zero)",
				ByArith(lift, scalarField))
			a.Show(
				"The lift of zero is congruent to zero",
				By(
					ringZero,
					zero,
					cancel,
					small,
					At(
						tensor_window.WindowCongruentDef,
						S,
						z,
						a.Term("S.lift(z, S.ring(z).zero)"),
						a.Term("window_field(S, z).zero"))))
		})
		// A sum of two scalars divisible by the modulus is divisible by it.
		addSmall := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀x y:rational_function(complex).",
			Hypotheses: []string{
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				"x ∈ window_field(S, z).carrier ∧ " +
					"(x = window_field(S, z).zero ∨ window_valuation(S, z)(x) ≤ window_valuation(S, z)(S.modulus(z)))",
				"y ∈ window_field(S, z).carrier ∧ " +
					"(y = window_field(S, z).zero ∨ window_valuation(S, z)(y) ≤ window_valuation(S, z)(S.modulus(z)))",
			},
			Conclusion: "window_field(S, z).add(x, y) ∈ window_field(S, z).carrier ∧ " +
				"(window_field(S, z).add(x, y) = window_field(S, z).zero ∨ " +
				"    window_valuation(S, z)(window_field(S, z).add(x, y)) ≤ window_valuation(S, z)(S.modulus(z)))",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			x, y *Expr[blockScalar],
			absolute, left, right Fact,
		) {
			scalarField := a.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			first := a.Conjuncts(
				left,
				"The first summand is a scalar",
				"The first summand is divisible")
			second := a.Conjuncts(
				right,
				"The second summand is a scalar",
				"The second summand is divisible")
			sum := a.Have(
				"The sum is a scalar",
				"window_field(S, z).add(x, y) ∈ window_field(S, z).carrier",
				By(first[0], second[0], At(comm_ring.AddIn.Read(field.RingOn.Read(scalarField)), x, y)))
			a.Cases(a.TermAs[Bool]("x = window_field(S, z).zero"))
			a.When(
				"The first summand vanishes",
				func(b *Argument, vanishes Fact) {
					dropped := b.Have(
						"The sum is the second summand",
						"window_field(S, z).add(x, y) = y",
						ByArith(vanishes, second[0], scalarField))
					b.Show(
						"The second summand is divisible",
						By(vanishes, second[1], dropped, second[0]))
				})
			a.Otherwise(
				"The first summand is nonzero",
				func(b *Argument, nonzero Fact) {
					b.Cases(b.TermAs[Bool]("y = window_field(S, z).zero"))
					b.When(
						"The second summand vanishes",
						func(c *Argument, vanishes Fact) {
							dropped := c.Have(
								"The sum is the first summand",
								"window_field(S, z).add(x, y) = x",
								ByArith(vanishes, first[0], scalarField))
							c.Show(
								"The first summand is divisible",
								By(first[1], vanishes, dropped, first[0]))
						})
					b.Otherwise(
						"Both summands are nonzero",
						func(c *Argument, secondNonzero Fact) {
							c.Show(
								"The ultrametric inequality bounds the sum by the larger valuation",
								ByArith(
									sum,
									first[0],
									second[0],
									first[1],
									second[1],
									nonzero,
									secondNonzero,
									At(ultrametric_log_abs.LogAbsUltrametric.Read(absolute), x, y),
									At(
										real_sup_inf.MaxLessEq,
										a.Term("window_valuation(S, z)(x)"),
										a.Term("window_valuation(S, z)(y)"),
										a.Term("window_valuation(S, z)(S.modulus(z))"))))
						})
				})
		})
		// The lift of a sum of letters is congruent to the sum of scalars
		// congruent to the lifts of the letters.
		addCongruent := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀x y:num. ∀a b:rational_function(complex).",
			Hypotheses: []string{
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				"window_ring_on(S, z)",
				"x ∈ S.ring(z).carrier ∧ a ∈ window_field(S, z).carrier ∧ window_congruent(S, z, S.lift(z, x), a)",
				"y ∈ S.ring(z).carrier ∧ b ∈ window_field(S, z).carrier ∧ window_congruent(S, z, S.lift(z, y), b)",
			},
			Conclusion: "S.ring(z).add(x, y) ∈ S.ring(z).carrier ∧ " +
				"window_field(S, z).add(a, b) ∈ window_field(S, z).carrier ∧ " +
				"window_congruent(S, z, S.lift(z, S.ring(z).add(x, y)), window_field(S, z).add(a, b))",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			x, y *Expr[Nat],
			a, b *Expr[blockScalar],
			absolute, ringOn, left, right Fact,
		) {
			first := arg.Conjuncts(
				left,
				"The first letter is a residue",
				"Its representative is a scalar",
				"Its lift is congruent to the representative")
			second := arg.Conjuncts(
				right,
				"The second letter is a residue",
				"Its representative is a scalar",
				"Its lift is congruent to the representative")
			scalarField := arg.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			ring := arg.Have(
				"The letters form a commutative ring",
				"comm_ring_on(S.ring(z))",
				By(ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			sum := arg.Have(
				"The sum of the letters is a letter",
				"S.ring(z).add(x, y) ∈ S.ring(z).carrier",
				By(first[0], second[0], At(comm_ring.AddIn.Read(ring), x, y)))
			lifts := arg.Have(
				"The lifts of the letters and of their sum are scalars",
				"S.lift(z, x) ∈ window_field(S, z).carrier ∧ "+
					"S.lift(z, y) ∈ window_field(S, z).carrier ∧ "+
					"S.lift(z, S.ring(z).add(x, y)) ∈ window_field(S, z).carrier",
				By(first[0], second[0], sum, ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			additive := arg.Have(
				"The lift of the sum is congruent to the sum of the lifts",
				"window_congruent(S, "+
					"    z, "+
					"    S.lift(z, S.ring(z).add(x, y)), "+
					"    window_field(S, z).add(S.lift(z, x), S.lift(z, y)))",
				By(first[0], second[0], ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			total := arg.Have(
				"The sum of the representatives is a scalar",
				"window_field(S, z).add(a, b) ∈ window_field(S, z).carrier",
				By(first[1], second[1], At(comm_ring.AddIn.Read(field.RingOn.Read(scalarField)), a, b)))
			both := arg.Have(
				"The sum of the lifts is a scalar",
				"window_field(S, z).add(S.lift(z, x), S.lift(z, y)) ∈ window_field(S, z).carrier",
				By(
					lifts,
					At(
						comm_ring.AddIn.Read(field.RingOn.Read(scalarField)),
						arg.Term("S.lift(z, x)"),
						arg.Term("S.lift(z, y)"))))
			firstGap := arg.Have(
				"The first lift less its representative is a scalar divisible by the modulus",
				"window_field(S, z).sub(S.lift(z, x), a) ∈ window_field(S, z).carrier ∧ "+
					"(window_field(S, z).sub(S.lift(z, x), a) = window_field(S, z).zero ∨ "+
					"    window_valuation(S, z)(window_field(S, z).sub(S.lift(z, x), a)) ≤ "+
					"    window_valuation(S, z)(S.modulus(z)))",
				By(
					lifts,
					first[1],
					first[2],
					At(comm_ring.SubIn.Read(field.RingOn.Read(scalarField)), arg.Term("S.lift(z, x)"), a),
					At(tensor_window.WindowCongruentDef, S, z, arg.Term("S.lift(z, x)"), a)))
			secondGap := arg.Have(
				"The second lift less its representative is a scalar divisible by the modulus",
				"window_field(S, z).sub(S.lift(z, y), b) ∈ window_field(S, z).carrier ∧ "+
					"(window_field(S, z).sub(S.lift(z, y), b) = window_field(S, z).zero ∨ "+
					"    window_valuation(S, z)(window_field(S, z).sub(S.lift(z, y), b)) ≤ "+
					"    window_valuation(S, z)(S.modulus(z)))",
				By(
					lifts,
					second[1],
					second[2],
					At(comm_ring.SubIn.Read(field.RingOn.Read(scalarField)), arg.Term("S.lift(z, y)"), b),
					At(tensor_window.WindowCongruentDef, S, z, arg.Term("S.lift(z, y)"), b)))
			together := arg.Have(
				"The lift of the sum less the sum of the lifts is a scalar divisible by the modulus",
				"window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), "+
					"    window_field(S, z).add(S.lift(z, x), S.lift(z, y))) ∈ "+
					"window_field(S, z).carrier ∧ "+
					"(window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), "+
					"        window_field(S, z).add(S.lift(z, x), S.lift(z, y))) = "+
					"    window_field(S, z).zero ∨ "+
					"    window_valuation(S, z)(window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), "+
					"            window_field(S, z).add(S.lift(z, x), S.lift(z, y)))) ≤ "+
					"    window_valuation(S, z)(S.modulus(z)))",
				By(
					lifts,
					both,
					additive,
					At(
						comm_ring.SubIn.Read(field.RingOn.Read(scalarField)),
						arg.Term("S.lift(z, S.ring(z).add(x, y))"),
						arg.Term("window_field(S, z).add(S.lift(z, x), S.lift(z, y))")),
					At(
						tensor_window.WindowCongruentDef,
						S,
						z,
						arg.Term("S.lift(z, S.ring(z).add(x, y))"),
						arg.Term("window_field(S, z).add(S.lift(z, x), S.lift(z, y))"))))
			gaps := arg.Have(
				"The sum of the two gaps is a scalar divisible by the modulus",
				"window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
					"    window_field(S, z).sub(S.lift(z, y), b)) ∈ "+
					"window_field(S, z).carrier ∧ "+
					"(window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
					"        window_field(S, z).sub(S.lift(z, y), b)) = "+
					"    window_field(S, z).zero ∨ "+
					"    window_valuation(S, z)(window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
					"            window_field(S, z).sub(S.lift(z, y), b))) ≤ "+
					"    window_valuation(S, z)(S.modulus(z)))",
				By(
					At(
						addSmall,
						S,
						z,
						arg.Term("window_field(S, z).sub(S.lift(z, x), a)"),
						arg.Term("window_field(S, z).sub(S.lift(z, y), b)")),
					absolute,
					firstGap,
					secondGap))
			whole := arg.Have(
				"Adding the gap of the sum to the sum of the gaps keeps divisibility",
				"window_field(S, z).add(window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), "+
					"        window_field(S, z).add(S.lift(z, x), S.lift(z, y))), "+
					"    window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
					"        window_field(S, z).sub(S.lift(z, y), b))) ∈ "+
					"window_field(S, z).carrier ∧ "+
					"(window_field(S, z).add(window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), "+
					"            window_field(S, z).add(S.lift(z, x), S.lift(z, y))), "+
					"        window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
					"            window_field(S, z).sub(S.lift(z, y), b))) = "+
					"    window_field(S, z).zero ∨ "+
					"    window_valuation(S, z)(window_field(S, z).add(window_field(S, z).sub( "+
					"                S.lift(z, S.ring(z).add(x, y)), "+
					"                window_field(S, z).add(S.lift(z, x), S.lift(z, y))), "+
					"            window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
					"                window_field(S, z).sub(S.lift(z, y), b)))) ≤ "+
					"    window_valuation(S, z)(S.modulus(z)))",
				By(
					At(
						addSmall,
						S,
						z,
						arg.Term(
							"window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), "+
								"    window_field(S, z).add(S.lift(z, x), S.lift(z, y)))"),
						arg.Term(
							"window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
								"    window_field(S, z).sub(S.lift(z, y), b))")),
					absolute,
					together,
					gaps))
			regroup := arg.Have(
				"The lift of the sum less the sum of the representatives is that total",
				"window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), window_field(S, z).add(a, b)) = "+
					"window_field(S, z).add(window_field(S, z).sub(S.lift(z, S.ring(z).add(x, y)), "+
					"        window_field(S, z).add(S.lift(z, x), S.lift(z, y))), "+
					"    window_field(S, z).add(window_field(S, z).sub(S.lift(z, x), a), "+
					"        window_field(S, z).sub(S.lift(z, y), b)))",
				ByArith(first[1], second[1], lifts, scalarField))
			arg.Show(
				"The lift of the sum is congruent to the sum of the representatives",
				By(
					regroup,
					whole,
					sum,
					total,
					At(
						tensor_window.WindowCongruentDef,
						S,
						z,
						arg.Term("S.lift(z, S.ring(z).add(x, y))"),
						arg.Term("window_field(S, z).add(a, b)"))))
		})
		// The lift of a finite sum of letters is congruent to the sum of
		// scalars congruent to the lifts of the terms.
		sumCongruent := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀T:set(num). " +
				"∀f:(num → num). " +
				"∀d:(num → rational_function(complex)).",
			Hypotheses: []string{
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				"window_ring_on(S, z)",
				"finite(T)",
				"∀i:num. " +
					"    i ∈ T ⇒ " +
					"    f(i) ∈ S.ring(z).carrier ∧ " +
					"    d(i) ∈ window_field(S, z).carrier ∧ " +
					"    window_congruent(S, z, S.lift(z, f(i)), d(i))",
			},
			Conclusion: "module_sum(S.ring(z).add, S.ring(z).zero, T, f) ∈ S.ring(z).carrier ∧ " +
				"module_sum(window_field(S, z).add, window_field(S, z).zero, T, d) ∈ " +
				"window_field(S, z).carrier ∧ " +
				"window_congruent(S, " +
				"    z, " +
				"    S.lift(z, module_sum(S.ring(z).add, S.ring(z).zero, T, f)), " +
				"    module_sum(window_field(S, z).add, window_field(S, z).zero, T, d))",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			T *Expr[Set[Nat]],
			f *Arrow[Nat, Nat],
			d *Arrow[Nat, blockScalar],
			absolute, ringOn, finiteSet, terms Fact,
		) {
			scalarField := a.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			ring := a.Have(
				"The letters form a commutative ring",
				"comm_ring_on(S.ring(z))",
				By(ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			empty := a.Have(
				"Over the empty set both sums are zero and the lift of zero is congruent to zero",
				"module_sum(S.ring(z).add, S.ring(z).zero, ∅⟨A:num⟩, f) ∈ S.ring(z).carrier ∧ "+
					"module_sum(window_field(S, z).add, window_field(S, z).zero, ∅⟨A:num⟩, d) ∈ "+
					"window_field(S, z).carrier ∧ "+
					"window_congruent(S, "+
					"    z, "+
					"    S.lift(z, module_sum(S.ring(z).add, S.ring(z).zero, ∅⟨A:num⟩, f)), "+
					"    module_sum(window_field(S, z).add, window_field(S, z).zero, ∅⟨A:num⟩, d))",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(finite_sum.ModuleSumEmpty)))
					b.Show(
						"The lift of zero is congruent to zero",
						By(absolute, ringOn, At(liftZero, S, z)))
				}))
			insert := a.Have(
				"Adding one term to each sum keeps the congruence",
				Statement{
					Binders: "∀x:num. ∀t:set(num).",
					Hypotheses: []string{
						"module_sum(S.ring(z).add, S.ring(z).zero, t, f) ∈ S.ring(z).carrier ∧ " +
							"module_sum(window_field(S, z).add, window_field(S, z).zero, t, d) ∈ " +
							"window_field(S, z).carrier ∧ " +
							"window_congruent(S, " +
							"    z, " +
							"    S.lift(z, module_sum(S.ring(z).add, S.ring(z).zero, t, f)), " +
							"    module_sum(window_field(S, z).add, window_field(S, z).zero, t, d))",
						"x ∉ t",
						"finite(t)",
						"f(x) ∈ S.ring(z).carrier ∧ " +
							"d(x) ∈ window_field(S, z).carrier ∧ " +
							"window_congruent(S, z, S.lift(z, f(x)), d(x))",
						"∀i:num. " +
							"    i ∈ t ⇒ " +
							"    f(i) ∈ S.ring(z).carrier ∧ " +
							"    d(i) ∈ window_field(S, z).carrier ∧ " +
							"    window_congruent(S, z, S.lift(z, f(i)), d(i))",
					},
					Conclusion: "module_sum(S.ring(z).add, S.ring(z).zero, insert(x, t), f) ∈ S.ring(z).carrier ∧ " +
						"module_sum(window_field(S, z).add, window_field(S, z).zero, insert(x, t), d) ∈ " +
						"window_field(S, z).carrier ∧ " +
						"window_congruent(S, " +
						"    z, " +
						"    S.lift(z, module_sum(S.ring(z).add, S.ring(z).zero, insert(x, t), f)), " +
						"    module_sum(window_field(S, z).add, window_field(S, z).zero, insert(x, t), d))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Nat]("x")
					t := b.FixAs[Set[Nat]]("t")
					extension := b.Assume()
					inductive := b.Conjuncts(
						extension,
						"The sum of letters so far is a letter",
						"The sum of scalars so far is a scalar",
						"The two sums so far are congruent",
						"The new index is not among the old ones",
						"The old set is finite",
						"The new letter is a residue",
						"The new scalar is a scalar",
						"The new lift is congruent to the new scalar",
						"Each old term is congruent")
					residue := b.Have(
						"The sum of letters over the extended set adds the new letter",
						"module_sum(S.ring(z).add, S.ring(z).zero, insert(x, t), f) = "+
							"S.ring(z).add(f(x), module_sum(S.ring(z).add, S.ring(z).zero, t, f))",
						By(
							inductive[4],
							inductive[3],
							inductive[5],
							inductive[8],
							At(finite_sum.ModuleSumInsert.Read(comm_ring.AddMonoidOn.Read(ring)), t, x, f)))
					value := b.Have(
						"The sum of scalars over the extended set adds the new scalar",
						"module_sum(window_field(S, z).add, window_field(S, z).zero, insert(x, t), d) = "+
							"window_field(S, z).add(d(x), module_sum(window_field(S, z).add, window_field(S, z).zero, t, d))",
						By(
							inductive[4],
							inductive[3],
							inductive[6],
							inductive[8],
							At(
								finite_sum.ModuleSumInsert.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(scalarField))),
								t,
								x,
								d)))
					b.Show(
						"The congruence of the two sums extends by the new term",
						By(
							At(
								addCongruent,
								S,
								z,
								b.Term("f(x)"),
								b.Term("module_sum(S.ring(z).add, S.ring(z).zero, t, f)"),
								b.Term("d(x)"),
								b.Term("module_sum(window_field(S, z).add, window_field(S, z).zero, t, d)")),
							value,
							residue,
							inductive[6],
							inductive[1],
							inductive[5],
							inductive[0],
							absolute,
							ringOn,
							inductive[7],
							inductive[2]))
				}))
			a.Show(
				"Induct over the finite set of terms",
				By(
					empty,
					insert,
					finiteSet,
					terms,
					At(
						finite_set.FiniteInductFreshOn,
						a.Term(
							"λt:set(num). "+
								"    module_sum(S.ring(z).add, S.ring(z).zero, t, f) ∈ S.ring(z).carrier ∧ "+
								"    module_sum(window_field(S, z).add, window_field(S, z).zero, t, d) ∈ "+
								"    window_field(S, z).carrier ∧ "+
								"    window_congruent(S, "+
								"        z, "+
								"        S.lift(z, module_sum(S.ring(z).add, S.ring(z).zero, t, f)), "+
								"        module_sum(window_field(S, z).add, window_field(S, z).zero, t, d))"),
						a.Term(
							"λi:num. "+
								"    f(i) ∈ S.ring(z).carrier ∧ "+
								"    d(i) ∈ window_field(S, z).carrier ∧ "+
								"    window_congruent(S, z, S.lift(z, f(i)), d(i))"),
						T)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			l *Expr[Nat],
			Lz *Expr[Set[Fun[Nat, Nat]]],
			block, lines, outputUnits, originBasis Fact,
		) {
			local := a.Conjuncts(
				a.Unfolded(block, WindowBlockOnDef),
				"The price of the block is a tensor functional",
				"The ring of the block is a window ring",
				"The group of the block is finite",
				"The group of the block is abelian",
				"The lifts of the block lift its letters at the valuation")
			functional, ringOn := local[0], local[1]
			absolute := a.Have(
				"The valuation of the block is an ultrametric log-absolute value",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			scalarField := a.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			ring := a.Have(
				"The letters form a commutative ring",
				"comm_ring_on(S.ring(z))",
				By(ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			modulus := a.Have(
				"The modulus is a nonzero scalar",
				"S.modulus(z) ∈ window_field(S, z).carrier ∧ S.modulus(z) ≠ window_field(S, z).zero",
				By(ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			tap := a.Have(
				"The tap letters of an origin label are residues",
				"∀u:(num → num). ∀i:num. u ∈ Lz ∧ i < 2 * k ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier",
				By(originBasis, At(OriginTapLabel, S, z, U, I1, I2, k, s, g, l, Lz)))
			coordinate := a.Have(
				"Each output query of each origin label has an integral discrepancy",
				Statement{
					Binders:    "∀u:(num → num). ∀j:num.",
					Hypotheses: []string{"u ∈ Lz", "j < conv_output_count(k, s)"},
					Conclusion: "∃δ:rational_function(complex). " +
						"    δ ∈ window_field(S, z).carrier ∧ " +
						"    (δ = window_field(S, z).zero ∨ window_valuation(S, z)(δ) ≤ &0) ∧ " +
						"    (∀b₁ r₁:num. " +
						"        r₁ < b₁ ⇒ " +
						"        module_sum(window_field(S, z).add, " +
						"            window_field(S, z).zero, " +
						"            {i:num | i < b₁}, " +
						"            λi:num. " +
						"                window_field(S, z).mul( " +
						"                    monoid_pow(window_field(S, z).mul, window_field(S, z).one, δ, i), " +
						"                    power_query_entry(window_field(S, z), " +
						"                        W(rem(j, s), z), " +
						"                        S.modulus(z), " +
						"                        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u))), " +
						"                        r₁, " +
						"                        i))) = " +
						"        monoid_pow(window_field(S, z).mul, " +
						"            window_field(S, z).one, " +
						"            window_field(S, z).mul(W(rem(j, s), z), «liftedSum»(u, j)), " +
						"            r₁))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Nat]]("u")
					b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"The label lies in the origin basis",
						"The query is one of the output queries")
					label, query := given[0], given[1]
					active := b.Have(
						"The query reads one of the s active lines",
						"rem(j, s) < s",
						ByArith(query, lines))
					unit := b.Have(
						"The output multiplier of the line is a scalar",
						"W(rem(j, s), z) ∈ window_field(S, z).carrier",
						By(active, outputUnits.At(b.Term("rem(j, s)"))))
					diagonal := b.Have(
						"The diagonal of the coefficient is finite",
						"finite(conv_diag(k, div(j, s)))",
						Derive(func(c *Argument) {
							c.Do(Simp(Fwd(ConvDiagDef)))
							c.Show(
								"It is a subset of the positions below k",
								BySets(
									At(num_segment.FiniteBelowStrict, k),
									At(
										finite_set.FiniteSubset,
										c.Term("{i:num | i < k ∧ i ≤ div(j, s) ∧ div(j, s) - i < k}"),
										c.Term("{i:num | i < k}"))))
						}))
					pairs := b.Have(
						"The lift of a product of two tap letters is congruent to the product of their lifts",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ conv_diag(k, div(j, s))"},
							Conclusion: "S.ring(z).mul(u(num_pair(i, 0)), u(num_pair(k + (div(j, s) - i), 0))) ∈ " +
								"S.ring(z).carrier ∧ " +
								"window_field(S, z).mul(S.lift(z, u(num_pair(i, 0))), " +
								"    S.lift(z, u(num_pair(k + (div(j, s) - i), 0)))) ∈ " +
								"window_field(S, z).carrier ∧ " +
								"window_congruent(S, " +
								"    z, " +
								"    S.lift(z, S.ring(z).mul(u(num_pair(i, 0)), u(num_pair(k + (div(j, s) - i), 0)))), " +
								"    window_field(S, z).mul(S.lift(z, u(num_pair(i, 0))), " +
								"        S.lift(z, u(num_pair(k + (div(j, s) - i), 0)))))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							pair := c.Assume()
							positions := c.Simplified(pair, Fwd(ConvDiagDef))
							indices := c.Have(
								"Both positions are among the 2k taps",
								"i < 2 * k ∧ k + (div(j, s) - i) < 2 * k",
								ByArith(positions))
							letters := c.Have(
								"Both tap letters are residues",
								"u(num_pair(i, 0)) ∈ S.ring(z).carrier ∧ u(num_pair(k + (div(j, s) - i), 0)) ∈ S.ring(z).carrier",
								By(label, indices, tap.At(u, i), tap.At(u, c.Term("k + (div(j, s) - i)"))))
							lifts := c.Have(
								"Their lifts are scalars",
								"S.lift(z, u(num_pair(i, 0))) ∈ window_field(S, z).carrier ∧ "+
									"S.lift(z, u(num_pair(k + (div(j, s) - i), 0))) ∈ window_field(S, z).carrier",
								By(letters, ringOn, At(tensor_window.WindowRingOnDef, S, z)))
							product := c.Have(
								"The product of the lifts is a scalar",
								"window_field(S, z).mul(S.lift(z, u(num_pair(i, 0))), "+
									"    S.lift(z, u(num_pair(k + (div(j, s) - i), 0)))) ∈ "+
									"window_field(S, z).carrier",
								By(
									lifts,
									At(
										comm_ring.MulIn.Read(field.RingOn.Read(scalarField)),
										c.Term("S.lift(z, u(num_pair(i, 0)))"),
										c.Term("S.lift(z, u(num_pair(k + (div(j, s) - i), 0)))"))))
							c.Show(
								"The lift of the product of letters is congruent to the product of the lifts",
								By(
									letters,
									product,
									ringOn,
									At(tensor_window.WindowRingOnDef, S, z),
									At(
										comm_ring.MulIn.Read(ring),
										c.Term("u(num_pair(i, 0))"),
										c.Term("u(num_pair(k + (div(j, s) - i), 0))"))))
						}))
					sum := b.Have(
						"The lifted coefficient is congruent to the convolution of the lifted letters",
						"conv_coeff(S.ring(z), k, div(j, s), «letters»(u)) ∈ S.ring(z).carrier ∧ "+
							"«liftedSum»(u, j) ∈ window_field(S, z).carrier ∧ "+
							"window_congruent(S, "+
							"    z, "+
							"    S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u))), "+
							"    «liftedSum»(u, j))",
						By(
							ConvCoeffDef,
							At(
								sumCongruent,
								S,
								z,
								b.Term("conv_diag(k, div(j, s))"),
								b.Term("λi:num. S.ring(z).mul(u(num_pair(i, 0)), u(num_pair(k + (div(j, s) - i), 0)))"),
								b.Term(
									"λi:num. "+
										"    window_field(S, z).mul(S.lift(z, u(num_pair(i, 0))), "+
										"        S.lift(z, u(num_pair(k + (div(j, s) - i), 0))))")),
							absolute,
							ringOn,
							diagonal,
							pairs))
					lifted := b.Have(
						"The lifted coefficient is a scalar",
						"S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u))) ∈ window_field(S, z).carrier",
						By(ringOn, sum, At(tensor_window.WindowRingOnDef, S, z)))
					difference := b.Have(
						"The convolution of the lifted letters less the lifted coefficient is divisible by the modulus",
						"window_field(S, z).sub(«liftedSum»(u, j), "+
							"    S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u)))) = "+
							"window_field(S, z).zero ∨ "+
							"window_valuation(S, z)(window_field(S, z).sub(«liftedSum»(u, j), "+
							"        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u))))) ≤ "+
							"window_valuation(S, z)(S.modulus(z))",
						By(
							At(
								reverseCongruence,
								S,
								z,
								b.Term("S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u)))"),
								b.Term("«liftedSum»(u, j)")),
							absolute,
							lifted,
							sum))
					b.Show(
						"Evaluate the output query at the congruent scalars",
						By(
							unit,
							lifted,
							absolute,
							modulus,
							sum,
							difference,
							At(
								OriginEvaluation,
								b.Term("window_field(S, z)"),
								b.Term("window_valuation(S, z)"),
								b.Term("S.modulus(z)"),
								b.Term("W(rem(j, s), z)"),
								b.Term("S.lift(z, conv_coeff(S.ring(z), k, div(j, s), «letters»(u)))"),
								b.Term("«liftedSum»(u, j)"))))
				}))
			a.Show(
				"Choose the discrepancy of each label at each query",
				By(coordinate))
		})
	}),
})}
