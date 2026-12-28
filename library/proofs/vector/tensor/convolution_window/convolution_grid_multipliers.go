package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/multivariate_rational_function"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// GridMultipliers realizes the levels of a local limit system at
// the scores of the convolution grid by constants. In units of the local
// scale times log p, the input score is an integer and the output score is
// twice that integer less a rational correction. The value group supplies
// both constants.
var GridMultipliers = gridMultipliersThm{family.Add(registry.ProofEntry{
	Name: "GridMultipliers",
	Key:  "prop_8be1018375e76273",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ h g ρ:real. " +
			"∀N q m s b:num. " +
			"∀S:window_system(D).",
		Hypotheses: []string{
			"&0 < h",
			"0 < q",
			"0 < b",
			"g = &4 * &N * &q * h",
			"ρ = κ * log(&p) / h / &q",
			"local_limit_system(H, p, «scale», S)",
		},
		Conclusion: "∃U W:(num → D → rational_function(complex)). " +
			"    window_levels(S, U, W, conv_scores(g, ρ, m), b, h, m, ρ, s)",
		Abbrev: Abbrev{
			{Name: "height", Text: "λj:num. &(j + 1) * &(2 * m + j) * g * ρ / &2"},
			{Name: "input", Text: "λj:num. &(j + 1) * &(2 * m + j) * &N"},
			{Name: "output", Text: "λj:num. &2 * «input»(j) - &(m + j) / &q"},
			{Name: "scale", Text: "κ / &b"},
			{Name: "scaled", Text: "λr:real. «scale» * (r * log(&p))"},
			{Name: "choice", Text: "λr:real. εf:(D → rational_function(complex)). " +
				"    window_multiplier(S, f, «scaled»(r))"},
			{Name: "valid", Text: "{i:D | " +
				"    nf_host(S.base(i)) ∧ " +
				"    (∃t:real. &0 < t ∧ S.point(i) ∈ price_system(H, t, p)) ∧ " +
				"    window_ring_on(S, i)}"},
			{Name: "contains", Text: "λF:field_ops(complex). {i:D | F.carrier ⊆ S.base(i).carrier}"},
			{Name: "values", Text: "λi:D. ∀u:complex. " +
				"    u ∈ S.base(i).carrier ∧ u ≠ &0 ⇒ " +
				"    window_valuation(S, i, window_constant(S, i, u)) = " +
				"    -(«scale» * place_value(p, window_place(p, z), u))"},
			{Name: "agrees", Text: "{i:D | " +
				"    S.point(i) = z ∧ " +
				"    «values»(i) ∧ " +
				"    (∀L:num. ∀u v:complex. " +
				"        window_valuation(S, i, S.modulus(i)) = -(&L * («scale» * log(&p))) ∧ " +
				"        u ∈ S.base(i).carrier ∧ " +
				"        v ∈ S.base(i).carrier ∧ " +
				"        u ∈ window_place(p, z) ∧ " +
				"        v ∈ window_place(p, z) ⇒ " +
				"        (window_residue(S, i, window_constant(S, i, u)) = " +
				"            window_residue(S, i, window_constant(S, i, v)) ⇔ " +
				"            place_residue(p, window_place(p, z), L, u) = " +
				"            place_residue(p, window_place(p, z), L, v)))}"},
			{Name: "realizes", Text: "λi:D. " +
				"    window_constant(S, i, x) ∈ «convField»(i).carrier ∧ " +
				"    window_constant(S, i, x) ≠ «convField»(i).zero ∧ " +
				"    window_valuation(S, i, window_constant(S, i, x)) = -«scaled»(r)"},
			{Name: "range", Text: "{place_value(p, window_place(p, z), u) | " +
				"    u:complex | " +
				"    u ∈ algebraic_numbers ∧ u ≠ &0}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ, h, g, ρ *Expr[Real],
		N, q, m, s, b *Expr[Nat],
		S *Expr[WindowSystem[D]],
		hPos, qPos, bPos, gap, step, local Fact,
	) {
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		scale := a.TermAs[Real]("«scale»")
		_, atPlace := a.Unpack(GroupPremises(local, tensor_window.LocalSystemPlace.At(H, p, scale, S)), "z")
		place := a.Conjuncts(
			atPlace,
			"The point belongs to the local price system",
			"Its place is a valuation ring above p",
			"Its prime agrees with the point on each host",
			"The window valuations and residues agree with the place on a large set")
		values := a.Have(
			"The values of nonzero algebraic numbers fill the rational multiples of log p",
			"«range» = {v * log(&p) | v:real | rational(v)}",
			By(
				place[1],
				valuation_tilt.AlgebraicValuationGroup.At(p, a.TermAs[Set[Complex]]("window_place(p, z)"))))
		system := a.Conjuncts(
			a.Unfolded(local, tensor_window.LocalLimitSystemDef),
			"S is a window system",
			"The scale is positive",
			"The point stabilizes",
			"The bases exhaust the number fields")
		valid := a.Conjuncts(
			a.Unfolded(system[0], tensor_window.WindowSystemOnDef),
			"H gives an adelic comparison",
			"p is prime",
			"The index filter is an ultrafilter",
			"The windows are valid on a large set",
			"The precision grows without bound")
		hosts := a.Conjuncts(
			valuation_tilt.AlgebraicNumbersGaloisHost,
			"Host elements are algebraic",
			"Every finite set of algebraic numbers lies in a Galois host")[1]
		available := a.Have(
			"Every scaled rational multiple is realized by a window multiplier",
			Statement{
				Binders:    "∀r:real.",
				Hypotheses: []string{"rational(r)"},
				Conclusion: "∃f:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
					"    window_multiplier(S, f, «scaled»(r))",
			},
			Derive(func(c *Argument) {
				r := c.FixAs[Real]("r")
				rationalR := c.Assume()
				inRange := c.Have(
					"The coefficient r gives a value at the fixed place",
					"r * log(&p) ∈ «range»",
					values.Rw(),
					Simp(
						Fwd(set_basic.SetMemberDef),
						Fwd(set_basic.SetComprehensionDef),
						Fwd(set_basic.ComprehensionSpecDef)),
					Witness(r),
					By(rationalR))
				x, value := c.UnpackAs[Complex](inRange, "x")
				F, host := c.ObtainAs[FieldOps[Complex]](
					"Choose a number field containing this nonzero algebraic number",
					"∃F:field_ops(complex). nf_galois(F) ∧ {x} ⊆ F.carrier",
					By(
						value,
						finite_set.FiniteSing.At(x),
						set_order.SingSubset.At(c.TermAs[Set[Complex]]("algebraic_numbers"), x),
						hosts.At(c.TermAs[Set[Complex]]("{x}"))))
				contains := c.Have(
					"The window bases eventually contain this field",
					"«contains»(F) ∈ S.filter",
					By(host, number_field_places.NfGaloisDef.At(F), system[3].At(F)))
				pointwise := c.Have(
					"On the common indices the constant has exactly the required valuation",
					"∀i:D. nf_host(S.base(i)) ∧ F.carrier ⊆ S.base(i).carrier ∧ «values»(i) ⇒ «realizes»(i)",
					Derive(func(d *Argument) {
						d.FixAs[D]("i")
						here := d.Conjuncts(
							d.Assume(),
							"The base is a number field in ℂ",
							"It contains the chosen host",
							"Constants have the prescribed place valuations")
						base := d.TermAs[FieldOps[Complex]]("S.base(i)")
						inBase := d.Have(
							"The chosen coefficient belongs to this base",
							"x ∈ S.base(i).carrier",
							BySets(host, here[1]))
						valuation := d.Have(
							"Evaluate the constant at the chosen place",
							"window_valuation(S, i, window_constant(S, i, x)) = -«scaled»(r)",
							By(Normalized, value, inBase, here[2].At(x)))
						baseData := d.Conjuncts(
							d.Unfolded(here[0], number_field_places.NfHostDef),
							"The base is a number field",
							"Its operations are restricted from ℂ")
						zero := d.Have(
							"The restriction keeps complex zero",
							"restrict_field(complex_field_ops, S.base(i).carrier).zero = &0",
							Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldZeroDef), Fwd(complex_field.ComplexFieldOpsDef)),
							Refl())
						nonzero := d.Have(
							"The coefficient is nonzero in the base field",
							"x ≠ S.base(i).zero",
							By(Normalized, value, baseData[1], zero))
						constant := d.Have(
							"The constant fraction remains nonzero in the rational function field",
							"window_constant(S, i, x) ∈ «convField»(i).carrier ∧ "+
								"window_constant(S, i, x) ≠ «convField»(i).zero",
							Simp(Fwd(tensor_window.WindowConstantDef), Fwd(tensor_window.WindowFieldDef)),
							By(
								baseData[0],
								number_field.NumberFieldDef.At(base),
								inBase,
								nonzero,
								multivariate_rational_function.ConstantFractionNonzero.At(
									base, d.TermAs[Nat]("S.variables(i)"), x)))
						d.Show(
							"Combine nonvanishing with the computed valuation",
							By(constant, valuation))
					}))
				c.Take(c.TermAs[Fun[D, scalar]]("λi:D. window_constant(S, i, x)"))
				c.Show(
					"The three large sets give one set of indices witnessing the multiplier",
					Unfold(tensor_window.WindowMultiplierDef),
					By(
						valid[2],
						valid[3],
						contains,
						place[3],
						pointwise,
						ultrafilter.UltraLargeOfThree.At(
							c.TermAs[Set[Set[D]]]("S.filter"),
							c.TermAs[Set[D]]("«valid»"),
							c.TermAs[Set[D]]("«contains»(F)"),
							c.TermAs[Set[D]]("«agrees»"),
							c.TermAs[Set[D]]("{i:D | «realizes»(i)}"))))
			}))
		chosen := a.Have(
			"Choose a multiplier for each rational coefficient",
			"∀r:real. rational(r) ⇒ window_multiplier(S, «choice»(r), «scaled»(r))",
			By(available))
		a.Take(a.TermAs[Fun2[Nat, D, scalar]]("λj:num. «choice»(«input»(j))"))
		a.Take(a.TermAs[Fun2[Nat, D, scalar]]("λj:num. «choice»(«output»(j))"))
		a.Do(Unfold(WindowLevelsDef), Unfold(ConvScoresDef))
		a.Do(SplitConj(
			Case(
				"The input multipliers include the extra endpoint",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					c.Assume()
					integer := c.Have(
						"The product of the three natural numbers is rational",
						"rational(«input»(j))",
						By(rational.OfNumRational, rational.RationalMul))
					input := c.Have(
						"The two factors of two cancel the factor four in the gap",
						"«height»(j) / (&2 * &b) = «scaled»(«input»(j))",
						ByArith(bPos, qPos, gap, step, hPos))
					c.Show(
						"Use the multiplier of that product",
						By(integer, chosen.At(c.TermAs[Real]("«input»(j)")), input))
				})),
			Case(
				"The output multipliers subtract the mesh correction",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					c.Assume()
					correction := c.Have(
						"The correction to the doubled coefficient is rational",
						"rational(«output»(j))",
						By(
							rational.OfNumRational,
							rational.RationalMul,
							rational.RationalDiv.At(c.TermAs[Real]("&(m + j)"), c.TermAs[Real]("&q")),
							rational.RationalSub.At(c.TermAs[Real]("&2 * «input»(j)"), c.TermAs[Real]("&(m + j) / &q"))))
					output := c.Have(
						"The mesh correction has coefficient (m + j) divided by q",
						"(«height»(j) - h * (&(m + j) * ρ)) / &b = «scaled»(«output»(j))",
						ByArith(bPos, qPos, gap, step, hPos))
					c.Show(
						"Use the multiplier of the corrected coefficient",
						By(correction, chosen.At(c.TermAs[Real]("«output»(j)")), output))
				})),
		))
	}),
})}
