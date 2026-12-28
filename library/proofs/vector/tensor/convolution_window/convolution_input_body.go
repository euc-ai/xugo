package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// InputBody — the coefficient of the input list of a block at
// the number labels of the zeroth entries of a family of site labels is
// the tap factor at the origin column times the product over the s + 1
// lines of the input factors of the line. The input list is the fresh
// context with the input queries attached, so its coefficient is the fresh
// coefficient times the product of the entries of the queries, one factor
// per query where the tap labels agree with the input and zero otherwise;
// the queries are indexed by input and line, and the product regroups by
// line into the input factors.
var InputBody = inputBodyThm{family.Add(registry.ProofEntry{
	Name: "InputBody",
	Key:  "prop_a024adc226dd39a1",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀e:(num → num). " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"power_lift_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    window_group(S, z), " +
				"    S.modulus(z), " +
				"    S.lift(z))",
			"∀j:num. j < s + 1 ⇒ U(j, z) ∈ window_field(S, z).carrier",
			"finite(window_group(S, z).carrier)",
			"originPart = " +
				"λinput q:(num → num). " +
				"    COND((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = input(i)) ∧ " +
				"        (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = input(i)), " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).zero)",
			"Fa = " +
				"λinput q p:(num → num). λj:num. " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {i:num | i < 2 * k}, " +
				"        λi:num. " +
				"            power_query_entry(window_field(S, z), " +
				"                U(j, z), " +
				"                S.modulus(z), " +
				"                S.lift(z, input(i)), " +
				"                p(num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
				"                q(num_pair(conv_leg(k, s, i, j) + 2, 0))))",
			"e ∈ cone_assignments(«inputs»)",
		},
		Conclusion: "«inputs».body(e).coeff(λi:num. " +
			"        COND(i < «inputs».legs, " +
			"            number_label(y(«inputs».site(i), num_pair(i, 0))), " +
			"            λj:num. 0)) = " +
			"window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
			"    module_sum(window_field(S, z).mul, " +
			"        window_field(S, z).one, " +
			"        {j:num | j < s + 1}, " +
			"        λj:num. Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j)))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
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
			{Name: "entry", Text: "λq:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        U(rem(q, s + 1), z), " +
				"        S.modulus(z), " +
				"        S.lift(z, e(div(q, s + 1))), " +
				"        y(«inputs».site(2 * k + 3 * q + 1), num_pair(2 * k + 3 * q + 1, 0)), " +
				"        y(«inputs».site(2 * k + 3 * q + 2), num_pair(2 * k + 3 * q + 2, 0)))"},
			{Name: "inputSite", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            depth_site(&0)))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
		originPart *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		Fa *Expr[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]]]]],
		e *Arrow[Nat, Nat],
		y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
		price, validLift, multipliers, finiteGroup, anchor, factors, word Fact,
	) {
		absolute := a.Have(
			"The window valuation is an ultrametric log-absolute value",
			"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
			By(tensor_functional.TensorFunctionalValuation.Read(price)))
		scalar := a.Have(
			"The window operations form a field",
			"field_on(window_field(S, z))",
			By(ultrametric_log_abs.LogAbsField.Read(absolute)))
		arity := a.Have(
			"The fresh context has the 2k inputs as its legs and its variables",
			"«fresh».legs = 2 * k ∧ «fresh».arity = 2 * k",
			By(FreshContextDef, cone_context.ConeArityDef, cone_context.ConeLegsDef))
		attached := a.Have(
			"The input list is the list of input queries attached to the fresh context",
			"«inputs» = "+
				"probe_list_attach(window_field(S, z), "+
				"    «fresh», "+
				"    «probe», "+
				"    λq:num. λx:(num → num). x(div(q, s + 1)), "+
				"    2 * k * (s + 1))",
			By(ConvInputsDef, FreshQueriesDef))
		zero := a.Have(
			"An assignment vanishes outside the 2k inputs",
			"∀i:num. ¬(i < 2 * k) ⇒ e(i) = 0",
			Derive(func(a *Argument) {
				a.Fix()
				outside := a.Assume()
				a.Do(By(
					word,
					At(InputArity, S, z, U, I1, I2, k, s, g),
					outside,
					At(cone_context.ConeAssignmentsDef, a.Term("«inputs»")),
					At(
						indexed_functions.IndexedFunctionsInactive,
						a.Term("{i:num | i < «inputs».arity}"),
						a.Term("λi:num. 0"),
						a.Term("«inputs».alphabet"),
						a.Term("i"),
						a.Term("e"))))
			}))
		pull := a.Have(
			"The assignment is its own pullback along the identity of the fresh context",
			"cone_assignment_pull(«fresh».arity, λi:num. i, e) = e",
			Derive(func(a *Argument) {
				a.Do(Simp(
					Fwd(cone_context.ConeAssignmentPullDef),
					Fwd(FreshContextDef),
					Fwd(cone_context.ConeArityDef)))
				a.Do(By(zero))
			}))
		lifted := a.Conjuncts(
			GroupPremises(validLift, word, At(MultiplierUnits, S, z, U, I1, I2, k, s, g, e)),
			"The modulus is a scalar",
			"The lifted letters are scalars")
		decode := a.Have(
			"A query index splits into an input and a line",
			"∀q:num. q < 2 * k * (s + 1) ⇒ div(q, s + 1) < 2 * k ∧ rem(q, s + 1) < s + 1",
			Derive(func(a *Argument) {
				a.Fix()
				bound := a.Assume()
				a.Do(ByArith(
					bound,
					At(nat_div_mod.Division, a.Term("q"), a.Term("s + 1")),
					At(nat_div_mod.LessEqRightDivEq, a.Term("s + 1"), a.Term("q"), a.Term("2 * k"))))
			}))
		encode := a.Have(
			"An input and a line give a query index with that quotient and remainder",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < 2 * k", "j < s + 1"},
				Conclusion: "i * (s + 1) + j < 2 * k * (s + 1) ∧ " +
					"rem(i * (s + 1) + j, s + 1) = j ∧ " +
					"div(i * (s + 1) + j, s + 1) = i",
			},
			Derive(func(a *Argument) {
				a.Fix()
				a.Fix()
				rangeData := a.Assume()
				next := a.Have(
					"Bound the successor of the input index",
					"i + 1 ≤ 2 * k",
					ByArith(rangeData))
				period := a.Have(
					"Scale by one period",
					"(i + 1) * (s + 1) ≤ (2 * k) * (s + 1)",
					ByArith(next))
				a.Do(ByArith(
					rangeData,
					period,
					At(nat_div_mod.DivModMultAdd, a.Term("s + 1"), a.Term("j"), a.Term("i"))))
			}))
		entries := a.Have(
			"Every entry of an input query is a scalar",
			"∀q:num. q < 2 * k * (s + 1) ⇒ «entry»(q) ∈ window_field(S, z).carrier",
			Derive(func(a *Argument) {
				a.Fix()
				bound := a.Assume()
				a.Do(By(
					scalar,
					bound,
					lifted[0],
					At(multipliers, a.Term("rem(q, s + 1)")),
					At(lifted[1], a.Term("div(q, s + 1)")),
					At(decode, a.Term("q")),
					At(
						EntryField,
						a.Term("window_field(S, z)"),
						a.Term("U(rem(q, s + 1), z)"),
						a.Term("S.modulus(z)"),
						a.Term("S.lift(z, e(div(q, s + 1)))"),
						a.Term("y(«inputs».site(2 * k + 3 * q + 1), num_pair(2 * k + 3 * q + 1, 0))"),
						a.Term("y(«inputs».site(2 * k + 3 * q + 2), num_pair(2 * k + 3 * q + 2, 0))"))))
			}))
		start := a.Have(
			"The fresh coefficient tests the tap labels against the input",
			"«fresh».body(e).coeff(λi:num. "+
				"        COND(i < «fresh».legs, number_label(y(«inputs».site(i), num_pair(i, 0))), λj:num. 0)) = "+
				"COND(∀i:num. i < 2 * k ⇒ y(«inputs».site(i), num_pair(i, 0)) = e(i), "+
				"    window_field(S, z).one, "+
				"    window_field(S, z).zero)",
			Derive(func(a *Argument) {
				a.Do(Simp(
					Fwd(FreshContextDef),
					Fwd(cone_context.ConeBodyDef),
					Fwd(cone_context.ConeLegsDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteCoeffDef)))
				compare := a.Have(
					"The tap tuples agree exactly when their labels agree at the origin",
					"((λi:num. COND(i < 2 * k, number_label(y(«inputs».site(i), num_pair(i, 0))), λj:num. 0)) = "+
						"    (λi:num. COND(i < 2 * k, number_label(e(i)), λj:num. 0))) ⇔ "+
						"(∀i:num. i < 2 * k ⇒ y(«inputs».site(i), num_pair(i, 0)) = e(i))",
					Derive(func(a *Argument) {
						a.Iff()
						a.Backward(
							"Matching labels give the required tuple",
							func(a *Argument, agrees Fact) {
								a.Do(Funext())
								a.Fix()
								a.Fix()
								a.Do(By(At(agrees, a.Term("i"))))
							})
						a.Forward(
							"Read the matching entries at an input",
							func(a *Argument, agrees Fact) {
								a.Fix()
								bound := a.Assume()
								a.Do(By(
									bound,
									agrees,
									At(
										site_tensor.NumberLabelInjective, a.Term("y(«inputs».site(i), num_pair(i, 0))"), a.Term("e(i)"))))
							})
					}))
				a.Do(By(compare))
			}))
		value := a.Have(
			"The fresh coefficient is a scalar",
			"«fresh».body(e).coeff(λi:num. "+
				"        COND(i < «fresh».legs, number_label(y(«inputs».site(i), num_pair(i, 0))), λj:num. 0)) ∈ "+
				"window_field(S, z).carrier",
			Derive(func(a *Argument) {
				a.Do(start.Rw())
				a.Cases(a.TermAs[Bool]("∀i:num. i < 2 * k ⇒ y(«inputs».site(i), num_pair(i, 0)) = e(i)"))
				a.When(
					"A matching word gives one",
					func(a *Argument, position Fact) {
						a.Do(By(position, comm_ring.OneIn.Read(field.RingOn.Read(scalar))))
					})
				a.Otherwise(
					"A mismatch gives zero",
					func(a *Argument, position Fact) {
						a.Do(By(position, comm_ring.ZeroIn.Read(field.RingOn.Read(scalar))))
					})
			}))
		expanded := a.Simplified(GroupPremises(
			scalar,
			entries,
			pull,
			value,
			At(
				ProbeProduct,
				a.Term("window_field(S, z)"),
				a.Term("window_group(S, z)"),
				a.Term("«fresh»"),
				a.Term("λq:num. conv_sector(k, I₁, I₂, div(q, s + 1))"),
				a.Term("λq:num. S.lift(z)"),
				a.Term("λq:num. U(rem(q, s + 1), z)"),
				a.Term("S.modulus(z)"),
				a.Term("λq:num. depth_site(&(rem(q, s + 1) + 1) * g)"),
				a.Term("λq:num. λx:(num → num). x(div(q, s + 1))"),
				a.Term("e"),
				a.Term("λi:num. y(«inputs».site(i), num_pair(i, 0))"),
				a.Term("2 * k * (s + 1)"))))
		body := a.Have(
			"The coefficient of the input list is the fresh coefficient times the product of the query entries",
			"«inputs».legs = conv_leg_count(k, s) ∧ "+
				"«inputs».body(e).coeff(λi:num. "+
				"        COND(i < «inputs».legs, "+
				"            number_label(y(«inputs».site(i), num_pair(i, 0))), "+
				"            λj:num. 0)) = "+
				"COND(∀q:num. "+
				"        q < 2 * k * (s + 1) ⇒ "+
				"        y(«inputs».site(2 * k + 3 * q), num_pair(2 * k + 3 * q, 0)) = e(div(q, s + 1)), "+
				"    window_field(S, z).mul(«fresh».body(e).coeff(λi:num. "+
				"                COND(i < «fresh».legs, "+
				"                    number_label(y(«inputs».site(i), num_pair(i, 0))), "+
				"                    λj:num. 0)), "+
				"        module_sum(window_field(S, z).mul, "+
				"            window_field(S, z).one, "+
				"            {q:num | q < 2 * k * (s + 1)}, "+
				"            «entry»)), "+
				"    window_field(S, z).zero)",
			By(attached, expanded, value, arity, At(ConvLegCountDef, k, s)))
		rectangle := a.Have(
			"Collect the query entries by line",
			"module_sum(window_field(S, z).mul, "+
				"    window_field(S, z).one, "+
				"    {q:num | q < 2 * k * (s + 1)}, "+
				"    «entry») = "+
				"module_sum(window_field(S, z).mul, "+
				"    window_field(S, z).one, "+
				"    {j:num | j < s + 1}, "+
				"    λj:num. "+
				"        module_sum(window_field(S, z).mul, "+
				"            window_field(S, z).one, "+
				"            {i:num | i < 2 * k}, "+
				"            λi:num. «entry»(i * (s + 1) + j)))",
			By(
				entries,
				At(
					finite_sum.RectangularProduct.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalar))),
					a.Term("«entry»"),
					a.Term("2 * k"),
					a.Term("s + 1"))))
		input := a.Conjuncts(
			GroupPremises(
				finiteGroup,
				At(QueryLegs, S, z, U, U, I1, I2, k, s, g, a.Term("0"), a.Term("0"))),
			"Count the input legs",
			"Locate the input legs",
			"Identify the truncated input labels",
			"Count the attached legs",
			"Locate the attached legs",
			"Identify the truncated attached labels")
		product := a.Have(
			"The product of the query entries is a scalar",
			"module_sum(window_field(S, z).mul, "+
				"    window_field(S, z).one, "+
				"    {q:num | q < 2 * k * (s + 1)}, "+
				"    «entry») ∈ "+
				"window_field(S, z).carrier",
			BySets(
				entries,
				At(
					finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalar))),
					a.Term("{q:num | q < 2 * k * (s + 1)}"),
					a.Term("«entry»")),
				num_segment.FiniteBelowStrict))
		origins := a.Have(
			"Each tap of the inputs sits at the origin",
			"∀i:num. i < 2 * k ⇒ «inputs».site(i) = depth_site(&0)",
			Derive(func(a *Argument) {
				a.Fix()
				bound := a.Assume()
				a.Do(ByArith(At(input[1], a.Term("i")), bound))
			}))
		triples := a.Have(
			"Each input query has its tap and its coefficient leg at the origin and its power leg at its depth",
			Statement{
				Binders:    "∀q:num.",
				Hypotheses: []string{"q < 2 * k * (s + 1)"},
				Conclusion: "«inputs».site(2 * k + 3 * q) = depth_site(&0) ∧ " +
					"«inputs».site(2 * k + 3 * q + 1) = conv_depth(g, rem(q, s + 1)) ∧ " +
					"«inputs».site(2 * k + 3 * q + 2) = depth_site(&0)",
			},
			Derive(func(a *Argument) {
				a.Fix()
				bound := a.Assume()
				positions := a.Have(
					"Recover the displacement within the triple",
					"∀r:num. r < 3 ⇒ 2 * k + 3 * q + r - 2 * k = q * 3 + r",
					ByArith())
				a.Do(ByArith(
					bound,
					At(positions, a.Term("0")),
					At(positions, a.Term("1")),
					At(positions, a.Term("2")),
					At(input[1], a.Term("2 * k + 3 * q")),
					At(input[1], a.Term("2 * k + 3 * q + 1")),
					At(input[1], a.Term("2 * k + 3 * q + 2")),
					At(nat_div_mod.DivModMultAdd, a.Term("3"), a.Term("0"), a.Term("q")),
					At(nat_div_mod.DivModMultAdd, a.Term("3"), a.Term("1"), a.Term("q")),
					At(nat_div_mod.DivModMultAdd, a.Term("3"), a.Term("2"), a.Term("q")),
					At(ConvLegCountDef, k, s)))
			}))
		factor := a.Have(
			"The entry of the query of an input on a line reads the line's depth and the origin",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < 2 * k", "j < s + 1"},
				Conclusion: "«entry»(i * (s + 1) + j) = " +
					"power_query_entry(window_field(S, z), " +
					"    U(j, z), " +
					"    S.modulus(z), " +
					"    S.lift(z, e(i)), " +
					"    y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
					"    y(depth_site(&0), num_pair(conv_leg(k, s, i, j) + 2, 0)))",
			},
			Derive(func(a *Argument) {
				a.Fix()
				a.Fix()
				rangeData := a.Assume()
				a.Do(By(
					At(encode, a.Term("i"), a.Term("j")),
					At(triples, a.Term("i * (s + 1) + j")),
					rangeData,
					At(ConvLegDef, k, s, a.Term("i"), a.Term("j"))))
			}))
		band := a.Have(
			"The entries of the queries of a line multiply to the input factor of the line",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < s + 1"},
				Conclusion: "module_sum(window_field(S, z).mul, " +
					"    window_field(S, z).one, " +
					"    {i:num | i < 2 * k}, " +
					"    λi:num. «entry»(i * (s + 1) + j)) = " +
					"Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j)",
			},
			Derive(func(a *Argument) {
				a.Fix()
				bound := a.Assume()
				moved := a.Have(
					"Move each leg to its prescribed site",
					"module_sum(window_field(S, z).mul, "+
						"    window_field(S, z).one, "+
						"    {i:num | i < 2 * k}, "+
						"    λi:num. «entry»(i * (s + 1) + j)) = "+
						"module_sum(window_field(S, z).mul, "+
						"    window_field(S, z).one, "+
						"    {i:num | i < 2 * k}, "+
						"    λi:num. "+
						"        power_query_entry(window_field(S, z), "+
						"            U(j, z), "+
						"            S.modulus(z), "+
						"            S.lift(z, e(i)), "+
						"            y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), "+
						"            y(depth_site(&0), num_pair(conv_leg(k, s, i, j) + 2, 0))))",
					BySets(
						bound,
						factor,
						At(
							finite_sum.ModuleSumCongruence,
							a.Term("window_field(S, z).mul"),
							a.Term("window_field(S, z).one"),
							a.Term("{i:num | i < 2 * k}"),
							a.Term("λi:num. «entry»(i * (s + 1) + j)"),
							a.Term(
								"λi:num. "+
									"    power_query_entry(window_field(S, z), "+
									"        U(j, z), "+
									"        S.modulus(z), "+
									"        S.lift(z, e(i)), "+
									"        y(conv_depth(g, j), num_pair(conv_leg(k, s, i, j) + 1, 0)), "+
									"        y(depth_site(&0), num_pair(conv_leg(k, s, i, j) + 2, 0)))"))))
				a.Do(By(factors, moved))
			}))
		allBands := a.Have(
			"The products over the lines are the input factors",
			"module_sum(window_field(S, z).mul, "+
				"    window_field(S, z).one, "+
				"    {j:num | j < s + 1}, "+
				"    λj:num. "+
				"        module_sum(window_field(S, z).mul, "+
				"            window_field(S, z).one, "+
				"            {i:num | i < 2 * k}, "+
				"            λi:num. «entry»(i * (s + 1) + j))) = "+
				"module_sum(window_field(S, z).mul, "+
				"    window_field(S, z).one, "+
				"    {j:num | j < s + 1}, "+
				"    λj:num. Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j))",
			BySets(
				Normalized,
				band,
				At(
					finite_sum.ModuleSumCongruence,
					a.Term("window_field(S, z).mul"),
					a.Term("window_field(S, z).one"),
					a.Term("{j:num | j < s + 1}"),
					a.Term(
						"λj:num. "+
							"    module_sum(window_field(S, z).mul, "+
							"        window_field(S, z).one, "+
							"        {i:num | i < 2 * k}, "+
							"        λi:num. «entry»(i * (s + 1) + j))"),
					a.Term("λj:num. Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j)"))))
		symbols := a.Have(
			"The tap test of the inputs reads the origin column",
			"(∀i:num. i < 2 * k ⇒ y(«inputs».site(i), num_pair(i, 0)) = e(i)) ⇔ "+
				"(∀i:num. i < 2 * k ⇒ y(depth_site(&0), num_pair(i, 0)) = e(i))",
			Derive(func(a *Argument) {
				a.Iff()
				a.Backward(
					"Replace the site by the origin",
					func(a *Argument, agrees Fact) {
						a.Fix()
						bound := a.Assume()
						a.Do(By(At(origins, a.Term("i")), At(agrees, a.Term("i")), bound))
					})
				a.Forward(
					"Read the site of the tap as the origin",
					func(a *Argument, agrees Fact) {
						a.Fix()
						bound := a.Assume()
						a.Do(By(At(origins, a.Term("i")), At(agrees, a.Term("i")), bound))
					})
			}))
		probes := a.Have(
			"The tap test of the input queries reads the origin column by input and line",
			"(∀q:num. "+
				"    q < 2 * k * (s + 1) ⇒ "+
				"    y(«inputs».site(2 * k + 3 * q), num_pair(2 * k + 3 * q, 0)) = e(div(q, s + 1))) ⇔ "+
				"(∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ y(depth_site(&0), num_pair(conv_leg(k, s, i, j), 0)) = e(i))",
			Derive(func(a *Argument) {
				a.Iff()
				a.Backward(
					"Read the query by its input and its line",
					func(a *Argument, agrees Fact) {
						a.Fix()
						bound := a.Assume()
						a.Do(ByArith(
							At(agrees, a.Term("div(q, s + 1)"), a.Term("rem(q, s + 1)")),
							At(triples, a.Term("q")),
							bound,
							At(nat_div_mod.Division, a.Term("q"), a.Term("s + 1")),
							At(nat_div_mod.LessEqRightDivEq, a.Term("s + 1"), a.Term("q"), a.Term("2 * k")),
							At(ConvLegDef, k, s, a.Term("div(q, s + 1)"), a.Term("rem(q, s + 1)"))))
					})
				a.Forward(
					"Encode an input and a line as a query index",
					func(a *Argument, agrees Fact) {
						a.Fix()
						a.Fix()
						rangeData := a.Assume()
						a.Do(By(
							At(encode, a.Term("i"), a.Term("j")),
							At(agrees, a.Term("i * (s + 1) + j")),
							At(triples, a.Term("i * (s + 1) + j")),
							rangeData,
							At(ConvLegDef, k, s, a.Term("i"), a.Term("j"))))
					})
			}))
		origin := a.Have(
			"The tap factor combines the two tap tests",
			"originPart(e, y(depth_site(&0))) = "+
				"COND((∀i:num. i < 2 * k ⇒ y(«inputs».site(i), num_pair(i, 0)) = e(i)) ∧ "+
				"    (∀q:num. "+
				"        q < 2 * k * (s + 1) ⇒ "+
				"        y(«inputs».site(2 * k + 3 * q), num_pair(2 * k + 3 * q, 0)) = e(div(q, s + 1))), "+
				"    window_field(S, z).one, "+
				"    window_field(S, z).zero)",
			Derive(func(a *Argument) {
				a.Do(symbols.Rw())
				a.Do(probes.Rw())
				a.Do(By(anchor))
			}))
		a.Do(allBands.RwRev())
		a.Do(rectangle.RwRev())
		whole := a.Conjuncts(
			body,
			"Count the input legs",
			"Read the coefficient at these labels")
		a.Do(whole[1].Rw())
		a.Do(origin.Rw())
		a.Do(start.Rw())
		a.Cases(a.TermAs[Bool](
			"∀q:num. " +
				"    q < 2 * k * (s + 1) ⇒ " +
				"    y(«inputs».site(2 * k + 3 * q), num_pair(2 * k + 3 * q, 0)) = e(div(q, s + 1))"))
		a.When(
			"Every tap test of the queries passes",
			func(a *Argument, position Fact) {
				a.Do(By(
					scalar,
					position,
					product,
					At(
						comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(scalar)),
						a.Term(
							"module_sum(window_field(S, z).mul, "+
								"    window_field(S, z).one, "+
								"    {q:num | q < 2 * k * (s + 1)}, "+
								"    «entry»)"))))
			})
		a.Otherwise(
			"A failed tap test annihilates both sides",
			func(a *Argument, position Fact) {
				vanished := a.Have(
					"Zero times the product of the entries is zero",
					"window_field(S, z).mul(window_field(S, z).zero, "+
						"    module_sum(window_field(S, z).mul, "+
						"        window_field(S, z).one, "+
						"        {q:num | q < 2 * k * (s + 1)}, "+
						"        «entry»)) = "+
						"window_field(S, z).zero",
					By(
						product,
						At(
							comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(scalar)),
							a.Term(
								"module_sum(window_field(S, z).mul, "+
									"    window_field(S, z).one, "+
									"    {q:num | q < 2 * k * (s + 1)}, "+
									"    «entry»)"))))
				a.Do(Simp(Fwd(position)))
				a.Do(By(vanished))
			})
	}),
})}
