// convolution_row_sum.go — the coefficient of a word before any active line
// is processed, expanded as a sum over the row of its origin label: the
// products of the output powers and the auxiliary entries are collected
// line by line, the output powers expand into power series of the
// discrepancies, and the product of these series distributes over the
// choices of exponents.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// RowSum — the tap factor times the product of the line factors
// before any active line is processed is the sum over the row of the origin
// label of the weight of each choice times the coefficient of the attached
// term at its column: the line factors collect into the product of the
// output powers, the input factors and the auxiliary entries; when the tap
// factor is nonzero each output power is the power series of its
// discrepancy at the output entries, and the product of the series
// distributes over the row; when it vanishes both sides are zero.
var RowSum = rowSumThm{family.Add(registry.ProofEntry{
	Name: "RowSum",
	Key:  "prop_753716d647d6cd9a",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀L:num. " +
			"∀Δ:((num → num) → num → rational_function(complex)). " +
			"∀Rz:((num → num) → set(num → num)). " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀wz:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Yz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀e q:(num → num). " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
			"field_on(window_field(S, z))",
			"originPart(e, q) ∈ window_field(S, z).carrier",
			"∀j:num. j < s + 1 ⇒ «input»(j) ∈ window_field(S, z).carrier",
			"∀j:num. j < conv_output_count(k, s) ⇒ «outputPower»(j) ∈ window_field(S, z).carrier",
			"∀j:num. j < 2 * k * s ⇒ «auxiliaryEntry»(j) ∈ window_field(S, z).carrier",
			"∀j:num. " +
				"    j < s ⇒ " +
				"    Fc(0, e, y, j) = " +
				"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {i:num | i < 2 * k - 1}, " +
				"                λi:num. «outputPower»(i * s + j)), " +
				"            «input»(j)), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {i:num | i < 2 * k}, " +
				"            λi:num. «auxiliaryEntry»(i * s + j)))",
			"Fc(0, e, y, s) = «input»(s)",
			"Rz(q) = " +
				"indexed_functions({j:num | j < conv_output_count(k, s)}, λr:num. 0, λr:num. {j:num | j < L})",
			"∀j t:num. j < conv_output_count(k, s) ∧ t < L ⇒ «power»(j, t) ∈ window_field(S, z).carrier",
			"∀j t:num. j < conv_output_count(k, s) ⇒ «outputEntry»(j, t) ∈ window_field(S, z).carrier",
			"∀d:(num → num). " +
				"    d ∈ Rz(q) ⇒ " +
				"    wz(q, d) = " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < conv_output_count(k, s)}, " +
				"        λj:num. «power»(j, d(j))) ∧ " +
				"    «coefficient»(d) = " +
				"    window_field(S, z).mul(window_field(S, z).mul(window_field(S, z).mul(originPart(e, q), " +
				"                module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    {j:num | j < s + 1}, " +
				"                    «input»)), " +
				"            module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {j:num | j < conv_output_count(k, s)}, " +
				"                λj:num. «outputEntry»(j, d(j)))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < 2 * k * s}, " +
				"            «auxiliaryEntry»))",
			"originPart(e, q) ≠ window_field(S, z).zero ⇒ " +
				"∀j:num. " +
				"    j < conv_output_count(k, s) ⇒ " +
				"    «outputPower»(j) = " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        {t:num | t < L}, " +
				"        λt:num. window_field(S, z).mul(«power»(j, t), «outputEntry»(j, t)))",
		},
		Conclusion: "window_field(S, z).mul(originPart(e, q), " +
			"    module_sum(window_field(S, z).mul, " +
			"        window_field(S, z).one, " +
			"        {j:num | j < s + 1}, " +
			"        λj:num. Fc(0, e, y, j))) = " +
			"module_sum(window_field(S, z).add, " +
			"    window_field(S, z).zero, " +
			"    Rz(q), " +
			"    λa:(num → num). window_field(S, z).mul(wz(q, a), «coefficient»(a)))",
		Abbrev: Abbrev{
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			// The convolution of the lifted input letters at the coefficient m.
			{Name: "lifted", Text: "λm:num. " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        conv_diag(k, m), " +
				"        λw:num. window_field(S, z).mul(S.lift(z, e(w)), S.lift(z, e(k + (m - w)))))"},
			// The power of the output multiplier times the lifted convolution
			// at the exponent the word carries on the power leg of the output
			// query j.
			{Name: "outputPower", Text: "λj:num. " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).mul(W(rem(j, s), z), «lifted»(div(j, s))), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)))"},
			// The entry of the auxiliary query j of a ratio, read at the
			// exponent on its power leg and the input exponent of its line.
			{Name: "auxiliaryEntry", Text: "λj:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        window_field(S, z).mul(W(rem(j, s), z), window_field(S, z).inv(U(rem(j, s), z))), " +
				"        S.modulus(z), " +
				"        window_field(S, z).zero, " +
				"        y(conv_depth(g, rem(j, s)), num_pair(«auxiliaryStart» + 3 * j + 1, 0)), " +
				"        q(num_pair(conv_leg(k, s, div(j, s), rem(j, s)) + 2, 0)))"},
			// The power of the discrepancy of the origin label at the output
			// query j.
			{Name: "power", Text: "λj t:num. " +
				"    monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(q, j), t)"},
			// The entry of the output query j at the exponent t.
			{Name: "outputEntry", Text: "λj t:num. " +
				"    power_query_entry(window_field(S, z), " +
				"        W(rem(j, s), z), " +
				"        S.modulus(z), " +
				"        S.lift(z, conv_coeff(S.ring(z), k, div(j, s), e)), " +
				"        y(conv_depth(g, rem(j, s)), num_pair(conv_leg_count(k, s) + 3 * j + 1, 0)), " +
				"        t)"},
			// The coefficient of the attached term at the column of a choice.
			{Name: "coefficient", Text: "λd:(num → num). " +
				"    Yz(e).coeff(λv:(num → real). COND(v = depth_site(&0), Φ(q, d), y(v)))"},
			// The input factor of the line j at the cleared column.
			{Name: "input", Text: "λj:num. Fa(e, Φ(q, λr:num. 0), y(conv_depth(g, j)), j)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A product over the rectangle below b · s is the product over the s
		// columns of the products over the b rows.
		columns := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀b s:num. " +
				"∀X:(num → rational_function(complex)).",
			Hypotheses: []string{"field_on(K)", "∀j:num. j < b * s ⇒ X(j) ∈ K.carrier"},
			Conclusion: "module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. X(j)) ∈ K.carrier ∧ " +
				"(∀j:num. j < s ⇒ module_sum(K.mul, K.one, {j:num | j < b}, λi:num. X(i * s + j)) ∈ K.carrier) ∧ " +
				"module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. X(j)) = " +
				"module_sum(K.mul, " +
				"    K.one, " +
				"    {j:num | j < s}, " +
				"    λj:num. module_sum(K.mul, K.one, {j:num | j < b}, λi:num. X(i * s + j)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			b, s *Expr[Nat],
			X *Arrow[Nat, blockScalar],
			fieldOn, entries Fact,
		) {
			full := a.Have(
				"The product over the rectangle is a scalar",
				"module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. X(j)) ∈ K.carrier",
				Derive(func(b1 *Argument) {
					factors := b1.Have(
						"Every entry of the rectangle is a scalar",
						"∀j:num. j ∈ {j:num | j < b * s} ⇒ X(j) ∈ K.carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							member := c.Assume()
							c.Show(
								"The index is below b · s",
								ByArith(member, entries.At(j)))
						}))
					b1.Show(
						"A finite product of scalars is a scalar",
						By(
							factors,
							At(num_segment.FiniteBelowStrict, a.Term("b * s")),
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
								a.Term("{j:num | j < b * s}"),
								a.Term("λj:num. X(j)"))))
				}))
			partial := a.Have(
				"Each column product is a scalar",
				"∀j:num. j < s ⇒ module_sum(K.mul, K.one, {j:num | j < b}, λi:num. X(i * s + j)) ∈ K.carrier",
				Derive(func(b1 *Argument) {
					b1.FixAs[Nat]("j")
					column := b1.Assume()
					values := b1.Have(
						"Every entry of the column lies in the rectangle",
						"∀i:num. i ∈ {j:num | j < b} ⇒ X(i * s + j) ∈ K.carrier",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							row := c.Assume()
							index := c.Have(
								"The row and the column give an index below b · s",
								"i * s + j < b * s",
								Derive(func(d *Argument) {
									next := d.Have(
										"The next row is still among the b rows",
										"i + 1 ≤ b ∧ s ≤ s",
										ByArith(row))
									d.Show(
										"Scale by the s columns",
										ByArith(next, column, At(nat_order.LessEqMul2, d.Term("i + 1"), b, s, s)))
								}))
							c.Show(
								"The entry at that index is a scalar",
								By(index, entries.At(c.Term("i * s + j"))))
						}))
					b1.Show(
						"A finite product of scalars is a scalar",
						By(
							values,
							At(num_segment.FiniteBelowStrict, b),
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
								b1.Term("{j:num | j < b}"),
								b1.Term("λi:num. X(i * s + j)"))))
				}))
			a.Show(
				"Read the rectangle column by column",
				By(
					entries,
					partial,
					full,
					At(
						finite_sum.RectangularProduct.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
						X,
						b,
						s)))
		})
		// The product of pointwise products of two sequences of scalars is
		// the product of their products.
		pairProducts := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀s:num. " +
				"∀X Y Z:(num → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"∀j:num. j < s ⇒ X(j) ∈ K.carrier",
				"∀j:num. j < s ⇒ Y(j) ∈ K.carrier",
				"∀j:num. j < s ⇒ Z(j) = K.mul(X(j), Y(j))",
			},
			Conclusion: "module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)) ∈ K.carrier ∧ " +
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Y(j)) ∈ K.carrier ∧ " +
				"(∀j:num. j < s ⇒ Z(j) ∈ K.carrier) ∧ " +
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j)) ∈ K.carrier ∧ " +
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j)) = " +
				"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)), " +
				"    module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Y(j)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			s *Expr[Nat],
			X, Y, Z *Arrow[Nat, blockScalar],
			fieldOn, left, right, multiply Fact,
		) {
			factors := a.Have(
				"Both factors and their product are scalars on the index set",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < s}"},
					Conclusion: "X(j) ∈ K.carrier ∧ Y(j) ∈ K.carrier ∧ Z(j) = K.mul(X(j), Y(j)) ∧ Z(j) ∈ K.carrier",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					member := b.Assume()
					below := b.Have(
						"The index is below s",
						"j < s",
						ByArith(member))
					b.Show(
						"The product of two scalars is a scalar",
						By(
							Normalized,
							below,
							left.At(j),
							right.At(j),
							multiply.At(j),
							At(comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)), b.Term("X(j)"), b.Term("Y(j)"))))
				}))
			product := a.Have(
				"Replace each entry by the indicated product",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j)) = "+
					"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. K.mul(X(j), Y(j)))",
				By(
					factors,
					At(
						finite_sum.ModuleSumCongruence,
						a.Term("K.mul"),
						a.Term("K.one"),
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. Z(j)"),
						a.Term("λj:num. K.mul(X(j), Y(j))"))))
			values := a.Have(
				"Each entry of the product sequence is a scalar",
				"∀j:num. j < s ⇒ Z(j) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					index := b.Assume()
					b.Show(
						"Read it off the index set",
						BySets(index, factors.At(j)))
				}))
			a.Show(
				"The product of pointwise products splits",
				By(
					factors,
					values,
					product,
					At(num_segment.FiniteBelowStrict, s),
					At(
						finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. X(j)")),
					At(
						finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. Y(j)")),
					At(
						finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. Z(j)")),
					At(
						finite_sum.ModuleSumAdd.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
						a.Term("{j:num | j < s}"),
						a.Term("λj:num. X(j)"),
						a.Term("λj:num. Y(j)"))))
		})
		// A product over s + 1 scalars is the product over the first s times
		// the last.
		splitLast := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀s:num. " +
				"∀X:(num → rational_function(complex)).",
			Hypotheses: []string{"field_on(K)", "∀j:num. j < s + 1 ⇒ X(j) ∈ K.carrier"},
			Conclusion: "module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)) ∈ K.carrier ∧ " +
				"X(s) ∈ K.carrier ∧ " +
				"module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j)) ∈ K.carrier ∧ " +
				"module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j)) = " +
				"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)), X(s))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			s *Expr[Nat],
			X *Arrow[Nat, blockScalar],
			fieldOn, values Fact,
		) {
			count := a.Have(
				"The last index is the successor's predecessor",
				"s + 1 = suc(s) ∧ s < s + 1",
				ByArith())
			prefix := a.Have(
				"The first s entries are scalars",
				"∀j:num. j ∈ {j:num | j < s} ⇒ X(j) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					member := b.Assume()
					b.Show(
						"An index below s is below s + 1",
						ByArith(member, values.At(j)))
				}))
			full := a.Have(
				"All s + 1 entries are scalars",
				"∀j:num. j ∈ {j:num | j < s + 1} ⇒ X(j) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					member := b.Assume()
					b.Show(
						"Read the bound off the index set",
						ByArith(member, values.At(j)))
				}))
			product := comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))
			sequence := a.Term("λj:num. X(j)")
			a.Do(SplitConjAll(
				Case(
					"The product of the first s entries is a scalar",
					By(
						prefix,
						At(num_segment.FiniteBelowStrict, s),
						At(finite_sum.ModuleSumIn.Read(product), a.Term("{j:num | j < s}"), sequence))),
				Case(
					"The last entry is a scalar",
					By(count, values.At(s))),
				Case(
					"The full product is a scalar",
					By(
						full,
						At(num_segment.FiniteBelowStrict, a.Term("s + 1")),
						At(finite_sum.ModuleSumIn.Read(product), a.Term("{j:num | j < s + 1}"), sequence))),
				Case(
					"The successor clause separates the last factor",
					By(count, values, At(finite_sum.ModuleSumBelowClauses.Read(product), sequence)))))
		})
		// The product over s + 1 lines of a factor that is a triple product
		// on the active lines and a single factor on the last line regroups
		// into three products.
		threeProducts := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀s:num. " +
				"∀X Y Z F:(num → rational_function(complex)). " +
				"∀A:rational_function(complex).",
			Hypotheses: []string{
				"field_on(K)",
				"A ∈ K.carrier",
				"∀j:num. j < s + 1 ⇒ X(j) ∈ K.carrier",
				"∀j:num. j < s ⇒ Y(j) ∈ K.carrier",
				"∀j:num. j < s ⇒ Z(j) ∈ K.carrier",
				"∀j:num. j < s ⇒ F(j) = K.mul(K.mul(Y(j), X(j)), Z(j))",
				"F(s) = X(s)",
			},
			Conclusion: "K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. F(j))) = " +
				"K.mul(K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))), " +
				"        module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j))), " +
				"    module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Y(j)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			s *Expr[Nat],
			X, Y, Z, F *Arrow[Nat, blockScalar],
			A *Expr[blockScalar],
			fieldOn, scalar, input, first, second, active, boundary Fact,
		) {
			T, definition := a.LetAs[Fun[Nat, blockScalar]]("T", "λj:num. K.mul(Y(j), X(j))")
			paired := a.Have(
				"The first factor of each active line is the first query times the input",
				"∀j:num. j < s ⇒ T(j) = K.mul(Y(j), X(j))",
				By(Normalized, definition))
			restricted := a.Have(
				"The input factors are scalars on the active lines",
				"∀j:num. j < s ⇒ X(j) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					before := b.Assume()
					b.Show(
						"An active line is one of the s + 1 lines",
						ByArith(before, input.At(j)))
				}))
			initial := a.Have(
				"Separate the first query product from the input product",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Y(j)) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)) ∈ K.carrier ∧ "+
					"(∀j:num. j < s ⇒ T(j) ∈ K.carrier) ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. T(j)) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. T(j)) = "+
					"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Y(j)), "+
					"    module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)))",
				By(At(pairProducts, K, s, Y, X, T), fieldOn, first, restricted, paired))
			firstPair := a.Conjuncts(
				initial,
				"The first query product is a scalar",
				"The input product is a scalar",
				"Each combined factor is a scalar",
				"The combined product is a scalar",
				"Split the first two products")
			combined := a.Have(
				"Separate the second query product as well",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. T(j)) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j)) ∈ K.carrier ∧ "+
					"(∀j:num. j < s ⇒ F(j) ∈ K.carrier) ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. F(j)) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. F(j)) = "+
					"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. T(j)), "+
					"    module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j)))",
				By(At(pairProducts, K, s, T, Z, F), fieldOn, firstPair[2], second, active))
			allThree := a.Conjuncts(
				combined,
				"The first pair has a scalar product",
				"The second query product is a scalar",
				"Every active factor is a scalar",
				"The active product is a scalar",
				"Factor the active product")
			inputs := a.Have(
				"Split off the last input factor",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)) ∈ K.carrier ∧ "+
					"X(s) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j)) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j)) = "+
					"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)), X(s))",
				By(At(splitLast, K, s, X), fieldOn, input))
			values := a.Have(
				"All line factors are scalars",
				"∀j:num. j < s + 1 ⇒ F(j) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					within := b.Assume()
					b.Cases(b.TermAs[Bool]("j = s"))
					b.When(
						"The last factor is the input factor",
						func(c *Argument, last Fact) {
							c.Show(
								"The input factor of the last line is a scalar",
								ByArith(last, boundary, input.At(s)))
						})
					b.Otherwise(
						"An earlier factor belongs to an active line",
						func(c *Argument, earlier Fact) {
							activeLine := c.Have(
								"The line is active",
								"j < s",
								ByArith(within, earlier))
							c.Show(
								"Its factor is a scalar",
								By(activeLine, allThree[2].At(j)))
						})
				}))
			total := a.Have(
				"Split off the last line factor",
				"module_sum(K.mul, K.one, {j:num | j < s}, λj:num. F(j)) ∈ K.carrier ∧ "+
					"F(s) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. F(j)) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. F(j)) = "+
					"K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. F(j)), F(s))",
				By(At(splitLast, K, s, F), fieldOn, values))
			last := a.Have(
				"The last input factor is a scalar",
				"X(s) ∈ K.carrier",
				By(inputs))
			reorder := a.Have(
				"Put the tap factor and the full input product before both query products",
				"K.mul(A, "+
					"    K.mul(K.mul(K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Y(j)), "+
					"                module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j))), "+
					"            module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j))), "+
					"        X(s))) = "+
					"K.mul(K.mul(K.mul(A, K.mul(module_sum(K.mul, K.one, {j:num | j < s}, λj:num. X(j)), X(s))), "+
					"        module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Z(j))), "+
					"    module_sum(K.mul, K.one, {j:num | j < s}, λj:num. Y(j)))",
				ByArith(fieldOn, scalar, last, firstPair[1], firstPair[0], allThree[1]))
			a.Show(
				"Assemble the three products",
				By(
					boundary,
					reorder,
					allThree[4],
					firstPair[4],
					allThree[3],
					allThree[0],
					firstPair[1],
					firstPair[0],
					allThree[1],
					total,
					inputs,
					combined,
					initial))
		})
		// The two query lists, indexed by coefficient and line, collect line
		// by line into the three products.
		collectBands := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀b c s:num. " +
				"∀X Y Z F:(num → rational_function(complex)). " +
				"∀A:rational_function(complex).",
			Hypotheses: []string{
				"field_on(K)",
				"A ∈ K.carrier",
				"∀j:num. j < s + 1 ⇒ X(j) ∈ K.carrier",
				"∀j:num. j < b * s ⇒ Y(j) ∈ K.carrier",
				"∀j:num. j < c * s ⇒ Z(j) ∈ K.carrier",
				"∀j:num. " +
					"    j < s ⇒ " +
					"    F(j) = " +
					"    K.mul(K.mul(module_sum(K.mul, K.one, {j:num | j < b}, λi:num. Y(i * s + j)), X(j)), " +
					"        module_sum(K.mul, K.one, {j:num | j < c}, λi:num. Z(i * s + j)))",
				"F(s) = X(s)",
			},
			Conclusion: "K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. F(j))) = " +
				"K.mul(K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))), " +
				"        module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j))), " +
				"    module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. Y(j)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			b, c, s *Expr[Nat],
			X, Y, Z, F *Arrow[Nat, blockScalar],
			A *Expr[blockScalar],
			fieldOn, scalar, input, left, right, active, boundary Fact,
		) {
			first := a.Have(
				"Collect the first list line by line",
				"module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. Y(j)) ∈ K.carrier ∧ "+
					"(∀j:num. j < s ⇒ module_sum(K.mul, K.one, {j:num | j < b}, λi:num. Y(i * s + j)) ∈ K.carrier) ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. Y(j)) = "+
					"module_sum(K.mul, "+
					"    K.one, "+
					"    {j:num | j < s}, "+
					"    λj:num. module_sum(K.mul, K.one, {j:num | j < b}, λi:num. Y(i * s + j)))",
				By(At(columns, K, b, s, Y), fieldOn, left))
			second := a.Have(
				"Collect the second list line by line",
				"module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j)) ∈ K.carrier ∧ "+
					"(∀j:num. j < s ⇒ module_sum(K.mul, K.one, {j:num | j < c}, λi:num. Z(i * s + j)) ∈ K.carrier) ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j)) = "+
					"module_sum(K.mul, "+
					"    K.one, "+
					"    {j:num | j < s}, "+
					"    λj:num. module_sum(K.mul, K.one, {j:num | j < c}, λi:num. Z(i * s + j)))",
				By(At(columns, K, c, s, Z), fieldOn, right))
			a.Show(
				"Regroup the three products",
				By(
					first,
					second,
					fieldOn,
					scalar,
					input,
					active,
					boundary,
					At(
						threeProducts,
						K,
						s,
						X,
						a.Term("λj:num. module_sum(K.mul, K.one, {j:num | j < b}, λi:num. Y(i * s + j))"),
						a.Term("λj:num. module_sum(K.mul, K.one, {j:num | j < c}, λi:num. Z(i * s + j))"),
						F,
						A)))
		})
		// A product of row sums expands as a sum over the choices of one
		// column in each row of the products of the chosen entries.
		expand := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀n m:num. " +
				"∀P Q:(num → num → rational_function(complex)). " +
				"∀D:set(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"D = indexed_functions({j:num | j < n}, λr:num. 0, λr:num. {j:num | j < m})",
				"∀j t:num. j < n ∧ t < m ⇒ P(j, t) ∈ K.carrier",
				"∀j t:num. j < n ∧ t < m ⇒ Q(j, t) ∈ K.carrier",
			},
			Conclusion: "finite(D) ∧ " +
				"(∀d:(num → num). " +
				"    d ∈ D ⇒ " +
				"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))) ∈ K.carrier ∧ " +
				"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j))) ∈ K.carrier ∧ " +
				"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))) ∈ " +
				"    K.carrier ∧ " +
				"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))) = " +
				"    K.mul(module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))), " +
				"        module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j))))) ∧ " +
				"module_sum(K.mul, " +
				"    K.one, " +
				"    {j:num | j < n}, " +
				"    λj:num. module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t)))) = " +
				"module_sum(K.add, " +
				"    K.zero, " +
				"    D, " +
				"    λd:(num → num). " +
				"        module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			n, m *Expr[Nat],
			P, Q *Arrow2[Nat, Nat, blockScalar],
			D *Expr[Set[Fun[Nat, Nat]]],
			fieldOn, choices, left, right Fact,
		) {
			finite := a.Have(
				"The set of choices is finite",
				"finite(D)",
				By(
					choices,
					At(num_segment.FiniteBelowStrict, n),
					At(num_segment.FiniteBelowStrict, m),
					At(
						indexed_functions.IndexedFunctionsFinite,
						a.Term("{j:num | j < n}"),
						a.Term("λr:num. 0"),
						a.Term("λr:num. {j:num | j < m}"))))
			valid := a.Have(
				"Every choice selects a column below m in each row",
				"∀d:(num → num). d ∈ D ⇒ ∀j:num. j < n ⇒ d(j) < m",
				Derive(func(b *Argument) {
					d := b.FixAs[Fun[Nat, Nat]]("d")
					choice := b.Assume()
					j := b.FixAs[Nat]("j")
					index := b.Assume()
					b.Show(
						"Read the coordinate of the choice at the row",
						BySets(
							choices,
							choice,
							index,
							At(
								indexed_functions.IndexedFunctionsCoordinate,
								a.Term("{j:num | j < n}"),
								a.Term("λr:num. 0"),
								a.Term("λr:num. {j:num | j < m}"),
								j,
								d)))
				}))
			entry := a.Have(
				"Each pointwise product is a scalar",
				"∀j t:num. j < n ∧ t < m ⇒ K.mul(P(j, t), Q(j, t)) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					t := b.FixAs[Nat]("t")
					bounds := b.Assume()
					indices := b.Conjuncts(
						bounds,
						"The row lies in range",
						"The column lies in range")
					b.Show(
						"The product of two scalars is a scalar",
						By(
							left.At(j, t),
							right.At(j, t),
							indices[0],
							indices[1],
							At(comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)), b.Term("P(j, t)"), b.Term("Q(j, t)"))))
				}))
			selected := a.Have(
				"Along any choice the product of the pointwise products splits",
				Statement{
					Binders:    "∀d:(num → num).",
					Hypotheses: []string{"d ∈ D"},
					Conclusion: "module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))) ∈ K.carrier ∧ " +
						"module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j))) ∈ K.carrier ∧ " +
						"module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))) ∈ K.carrier ∧ " +
						"module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))) = " +
						"K.mul(module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))), " +
						"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j))))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Fun[Nat, Nat]]("d")
					choice := b.Assume()
					values := b.Have(
						"Each selected pair consists of scalars",
						"∀j:num. j ∈ {j:num | j < n} ⇒ P(j, d(j)) ∈ K.carrier ∧ Q(j, d(j)) ∈ K.carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							member := c.Assume()
							c.Show(
								"The chosen column lies below m",
								ByArith(member, valid.At(d), choice, left.At(j, c.Term("d(j)")), right.At(j, c.Term("d(j)"))))
						}))
					b.Show(
						"The product of the pointwise products is the product of the two products",
						By(
							finite,
							values,
							At(num_segment.FiniteBelowStrict, n),
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
								b.Term("{j:num | j < n}"),
								b.Term("λj:num. P(j, d(j))")),
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
								b.Term("{j:num | j < n}"),
								b.Term("λj:num. Q(j, d(j))")),
							At(
								finite_sum.ModuleSumAdd.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
								b.Term("{j:num | j < n}"),
								b.Term("λj:num. P(j, d(j))"),
								b.Term("λj:num. Q(j, d(j))")),
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
								b.Term("{j:num | j < n}"),
								b.Term("λj:num. K.mul(P(j, d(j)), Q(j, d(j)))")),
							At(
								comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
								b.Term("module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j)))"),
								b.Term("module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j)))"))))
				}))
			rectangle := a.Have(
				"Every entry of the matrix of pointwise products is a scalar",
				"∀j t:num. j ∈ {j:num | j < n} ∧ t ∈ {j:num | j < m} ⇒ K.mul(P(j, t), Q(j, t)) ∈ K.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					t := b.FixAs[Nat]("t")
					members := b.Assume()
					b.Show(
						"Read the bounds off the index sets",
						BySets(entry.At(j, t), members))
				}))
			a.Show(
				"The product of the row sums distributes over the choices",
				By(
					choices,
					finite,
					selected,
					rectangle,
					At(num_segment.FiniteBelowStrict, n),
					At(num_segment.FiniteBelowStrict, m),
					At(
						comm_ring.ProductOfSumsOn.Read(field.RingOn.Read(fieldOn)),
						a.Term("{j:num | j < n}"),
						a.Term("λr:num. 0"),
						a.Term("λr:num. {j:num | j < m}"),
						a.Term("λj t:num. K.mul(P(j, t), Q(j, t))"))))
		})
		// The weighted sum over the choices, with a common prefactor in every
		// summand, is the prefactor times the product of the row sums.
		weightedExpansion := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀n m:num. " +
				"∀P Q:(num → num → rational_function(complex)). " +
				"∀D:set(num → num). " +
				"∀W Y:((num → num) → rational_function(complex)). " +
				"∀A C:rational_function(complex).",
			Hypotheses: []string{
				"field_on(K)",
				"D = indexed_functions({j:num | j < n}, λr:num. 0, λr:num. {j:num | j < m})",
				"∀j t:num. j < n ∧ t < m ⇒ P(j, t) ∈ K.carrier",
				"∀j t:num. j < n ∧ t < m ⇒ Q(j, t) ∈ K.carrier",
				"A ∈ K.carrier",
				"C ∈ K.carrier",
				"∀d:(num → num). " +
					"    d ∈ D ⇒ " +
					"    W(d) = module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))) ∧ " +
					"    Y(d) = K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j)))), C)",
			},
			Conclusion: "module_sum(K.add, K.zero, D, λd:(num → num). K.mul(W(d), Y(d))) = " +
				"K.mul(K.mul(A, C), " +
				"    module_sum(K.mul, " +
				"        K.one, " +
				"        {j:num | j < n}, " +
				"        λj:num. module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t)))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			n, m *Expr[Nat],
			P, Q *Arrow2[Nat, Nat, blockScalar],
			D *Expr[Set[Fun[Nat, Nat]]],
			W, Y *Arrow[Fun[Nat, Nat], blockScalar],
			A, C *Expr[blockScalar],
			fieldOn, choices, left, right, origin, extra, summands Fact,
		) {
			expansion := a.Conjuncts(
				GroupPremises(fieldOn, choices, left, right, At(expand, K, n, m, P, Q, D)),
				"The set of choices is finite",
				"All selected products are scalars",
				"Expand the product of the row sums")
			factor := a.Have(
				"Each summand is the prefactor times the product of the chosen entries",
				Statement{
					Binders:    "∀d:(num → num).",
					Hypotheses: []string{"d ∈ D"},
					Conclusion: "K.mul(W(d), Y(d)) = " +
						"K.mul(K.mul(A, C), " +
						"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Fun[Nat, Nat]]("d")
					choice := b.Assume()
					selected := b.Have(
						"The chosen products are scalars and their product splits",
						"module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))) ∈ K.carrier ∧ "+
							"module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j))) ∈ K.carrier ∧ "+
							"module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))) = "+
							"K.mul(module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))), "+
							"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j))))",
						By(choice, expansion[1].At(d)))
					terms := b.Have(
						"Identify the weight and the coefficient of the choice",
						"W(d) = module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))) ∧ "+
							"Y(d) = K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j)))), C)",
						By(choice, summands.At(d)))
					b.Show(
						"Regroup the four factors",
						ByArith(fieldOn, origin, extra, selected, terms))
				}))
			replace := a.Have(
				"Substitute the factored summands",
				"module_sum(K.add, K.zero, D, λd:(num → num). K.mul(W(d), Y(d))) = "+
					"module_sum(K.add, "+
					"    K.zero, "+
					"    D, "+
					"    λd:(num → num). "+
					"        K.mul(K.mul(A, C), "+
					"            module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j))))))",
				By(
					factor,
					At(
						finite_sum.ModuleSumCongruence,
						a.Term("K.add"),
						a.Term("K.zero"),
						D,
						a.Term("λd:(num → num). K.mul(W(d), Y(d))"),
						a.Term(
							"λd:(num → num). "+
								"    K.mul(K.mul(A, C), "+
								"        module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j)))))"))))
			zero := a.Have(
				"Multiplication by the prefactor sends zero to zero",
				"K.mul(K.mul(A, C), K.zero) = K.zero",
				ByArith(fieldOn, origin, extra))
			add := a.Have(
				"Multiplication by the prefactor distributes over sums",
				Statement{
					Binders:    "∀u v:rational_function(complex).",
					Hypotheses: []string{"u ∈ K.carrier", "v ∈ K.carrier"},
					Conclusion: "K.mul(K.mul(A, C), K.add(u, v)) = K.add(K.mul(K.mul(A, C), u), K.mul(K.mul(A, C), v))",
				},
				Derive(func(b *Argument) {
					b.FixAs[blockScalar]("u")
					b.FixAs[blockScalar]("v")
					scalars := b.Assume()
					b.Show(
						"Distributivity in the field",
						ByArith(fieldOn, origin, extra, scalars))
				}))
			distribute := a.Have(
				"Pull the prefactor out of the sum over the choices",
				"K.mul(K.mul(A, C), "+
					"    module_sum(K.add, "+
					"        K.zero, "+
					"        D, "+
					"        λd:(num → num). "+
					"            module_sum(K.mul, "+
					"                K.one, "+
					"                {j:num | j < n}, "+
					"                λj:num. K.mul(P(j, d(j)), Q(j, d(j)))))) = "+
					"module_sum(K.add, "+
					"    K.zero, "+
					"    D, "+
					"    λd:(num → num). "+
					"        K.mul(K.mul(A, C), "+
					"            module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j))))))",
				By(
					expansion[0],
					expansion[1],
					zero,
					add,
					At(
						finite_sum.ModuleSumMonoidHomomorphism.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(fieldOn))),
						a.Term("K.add"),
						a.Term("K.zero"),
						a.Term("λx:rational_function(complex). K.mul(K.mul(A, C), x)"),
						D,
						a.Term(
							"λd:(num → num). "+
								"    module_sum(K.mul, K.one, {j:num | j < n}, λj:num. K.mul(P(j, d(j)), Q(j, d(j))))"))))
			a.Show(
				"The weighted sum is the prefactor times the product of the row sums",
				By(distribute, replace, expansion[2]))
		})
		// The product of the line factors, times the tap factor, is the sum
		// over the choices of the weight times the coefficient at the choice:
		// n is the number of output queries, the b coefficients on each of the
		// s active lines.
		combine := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀b c m s n:num. " +
				"∀X Y Z F:(num → rational_function(complex)). " +
				"∀A:rational_function(complex). " +
				"∀P Q:(num → num → rational_function(complex)). " +
				"∀D:set(num → num). " +
				"∀W G:((num → num) → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"n = b * s",
				"A ∈ K.carrier",
				"∀j:num. j < s + 1 ⇒ X(j) ∈ K.carrier",
				"∀j:num. j < n ⇒ Y(j) ∈ K.carrier",
				"∀j:num. j < c * s ⇒ Z(j) ∈ K.carrier",
				"∀j:num. " +
					"    j < s ⇒ " +
					"    F(j) = " +
					"    K.mul(K.mul(module_sum(K.mul, K.one, {j:num | j < b}, λi:num. Y(i * s + j)), X(j)), " +
					"        module_sum(K.mul, K.one, {j:num | j < c}, λi:num. Z(i * s + j)))",
				"F(s) = X(s)",
				"D = indexed_functions({j:num | j < n}, λr:num. 0, λr:num. {j:num | j < m})",
				"∀j t:num. j < n ∧ t < m ⇒ P(j, t) ∈ K.carrier",
				"∀j t:num. j < n ⇒ Q(j, t) ∈ K.carrier",
				"∀d:(num → num). " +
					"    d ∈ D ⇒ " +
					"    W(d) = module_sum(K.mul, K.one, {j:num | j < n}, λj:num. P(j, d(j))) ∧ " +
					"    G(d) = " +
					"    K.mul(K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))), " +
					"            module_sum(K.mul, K.one, {j:num | j < n}, λj:num. Q(j, d(j)))), " +
					"        module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j)))",
				"A ≠ K.zero ⇒ " +
					"∀j:num. " +
					"    j < n ⇒ Y(j) = module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t)))",
			},
			Conclusion: "K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. F(j))) = " +
				"module_sum(K.add, K.zero, D, λd:(num → num). K.mul(W(d), G(d)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			b, c, m, s, n *Expr[Nat],
			X, Y, Z, F *Arrow[Nat, blockScalar],
			A *Expr[blockScalar],
			P, Q *Arrow2[Nat, Nat, blockScalar],
			D *Expr[Set[Fun[Nat, Nat]]],
			W, G *Arrow[Fun[Nat, Nat], blockScalar],
			fieldOn, count, scalar, input, outputs, right, active, boundary, rows, coefficients, outputEntries Fact,
			weights, evaluate Fact,
		) {
			// The first list has b entries on each of the s lines.
			left := a.Simplified(outputs, Fwd(count))
			choices := a.Simplified(rows, Fwd(count))
			powers := a.Simplified(coefficients, Fwd(count))
			summands := a.Simplified(weights, Fwd(count))
			series := a.Simplified(evaluate, Fwd(count))
			entries := a.Have(
				"Each output entry below the level is a scalar",
				"∀j t:num. j < b * s ∧ t < m ⇒ Q(j, t) ∈ K.carrier",
				Derive(func(b1 *Argument) {
					j := b1.FixAs[Nat]("j")
					t := b1.FixAs[Nat]("t")
					bounds := b1.Assume()
					b1.Show(
						"The entry at the query is a scalar at every exponent",
						By(Normalized, count, bounds, outputEntries.At(j, t)))
				}))
			bands := a.Have(
				"Collect the input factors and the two query lists",
				"K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. F(j))) = "+
					"K.mul(K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))), "+
					"        module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j))), "+
					"    module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. Y(j)))",
				By(
					At(collectBands, K, b, c, s, X, Y, Z, F, A),
					fieldOn,
					scalar,
					input,
					left,
					right,
					active,
					boundary))
			second := a.Have(
				"The product of the second list is a scalar",
				"module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j)) ∈ K.carrier",
				By(At(columns, K, c, s, Z), fieldOn, right))
			first := a.Have(
				"The product of the first list is a scalar",
				"module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. Y(j)) ∈ K.carrier",
				By(At(columns, K, b, s, Y), fieldOn, left))
			inputs := a.Have(
				"The product of the input factors is a scalar",
				"module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j)) ∈ K.carrier",
				By(fieldOn, input, At(splitLast, K, s, X)))
			prefactor := a.Have(
				"The tap factor times the input product is a scalar",
				"K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))) ∈ K.carrier",
				By(
					scalar,
					inputs,
					At(
						comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
						A,
						a.Term("module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))"))))
			sum := a.Have(
				"The weighted sum is the prefactor times the product of the row sums",
				"module_sum(K.add, K.zero, D, λd:(num → num). K.mul(W(d), G(d))) = "+
					"K.mul(K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))), "+
					"        module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j))), "+
					"    module_sum(K.mul, "+
					"        K.one, "+
					"        {j:num | j < b * s}, "+
					"        λj:num. module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t)))))",
				By(
					At(
						weightedExpansion,
						K,
						a.Term("b * s"),
						m,
						P,
						Q,
						D,
						W,
						G,
						a.Term("K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j)))"),
						a.Term("module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j))")),
					fieldOn,
					choices,
					powers,
					entries,
					summands,
					prefactor,
					second))
			a.Cases(a.TermAs[Bool]("A = K.zero"))
			a.When(
				"A vanishing tap factor annihilates both sides",
				func(b1 *Argument, vanishes Fact) {
					expansion := b1.Conjuncts(
						GroupPremises(fieldOn, choices, powers, entries, At(expand, K, a.Term("b * s"), m, P, Q, D)),
						"The set of choices is finite",
						"All selected products are scalars",
						"Expand the product of the row sums")
					total := b1.Have(
						"The expanded sum is a scalar",
						"module_sum(K.add, "+
							"    K.zero, "+
							"    D, "+
							"    λd:(num → num). "+
							"        module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. K.mul(P(j, d(j)), Q(j, d(j))))) ∈ "+
							"K.carrier",
						By(
							expansion[0],
							expansion[1],
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(fieldOn))),
								D,
								a.Term(
									"λd:(num → num). "+
										"    module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. K.mul(P(j, d(j)), Q(j, d(j))))"))))
					rowSums := b1.Have(
						"The product of the row sums is a scalar",
						"module_sum(K.mul, "+
							"    K.one, "+
							"    {j:num | j < b * s}, "+
							"    λj:num. module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t)))) ∈ "+
							"K.carrier",
						By(expansion[2], total))
					vanished := b1.Have(
						"Both products with the vanishing prefactor are zero",
						"K.mul(K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))), "+
							"        module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j))), "+
							"    module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. Y(j))) = "+
							"K.mul(K.mul(K.mul(A, module_sum(K.mul, K.one, {j:num | j < s + 1}, λj:num. X(j))), "+
							"        module_sum(K.mul, K.one, {j:num | j < c * s}, λj:num. Z(j))), "+
							"    module_sum(K.mul, "+
							"        K.one, "+
							"        {j:num | j < b * s}, "+
							"        λj:num. module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t)))))",
						ByArith(fieldOn, vanishes, scalar, first, rowSums, second, inputs))
					b1.Show(
						"Both sides are the vanishing product",
						By(bands, vanished, sum))
				})
			a.Otherwise(
				"A nonzero tap factor expands every output power",
				func(b1 *Argument, nonzero Fact) {
					expanded := b1.Have(
						"Replace each output power by its power series",
						"module_sum(K.mul, K.one, {j:num | j < b * s}, λj:num. Y(j)) = "+
							"module_sum(K.mul, "+
							"    K.one, "+
							"    {j:num | j < b * s}, "+
							"    λj:num. module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t))))",
						By(
							nonzero,
							series,
							At(
								finite_sum.ModuleSumCongruence,
								a.Term("K.mul"),
								a.Term("K.one"),
								a.Term("{j:num | j < b * s}"),
								a.Term("λj:num. Y(j)"),
								a.Term("λj:num. module_sum(K.add, K.zero, {j:num | j < m}, λt:num. K.mul(P(j, t), Q(j, t)))"))))
					b1.Show(
						"Both sides are the product of the collected factors",
						By(bands, sum, expanded))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			k, s *Expr[Nat],
			g *Expr[Real],
			L *Expr[Nat],
			Δ *Arrow2[Fun[Nat, Nat], Nat, blockScalar],
			Rz *Arrow[Fun[Nat, Nat], Set[Fun[Nat, Nat]]],
			Φ *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]],
			wz *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
			Yz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			originPart *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
			Fa *Expr[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, blockScalar]]]]],
			Fc *Expr[Fun3[Nat, Fun[Nat, Nat], Fun2[Fun[Nat, Real], Nat, Nat], Fun[Nat, blockScalar]]],
			e, q *Arrow[Nat, Nat],
			y *Arrow2[Fun[Nat, Real], Nat, Nat],
			fieldOn, tap, inputs, outputPowers, auxiliaryEntries, lineFactors, lastFactor, row, powers Fact,
			outputEntries, weights, series Fact,
		) {
			a.Show(
				"Combine the line factors over the s + 1 lines and distribute the output powers over the row",
				By(
					fieldOn,
					tap,
					inputs,
					outputPowers,
					auxiliaryEntries,
					lineFactors,
					lastFactor,
					row,
					powers,
					outputEntries,
					weights,
					series,
					At(ConvOutputCountDef, k, s),
					At(
						combine,
						a.Term("window_field(S, z)"),
						a.Term("2 * k - 1"),
						a.Term("2 * k"),
						L,
						s,
						a.Term("conv_output_count(k, s)"),
						a.Term("«input»"),
						a.Term("«outputPower»"),
						a.Term("«auxiliaryEntry»"),
						a.Term("λj:num. Fc(0, e, y, j)"),
						a.Term("originPart(e, q)"),
						a.Term("«power»"),
						a.Term("«outputEntry»"),
						a.Term("Rz(q)"),
						a.Term("wz(q)"),
						a.Term("«coefficient»"))))
		})
	}),
})}
