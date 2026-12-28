// copies.go — copies of a context read field by field: their variables and legs stand in blocks,
// one block to a copy, each with the alphabets, sectors and sites of the context; and a leg of the
// context that carries one label at every assignment carries it in each copy.
//
// An explicit tap of a context read on its copies: one leg to a copy.
//
// The sites of copies of a context at a radius lie among the sites of the context.
//
// The rear reference of copies of a context: their number times the rear reference of the context.
//
// Copies of a context are worth, at each positive radius, their number times the context beside the
// value of no copy.
//
// N copies of a context side by side: a context whose cone value is N times the context's.

package cone_copies

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeCopiesFields — N copies of a context C read field by field: they have N times C's variables
// and N times its legs; the copy i holds the variables i·C.arity + l, each with the alphabet and the
// sector of C's variable l, and the legs i·C.legs + l, each at the site of C's leg l. By induction on
// N: one more copy is the product with C, whose variables and legs are those of the N copies and
// then C's.
var ConeCopiesFields = coneCopiesFieldsThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesFields",
	Key:  "prop_6374f7152d26635e",
	Build: family.Theorem(
		"∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. "+
			"    cone_copies(K, C, N).arity = N * C.arity ∧ "+
			"    cone_copies(K, C, N).legs = N * C.legs ∧ "+
			"    (∀i l:num. "+
			"        i < N ∧ l < C.arity ⇒ "+
			"        i * C.arity + l < cone_copies(K, C, N).arity ∧ "+
			"        cone_copies(K, C, N).alphabet(i * C.arity + l) = C.alphabet(l) ∧ "+
			"        cone_copies(K, C, N).sector(i * C.arity + l) = C.sector(l)) ∧ "+
			"    (∀i l:num. "+
			"        i < N ∧ l < C.legs ⇒ "+
			"        i * C.legs + l < cone_copies(K, C, N).legs ∧ "+
			"        cone_copies(K, C, N).site(i * C.legs + l) = C.site(l))",
		func(a *Argument, K *Expr[FieldOps[A]], C *Expr[ConeContext[A]]) {
			blocks := a.Have(
				"of n blocks of k places each, the place l of the block i is the place i·k + l, below n·k",
				"∀n k i l:num. i < n ∧ l < k ⇒ i * k + l < n * k",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					b.FixAs[Nat]("k")
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("l")
					within := b.Assume()
					fits := b.Have(
						"the blocks up to the block i fit within the n blocks",
						"(i + 1) * k ≤ n * k",
						ByArith(within))
					b.Show(
						"and the place l of the block i lies within them",
						ByArith(fits, within))
				}))
			N := a.Binder("N")
			a.Induct(N)
			a.Base(
				"no copy has no variable and no leg",
				Simp(Fwd(ConeCopiesDef)),
				ByArith())
			a.Step(
				"one more copy is the product with C, whose variables and legs follow those of the N copies",
				func(b *Argument, fewer Fact) {
					before := b.Conjuncts(
						fewer,
						"N copies have N times C's variables",
						"and N times its legs",
						"their copy i holds the variables i·C.arity + l, with C's alphabets and sectors",
						"and the legs i·C.legs + l, at C's sites")
					more := b.TermAs[Nat]("suc(N)")
					counts := b.Have(
						"the product adds C's variables and legs to those of the N copies",
						"cone_copies(K, C, suc(N)).arity = suc(N) * C.arity ∧ "+
							"cone_copies(K, C, suc(N)).legs = suc(N) * C.legs",
						Simp(Fwd(ConeCopiesDef), Fwd(cone_product.ConeProductDef)),
						ByArith(before[0], before[1]))
					variablesAmong := b.Have(
						"so each of the N + 1 copies holds variables of theirs",
						"∀i l:num. i < suc(N) ∧ l < C.arity ⇒ i * C.arity + l < cone_copies(K, C, suc(N)).arity",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							l := c.FixAs[Nat]("l")
							within := c.Assume()
							c.Show(
								"the place l of the block i of N + 1 blocks of C.arity places",
								ByArith(within, counts, blocks.At(more, c.TermAs[Nat]("C.arity"), i, l)))
						}))
					variables := b.Have(
						"with C's alphabets and sectors",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i < suc(N)",
								"l < C.arity",
							},
							Conclusion: "cone_copies(K, C, suc(N)).alphabet(i * C.arity + l) = C.alphabet(l) ∧ " +
								"cone_copies(K, C, suc(N)).sector(i * C.arity + l) = C.sector(l)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							l := c.FixAs[Nat]("l")
							within := c.Assume()
							c.Cases(c.TermAs[Bool]("i < N"))
							c.When(
								"in one of the first N copies",
								func(d *Argument, early Fact) {
									held := d.Conjuncts(
										GroupPremises(early, within, before[2].At(i, l)),
										"its variable is a variable of the N copies",
										"with C's alphabet there",
										"and C's sector")
									d.Show(
										"where the product reads the N copies",
										Simp(Fwd(ConeCopiesDef), Fwd(cone_product.ConeProductDef)),
										By(held[0], held[1], held[2]))
								})
							c.Otherwise(
								"in the last copy",
								func(d *Argument, last Fact) {
									past := d.Have(
										"its variable is past the N copies, C's variable l after them",
										"¬(i * C.arity + l < cone_copies(K, C, N).arity) ∧ "+
											"i * C.arity + l - cone_copies(K, C, N).arity = l",
										ByArith(last, before[0], within))
									d.Show(
										"where the product reads C",
										Simp(Fwd(ConeCopiesDef), Fwd(cone_product.ConeProductDef)),
										By(Normalized, past))
								})
						}))
					legsAmong := b.Have(
						"each of the N + 1 copies holds legs of theirs",
						"∀i l:num. i < suc(N) ∧ l < C.legs ⇒ i * C.legs + l < cone_copies(K, C, suc(N)).legs",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							l := c.FixAs[Nat]("l")
							within := c.Assume()
							c.Show(
								"the place l of the block i of N + 1 blocks of C.legs places",
								ByArith(within, counts, blocks.At(more, c.TermAs[Nat]("C.legs"), i, l)))
						}))
					sites := b.Have(
						"at C's sites",
						"∀i l:num. i < suc(N) ∧ l < C.legs ⇒ cone_copies(K, C, suc(N)).site(i * C.legs + l) = C.site(l)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							l := c.FixAs[Nat]("l")
							within := c.Assume()
							c.Cases(c.TermAs[Bool]("i < N"))
							c.When(
								"in one of the first N copies",
								func(d *Argument, early Fact) {
									held := d.Conjuncts(
										GroupPremises(early, within, before[3].At(i, l)),
										"its leg is a leg of the N copies",
										"at C's site there")
									d.Show(
										"where the product reads the N copies",
										Simp(Fwd(ConeCopiesDef), Fwd(cone_product.ConeProductDef)),
										By(held[0], held[1]))
								})
							c.Otherwise(
								"in the last copy",
								func(d *Argument, last Fact) {
									past := d.Have(
										"its leg is past the N copies, C's leg l after them",
										"¬(i * C.legs + l < cone_copies(K, C, N).legs) ∧ i * C.legs + l - cone_copies(K, C, N).legs = l",
										ByArith(last, before[1], within))
									d.Show(
										"where the product reads C",
										Simp(Fwd(ConeCopiesDef), Fwd(cone_product.ConeProductDef)),
										By(Normalized, past))
								})
						}))
					b.Show(
						"so the N + 1 copies have the fields of N + 1 copies",
						By(counts, variablesAmong, variables, legsAmong, sites))
				})
		}),
})}

// ConeCopiesSites — every leg of N copies of C stands at the site of a leg of C, and every
// variable of the copies has the sector of a variable of C: dividing by the number of C's legs, a
// leg of the copies is the leg i·C.legs + l of a copy i, which stands at the site of C's leg l, and
// likewise a variable of the copies is the variable m·C.arity + k of a copy m, which has the sector
// of C's variable k.
var ConeCopiesSites = coneCopiesSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesSites",
	Key:  "prop_9532fbef787b1756",
	Build: family.Theorem(
		"∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. "+
			"    (∀j:num. "+
			"        j < cone_copies(K, C, N).legs ⇒ "+
			"        ∃l:num. l < C.legs ∧ cone_copies(K, C, N).site(j) = C.site(l)) ∧ "+
			"    (∀i:num. "+
			"        i < cone_copies(K, C, N).arity ⇒ "+
			"        ∃k:num. k < C.arity ∧ cone_copies(K, C, N).sector(i) = C.sector(k))",
		func(a *Argument, K *Expr[FieldOps[A]], C *Expr[ConeContext[A]], N *Expr[Nat]) {
			fields := copiesClauses(a, At(ConeCopiesFields, K, C, N))
			blocks := a.Have(
				"a place below n·k is the place l of one of n blocks of k places each",
				"∀n k j:num. j < n * k ⇒ ∃i l:num. i < n ∧ l < k ∧ j = i * k + l",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					k := b.FixAs[Nat]("k")
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					nonempty := b.Have(
						"the blocks are not empty",
						"k ≠ 0",
						ByArith(below))
					i, l, division := b.Obtain2As[Nat, Nat](
						"divide j by k, with the quotient i and the remainder l",
						"∃i l:num. j = i * k + l ∧ l < k",
						By(nonempty, nat_div_mod.DivModExist.At(j, k)))
					b.Take(i)
					b.Take(l)
					b.Show(
						"the quotient is below n, as i·k is at most j",
						ByArith(below, division))
				}))
			legs := a.Have(
				"every leg of the copies stands at the site of a leg of C",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < cone_copies(K, C, N).legs"},
					Conclusion: "∃l:num. l < C.legs ∧ cone_copies(K, C, N).site(j) = C.site(l)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					i, l, place := b.Obtain2As[Nat, Nat](
						"j is the leg l of a copy i",
						"∃i l:num. i < N ∧ l < C.legs ∧ j = i * C.legs + l",
						By(below, fields.legs, blocks.At(N, b.TermAs[Nat]("C.legs"), j)))
					b.Take(l)
					b.Show(
						"which stands at the site of C's leg l",
						By(Normalized, place, fields.sites.At(i, l)))
				}))
			variables := a.Have(
				"and every variable of the copies has the sector of a variable of C",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < cone_copies(K, C, N).arity"},
					Conclusion: "∃k:num. k < C.arity ∧ cone_copies(K, C, N).sector(i) = C.sector(k)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					m, k, place := b.Obtain2As[Nat, Nat](
						"i is the variable k of a copy m",
						"∃m k:num. m < N ∧ k < C.arity ∧ i = m * C.arity + k",
						By(below, fields.arity, blocks.At(N, b.TermAs[Nat]("C.arity"), i)))
					b.Take(k)
					b.Show(
						"which has the sector of C's variable k",
						By(Normalized, place, fields.variables.At(m, k)))
				}))
			a.Show(
				"so the copies have the sites and the sectors of C",
				By(legs, variables))
		}),
})}

// ConeCopiesTapLegs — where the leg j of C stands at a and carries at every assignment x the one
// label of the number f(x), the leg i·C.legs + j of N copies, i < N, is a leg of theirs, stands at
// a, and carries at every assignment x of the copies the label of f at the part of x that the copy
// i reads. The leg and its site are those of the copy i. For the label, by induction on N: a
// coefficient of N + 1 copies is a coefficient of the first N copies times one of C, both in K, so
// where it is not zero neither factor is; a leg of the first N copies then carries its label by
// induction, and the leg j of the last copy carries the label that C's body gives it at the last
// part.
var ConeCopiesTapLegs = coneCopiesTapLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesTapLegs",
	Key:  "prop_aaaf98a2cf128ff7",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀a:(num → real). " +
			"∀j N i:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"j < C.legs",
			"C.site(j) = a",
			"∀x:(num → num). ∀y:(num → num → num). " +
				"    x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = number_label(f(x))",
			"i < N",
		},
		Conclusion: "i * C.legs + j < cone_copies(K, C, N).legs ∧ " +
			"cone_copies(K, C, N).site(i * C.legs + j) = a ∧ " +
			"(∀x:(num → num). ∀y:(num → num → num). " +
			"    x ∈ cone_assignments(cone_copies(K, C, N)) ∧ " +
			"    cone_copies(K, C, N).body(x).coeff(y) ≠ K.zero ⇒ " +
			"    y(i * C.legs + j) = number_label(f(«part»(i, x))))",
		Abbrev: Abbrev{
			// The part of an assignment that the first n copies read, and the tail past them.
			{Name: "first", Text: "λn:num. λx:(num → num). λk:num. COND(k < n * C.arity, x(k), 0)"},
			{Name: "tail", Text: "λn:num. λx:(num → num). λk:num. x(n * C.arity + k)"},
			// The labels of a choice on the legs of the first n copies, and those on the legs past them.
			{Name: "firstLabels", Text: "λn:num. λy:(num → num → num). λj:num. " +
				"    COND(j < n * C.legs, y(j), λk:num. 0)"},
			{Name: "tailLabels", Text: "λn:num. λy:(num → num → num). λj:num. y(n * C.legs + j)"},
			// The coefficients of the first n copies and of C that a coefficient of n + 1 copies multiplies.
			{Name: "firstCoeff", Text: "λn:num. λx:(num → num). λy:(num → num → num). " +
				"    cone_copies(K, C, n).body(«first»(n, x)).coeff(«firstLabels»(n, y))"},
			{Name: "lastCoeff", Text: "λn:num. λx:(num → num). λy:(num → num → num). " +
				"    C.body(«tail»(n, x)).coeff(«tailLabels»(n, y))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		coefficient := ctx.Lemma(
			"∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. ∀x:(num → num). ∀y:(num → num → num). "+
				"    cone_copies(K, C, suc(N)).body(x).coeff(y) = «firstCoeff»(N, x, y) * «lastCoeff»(N, x, y)",
			func(
				a *Argument,
				K *Expr[FieldOps[A]],
				C *Expr[ConeContext[A]],
				N *Expr[Nat],
				x *Arrow[Nat, Nat],
				y *Arrow2[Nat, Nat, Nat],
			) {
				fields := copiesClauses(a, At(ConeCopiesFields, K, C, N))
				a.Show(
					"the coefficient of the product with C is the product of the "+
						"two, read on the variables and legs of the N copies and past them",
					Simp(Fwd(ConeCopiesDef)),
					By(Normalized, fields.arity, fields.legs))
			})
		inField := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀N:num. " +
				"∀x:(num → num). " +
				"∀y:(num → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"x ∈ cone_assignments(cone_copies(K, C, N))",
			},
			Conclusion: "cone_copies(K, C, N).body(x).coeff(y) ∈ K.carrier",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
		) {
			ring := field.RingOn.Read(isField)
			N := a.Binder("N")
			a.Induct(N)
			a.Base(
				"the body of no copy is the unit tensor",
				func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					b.Assume()
					b.Show(
						"whose coefficients are the one and the zero of K",
						Simp(Fwd(ConeCopiesDef)),
						By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring)))
				})
			a.Step(
				"a coefficient of one more copy is a coefficient of the N copies times one of C",
				func(b *Argument, fewer Fact) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					inNext := b.Assume()
					split := b.Conjuncts(
						GroupPremises(inNext, At(ConeCopiesAssignmentSplit, K, C, N, x)),
						"the first N copies read an assignment of theirs",
						"the last part of x is an assignment of C",
						"and is the tail of x past the first N copies",
						"a part before the last is a part of what the first N copies read")
					tailIn := b.Have(
						"so the tail of x is an assignment of C",
						"«tail»(N, x) ∈ cone_assignments(C)",
						By(split[1], split[2]))
					b.Show(
						"the first factor lies in K by induction, the second as a coefficient of the context C",
						By(
							At(coefficient, K, C, N, x, y),
							isField,
							context,
							split[0],
							tailIn,
							fewer.At(
								b.TermAs[Fun[Nat, Nat]]("«first»(N, x)"), b.TermAs[Fun2[Nat, Nat, Nat]]("«firstLabels»(N, y)")),
							cone_context.ConeCoeffInField.At(
								K,
								ν,
								C,
								b.TermAs[Fun[Nat, Nat]]("«tail»(N, x)"),
								b.TermAs[Fun2[Nat, Nat, Nat]]("«tailLabels»(N, y)")),
							At(
								comm_ring.MulIn.Read(ring),
								b.TermAs[A]("«firstCoeff»(N, x, y)"),
								b.TermAs[A]("«lastCoeff»(N, x, y)"))))
				})
		})
		labels := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀f:((num → num) → num). " +
				"∀j N i:num. " +
				"∀x:(num → num). " +
				"∀y:(num → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"j < C.legs",
				"∀u:(num → num). ∀v:(num → num → num). " +
					"    u ∈ cone_assignments(C) ∧ C.body(u).coeff(v) ≠ K.zero ⇒ v(j) = number_label(f(u))",
				"i < N",
				"x ∈ cone_assignments(cone_copies(K, C, N))",
				"cone_copies(K, C, N).body(x).coeff(y) ≠ K.zero",
			},
			Conclusion: "y(i * C.legs + j) = number_label(f(«part»(i, x)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
			f *Arrow[Fun[Nat, Nat], Nat],
			j *Expr[Nat],
			legJ, reads Fact,
		) {
			N := a.Binder("N")
			a.Induct(N)
			a.Base(
				"no copy has no leg",
				ByArith())
			a.Step(
				"a nonzero coefficient of one more copy is a product "+
					"of nonzero coefficients of the N copies and of C",
				func(b *Argument, fewer Fact) {
					i := b.FixAs[Nat]("i")
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					given := b.Conjuncts(
						b.Assume(),
						"i is one of the N + 1 copies",
						"x is an assignment of theirs",
						"at which the coefficient of y is not zero")
					fields := copiesClauses(b, At(ConeCopiesFields, K, C, N))
					split := b.Conjuncts(
						GroupPremises(given[1], At(ConeCopiesAssignmentSplit, K, C, N, x)),
						"the first N copies read an assignment of theirs",
						"the last part of x is an assignment of C",
						"and is the tail of x past the first N copies",
						"a part before the last is a part of what the first N copies read")
					first := b.TermAs[Fun[Nat, Nat]]("«first»(N, x)")
					firstLabels := b.TermAs[Fun2[Nat, Nat, Nat]]("«firstLabels»(N, y)")
					tail := b.TermAs[Fun[Nat, Nat]]("«tail»(N, x)")
					tailLabels := b.TermAs[Fun2[Nat, Nat, Nat]]("«tailLabels»(N, y)")
					tailIn := b.Have(
						"so the tail of x is an assignment of C",
						"«tail»(N, x) ∈ cone_assignments(C)",
						By(split[1], split[2]))
					factors := b.Have(
						"the two factors of the coefficient lie in K",
						"«firstCoeff»(N, x, y) ∈ K.carrier ∧ «lastCoeff»(N, x, y) ∈ K.carrier",
						By(
							isField,
							context,
							split[0],
							tailIn,
							At(inField, K, ν, C, N, first, firstLabels),
							cone_context.ConeCoeffInField.At(K, ν, C, tail, tailLabels)))
					nonzero := b.Have(
						"and neither is zero, their product being the nonzero coefficient",
						"«firstCoeff»(N, x, y) ≠ K.zero ∧ «lastCoeff»(N, x, y) ≠ K.zero",
						By(
							given[2],
							At(coefficient, K, C, N, x, y),
							factors,
							At(
								field.MulEqZeroOn.Read(isField),
								b.TermAs[A]("«firstCoeff»(N, x, y)"),
								b.TermAs[A]("«lastCoeff»(N, x, y)"))))
					b.Cases(b.TermAs[Bool]("i < N"))
					b.When(
						"on the leg of one of the first N copies",
						func(c *Argument, early Fact) {
							c.Show(
								"a leg of the N copies, which carries its label by induction, on the same part of x",
								By(
									fewer.At(i, first, firstLabels),
									early,
									split[0],
									nonzero,
									legJ,
									fields.sites.At(i, j),
									fields.legs,
									split[3].At(i)))
						})
					b.Otherwise(
						"on the leg of the last copy",
						func(c *Argument, last Fact) {
							isLast := c.Have(
								"the copy is the last",
								"i = N",
								ByArith(last, given[0]))
							c.Show(
								"the leg j of C past the N copies, which C's body labels by f at the tail, the last part of x",
								isLast.Rw(),
								split[2].Rw(),
								By(reads.At(tail, tailLabels), tailIn, nonzero))
						})
				})
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
			f *Arrow[Fun[Nat, Nat], Nat],
			a *Arrow[Nat, Real],
			j *Expr[Nat],
			legJ, siteA, reads Fact,
			N, i *Expr[Nat],
			below Fact,
		) {
			fields := copiesClauses(arg, At(ConeCopiesFields, K, C, N))
			arg.Show(
				"the leg is the leg j of the copy i, at C's site, and carries the label at every assignment",
				By(
					isField,
					context,
					legJ,
					siteA,
					reads,
					below,
					fields.sites.At(i, j),
					At(labels, K, ν, C, f, j, N, i)))
		})
	}),
})}

// copiesData holds the four clauses of the fields of copies of a context.
type copiesData struct {
	arity     Fact // the copies have their number times the context's variables
	legs      Fact // and their number times its legs
	variables Fact // the copy i holds the variables i·C.arity + l, with C's alphabets and sectors
	sites     Fact // and the legs i·C.legs + l, at C's sites
}

// copiesClauses reads the clauses of ConeCopiesFields at given copies apart.
func copiesClauses(a *Argument, data Fact) copiesData {
	c := a.Conjuncts(
		data,
		"the copies have their number times C's variables",
		"and their number times its legs",
		"the copy i holds the variables i·C.arity + l, with C's alphabets and sectors",
		"and the legs i·C.legs + l, at C's sites")
	return copiesData{arity: c[0], legs: c[1], variables: c[2], sites: c[3]}
}

// ConeCopiesExplicitTap — where a context has an explicit tap of f at a, its N copies have N
// distinct legs at a, the leg of the copy i carrying at every assignment the label of f at the
// part of the assignment that the copy reads. The tap is a leg j of the context; the copy i has
// the leg i·C.legs + j, which stands at a and carries that label (ConeCopiesTapLegs), and these
// legs are distinct since j is below the number of legs of the context.
var ConeCopiesExplicitTap = coneCopiesExplicitTapThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesExplicitTap",
	Key:  "prop_bcbbbd651c4019b0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀a:(num → real). " +
			"∀N:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_explicit_tap(K, C, f, a)",
		},
		Conclusion: "∃ρ:(num → num). " +
			"    injective_on({i:num | i < N}, ρ) ∧ " +
			"    (∀i:num. " +
			"        i < N ⇒ " +
			"        ρ(i) < cone_copies(K, C, N).legs ∧ " +
			"        cone_copies(K, C, N).site(ρ(i)) = a ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). " +
			"            x ∈ cone_assignments(cone_copies(K, C, N)) ∧ " +
			"            cone_copies(K, C, N).body(x).coeff(y) ≠ K.zero ⇒ " +
			"            y(ρ(i)) = number_label(f(«part»(i, x)))))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		context cone_context.ConeContextFact[on.K],
		f *Arrow[Fun[Nat, Nat], Nat],
		a *Arrow[Nat, Real],
		N *Expr[Nat],
		explicit Fact,
	) {
		j, tap := arg.UnpackAs[Nat](arg.Unfolded(explicit, cone_tap.ConeExplicitTapDef), "j")
		arg.Take(arg.TermAs[Fun[Nat, Nat]]("λi:num. i * C.legs + j"))
		arg.Show(
			"the copy i reads the tap at its leg i·C.legs + j",
			SplitConj(
				Case(
					"the legs of distinct copies are distinct, j being below the number of legs of C",
					ByArith(tap, functions.InjectiveOnDef)),
				Case(
					"the leg of the copy i stands at a and carries the label of f at the part the copy reads",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						b.Show(
							"as the leg j does in C",
							By(isField, context, tap, below, At(ConeCopiesTapLegs, K, ν, C, f, a, j, N, i)))
					}))))
	}),
})}

// ConeCopiesSitesWithin — the sites of N copies of a context at a radius lie among the sites of the
// context: a leg of the copies stands at the site of a leg of the context, and a variable of theirs
// has the sector of one of its variables, so its rear points are rear points of the context
// (ConeCopiesSites); the origin is a rear site of both.
var ConeCopiesSitesWithin = coneCopiesSitesWithinThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesSitesWithin",
	Key:  "prop_27d04d158a60a1a9",
	Build: family.Theorem(
		"∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. ∀r:real. "+
			"    cone_sites(cone_copies(K, C, N), r) ⊆ cone_sites(C, r)",
		func(a *Argument, K *Expr[FieldOps[A]], C *Expr[ConeContext[A]], N *Expr[Nat], r *Expr[Real]) {
			a.Show(
				"a leg of the copies stands at the site of a leg of C, "+
					"and a variable of theirs has the sector of a variable of C",
				Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef)),
				BySets(At(ConeCopiesSites, K, C, N)))
		}),
})}

// ConeCopiesRearReference — the rear reference of N copies of a context at a radius is N times
// that of the context, by induction on N: one more copy is the product with C, and the sum over
// its variables splits into the sum over the variables of the first N copies, which keep their
// alphabets and sectors, and the sum over C's variables after them.
var ConeCopiesRearReference = coneCopiesRearReferenceThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesRearReference",
	Key:  "prop_ab90bf9269e8fa59",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. ∀r:real.",
		Conclusion: "cone_rear_reference(cone_copies(K, C, N), r) = &N * cone_rear_reference(C, r)",
		Abbrev: Abbrev{
			// The term of the variable i in the rear reference of n copies at the radius r.
			{Name: "term", Text: "λn:num. λi:num. " +
				"    log(&card(cone_copies(K, C, n).alphabet(i))) * " +
				"    plane_width({λk:num. &0} ∪ sector_rear_points(cone_copies(K, C, n).sector(i), r))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[A]], C *Expr[ConeContext[A]]) {
		N := a.Binder("N")
		a.Induct(N)
		a.Base(
			"no copy has no variable, and the empty sum is zero",
			Simp(Fwd(cone_value.ConeRearReferenceDef), Fwd(ConeCopiesDef), Fwd(real_sum.BelowClauses)),
			ByArith())
		a.Step(
			"one more copy is the product with C, whose rear reference adds C's to that of the N copies",
			func(b *Argument, fewer Fact) {
				r := b.FixAs[Real]("r")
				variables := b.Have(
					"N + 1 copies have the variables of the N copies and then C's",
					"cone_copies(K, C, suc(N)).arity = cone_copies(K, C, N).arity + C.arity",
					ByArith(
						copiesClauses(b, At(ConeCopiesFields, K, C, N)).arity,
						copiesClauses(b, At(ConeCopiesFields, K, C, b.TermAs[Nat]("suc(N)"))).arity))
				whole := b.BigOpAs[Nat, Real]("Σ_{i<cone_copies(K, C, suc(N)).arity} «term»(suc(N), i)")
				split := b.Have(
					"so their rear reference sums over the variables of the first N copies and over C's after them",
					"cone_rear_reference(cone_copies(K, C, suc(N)), r) = "+
						"Σ_{i<cone_copies(K, C, N).arity} «term»(suc(N), i) + "+
						"Σ_{i<C.arity} «term»(suc(N), cone_copies(K, C, N).arity + i)",
					Simp(Fwd(cone_value.ConeRearReferenceDef)),
					By(
						variables,
						real_sum.BelowSplit.At(
							b.TermAs[Nat]("cone_copies(K, C, N).arity"),
							b.TermAs[Nat]("C.arity"),
							whole.Summand())))
				kept := b.Have(
					"on a variable of the first N copies the product keeps their alphabet and sector",
					"∀i:num. i < cone_copies(K, C, N).arity ⇒ «term»(suc(N), i) = «term»(N, i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Assume()
						c.Show(
							"the product reads the N copies there",
							Simp(Fwd(ConeCopiesDef), Fwd(cone_product.ConeProductDef)),
							Basic())
					}))
				early := b.BigOpAs[Nat, Real]("Σ_{i<cone_copies(K, C, N).arity} «term»(suc(N), i)")
				before := b.BigOpAs[Nat, Real]("Σ_{i<cone_copies(K, C, N).arity} «term»(N, i)")
				first := b.Have(
					"so the first sum is the rear reference of the N copies",
					"Σ_{i<cone_copies(K, C, N).arity} «term»(suc(N), i) = cone_rear_reference(cone_copies(K, C, N), r)",
					Simp(Fwd(cone_value.ConeRearReferenceDef)),
					By(kept, real_sum.Congruence.At(early.Range(), early.Summand(), before.Summand())))
				second := b.Have(
					"past them the product reads C, so the second sum is the rear reference of C",
					"Σ_{i<C.arity} «term»(suc(N), cone_copies(K, C, N).arity + i) = cone_rear_reference(C, r)",
					Simp(Fwd(cone_value.ConeRearReferenceDef), Fwd(ConeCopiesDef), Fwd(cone_product.ConeProductDef)),
					ByArith())
				b.Show(
					"the N copies are worth N times C's rear reference by induction, and C's is added",
					ByArith(split, first, second, fewer.At(r)))
			})
	}),
})}

// ConeCopiesRearValue — at a positive radius N copies of a context are worth the value of no copy
// plus N times the value of the context, by induction on N: one more copy is the product with the
// context (ConeCopiesDef), the copies before it form a context (ConeCopiesValue), and the value at
// the radius adds on the product (cone_product.ConeValueProduct).
var ConeCopiesRearValue = coneCopiesRearValueThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesRearValue",
	Key:  "prop_8efe7c19f69c803e",
	Reading: "At a positive radius, N copies of a context side by side are worth " +
		"N times the context, beside the value of no copy, which does not depend on N.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀r:real. " +
			"∀N:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"&0 < r",
		},
		Conclusion: "cone_rear_value(K, p, cone_copies(K, C, N), r) = " +
			"cone_rear_value(K, p, cone_copies(K, C, 0), r) + &N * cone_rear_value(K, p, C, r)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context, positive Fact,
	) {
		N := a.Binder("N")
		a.Induct(N)
		a.Base(
			"no copy is worth itself",
			ByArith())
		a.Step(
			"one more copy is the product with the context, and values at the radius add on products",
			func(b *Argument, copies Fact) {
				before := b.TermAs[ConeContext[A]]("cone_copies(K, C, N)")
				more := b.Have(
					"N + 1 copies are N copies beside the context",
					"cone_copies(K, C, suc(N)) = cone_product(K, cone_copies(K, C, N), C)",
					By(ConeCopiesDef))
				formed := b.Have(
					"N copies form a context",
					"cone_context_on(K, ν, cone_copies(K, C, N))",
					By(functional, context, At(ConeCopiesValue, K, ν, p, C, N)))
				added := b.Have(
					"the value at r of N copies beside the context is the sum of the two values",
					"cone_rear_value(K, p, cone_product(K, cone_copies(K, C, N), C), r) = "+
						"cone_rear_value(K, p, cone_copies(K, C, N), r) + cone_rear_value(K, p, C, r)",
					By(functional, context, positive, formed, cone_product.ConeValueProduct.At(K, ν, p, before, C)))
				b.Show(
					"so N + 1 copies are worth one more value of the context",
					ByArith(more, copies, added))
			})
	}),
})}

// ConeCopiesValue — N copies of a context side by side form a context whose cone value is N times
// the context's, by induction on N. With no copy there is no variable and no leg, and the body is the
// unit tensor at every assignment: a context of value zero (cone_value.ConeUnitValue). One more copy is the
// product with the context, and the cone values of two contexts add on their product
// (cone_product.ConeValueProduct).
var ConeCopiesValue = coneCopiesValueThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesValue",
	Key:  "prop_ad9fab887eb3cd9d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀N:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "cone_context_on(K, ν, cone_copies(K, C, N)) ∧ " +
			"cone_value(K, p, cone_copies(K, C, N)) = &N * cone_value(K, p, C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context Fact,
	) {
		N := a.Binder("N")
		a.Induct(N)
		a.Base(
			"with no copy the body is the unit tensor, a context valued at zero",
			func(b *Argument) {
				noCopy := b.Have(
					"no copy is the context with no variable and no leg and the unit for body",
					"cone_copies(K, C, 0) = "+
						"cone_context_of(0, C.alphabet, C.sector, 0, C.site, λx:(num → num). site_unit(field_ring(K)))",
					By(ConeCopiesDef))
				b.Show(
					"which is a context of value zero",
					noCopy.Rw(),
					ByArith(
						functional,
						At(
							cone_value.ConeUnitValue,
							K,
							ν,
							p,
							b.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("C.sector"),
							b.TermAs[Fun2[Nat, Nat, Real]]("C.site"))))
			})
		a.Step(
			"one more copy is the product with the context, and values add on products",
			func(b *Argument, copies Fact) {
				previous := b.Conjuncts(
					copies,
					"N copies form a context",
					"valued at N times the context")
				copiesContext, copiesValue := previous[0], previous[1]
				b.Show(
					"N + 1 copies are N copies beside one more",
					ByArith(
						copiesContext,
						copiesValue,
						context,
						functional,
						ConeCopiesDef,
						At(
							cone_product.ConeValueProduct.Inst[A](),
							K,
							ν,
							p,
							b.TermAs[ConeContext[A]]("cone_copies(K, C, N)"),
							C)))
			})
	}),
})}
