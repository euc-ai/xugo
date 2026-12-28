package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketLetterDigits — read the letters of each raw leaf as residue-field
// coordinates. Lift each field element once and use those lifts as the digit
// representatives. The inverse index table then recovers each active digit.
var RawPacketLetterDigits = rawPacketLetterDigitsThm{family.Add(registry.ProofEntry{
	Name: "RawPacketLetterDigits",
	Key:  "prop_a7b9e1ff3a120458",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀S:set(set(complex)). " +
			"∀F:(set(complex) → field_ops(num)). " +
			"∀ρ:(set(complex) → complex → num). " +
			"∀M:(set(complex) → num → num). " +
			"∀m:num. " +
			"∀b:(num → set(complex)). " +
			"∀l j:(num → num). " +
			"∀ι:(set(complex) → num → num → num).",
		Hypotheses: []string{
			"batch_ring_on(E, Θ, x, G, δ, μ)",
			"tree_packet_on(E, x, G, B)",
			"packet_raw(E, x, G, p, d, H, μ, B)",
			"δ ≠ &0",
			"calibration_batch(G) ≠ 0",
			"finite(S)",
			"∀q:set(complex). q ∈ S ⇒ nf_prime(E, q) ∧ nf_order(E, q, δ) = 1 ∧ «reduces»(q)",
			"∀q:set(complex). nf_prime(E, q) ∧ q ∉ S ⇒ «digits»(q) = 0",
			"∀q:set(complex). ∀k:num. q ∈ S ∧ k ≤ window_far_leaves(x) ⇒ M(q, k) = «L»(q, k)",
			"∀i:num. " +
				"    i < m ⇒ " +
				"    b(i) ∈ S ∧ l(i) < window_far_leaves(x) + 1 ∧ j(i) < M(b(i), l(i)) ∧ ι(b(i), l(i), j(i)) = i",
			"∀q:set(complex). ∀k z:num. " +
				"    q ∈ S ∧ k < window_far_leaves(x) + 1 ∧ z < M(q, k) ⇒ " +
				"    ι(q, k, z) < m ∧ b(ι(q, k, z)) = q ∧ l(ι(q, k, z)) = k ∧ j(ι(q, k, z)) = z",
		},
		Conclusion: "∃e:(set(complex) → num → complex). ∃v:(num → num → num). " +
			"    «lifts»(e) ∧ " +
			"    (∀i a:num. i < m ∧ a ∈ B.letters(l(i)) ⇒ v(i, a) ∈ F(b(i)).carrier) ∧ " +
			"    (∀k:num. " +
			"        k < window_far_leaves(x) + 1 ⇒ " +
			"        ∀y:(num → num). «typed»(k, y) ⇒ ∃!a:num. a ∈ B.letters(k) ∧ «agrees»(v, k, a, y)) ∧ " +
			"    (∀q:set(complex). ∀k a:num. " +
			"        q ∈ S ∧ k < window_far_leaves(x) + 1 ∧ a ∈ B.letters(k) ⇒ " +
			"        «matched»(q, «rep»(k, a), M(q, k), «row»(e, k, λi:num. v(i, a), q)))",
		Abbrev: Abbrev{
			{Name: "digit", Text: "λR:(set(complex) → set(complex)). λq:set(complex). λz:complex. " +
				"    z ∈ R(q) ∧ z ∈ nf_integers(E).carrier"},
			{Name: "residues", Text: "λR:(set(complex) → set(complex)). λq:set(complex). ∀c:complex. " +
				"    c ∈ nf_integers(E).carrier ⇒ ∃!z:complex. «digit»(R, q, z) ∧ c - z ∈ q"},
			{Name: "section", Text: "λe:(set(complex) → num → complex). λq:set(complex). λz:complex. " +
				"    ρ(q, z) ∈ F(q).carrier ∧ e(q, ρ(q, z)) = z"},
			{Name: "lift", Text: "λt:num. λz:complex. λi:num. " +
				"    COND(i = rem(t, calibration_batch(G)), " +
				"        z * monoid_pow(complex_mul, &1, δ, div(t, calibration_batch(G))), " +
				"        &0)"},
			{Name: "terms", Text: "λf:(num → complex). λi t:num. «lift»(t, f(t), i)"},
			{Name: "sum", Text: "λn:num. λf:(num → complex). λi:num. " +
				"    module_sum(complex_add, &0, {t:num | t < n}, «terms»(f, i))"},
			{Name: "matched", Text: "λq:set(complex). λw:(num → complex). λn:num. λf:(num → complex). " +
				"    (λi:num. w(i) - «sum»(n, f, i)) ∈ batch_digit_ideal(E, q, calibration_batch(G), n)"},
			{Name: "digits", Text: "raw_digits(E, G, p, d, H)"},
			{Name: "L", Text: "λq:set(complex). λk:num. " +
				"    div(«digits»(q), COND(k = 0, 2, 2 * window_far_leaves(x)))"},
			{Name: "rep", Text: "λk a:num. batch_apply(calibration_batch(G), μ(k), B.decode(k, a))"},
			{Name: "valid", Text: "λR:(set(complex) → set(complex)). " +
				"λk:num. " +
				"λT:(set(complex) → num → complex). " +
				"∀q:set(complex). " +
				"    q ∈ S ⇒ ∀z:num. z < «L»(q, k) ⇒ «digit»(R, q, T(q, z))"},
			{Name: "fits", Text: "λk a:num. λT:(set(complex) → num → complex). ∀q:set(complex). " +
				"    q ∈ S ⇒ «matched»(q, «rep»(k, a), «L»(q, k), T(q))"},
			{Name: "expansion", Text: "λR:(set(complex) → set(complex)). " +
				"λk a:num. " +
				"λT:(set(complex) → num → complex). " +
				"    «valid»(R, k, T) ∧ " +
				"    «fits»(k, a, T) ∧ " +
				"    (∀U:(set(complex) → num → complex). " +
				"        «valid»(R, k, U) ∧ «fits»(k, a, U) ⇒ " +
				"        ∀q:set(complex). q ∈ S ⇒ ∀z:num. z < «L»(q, k) ⇒ U(q, z) = T(q, z))"},
			{Name: "letters", Text: "λR:(set(complex) → set(complex)). λk:num. " +
				"    (∀T:(set(complex) → num → complex). " +
				"        «valid»(R, k, T) ⇒ ∃!a:num. a ∈ B.letters(k) ∧ «fits»(k, a, T)) ∧ " +
				"    (∀a:num. a ∈ B.letters(k) ⇒ ∃T:(set(complex) → num → complex). «expansion»(R, k, a, T))"},
			{Name: "row", Text: "λe:(set(complex) → num → complex). " +
				"λk:num. " +
				"λy:(num → num). " +
				"λq:set(complex). " +
				"λz:num. " +
				"    e(q, y(ι(q, k, z)))"},
			{Name: "typed", Text: "λk:num. λy:(num → num). ∀i:num. i < m ∧ l(i) = k ⇒ y(i) ∈ F(b(i)).carrier"},
			{Name: "agrees", Text: "λv:(num → num → num). λk a:num. λy:(num → num). ∀i:num. " +
				"    i < m ∧ l(i) = k ⇒ v(i, a) = y(i)"},
			{Name: "reduces", Text: "λq:set(complex). " +
				"    image(ρ(q), nf_integers(E).carrier) = F(q).carrier ∧ " +
				"    (∀u v:complex. " +
				"        u ∈ nf_integers(E).carrier ∧ v ∈ nf_integers(E).carrier ⇒ " +
				"        (ρ(q, u) = ρ(q, v) ⇔ u - v ∈ q))"},
			{Name: "lifts", Text: "λe:(set(complex) → num → complex). ∀q:set(complex). ∀u:num. " +
				"    q ∈ S ∧ u ∈ F(q).carrier ⇒ e(q, u) ∈ nf_integers(E).carrier ∧ ρ(q, e(q, u)) = u"},
			{Name: "representatives", Text: "λe:(set(complex) → num → complex). " +
				"λR:(set(complex) → set(complex)). " +
				"    «lifts»(e) ∧ " +
				"    (∀q:set(complex). ∀u:num. q ∈ S ∧ u ∈ F(q).carrier ⇒ «digit»(R, q, e(q, u))) ∧ " +
				"    (∀q:set(complex). ∀z:complex. q ∈ S ∧ z ∈ R(q) ⇒ «section»(e, q, z)) ∧ " +
				"    (∀q:set(complex). q ∈ S ⇒ «residues»(R, q))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		chooseLifts := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀S:set(set(complex)). " +
				"∀F:(set(complex) → field_ops(num)). " +
				"∀ρ:(set(complex) → complex → num).",
			Hypotheses: []string{"∀q:set(complex). q ∈ S ⇒ «reduces»(q)"},
			Conclusion: "∃e:(set(complex) → num → complex). ∃R:(set(complex) → set(complex)). " +
				"    «representatives»(e, R)",
		}, func(
			arg *Argument,
			E *Expr[FieldOps[Complex]],
			S *Expr[Set[Set[Complex]]],
			F *Arrow[Set[Complex], FieldOps[Nat]],
			ρ *Arrow2[Set[Complex], Complex, Nat],
			quotient Fact,
		) {
			integers := arg.TermAs[Set[Complex]]("nf_integers(E).carrier")
			onto := arg.Have(
				"Each field element has an integral representative",
				Statement{
					Binders:    "∀q:set(complex). ∀u:num.",
					Hypotheses: []string{"q ∈ S", "u ∈ F(q).carrier"},
					Conclusion: "∃z:complex. z ∈ nf_integers(E).carrier ∧ ρ(q, z) = u",
				},
				Derive(func(t *Argument) {
					q := t.FixAs[Set[Complex]]("q")
					u := t.FixAs[Nat]("u")
					member := t.Assume()
					t.Show(
						"Read the preimage from the image of the integers",
						By(
							Normalized,
							member,
							quotient.At(q),
							set_basic.InImage.At(t.TermAs[Fun[Complex, Nat]]("ρ(q)"), integers, u)))
				}))
			e, section := arg.ObtainAs[Fun2[Set[Complex], Nat, Complex]](
				"Choose one lift for every residue at every prime",
				"∃e:(set(complex) → num → complex). «lifts»(e)",
				By(onto))
			arg.Take(e)
			arg.Take(arg.TermAs[Fun[Set[Complex], Set[Complex]]]("λq:set(complex). image(e(q), F(q).carrier)"))
			arg.Show(
				"The images of the sections are complete systems of representatives",
				SplitConjAll(
					Case(
						"Reduction undoes the lift",
						By(section)),
					Case(
						"All lifts are integral digits",
						BySets(section)),
					Case(
						"Lifting undoes reduction on the chosen image",
						BySets(section)),
					Case(
						"Each integer has a unique congruent digit",
						Derive(func(t *Argument) {
							q := t.FixAs[Set[Complex]]("q")
							active := t.Assume()
							t.FixAs[Complex]("c")
							integral := t.Assume()
							residue := t.TermAs[Nat]("ρ(q, c)")
							inField := t.Have(
								"The reduction of the integer belongs to the field",
								"ρ(q, c) ∈ F(q).carrier",
								By(
									integral,
									active,
									quotient.At(q),
									set_basic.InImage.At(t.TermAs[Fun[Complex, Nat]]("ρ(q)"), integers, residue)))
							t.Take(t.TermAs[Complex]("e(q, ρ(q, c))"))
							t.Show(
								"Use the lift of the residue of the integer",
								SplitConj(
									Case(
										"Its residue is the prescribed one",
										BySets(integral, active, inField, section.At(q, residue), quotient.At(q))),
									Case(
										"A congruent digit is the lift of that same residue",
										BySets(integral, active, section.At(q), quotient.At(q))),
								))
						})),
				))
		})
		sameSum := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀G:num. " +
				"∀δ:complex. " +
				"∀q:set(complex). " +
				"∀w:(num → complex). " +
				"∀n:num. " +
				"∀f g:(num → complex).",
			Hypotheses: []string{
				"«matched»(q, w, n, f)",
				"∀t:num. t < n ⇒ f(t) = g(t)",
			},
			Conclusion: "«matched»(q, w, n, g)",
		},
			func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				G *Expr[Nat],
				δ *Expr[Complex],
				q *Expr[Set[Complex]],
				w *Arrow[Nat, Complex],
				n *Expr[Nat],
				f, g *Arrow[Nat, Complex],
				matches, agree Fact,
			) {
				equal := a.Have(
					"Only the active prefix contributes to a batch sum",
					"«sum»(n, f) = «sum»(n, g)",
					Funext(),
					StripQuant(),
					ByModuleSum(agree))
				a.Show(
					"Equal sums leave the same remainder",
					By(equal, matches))
			})
		return ctx.Theorem(headline,
			func(
				arg *Argument,
				E *Expr[FieldOps[Complex]],
				Θ *Expr[Set[Real]],
				x *Expr[Real],
				G, p, d, H *Expr[Nat],
				δ *Expr[Complex],
				μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
				B *Expr[TreePacket],
				S *Expr[Set[Set[Complex]]],
				F *Arrow[Set[Complex], FieldOps[Nat]],
				ρ *Arrow2[Set[Complex], Complex, Nat],
				M *Arrow2[Set[Complex], Nat, Nat],
				m *Expr[Nat],
				b *Arrow[Nat, Set[Complex]],
				l, j *Arrow[Nat, Nat],
				ι *Expr[Fun3[Set[Complex], Nat, Nat, Nat]],
				batch, packet, raw, nonzero, width, finite, fields, support, lengths, table, inverse Fact,
			) {

				reductions := arg.Have(
					"The maps are onto and their fibres are congruence classes",
					"∀q:set(complex). q ∈ S ⇒ «reduces»(q)",
					By(fields))
				e, R, systems := arg.Obtain2As[Fun2[Set[Complex], Nat, Complex], Fun[Set[Complex], Set[Complex]]](
					"Choose the integral representatives used to expand the letters",
					"∃e:(set(complex) → num → complex). ∃R:(set(complex) → set(complex)). «representatives»(e, R)",
					By(reductions, At(chooseLifts, E, S, F, ρ)))
				parts := arg.Conjuncts(
					systems,
					"Reduction after lifting",
					"Lifts are digits",
					"Lifting after reduction",
					"Unique representative of each congruence class")
				lift, digit, recover, residues := parts[0], parts[1], parts[2], parts[3]
				primes := arg.Have(
					"The active ideals are prime",
					"∀q:set(complex). q ∈ S ⇒ nf_prime(E, q)",
					By(fields))
				order := arg.Have(
					"The parameter has order one at every active prime",
					"∀q:set(complex). q ∈ S ⇒ nf_order(E, q, δ) = 1",
					By(fields))
				leafDigits := arg.Have(
					"At each leaf the active digit prefixes classify the letters",
					"∀k:num. k < window_far_leaves(x) + 1 ⇒ «letters»(R, k)",
					Derive(func(t *Argument) {
						k := t.FixAs[Nat]("k")
						leaf := t.Assume()
						inRange := t.Have(
							"The leaf lies in the packet",
							"k ≤ window_far_leaves(x)",
							ByArith(leaf))
						outside := t.Have(
							"A prime off the support has zero prefix length",
							"∀q:set(complex). nf_prime(E, q) ∧ q ∉ S ⇒ «L»(q, k) = 0",
							Derive(func(u *Argument) {
								q := u.FixAs[Set[Complex]]("q")
								off := u.Assume()
								u.Show(
									"Dividing the zero digit count leaves zero",
									By(off, support.At(q), nat_div_mod.ZeroDiv))
							}))
						t.Show(
							"Apply the digit bijection for this system of representatives",
							By(
								batch,
								packet,
								raw,
								inRange,
								finite,
								primes,
								order,
								nonzero,
								width,
								outside,
								residues,
								RawLeafDigitBijection.At(E, Θ, x, G, p, d, H, δ, μ, B, k, S, R)))
					}))
				expansions := arg.Have(
					"Each letter has an expansion unique on the active prefixes",
					Statement{
						Binders:    "∀k a:num.",
						Hypotheses: []string{"k < window_far_leaves(x) + 1", "a ∈ B.letters(k)"},
						Conclusion: "∃T:(set(complex) → num → complex). «expansion»(R, k, a, T)",
					},
					Derive(func(t *Argument) {
						k := t.FixAs[Nat]("k")
						t.FixAs[Nat]("a")
						letter := t.Assume()
						t.Show(
							"Expand the given letter",
							By(letter, leafDigits.At(k)))
					}))
				_, chosen := arg.ObtainAs[Fun3[Nat, Nat, Set[Complex], Fun[Nat, Complex]]](
					"Choose these expansions simultaneously",
					"∃D:(num → num → set(complex) → num → complex). ∀k a:num. "+
						"    k < window_far_leaves(x) + 1 ∧ a ∈ B.letters(k) ⇒ «expansion»(R, k, a, D(k, a))",
					By(expansions))
				arg.Take(e)
				v, reading := arg.LetAs[Fun2[Nat, Nat, Nat]]("v", "λi a:num. ρ(b(i), D(l(i), a, b(i), j(i)))")
				length := arg.Have(
					"The index table uses the active prefix lengths",
					"∀q:set(complex). ∀k:num. q ∈ S ∧ k < window_far_leaves(x) + 1 ⇒ M(q, k) = «L»(q, k)",
					Derive(func(t *Argument) {
						q := t.FixAs[Set[Complex]]("q")
						k := t.FixAs[Nat]("k")
						active := t.Assume()
						t.Show(
							"Read the length at this prime and leaf",
							ByArith(active, lengths.At(q, k)))
					}))
				arg.Take(v)
				coordinate := arg.Have(
					"Each coordinate lies in its field and lifts back to the chosen digit",
					Statement{
						Binders:    "∀i a:num.",
						Hypotheses: []string{"i < m", "a ∈ B.letters(l(i))"},
						Conclusion: "v(i, a) ∈ F(b(i)).carrier ∧ e(b(i), v(i, a)) = D(l(i), a, b(i), j(i))",
					},
					Derive(func(t *Argument) {
						i := t.FixAs[Nat]("i")
						a := t.FixAs[Nat]("a")
						entry := t.Assume()
						active := t.Have(
							"The listed position is in the active prefix",
							"j(i) < «L»(b(i), l(i))",
							By(entry, table.At(i), length.At(b.Apply(i), l.Apply(i))))
						member := t.Have(
							"The expansion uses a chosen representative at that position",
							"D(l(i), a, b(i), j(i)) ∈ R(b(i))",
							By(entry, table.At(i), active, chosen.At(l.Apply(i), a)))
						z := t.TermAs[Complex]("D(l(i), a, b(i), j(i))")
						t.Show(
							"Reduction and lifting are inverse on these representatives",
							By(reading, entry, table.At(i), member, recover.At(b.Apply(i), z)))
					}))
				synthesis := arg.Have(
					"Lifting a row of coordinates recovers the letter modulo every digit ideal",
					Statement{
						Binders:    "∀k a:num. ∀y:(num → num).",
						Hypotheses: []string{"k < window_far_leaves(x) + 1", "a ∈ B.letters(k)", "«agrees»(v, k, a, y)"},
						Conclusion: "«fits»(k, a, «row»(e, k, y))",
					},
					Derive(func(t *Argument) {
						k := t.FixAs[Nat]("k")
						a := t.FixAs[Nat]("a")
						t.FixAs[Fun[Nat, Nat]]("y")
						agreement := t.Assume()
						q := t.FixAs[Set[Complex]]("q")
						active := t.Assume()
						same := t.Have(
							"The inverse table picks out precisely the chosen digits",
							"∀z:num. z < «L»(q, k) ⇒ D(k, a, q, z) = e(q, y(ι(q, k, z)))",
							Derive(func(u *Argument) {
								z := u.FixAs[Nat]("z")
								inside := u.Assume()
								i := u.TermAs[Nat]("ι(q, k, z)")
								u.Show(
									"Read the coordinate and lift its value",
									By(inside, active, agreement, length.At(q, k), inverse.At(q, k, z), coordinate.At(i, a)))
							}))
						original := t.Have(
							"The chosen expansion has the prescribed remainder",
							"«matched»(q, «rep»(k, a), «L»(q, k), D(k, a, q))",
							By(active, agreement, chosen.At(k, a)))
						w := t.TermAs[Fun[Nat, Complex]]("«rep»(k, a)")
						n := t.TermAs[Nat]("«L»(q, k)")
						f := t.TermAs[Fun[Nat, Complex]]("D(k, a, q)")
						g := t.TermAs[Fun[Nat, Complex]]("«row»(e, k, y, q)")
						t.Show(
							"The active digits determine the same sum",
							By(original, same, At(sameSum, E, G, δ, q, w, n, f, g)))
					}))

				arg.Show(
					"The coordinate readings give the required parametrization",
					SplitConjAll(
						Case(
							"Each field element has its integral lift",
							By(lift)),
						Case(
							"Each coordinate is a field element",
							By(coordinate)),
						Case(
							"A field row determines exactly one letter",
							Derive(func(t *Argument) {
								k := t.FixAs[Nat]("k")
								leaf := t.Assume()
								y := t.FixAs[Fun[Nat, Nat]]("y")
								typed := t.Assume()
								_, row := t.LetAs[Fun2[Set[Complex], Nat, Complex]]("U", "«row»(e, k, y)")
								valid := t.Have(
									"Lifting a field row gives integral representatives at every active position",
									"«valid»(R, k, U)",
									Derive(func(u *Argument) {
										q := u.FixAs[Set[Complex]]("q")
										active := u.Assume()
										z := u.FixAs[Nat]("z")
										inside := u.Assume()
										i := u.TermAs[Nat]("ι(q, k, z)")
										value := u.TermAs[Nat]("y(ι(q, k, z))")
										u.Show(
											"The inverse table gives a field element at this prime",
											By(
												leaf,
												inside,
												row,
												active,
												length.At(q, k),
												inverse.At(q, k, z),
												typed.At(i),
												digit.At(q, value)))
									}))
								equivalent := t.Have(
									"A letter reads as the given row exactly when it represents the lifted digits",
									"∀a:num. a ∈ B.letters(k) ∧ «agrees»(v, k, a, y) ⇔ a ∈ B.letters(k) ∧ «fits»(k, a, U)",
									Derive(func(u *Argument) {
										a := u.FixAs[Nat]("a")
										u.Iff()
										u.Forward(
											"The lifted readings give the required congruences",
											func(r *Argument, reads Fact) {
												r.Show(
													"Apply synthesis to the specified field row",
													By(reads, leaf, row, synthesis.At(k, a, y)))
											})
										u.Backward(
											"The congruences force the readings",
											func(r *Argument, represents Fact) {
												same := r.Have(
													"Uniqueness of expansion identifies every active digit",
													"∀q:set(complex). q ∈ S ⇒ ∀z:num. z < «L»(q, k) ⇒ U(q, z) = D(k, a, q, z)",
													By(represents, leaf, valid, chosen.At(k, a)))
												r.Show(
													"Read the letter at the positions on its leaf",
													SplitConj(
														Case(
															"The representative is a letter",
															By(represents)),
														Case(
															"Its digits reduce to the prescribed values",
															Derive(func(s *Argument) {
																i := s.FixAs[Nat]("i")
																onLeaf := s.Assume()
																listed := s.Have(
																	"The listed digit is the lift of this coordinate",
																	"D(l(i), a, b(i), j(i)) = e(b(i), y(i))",
																	By(onLeaf, row, table.At(i), length.At(b.Apply(i), k), same.At(b.Apply(i), j.Apply(i))))
																s.Show(
																	"Reduce the lifted coordinate in its own field",
																	By(listed, reading, onLeaf, table.At(i), typed.At(i), lift.At(b.Apply(i), s.TermAs[Nat]("y(i)"))))
															})),
													))
											})
									}))
								t.Show(
									"Decode the lifted row using the leaf bijection",
									Simp(Fwd(equivalent)),
									By(valid, leaf, leafDigits.At(k)))
							})),
						Case(
							"The lifted readings give the specified remainder at each prime",
							Derive(func(t *Argument) {
								q := t.FixAs[Set[Complex]]("q")
								k := t.FixAs[Nat]("k")
								a := t.FixAs[Nat]("a")
								active := t.Assume()
								values := t.TermAs[Fun[Nat, Nat]]("λi:num. v(i, a)")
								t.Show(
									"Specialize synthesis to the readings of the letter itself",
									By(active, length.At(q, k), synthesis.At(k, a, values)))
							})),
					))
			})
	}),
})}
