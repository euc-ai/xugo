package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// VectorDigitProductReadings — prepending the digit blocks lists each block
// in its original internal order. Decode a position by the block endpoints
// counted from the right. Each block contributes its width times its weight,
// and reading the list through this decoder preserves its exact cost.
var VectorDigitProductReadings = vectorDigitProductReadingsThm{family.Add(registry.ProofEntry{
	Name: "VectorDigitProductReadings",
	Key:  "prop_db34c70708ddb648",
	Build: family.Sections(Statement{
		Binders: "∀B:set(P). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀m:(P → num). " +
			"∀k:(num → num). " +
			"∀T:(P → num → gate_term(D)). " +
			"∀F:(P → D → num → cone_probe(A)). " +
			"∀t:(num → num → gate_term(D)). " +
			"∀L:(num → D → num → cone_probe(A)).",
		Hypotheses: []string{
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"k(0) = 0",
			"∀s:num. s < r ⇒ k(suc(s)) = m(δ(s)) + k(s)",
			"∀s:num. s < r ⇒ t(suc(s)) = «prependTerms»(s) ∧ L(suc(s)) = «prependProbes»(s)",
		},
		Conclusion: "∃d:(P → num). ∃g:(num → prod(P, num)). " +
			"    (∀j:num. " +
			"        j < k(r) ⇒ fst(g(j)) ∈ B ∧ snd(g(j)) < m(fst(g(j))) ∧ d(fst(g(j))) + snd(g(j)) = j) ∧ " +
			"    (∀p:P. ∀l:num. p ∈ B ∧ l < m(p) ⇒ d(p) + l < k(r) ∧ g(d(p) + l) = (p, l)) ∧ " +
			"    (∀w:(P → real). Σ_{j<k(r)} w(fst(g(j))) = Σ_{b∈B} &m(b) * w(b)) ∧ " +
			"    (∀U:set(set(D)). " +
			"    ∀K:(D → field_ops(A)). " +
			"    ∀ν:(D → A → real). " +
			"    ∀p:(D → site_tensor(A, num → real) → real). " +
			"    ∀C:(D → cone_context(A)). " +
			"    ∀Z:(num → D → group_ops(num)). " +
			"    ∀S:(num → prod(real, real)). " +
			"    ∀l:(num → D → (num → num) → num). " +
			"    ∀N:set(num). " +
			"        term_list_on(U, K, ν, p, C, Z, S, l, N, t(r), L(r), k(r)) ⇒ " +
			"        term_list_on(U, K, ν, p, C, Z, S, l, N, «terms»(g), «probes»(g), k(r)) ∧ " +
			"        term_list_cost(U, K, ν, p, C, Z, S, l, «terms»(g), «probes»(g), k(r)) = " +
			"        term_list_cost(U, K, ν, p, C, Z, S, l, t(r), L(r), k(r)))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{s:num | s < r}"},
			{Name: "prependTerms", Text: "λs:num. λj:num. COND(j < m(δ(s)), T(δ(s), j), t(s, j - m(δ(s))))"},
			{Name: "prependProbes", Text: "λs:num. λi:D. λj:num. " +
				"    COND(j < m(δ(s)), F(δ(s), i, j), L(s, i, j - m(δ(s))))"},
			{Name: "terms", Text: "λq:(num → prod(P, num)). λj:num. T(fst(q(j)), snd(q(j)))"},
			{Name: "probes", Text: "λq:(num → prod(P, num)). λi:D. λj:num. F(fst(q(j)), i, snd(q(j)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		prefix := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀Z:(num → D → group_ops(num)). " +
				"∀S:(num → prod(real, real)). " +
				"∀l:(num → D → (num → num) → num). " +
				"∀N:set(num). " +
				"∀t T:(num → gate_term(D)). " +
				"∀L F:(D → num → cone_probe(A)). " +
				"∀k:num.",
			Hypotheses: []string{
				"∀j:num. j < k ⇒ t(j) = T(j) ∧ (∀i:D. L(i, j) = F(i, j))",
				"term_list_on(U, K, ν, p, C, Z, S, l, N, t, L, k)",
			},
			Conclusion: "term_list_on(U, K, ν, p, C, Z, S, l, N, T, F, k) ∧ " +
				"term_list_cost(U, K, ν, p, C, Z, S, l, T, F, k) = term_list_cost(U, K, ν, p, C, Z, S, l, t, L, k)",
			Abbrev: Abbrev{
				{Name: "chain", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), n)"},
				{Name: "realized", Text: "λz:gate_term(D). " +
					"    term_realized(U, " +
					"        K, " +
					"        ν, " +
					"        p, " +
					"        «chain», " +
					"        Z, " +
					"        S, " +
					"        λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
					"        r, " +
					"        z)"},
			},
		}, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t, T *Arrow[Nat, GateTerm[D]],
			L, F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			agree, valid Fact,
		) {
			a.Show(
				"Transfer the list conditions and compare the predicates choosing the cost",
				SplitConj(
					Case(
						"Each used column carries the same term and probe",
						Derive(func(b *Argument) {
							source := b.Unfolded(valid, term_circuit.TermListOnDef)
							b.Show(
								"Keep the inputs and transport the two column conditions",
								Simp(Fwd(term_circuit.TermListOnDef)),
								SplitConjAll(
									Case(
										"Input tempering is unchanged",
										By(source)),
									Case(
										"The same terms are formed",
										By(Normalized, agree, source)),
									Case(
										"Boundedness follows from equality of the whole probe column",
										Derive(func(c *Argument) {
											j := c.FixAs[Nat]("j")
											used := c.Assume()
											column := c.Have(
												"The probes agree at every site",
												"(λi:D. L(i, j)) = λi:D. F(i, j)",
												By(Normalized, used, agree.At(j)))
											c.Show(
												"Use the original bound at this term",
												column.RwRev(),
												By(Normalized, used, source, agree.At(j)))
										}))))
						})),
					Case(
						"The same evaluations witness each candidate cost",
						Unfold(term_circuit.TermListCostDef),
						Congr(),
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Fun[D, Real]]("c")
							b.FixAs[Fun2[D, Nat, ConeProbe[A]]]("P")
							b.FixAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("g")
							b.FixAs[Nat]("n")
							b.FixAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("r")
							charges := b.Have(
								"Probe charges use only the first k entries",
								"∀i:D. "+
									"    probe_list_cost(K(i), p(i), «chain»(i), F(i), λj:num. r(T(j), i), k) = "+
									"    probe_list_cost(K(i), p(i), «chain»(i), L(i), λj:num. r(t(j), i), k)",
								By(agree, probe_lattice.ProbeListCostCongruence))
							readings := b.Have(
								"A fixed realization reads the same terms at all used positions",
								"∀j:num. j < k ⇒ («realized»(T(j)) ⇔ «realized»(t(j)))",
								By(agree))
							b.Show(
								"The two predicates agree for this cost and these witnesses",
								By(charges, readings))
						}))))
		})

		placed := ctx.Lemma(Statement{
			Binders: "∀δ:(num → P). " +
				"∀r:num. " +
				"∀m:(P → num). " +
				"∀k:(num → num). " +
				"∀T:(P → num → gate_term(D)). " +
				"∀F:(P → D → num → cone_probe(A)). " +
				"∀t:(num → num → gate_term(D)). " +
				"∀L:(num → D → num → cone_probe(A)). " +
				"∀s l a:num.",
			Hypotheses: []string{
				"∀h:num. h < r ⇒ k(suc(h)) = m(δ(h)) + k(h)",
				"∀h:num. h < r ⇒ t(suc(h)) = «prependTerms»(h) ∧ L(suc(h)) = «prependProbes»(h)",
				"s < a",
				"a ≤ r",
				"l < m(δ(s))",
			},
			Conclusion: "k(suc(s)) ≤ k(a) ∧ " +
				"t(a, «position») = T(δ(s), l) ∧ " +
				"(∀i:D. L(a, i, «position») = F(δ(s), i, l))",
			Abbrev: Abbrev{{Name: "position", Text: "k(a) - k(suc(s)) + l"}},
		}, func(
			arg *Argument,
			δ *Arrow[Nat, P],
			r *Expr[Nat],
			m *Arrow[P, Nat],
			k *Arrow[Nat, Nat],
			T *Arrow2[P, Nat, GateTerm[D]],
			F *Expr[Fun3[P, D, Nat, ConeProbe[A]]],
			t *Arrow2[Nat, Nat, GateTerm[D]],
			L *Expr[Fun3[Nat, D, Nat, ConeProbe[A]]],
			s, l, a *Expr[Nat],
		) {
			arg.Induct(a)
			arg.Base(
				"Before the first block there is no index s",
				ByArith())
			arg.Step(
				"Track position l in block s through one more insertion",
				func(b *Argument, previous Fact) {
					stage := b.Assume()
					bounds := b.Conjuncts(
						stage,
						"The length grows by the block width",
						"Prepend both lists",
						"Block s has appeared",
						"The new length is defined",
						"Position l lies in block s")
					length, prepend, active, inside := bounds[0], bounds[1], bounds[3], bounds[4]
					next := b.Have(
						"The insertion at a is available",
						"a < r",
						ByArith(active))
					lists := b.Conjuncts(
						GroupPremises(next, prepend.At(a)),
						"Prepend the terms",
						"Prepend the probes at every site")
					b.Do(lists[0].Rw(), lists[1].Rw())
					b.Cases(b.TermAs[Bool]("s = a"))
					b.When(
						"The new block starts at zero, so l is already its position",
						func(c *Argument, fresh Fact) {
							c.Show(
								"Read both new entries at l",
								ByArith(inside, fresh))
						})
					b.Otherwise(
						"The old block moves right by the width of the new block",
						func(c *Argument, old Fact) {
							c.Show(
								"Subtracting the new width restores the previous position",
								ByArith(old, previous, stage, length.At(a)))
						})
				})
		})

		weightSum := ctx.Lemma(Statement{
			Binders: "∀B:set(P). ∀m d:(P → num). ∀g:(num → prod(P, num)). ∀n:num. ∀w:(P → real).",
			Hypotheses: []string{
				"∀j:num. j < n ⇒ fst(g(j)) ∈ B ∧ snd(g(j)) < m(fst(g(j))) ∧ d(fst(g(j))) + snd(g(j)) = j",
				"∀p:P. ∀l:num. p ∈ B ∧ l < m(p) ⇒ d(p) + l < n ∧ g(d(p) + l) = (p, l)",
			},
			Conclusion: "Σ_{j<n} w(fst(g(j))) = Σ_{b∈B} &m(b) * w(b)",
			Abbrev: Abbrev{
				{Name: "slots", Text: "{j:num | j < n}"},
				{Name: "owner", Text: "λj:num. fst(g(j))"},
				{Name: "fibre", Text: "λp:P. {j:num | j ∈ «slots» ∧ «owner»(j) = p}"},
				{Name: "digits", Text: "λp:P. {l:num | l < m(p)}"},
				{Name: "shift", Text: "λp:P. λl:num. d(p) + l"},
			},
		}, func(
			a *Argument,
			B *Expr[Set[P]],
			m, d *Arrow[P, Nat],
			g *Arrow[Nat, Prod[P, Nat]],
			n *Expr[Nat],
			w *Arrow[P, Real],
			decode, encode Fact,
		) {
			inside := a.Have(
				"Each position belongs to a block of B",
				"image(«owner», «slots») ⊆ B",
				BySets(decode))
			contribution := a.Have(
				"The weight of a block occurs once for each of its digits",
				"∀p:P. p ∈ B ⇒ (Σ_{j∈«fibre»(p)} w(«owner»(j))) = &m(p) * w(p)",
				Derive(func(b *Argument) {
					p := b.FixAs[P]("p")
					member := b.Assume()
					fibre := b.Have(
						"Translation by d enumerates exactly this block",
						"«fibre»(p) = image(«shift»(p), «digits»(p))",
						BySets(decode, member, encode.At(p), pairs.Fst))
					distinct := b.Have(
						"Different digits have different translated positions",
						"injective_on(«digits»(p), «shift»(p))",
						ByArith(functions.InjectiveOnDef))
					shift := b.TermAs[Fun[Nat, Nat]]("«shift»(p)")
					constant := b.TermAs[Fun[Nat, Real]]("λj:num. w(p)")
					b.Show(
						"Sum the constant block weight over its translated digits",
						CalcEq(Leg(
							b.BigOpAs[Nat, Real]("Σ_{j∈«fibre»(p)} w(p)"),
							"All positions in the fibre have owner p",
							BySets(real_sum.Congruence)),
							FinalLeg(
								"The digit range has length m(p)",
								fibre.Rw(),
								By(
									distinct,
									real_sum.Image.At(b.TermAs[Set[Nat]]("«digits»(p)"), shift, constant),
									functions.ComposeApply.At(constant, shift),
									real_sum.ConstBelow.At(m.Apply(p), w.Apply(p))))))
				}))
			a.Show(
				"Group positions by their owners, including blocks of width zero",
				CalcEq(Leg(
					a.BigOpAs[P, Real]("Σ_{p∈B} Σ_{j∈«fibre»(p)} w(«owner»(j))"),
					"The fibres partition the positions",
					By(
						inside,
						num_segment.FiniteBelowStrict.At(n),
						real_sum.Regroup.At(
							a.TermAs[Set[Nat]]("«slots»"),
							a.TermAs[Fun[Nat, P]]("«owner»"),
							a.TermAs[Fun[Nat, Real]]("λj:num. w(«owner»(j))"),
							B))),
					FinalLeg(
						"Insert each block contribution",
						By(contribution, real_sum.Congruence))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			B *Expr[Set[P]],
			δ *Arrow[Nat, P],
			r *Expr[Nat],
			m *Arrow[P, Nat],
			k *Arrow[Nat, Nat],
			T *Arrow2[P, Nat, GateTerm[D]],
			F *Expr[Fun3[P, D, Nat, ConeProbe[A]]],
			t *Arrow[Nat, Fun[Nat, GateTerm[D]]],
			L *Expr[Fun3[Nat, D, Nat, ConeProbe[A]]],
			listed, distinct, zero, lengths, prepend Fact,
		) {
			reverse := a.TermAs[Bool]("⊤")
			d, g, addresses := a.Obtain2As[Fun[P, Nat], Fun[Nat, Prod[P, Nat]]](
				"Number blocks from the right and digits within each block from the left",
				"∃d:(P → num). ∃g:(num → prod(P, num)). "+
					"    (∀s:num. s < r ⇒ d(δ(s)) = k(r) - k(suc(s))) ∧ "+
					"    (∀j:num. "+
					"        j < k(r) ⇒ fst(g(j)) ∈ B ∧ snd(g(j)) < m(fst(g(j))) ∧ d(fst(g(j))) + snd(g(j)) = j) ∧ "+
					"    (∀p:P. ∀l:num. p ∈ B ∧ l < m(p) ⇒ d(p) + l < k(r) ∧ g(d(p) + l) = (p, l))",
				By(lengths, listed, zero, distinct, num_segment.FiniteBlockListing.At(B, δ, r, m, k, reverse)))
			laws := a.Conjuncts(
				addresses,
				"The offset counts the digits prepended afterwards",
				"Decode each position",
				"Encode each digit")
			offset, decode, encode := laws[0], laws[1], laws[2]
			a.Take(d)
			a.Take(g)
			a.Show(
				"Use the same addresses for both weights and list entries",
				SplitConjAll(
					Case(
						"Every position decodes to a valid digit",
						By(decode)),
					Case(
						"Every digit returns to its original address",
						By(encode)),
					Case(
						"The sum counts each block with its multiplicity",
						Derive(func(b *Argument) {
							w := b.FixAs[Fun[P, Real]]("w")
							b.Show(
								"Apply the block sum formula",
								By(decode, encode, At(weightSum, B, m, d, g, k.Apply(r), w)))
						})),
					Case(
						"The decoded terms and probes represent the given list at the same cost",
						Derive(func(b *Argument) {
							agree := b.Have(
								"Read both entries from the block containing j",
								"∀j:num. j < k(r) ⇒ t(r, j) = «terms»(g, j) ∧ (∀i:D. L(r, i, j) = «probes»(g, i, j))",
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									used := c.Assume()
									s, block := c.ObtainAs[Nat](
										"Choose the insertion stage for this block",
										"∃s:num. s < r ∧ fst(g(j)) = δ(s)",
										BySets(listed, used, decode.At(j)))
									position := c.Have(
										"The offset and the digit number recover the final position",
										"snd(g(j)) < m(δ(s)) ∧ j = k(r) - k(suc(s)) + snd(g(j))",
										ByArith(block, used, decode.At(j), offset.At(s)))
									c.Show(
										"Use the entry placed at stage s, after all r insertions",
										By(
											Normalized,
											lengths,
											prepend,
											block,
											position,
											nat_order.LessEqRefl.At(r),
											At(placed, δ, r, m, k, T, F, t, L, s, c.TermAs[Nat]("snd(g(j))"), r)))
								}))
							U := b.FixAs[Set[Set[D]]]("U")
							K := b.FixAs[Fun[D, FieldOps[A]]]("K")
							ν := b.FixAs[Fun2[D, A, Real]]("ν")
							p := b.FixAs[Fun2[D, SiteTensor[A, Fun[Nat, Real]], Real]]("p")
							C := b.FixAs[Fun[D, ConeContext[A]]]("C")
							Z := b.FixAs[Fun2[Nat, D, GroupOps[Nat]]]("Z")
							S := b.FixAs[Fun[Nat, Prod[Real, Real]]]("S")
							l := b.FixAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("l")
							N := b.FixAs[Set[Nat]]("N")
							valid := b.Assume()
							b.Show(
								"Agreement through the used prefix transfers validity and the exact cost",
								By(
									agree,
									valid,
									At(
										prefix,
										U,
										K,
										ν,
										p,
										C,
										Z,
										S,
										l,
										N,
										t.Apply(r),
										b.TermAs[Fun[Nat, GateTerm[D]]]("«terms»(g)"),
										b.TermAs[Fun2[D, Nat, ConeProbe[A]]]("L(r)"),
										b.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«probes»(g)"),
										k.Apply(r))))
						}))))
		})
	}),
})}
