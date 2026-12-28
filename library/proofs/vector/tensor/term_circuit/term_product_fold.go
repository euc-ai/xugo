package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermProductFold — adjoining each factor once on disjoint inputs gives
// a list on the final product. Its cost dominates the sum of the factor
// costs, even when the initial list is nonempty.
var TermProductFold = termProductFoldThm{family.Add(registry.ProofEntry{
	Name: "TermProductFold",
	Key:  "prop_ba284d77e4ddbbff",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀B:set(P). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀E:(num → D → cone_context(A)). " +
			"∀C:(P → D → cone_context(A)). " +
			"∀l:(num → num → D → (num → num) → num). " +
			"∀N:(num → set(num)). " +
			"∀M:(P → set(num)). " +
			"∀t:(num → num → gate_term(D)). " +
			"∀T:(P → num → gate_term(D)). " +
			"∀F:(num → D → num → cone_probe(A)). " +
			"∀G:(P → D → num → cone_probe(A)). " +
			"∀k:(num → num). " +
			"∀n:(P → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"B = image(δ, {j:num | j < r})",
			"injective_on({j:num | j < r}, δ)",
			"probe_limit_context(U, K, ν, E(0))",
			"term_list_on(U, K, ν, p, E(0), Z, I, l(0), N(0), t(0), F(0), k(0))",
			"∀b:P. b ∈ B ⇒ «factor»(b)",
			"∀s:num. " +
				"    s < r ⇒ " +
				"    (∀m:num. ¬(m ∈ N(s) ∧ m ∈ M(δ(s)))) ∧ " +
				"    (∀m:num. m ∈ M(δ(s)) ⇒ l(s, m) = l(0, m)) ∧ " +
				"    E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), C(δ(s), i))) ∧ " +
				"    N(suc(s)) = N(s) ∪ M(δ(s)) ∧ " +
				"    k(suc(s)) = n(δ(s)) + k(s) ∧ " +
				"    t(suc(s)) = (λj:num. COND(j < n(δ(s)), T(δ(s), j), t(s, j - n(δ(s))))) ∧ " +
				"    F(suc(s)) = (λi:D. λj:num. COND(j < n(δ(s)), G(δ(s), i, j), F(s, i, j - n(δ(s))))) ∧ " +
				"    (∀m:num. " +
				"        m ∈ N(s) ∪ M(δ(s)) ⇒ " +
				"        l(suc(s), m) = " +
				"        COND(m ∈ N(s), " +
				"            probe_limit_carry(E(s), λi:D. λv:num. v, l(s, m)), " +
				"            probe_limit_carry(C(δ(s)), λi:D. λv:num. E(s, i).arity + v, l(s, m))))",
		},
		Conclusion: "«prefix»(r) ∧ ultra_below(U, λi:D. Σ_{b∈B} «factorCost»(b, i), «prefixCost»(r))",
		Abbrev: Abbrev{
			{Name: "prefix", Text: "λq:num. " +
				"    probe_limit_context(U,K,ν,E(q)) ∧ term_list_on(U,K,ν,p,E(q),Z,I,l(q),N(q),t(q),F(q),k(q))"},
			{Name: "factor", Text: "λx:P. " +
				"    probe_limit_context(U,K,ν,C(x)) ∧ term_list_on(U,K,ν,p,C(x),Z,I,l(0),M(x),T(x),G(x),n(x))"},
			{Name: "prefixCost", Text: "λq:num. term_list_cost(U,K,ν,p,E(q),Z,I,l(q),t(q),F(q),k(q))"},
			{Name: "factorCost", Text: "λx:P. term_list_cost(U,K,ν,p,C(x),Z,I,l(0),T(x),G(x),n(x))"},
			{Name: "increment", Text: "λq:num. " +
				"    ultra_below(U,λi:D. «factorCost»(δ(q),i)+«prefixCost»(q,i), «prefixCost»(suc(q)))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			B *Expr[Set[P]],
			δ *Arrow[Nat, P],
			r *Expr[Nat],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			E *Arrow[Nat, Fun[D, ConeContext[A]]],
			C *Arrow[P, Fun[D, ConeContext[A]]],
			l *Arrow[Nat, Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Arrow[Nat, Set[Nat]],
			M *Arrow[P, Set[Nat]],
			t *Arrow[Nat, Fun[Nat, GateTerm[D]]],
			T *Arrow[P, Fun[Nat, GateTerm[D]]],
			F *Arrow[Nat, Fun2[D, Nat, ConeProbe[A]]],
			G *Arrow[P, Fun2[D, Nat, ConeProbe[A]]],
			k *Arrow[Nat, Nat],
			n *Arrow[P, Nat],
			system, enumeration, distinct, initialContext, initialList, factors, recursion Fact,
		) {
			zero := a.TermAs[Nat]("0")
			advance := a.Have(
				"Each new factor preserves validity and contributes at least its own cost",
				"∀s:num. s < r ∧ «prefix»(s) ⇒ «prefix»(suc(s)) ∧ «increment»(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[Nat]("s")
					current := b.Conjuncts(
						b.Assume(),
						"The enumeration has another factor",
						"The prefix is a limit context",
						"Its term list is valid")
					x := δ.Apply(s)
					inB := b.Have(
						"The next index belongs to the enumerated set",
						"δ(s) ∈ B",
						BySets(current[0], enumeration))
					next := b.Conjuncts(
						GroupPremises(current[0], recursion.At(s)),
						"The supports are disjoint",
						"The prefix assignment agrees with the initial assignment on the new support",
						"The next context is the product",
						"The next support is the union",
						"The lengths add",
						"The new terms precede the old terms",
						"The probes follow the same order",
						"The assignment carries each input into the corresponding block")
					factor := b.Have(
						"The next factor has a valid list at the initial assignment",
						"«factor»(δ(s))",
						By(inB, factors.At(x)))
					b.Show(
						"Apply the two-list bound to the prefix and this factor",
						Simp(Fwd(next[2]), Fwd(next[3]), Fwd(next[4]), Fwd(next[5]), Fwd(next[6])),
						By(
							system,
							current[1],
							current[2],
							factor,
							next[0],
							next[1],
							next[7],
							TermProductStep.At(
								U,
								K,
								ν,
								p,
								E.Apply(s),
								C.Apply(x),
								Z,
								I,
								l.Apply(s),
								N.Apply(s),
								M.Apply(x),
								t.Apply(s),
								F.Apply(s),
								k.Apply(s),
								T.Apply(x),
								G.Apply(x),
								n.Apply(x),
								l.Apply(b.TermAs[Nat]("suc(s)")),
								l.Apply(zero))))
				}))
			prefixes := a.Have(
				"Every prefix through the last factor has a valid list",
				"∀s:num. s ≤ r ⇒ «prefix»(s)",
				Derive(func(b *Argument) {
					s := b.Binder("s")
					b.Induct(s)
					b.Base(
						"Before any factor is adjoined the given list is valid",
						By(initialContext, initialList))
					b.Step(
						"Adjoin the next factor within the enumeration",
						func(c *Argument, ih Fact) {
							within := c.Assume()
							bounds := c.Have(
								"The preceding prefix lies strictly before the end",
								"s < r ∧ s ≤ r",
								ByArith(within))
							c.Show(
								"Extend the preceding valid prefix",
								By(bounds, ih, advance.At(s)))
						})
				}))
			increments := a.Have(
				"Each factor cost bounds the corresponding increase from below",
				"∀s:num. s < r ⇒ «increment»(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[Nat]("s")
					before := b.Assume()
					within := b.Have(
						"The current prefix lies in range",
						"s ≤ r",
						ByArith(before))
					b.Show(
						"Use the cost bound at this valid prefix",
						By(before, within, prefixes.At(s), advance.At(s)))
				}))
			a.Show(
				"Take the last prefix and sum the increases",
				SplitConj(
					Case(
						"The final product carries its list",
						ByArith(prefixes.At(r))),
					Case(
						"Count every factor once and discard the nonnegative initial cost",
						Derive(func(b *Argument) {
							ultra := b.Have(
								"The system supplies the ultrafilter",
								"ultra_on(U)",
								By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
							nonnegative := b.Have(
								"The initial list has nonnegative cost",
								"ultra_below(U, λi:D. &0, «prefixCost»(0))",
								By(
									system,
									initialContext,
									initialList,
									TermAttachmentRule.At(
										U,
										K,
										ν,
										p,
										E.Apply(zero),
										Z,
										I,
										l.Apply(zero),
										N.Apply(zero),
										t.Apply(zero),
										F.Apply(zero),
										k.Apply(zero))))
							b.Show(
								"Telescope along the injective enumeration",
								By(
									ultra,
									enumeration,
									distinct,
									nonnegative,
									increments,
									probe_limit.UltraBelowIncrements.At(
										U,
										B,
										δ,
										r,
										b.TermAs[Fun2[P, D, Real]]("«factorCost»"),
										b.TermAs[Fun2[Nat, D, Real]]("«prefixCost»"))))
						}))))
		}),
})}
