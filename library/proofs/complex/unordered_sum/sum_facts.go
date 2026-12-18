package unordered_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SumsEqOn — an unordered sum reads its family on the index set only: two
// families that agree on J have the same finite subsums over the finite
// subsets of J, so their nets of finite subsums converge together.
var SumsEqOn = sumsEqOnThm{family.Add(registry.ProofEntry{
	Name: "SumsEqOn",
	Key:  "prop_734f97915f7ed6cc",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀a b:(I → complex). ∀z:complex.",
		Hypotheses: []string{
			"∀i:I. i ∈ J ⇒ a(i) = b(i)",
			"unordered_complex_sums(J, a, z)",
		},
		Conclusion: "unordered_complex_sums(J, b, z)",
	}, func(
		arg *Argument,
		J *Expr[Set[I]],
		a, b *Arrow[I, Complex],
		z *Expr[Complex],
		agree, sums Fact,
	) {
		subsums := arg.Have(
			"a and b have the same sum over every subset of J",
			Statement{
				Binders:    "∀G:set(I).",
				Hypotheses: []string{"G ⊆ J"},
				Conclusion: "module_sum(complex_add, complex_of_real(&0), G, a) = " +
					"module_sum(complex_add, complex_of_real(&0), G, b)",
			},
			By(agree, finite_sum.ModuleSumCongruence, set_basic.SubsetDef))
		arg.Show(
			"so the two nets of finite subsums are one net",
			By(sums, subsums, SumsDef.At(J, a, z), SumsDef.At(J, b, z)))
	}),
})}

// SumsSingle — a family that vanishes on J off one index i of J sums to its
// value at i: the singleton {i} is already a final controlling set, and the
// sum over it is a(i).
var SumsSingle = sumsSingleThm{family.Add(registry.ProofEntry{
	Name: "SumsSingle",
	Key:  "prop_d1a3d098754b30bc",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀a:(I → complex). ∀i:I.",
		Hypotheses: []string{
			"i ∈ J",
			"∀k:I. k ∈ J ∧ k ≠ i ⇒ a(k) = complex_of_real(&0)",
		},
		Conclusion: "unordered_complex_sums(J, a, a(i))",
	}, func(arg *Argument, J *Expr[Set[I]], a *Arrow[I, Complex], i *Expr[I], inJ, vanish Fact) {
		single := arg.TermAs[Set[I]]("{i}")
		arg.Show(
			"the finite sums over the sets between {i} and J are all a(i)",
			BySets(
				inJ,
				vanish,
				finite_set.FiniteSing.At(i),
				FiniteSum.At(J, single, a),
				finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)).At(
					single, i, a)))
	}),
})}

// SumIsLimit — the chosen sum of a summable family is its sum: some sum
// exists, so the choice is one, and a family has only one sum.
var SumIsLimit = sumIsLimitThm{family.Add(registry.ProofEntry{
	Name: "SumIsLimit",
	Key:  "prop_5b3862a3958f3722",
	Build: family.Theorem(Statement{
		Binders:    "∀J:set(I). ∀a:(I → complex). ∀z:complex.",
		Hypotheses: []string{"unordered_complex_sums(J, a, z)"},
		Conclusion: "unordered_complex_sum(J, a) = z",
	}, func(arg *Argument, J *Expr[Set[I]], a *Arrow[I, Complex], z *Expr[Complex], sums Fact) {
		arg.Show(
			"the chosen sum and z are two sums of one family",
			By(
				sums,
				arg.Have(
					"some sum exists, so the chosen sum is one",
					"unordered_complex_sums(J, a, unordered_complex_sum(J, a))",
					By(HilbertDenoted, sums, SumDef.At(J, a))),
				SumUnique.At(J, a, arg.TermAs[Complex]("unordered_complex_sum(J, a)"), z)))
	}),
})}

// TailApproximation — a complex family whose finite sums of moduli outside
// a finite set F stay below η sums over S, to within η of its finite sum
// over F ∩ S: cut off on F ∩ S the family is absolutely summable with sum at
// most η (SumAbsolute), kept on F ∩ S it sums to the finite sum (FiniteSum),
// and the two add up to the family.
var TailApproximation = tailApproximationThm{family.Add(registry.ProofEntry{
	Name: "TailApproximation",
	Key:  "prop_51812cd2257448cb",
	Build: family.Theorem(Statement{
		Binders: "∀S F:set(A). ∀f:(A → complex). ∀η:real.",
		Hypotheses: []string{
			"finite(F)",
			"∀T:set(A). finite(T) ∧ T ⊆ S ∖ F ⇒ Σ_{a∈T} |f(a)| ≤ η",
		},
		Conclusion: "unordered_complex_sums(S, f, unordered_complex_sum(S, f)) ∧ " +
			"|unordered_complex_sum(S, f) - module_sum(complex_add, &0, F ∩ S, f)| ≤ η",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λa:A. COND(a ∈ F ∩ S, complex_of_real(&0), f(a))"},
			{Name: "kept", Text: "λa:A. COND(a ∈ F ∩ S, f(a), complex_of_real(&0))"},
		},
	}, func(a *Argument, S, F *Expr[Set[A]], f *Arrow[A, Complex], η *Expr[Real], finite, small Fact) {
		part := a.TermAs[Set[A]]("F ∩ S")
		cut := a.TermAs[Fun[A, Complex]]("«cut»")
		kept := a.TermAs[Fun[A, Complex]]("«kept»")
		cutSum := a.TermAs[Complex]("unordered_complex_sum(S, «cut»)")
		finiteSum := a.TermAs[Complex]("module_sum(complex_add, &0, F ∩ S, f)")
		bounded := a.Have(
			"the family cut off on F ∩ S has finite sums of moduli at most η",
			"∀T:set(A). finite(T) ∧ T ⊆ S ⇒ Σ_{a∈T} |«cut»(a)| ≤ η",
			Derive(func(b *Argument) {
				T := b.FixAs[Set[A]]("T")
				inS := b.Assume()
				pointwise := b.Have(
					"termwise the cut modulus is |f| off F",
					"∀a:A. a ∈ T ⇒ |«cut»(a)| = COND(a ∉ F, |f(a)|, &0)",
					Derive(func(c *Argument) {
						c.FixAs[A]("a")
						inT := c.Assume()
						c.Cases(c.TermAs[Bool]("a ∈ F"))
						c.When(
							"on F the term is cut",
							func(d *Argument, inF Fact) {
								d.Show(
									"both are 0",
									ByArith(
										d.Have(
											"a lies in F ∩ S",
											"a ∈ F ∩ S",
											BySets(inF, inT, inS)),
										inF))
							})
						c.Otherwise(
							"off F the term is kept",
							func(d *Argument, offF Fact) {
								d.Show(
									"both are |f(a)|",
									ByArith(
										d.Have(
											"a is not in F ∩ S",
											"a ∉ F ∩ S",
											BySets(offF)),
										offF))
							})
					}))
				restricted := b.TermAs[Set[A]]("{a:A | a ∈ T ∧ a ∉ F}")
				same := b.Have(
					"the sum over T is the sum of |f| over the indices of T off F",
					"Σ_{a∈T} |«cut»(a)| = Σ_{a∈{a:A | a ∈ T ∧ a ∉ F}} |f(a)|",
					By(
						pointwise,
						real_sum.Congruence.At(
							T,
							b.TermAs[Fun[A, Real]]("λa:A. |«cut»(a)|"),
							b.TermAs[Fun[A, Real]]("λa:A. COND(a ∉ F, |f(a)|, &0)")),
						real_sum.Restrict.At(
							T, b.TermAs[Fun[A, Bool]]("λa:A. a ∉ F"), b.TermAs[Fun[A, Real]]("λa:A. |f(a)|"))))
				outside := b.Have(
					"those indices form a finite set outside F",
					"finite({a:A | a ∈ T ∧ a ∉ F}) ∧ {a:A | a ∈ T ∧ a ∉ F} ⊆ S ∖ F",
					BySets(inS, finite_set.FiniteRestrict.At(T, b.TermAs[Fun[A, Bool]]("λa:A. a ∉ F"))))
				b.Show(
					"so the sum is at most η",
					ByArith(GroupPremises(outside, small.At(restricted)), same))
			}))
		absolutely := a.Conjuncts(
			GroupPremises(bounded, SumAbsolute.At(S, cut, η)),
			"the cut family sums",
			"to at most η in modulus")
		finitePart := a.Have(
			"F ∩ S is a finite part of S",
			"finite(F ∩ S) ∧ F ∩ S ⊆ S",
			BySets(finite, finite_set.FiniteInter.At(F, S)))
		keptSum := a.Have(
			"the family kept on F ∩ S sums to the finite sum",
			"unordered_complex_sums(S, «kept», module_sum(complex_add, &0, F ∩ S, f))",
			By(
				finitePart,
				FiniteSum.At(S, part, kept),
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[Complex]]("complex_add"), a.TermAs[Complex]("&0"), part, kept, f)))
		together := a.Have(
			"the two families add up to f",
			"∀a:A. a ∈ S ⇒ «cut»(a) + «kept»(a) = f(a)",
			Derive(func(b *Argument) {
				b.FixAs[A]("a")
				b.Assume()
				b.Cases(b.TermAs[Bool]("a ∈ F ∩ S"))
				b.When(
					"on F ∩ S",
					func(c *Argument, inside Fact) {
						c.Show(
							"0 + f(a)",
							ByArith(inside))
					})
				b.Otherwise(
					"off F ∩ S",
					func(c *Argument, outside Fact) {
						c.Show(
							"f(a) + 0",
							ByArith(outside))
					})
			}))
		whole := a.Have(
			"so f sums to the sum of the two sums",
			"unordered_complex_sums(S, "+
				"    f, "+
				"    unordered_complex_sum(S, «cut») + module_sum(complex_add, &0, F ∩ S, f))",
			By(
				absolutely[0],
				keptSum,
				together,
				SumLinear.At(S, cut, kept, a.TermAs[Complex]("&1"), cutSum, finiteSum),
				SumsEqOn.At(
					S,
					a.TermAs[Fun[A, Complex]]("λa:A. «cut»(a) + «kept»(a)"),
					f,
					a.TermAs[Complex]("unordered_complex_sum(S, «cut») + module_sum(complex_add, &0, F ∩ S, f)"))))
		a.Show(
			"its sum differs from the finite sum by the sum of the cut family",
			ByArith(
				whole,
				absolutely[1],
				SumIsLimit.At(
					S,
					f,
					a.TermAs[Complex]("unordered_complex_sum(S, «cut») + module_sum(complex_add, &0, F ∩ S, f)"))))
	}),
})}

// SumAlongEnumeration — when a sequence e runs through J, the finite sums of
// a family over the parts of J that e enumerates first converge to its
// unordered sum z: some finite F₀ ⊆ J brings every finite sum between F₀
// and J within ε of z, each index of F₀ is enumerated by some time, and from
// the last of those times on every initial part is such a finite sum.
var SumAlongEnumeration = sumAlongEnumerationThm{family.Add(registry.ProofEntry{
	Name: "SumAlongEnumeration",
	Key:  "prop_99312297e5bc9dbc",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀e:(num → I). ∀a:(I → complex). ∀z:complex.",
		Hypotheses: []string{
			"J ⊆ image(e, 𝕌)",
			"unordered_complex_sums(J, a, z)",
		},
		Conclusion: "(λk:num. |module_sum(complex_add, complex_of_real(&0), «initial»(k), a) - z|) ⟶ &0",
		Abbrev: Abbrev{
			{Name: "initial", Text: "λk:num. {i:I | i ∈ J ∧ ∃m:num. m < k ∧ e(m) = i}"},
		},
	}, func(
		arg *Argument,
		J *Expr[Set[I]],
		e *Arrow[Nat, I],
		a *Arrow[I, Complex],
		z *Expr[Complex],
		enumerated, sums Fact,
	) {
		initial := arg.TermAs[Fun2[Nat, I, Bool]]("«initial»")
		arg.Show(
			"the sums over the parts of J that e enumerates first converge to z",
			Unfold(real_sequences.RealConvergesToDef),
			Derive(func(b *Argument) {
				b.FixAs[Real]("ε")
				positive := b.Assume()
				F0, controls := b.ObtainAs[Set[I]](
					"a finite F₀ in J controls the sums to within ε",
					"∃F₀:set(I). "+
						"    finite(F₀) ∧ "+
						"    F₀ ⊆ J ∧ "+
						"    (∀G:set(I). "+
						"        finite(G) ∧ F₀ ⊆ G ∧ G ⊆ J ⇒ "+
						"        |module_sum(complex_add, complex_of_real(&0), G, a) - z| < ε)",
					By(positive, sums, SumsDef))
				control := b.Conjuncts(
					controls,
					"F₀ is finite",
					"F₀ lies in J",
					"every finite G between F₀ and J has its sum within ε of z")
				increasing := b.Have(
					"the initial parts increase with k",
					"∀i j:num. i ≤ j ⇒ «initial»(i) ⊆ «initial»(j)",
					BySets(nat_order.LessThanLessEqTrans))
				reached := b.Have(
					"each index of F₀ lies in some initial part",
					"∀x:I. x ∈ F₀ ⇒ ∃n:num. x ∈ «initial»(n)",
					Derive(func(c *Argument) {
						c.FixAs[I]("x")
						inF0 := c.Assume()
						_, enumerates := c.ObtainAs[Nat](
							"e enumerates x at some m",
							"∃m:num. x = e(m)",
							BySets(inF0, control[1], enumerated))
						c.Take(c.Term("m + 1"))
						c.Show(
							"x lies in the initial part of length m + 1",
							BySets(
								c.Have(
									"m comes before m + 1",
									"m < m + 1",
									ByArith()),
								enumerates,
								inF0,
								control[1]))
					}))
				N, eventually := b.ObtainAs[Nat](
					"from some N on, every initial part contains F₀",
					"∃N:num. ∀n:num. N ≤ n ⇒ F₀ ⊆ «initial»(n)",
					By(control[0], reached, increasing, finite_set.FiniteSubsetIncreasingUnion.At(initial, F0)))
				b.Take(N)
				n := b.FixAs[Nat]("n")
				late := b.Assume()
				b.Show(
					"so from N on each initial part is a finite G between F₀ and J",
					ByArith(
						b.Have(
							"the initial part of length n is a finite part of J",
							"finite(«initial»(n)) ∧ «initial»(n) ⊆ J",
							SplitConj(
								Case(
									"it lies in the image of the first n indices, a finite set",
									By(
										b.Have(
											"the initial part lies in that image",
											"«initial»(n) ⊆ image(e, {m:num | m < n})",
											BySets()),
										finite_set.FiniteSubset.At(
											b.TermAs[Set[I]]("«initial»(n)"),
											b.TermAs[Set[I]]("image(e, {m:num | m < n})")),
										finite_set.FiniteImage.At(e, b.TermAs[Set[Nat]]("{m:num | m < n}")),
										num_segment.FiniteBelowStrict.At(n))),
								Case(
									"it lies in J",
									BySets()))),
						control[2].At(b.TermAs[Set[I]]("«initial»(n)")),
						eventually.At(n),
						late))
			}))
	}),
})}
