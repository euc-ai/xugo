// truncation_bound.go — the values of the truncations of a context at a radius are bounded above: a
// nonzero coefficient of the tensor with rear taps comes from one assignment and one choice of
// labels of its truncated body, where the decay bounds its ν; the weights over the choices of
// labels add up to at most a product of geometric bounds, one per leg; so the soft bound gives one
// bound at every level.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// WordProductCoeff — a nonzero coefficient of a tensor G times a basis tensor sits at a choice of
// labels pairing a choice of G's labels with the word, and it is G's coefficient at that choice:
// the basis tensor's coefficient is one at its word and zero at every other choice.
var WordProductCoeff = wordProductCoeffThm{family.Add(registry.ProofEntry{
	Name: "WordProductCoeff",
	Key:  "prop_b663d6f755be48cc",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀J:set(B). " +
			"∀G:site_tensor(A, B). " +
			"∀L:(B → set(num → num)). " +
			"∀w z:(B → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"site_tensor_on(field_ring(K), J, G)",
			"«product».coeff(z) ≠ K.zero",
		},
		Conclusion: "z = (λs:B. label_pair(λk:num. z(s, 2 * k), w(s))) ∧ " +
			"«product».coeff(z) = G.coeff(«first»)",
		Abbrev: Abbrev{
			{Name: "product", Text: "site_product(field_ring(K), G, site_word(field_ring(K), L, w))"},
			{Name: "first", Text: "λs:B. λk:num. z(s, 2 * k)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		J *Expr[Set[B]],
		G *Expr[SiteTensor[A, B]],
		L *Arrow[B, Set[Fun[Nat, Nat]]],
		w, z *Arrow2[B, Nat, Nat],
		isField, on, nonzero Fact,
	) {
		ring := field.RingOn.Read(isField)
		inCarrier := At(site_tensor.OnCoeffIn.Read(ring), J, G, a.TermAs[Fun2[B, Nat, Nat]]("«first»"))
		unfolded := a.Have(
			"z pairs labels of G and L at each site, and the coefficient there "+
				"is G's at the first labels times the basis tensor's at the second",
			"(∀s:B. ∃u v:num → num. u ∈ G.labels(s) ∧ v ∈ L(s) ∧ z(s) = label_pair(u, v)) ∧ "+
				"G.coeff(«first») * COND((λs:B. λk:num. z(s, 2 * k + 1)) = w, K.one, K.zero) ≠ K.zero",
			By(a.Simplified(
				nonzero,
				Fwd(site_tensor.SiteProductDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(site_tensor.SiteLabelsDef))))
		atWord := a.Have(
			"so the second labels are the word, and G's coefficient at the first is not zero",
			"(λs:B. λk:num. z(s, 2 * k + 1)) = w ∧ G.coeff(«first») ≠ K.zero",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("(λs:B. λk:num. z(s, 2 * k + 1)) = w"))
				b.When(
					"at the word the basis coefficient is one",
					func(c *Argument, word Fact) {
						c.Show(
							"and G's coefficient times one is G's",
							ByArith(ring, word, unfolded, on, inCarrier))
					})
				b.Otherwise(
					"elsewhere it is zero",
					func(c *Argument, other Fact) {
						c.Show(
							"and the product would vanish",
							ByArith(ring, other, unfolded, on, inCarrier))
					})
			}))
		value := a.Have(
			"so the product's coefficient at z is G's at the first labels",
			"«product».coeff(z) = G.coeff(«first»)",
			Simp(
				Fwd(site_tensor.SiteProductDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(site_tensor.SiteLabelsDef)),
			ByArith(ring, unfolded, atWord, on, inCarrier))
		paired := a.Have(
			"at each site z is the pair of its first labels and the word",
			"∀s:B. z(s) = label_pair(λk:num. z(s, 2 * k), w(s))",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				member := b.Have(
					"z(s) pairs a label of G with a label of L",
					"z(s) ∈ {label_pair(u, v):num → num | u:num → num, v:num → num | u ∈ G.labels(s) ∧ v ∈ L(s)}",
					BySets(unfolded))
				b.Show(
					"so it pairs its even places with its odd ones, which are the word's",
					By(
						member,
						atWord,
						At(
							site_tensor.PairLabelProjections,
							b.TermAs[Set[Fun[Nat, Nat]]]("G.labels(s)"),
							b.TermAs[Set[Fun[Nat, Nat]]]("L(s)"),
							b.TermAs[Fun[Nat, Nat]]("z(s)"))))
			}))
		a.Show(
			"z is the pair of its first labels and the word, at a coefficient of G",
			By(paired, value))
	}),
})}

// GroupedWordProductCoeff — a nonzero coefficient of a tensor on numbered legs, grouped at sites
// and multiplied by a basis tensor, sits at the pair of a packed choice t of the tensor's labels
// with the word, and it is the tensor's coefficient at t; t reads the label of the leg i off the
// even places of the label at the leg's site.
var GroupedWordProductCoeff = groupedWordProductCoeffThm{family.Add(registry.ProofEntry{
	Name: "GroupedWordProductCoeff",
	Key:  "prop_da08a204abd9199f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀J:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀v:(num → B). " +
			"∀L:(B → set(num → num)). " +
			"∀w z:(B → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"site_tensor_on(field_ring(K), J, T)",
			"«product».coeff(z) ≠ K.zero",
		},
		Conclusion: "z = " +
			"(λs:B. label_pair(label_pack(λi:num. COND(v(i) = s, «unpacked»(i), λk:num. 0)), w(s))) ∧ " +
			"T.coeff(«unpacked») ≠ K.zero ∧ " +
			"«product».coeff(z) = T.coeff(«unpacked»)",
		Abbrev: Abbrev{
			{Name: "product", Text: "site_product(field_ring(K), " +
				"    site_group(field_ring(K), T, v), " +
				"    site_word(field_ring(K), L, w))"},
			{Name: "unpacked", Text: "λi:num. λj:num. z(v(i), 2 * num_pair(i, j))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		J *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		v *Arrow[Nat, B],
		L *Arrow[B, Set[Fun[Nat, Nat]]],
		w, z *Arrow2[B, Nat, Nat],
		isField, on, nonzero Fact,
	) {
		ring := field.RingOn.Read(isField)
		grouped := a.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), T, v)")
		first := a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. z(s, 2 * k)")
		groupedOn := a.Have(
			"the grouped tensor is a tensor on the sites of the legs",
			"site_tensor_on(field_ring(K), image(v, J), site_group(field_ring(K), T, v))",
			By(on, At(index_placement.GroupOn.Read(ring), J, T, v)))
		word := a.Have(
			"z pairs its first labels with the word, at the grouped tensor's coefficient there",
			"z = (λs:B. label_pair(λk:num. z(s, 2 * k), w(s))) ∧ "+
				"«product».coeff(z) = site_group(field_ring(K), T, v).coeff(λs:B. λk:num. z(s, 2 * k))",
			By(
				isField,
				nonzero,
				groupedOn,
				At(WordProductCoeff, K, a.TermAs[Set[B]]("image(v, J)"), grouped, L, w, z)))
		packed := a.Have(
			"the first labels pack the choice t they unpack to, at T's coefficient at t",
			"(λs:B. λk:num. z(s, 2 * k)) = "+
				"(λb:B. label_pack(λi:num. COND(v(i) = b, «unpacked»(i), λk:num. 0))) ∧ "+
				"site_group(field_ring(K), T, v).coeff(λs:B. λk:num. z(s, 2 * k)) = T.coeff(«unpacked»)",
			By(
				nonzero,
				word,
				At(index_placement.GroupCoeffUnpacked, a.TermAs[RingOps[A]]("field_ring(K)"), T, v, first)))
		a.Show(
			"so z pairs the pack of t with the word, at T's coefficient at t",
			By(nonzero, word, packed))
	}),
})}

// ConeBackedCoefficient — a nonzero coefficient of the tensor with rear taps of a truncated
// context comes from one assignment x and one choice t of labels of the truncated body at x: it
// sits at the pair, at each site, of the pack of t's labels of the legs placed there with x's
// rear word, and it is the body's coefficient at t. The tensor is the sum over the assignments of
// the grouped truncated bodies times the basis tensors of their rear words; a nonzero sum has a
// nonzero term, which sits at such a pair; and no other assignment contributes there, since its
// body would be nonzero at the same t, which the separating taps read as the same assignment.
var ConeBackedCoefficient = coneBackedCoefficientThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedCoefficient",
	Key:  "prop_e7aba3ade5ebb123",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀r:real. " +
			"∀n:num. " +
			"∀z:((num → real) → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"«backed».coeff(z) ≠ K.zero",
		},
		Conclusion: "∃x:(num → num). ∃t:(num → num → num). " +
			"    x ∈ cone_assignments(C) ∧ " +
			"    t ∈ indexed_functions({j:num | j < C.legs}, λj:num. λk:num. 0, «truncated»(n, x).labels) ∧ " +
			"    «truncated»(n, x).coeff(t) ≠ K.zero ∧ " +
			"    z = «tap»(x, t) ∧ " +
			"    «backed».coeff(z) = «truncated»(n, x).coeff(t)",
		Abbrev: Abbrev{
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, x, s))"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), «truncated»(n, x), C.site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(C, r, x)))"},
			{Name: "unpacked", Text: "λi:num. λj:num. z(C.site(i), 2 * num_pair(i, j))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		n *Expr[Nat],
		z *Arrow2[Fun[Nat, Real], Nat, Nat],
		isField, context, nonzero Fact,
	) {
		ring := field.RingOn.Read(isField)
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < C.legs}")
		unpacked := a.TermAs[Fun2[Nat, Nat, Nat]]("«unpacked»")
		sites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")
		words := a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«word»")
		atZ := a.TermAs[Fun[Fun[Nat, Nat], A]]("λx:(num → num). «term»(x).coeff(z)")
		sum := a.Have(
			"the tensor with rear taps of the truncation is the sum over the assignments of their terms",
			"«backed» = site_family_sum(field_ring(K), cone_assignments(C), «term»)",
			By(At(ConeBackedTruncation, K, C, n, r)))
		coefficient := a.Have(
			"so its coefficient at z is the sum of theirs",
			"«backed».coeff(z) = "+
				"module_sum(field_ring(K).add, "+
				"    field_ring(K).zero, "+
				"    cone_assignments(C), "+
				"    λx:(num → num). «term»(x).coeff(z))",
			sum.Rw(),
			Simp(Fwd(tensor_family.SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
			Refl())
		onLegs := a.Have(
			"at every assignment the truncated body is a tensor on the legs",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x))",
			},
			By(context, cone_context.ConeTruncateOnLegs))
		finiteAssignments := a.Have(
			"there are finitely many assignments",
			"finite(cone_assignments(C))",
			By(context, At(cone_context.ConeAssignmentsFinite, K, ν, C)))
		x, contributes := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment x whose term is nonzero at z, the sum not being zero",
			"∃x:(num → num). x ∈ cone_assignments(C) ∧ «term»(x).coeff(z) ≠ K.zero",
			By(
				finiteAssignments,
				nonzero,
				coefficient,
				At(finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(ring)), assignments, atZ)))
		atX := a.Have(
			"so z pairs the pack of the choice t it unpacks to with "+
				"x's rear word, at the truncated body's coefficient at t",
			"z = «tap»(x, «unpacked») ∧ "+
				"«truncated»(n, x).coeff(«unpacked») ≠ K.zero ∧ "+
				"«term»(x).coeff(z) = «truncated»(n, x).coeff(«unpacked»)",
			By(
				isField,
				onLegs.At(x),
				contributes,
				At(
					GroupedWordProductCoeff,
					K,
					legs,
					a.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
					sites,
					words,
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("cone_rear_word(C, r, x)"),
					z)))
		alone := a.Have(
			"no other assignment contributes at z: its body would "+
				"be nonzero at t too, with the same labels at the taps",
			"∀y:(num → num). y ∈ cone_assignments(C) ∧ «term»(y).coeff(z) ≠ K.zero ⇒ y = x",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]("y")
				other := b.Assume()
				atY := b.Have(
					"the truncated body at y is nonzero at t",
					"«truncated»(n, y).coeff(«unpacked») ≠ K.zero",
					By(
						isField,
						onLegs.At(y),
						other,
						At(
							GroupedWordProductCoeff,
							K,
							legs,
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, y)"),
							sites,
							words,
							b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("cone_rear_word(C, r, y)"),
							z)))
				b.Show(
					"and the taps tell the two assignments apart, both bodies being nonzero at t",
					By(
						atY,
						atX,
						contributes,
						other,
						context,
						At(cone_context.ConeTapsSeparate, K, ν, C, n, y, x, unpacked)))
			}))
		values := a.Have(
			"every term lies in K at z, and the terms other than x's vanish there",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«term»(y).coeff(z) ∈ K.carrier ∧ (y ≠ x ⇒ «term»(y).coeff(z) = K.zero)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]("y")
				isAssignment := b.Assume()
				b.Cases(b.TermAs[Bool]("y = x"))
				b.When(
					"at x the term is the body's coefficient at t",
					func(c *Argument, same Fact) {
						c.Do(same.Rw())
						c.Show(
							"which lies in K",
							By(
								onLegs.At(x),
								contributes,
								atX,
								At(
									site_tensor.OnCoeffIn.Read(ring),
									legs,
									c.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
									unpacked)))
					})
				b.Otherwise(
					"at any other assignment the term vanishes at z",
					func(c *Argument, apart Fact) {
						c.Show(
							"and zero lies in K",
							By(apart, alone.At(y), isAssignment, comm_ring.ZeroIn.Read(ring)))
					})
			}))
		single := a.Have(
			"so the sum reads x's term at z, the only one not zero there",
			"«backed».coeff(z) = «term»(x).coeff(z)",
			sum.Rw(),
			By(
				finiteAssignments,
				values,
				contributes,
				field.FieldRingDef,
				module_record.RingCarrierDef,
				module_record.RingZeroDef,
				Read(tensor_family.SiteFamilySumOneTerm, ring).At(
					assignments,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»"),
					x,
					z)))
		choice := a.Have(
			"t is a choice of the labels of the truncated body at x, its coefficient there not being zero",
			"«unpacked» ∈ indexed_functions({j:num | j < C.legs}, λj:num. λk:num. 0, «truncated»(n, x).labels)",
			By(
				onLegs.At(x),
				contributes,
				atX,
				At(
					site_tensor.OnOffChoiceZero, F, legs, a.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"), unpacked)))
		a.Take(x)
		a.Take(unpacked)
		a.Show(
			"x and t, at the body's coefficient at t",
			By(single, contributes, choice, atX))
	}),
})}

// NumberLabelsGeometric — over labels of numbers below n, the weights exp(−a·i) at the number
// i of each label add up to at most 1/(1 − exp(−a)), for a > 0: each label is the label of its
// number, so the sum is covered by the geometric sum of exp(−a)^i over 0 .. n, which
// (1 − exp(−a)) multiplies to 1 − exp(−a)^(n + 1).
var NumberLabelsGeometric = numberLabelsGeometricThm{family.Add(registry.ProofEntry{
	Name: "NumberLabelsGeometric",
	Key:  "prop_386fae1a08f60cf1",
	Build: family.Theorem(Statement{
		Binders:    "∀a:real. ∀n:num. ∀L:set(num → num).",
		Hypotheses: []string{"&0 < a"},
		Conclusion: "Σ_{u∈L ∩ number_labels(n)} exp(-a * &u(0)) ≤ &1 / (&1 - exp(-a))",
	}, func(arg *Argument, a *Expr[Real], n *Expr[Nat], L *Expr[Set[Fun[Nat, Nat]]], positive Fact) {
		labels := arg.TermAs[Set[Fun[Nat, Nat]]]("L ∩ number_labels(n)")
		ratio := arg.TermAs[Real]("exp(-a)")
		finite := arg.Have(
			"the labels in L of the numbers below n are finitely many",
			"finite(L ∩ number_labels(n))",
			BySets(
				site_tensor.NumberLabelsCard.At(n),
				At(finite_set.FiniteSubset, labels, arg.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)"))))
		covered := arg.Have(
			"each such label is the label of its number i, at most n, where its weight is exp(−a)^i",
			Statement{
				Binders: "∀u:num → num.",
				Hypotheses: []string{
					"u ∈ L ∩ number_labels(n)",
				},
				Conclusion: "∃k:num. k ∈ 0 .. n ∧ number_label(k) = u ∧ exp(-a * &u(0)) ≤ exp(-a) ^ k",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("u")
				member := b.Assume()
				i, number := b.ObtainAs[Nat](
					"the number i of the label",
					"∃i:num. i < n ∧ u = number_label(i)",
					BySets(member))
				b.Take(i)
				b.Show(
					"i is at most n, and the label's first place is i",
					ByArith(number, site_tensor.NumberLabelDef, real_exp_log.ExpNatMul.At(i, b.TermAs[Real]("-a"))))
			}))
		nonnegative := arg.Have(
			"the powers of exp(−a) are nonnegative",
			"∀k:num. k ∈ 0 .. n ⇒ &0 ≤ exp(-a) ^ k",
			ByArith(real_exp_log.ExpPositive.At(arg.TermAs[Real]("-a")), real_pow.PowNonneg))
		dominated := arg.Have(
			"so the sum is at most the geometric sum over 0 .. n",
			"Σ_{u∈L ∩ number_labels(n)} exp(-a * &u(0)) ≤ Σ_{k∈0 .. n} exp(-a) ^ k",
			By(
				finite,
				covered,
				nonnegative,
				num_segment.Finite.At(arg.TermAs[Nat]("0"), n),
				At(
					real_sum.Covered,
					labels,
					arg.TermAs[Set[Nat]]("0 .. n"),
					arg.TermAs[Fun[Nat, Fun[Nat, Nat]]]("number_label"),
					arg.TermAs[Fun[Fun[Nat, Nat], Real]]("λu:num → num. exp(-a * &u(0))"),
					arg.TermAs[Fun[Nat, Real]]("λk:num. exp(-a) ^ k"))))
		arg.Show(
			"(1 − q) times the geometric sum is 1 − q^(n + 1), at most 1, with 0 < q = exp(−a) < 1",
			ByArith(
				dominated,
				positive,
				real_series.GeometricPartialSum.At(ratio, n),
				real_pow.PowNonneg.At(ratio, arg.TermAs[Nat]("n + 1")),
				real_exp_log.ExpPositive.At(arg.TermAs[Real]("-a")),
				real_exp_log.ExpLessIff.At(arg.TermAs[Real]("-a"), arg.TermAs[Real]("&0")),
				real_exp_log.ExpZero))
	}),
})}

// LegSumsBound — over the choices of labels of m legs, each leg with infinitely many labels cut
// to the labels of the numbers below n, the weights exp(−a·Σ i_j), i_j the number at the infinite
// leg j, add up to at most the product over the legs of the number of labels of a finite leg and
// 1/(1 − exp(−a)) for an infinite one, for a > 0 and whatever n: the weight of a choice is the
// product of its legs' weights, so the sum is the product of the legs' sums, each at most its
// bound.
var LegSumsBound = legSumsBoundThm{family.Add(registry.ProofEntry{
	Name: "LegSumsBound",
	Key:  "prop_543440f07248e83a",
	Build: family.Theorem(Statement{
		Binders:    "∀L:(num → set(num → num)). ∀m n:num. ∀a:real.",
		Hypotheses: []string{"&0 < a"},
		Conclusion: "Σ_{t∈«choices»} exp(-a * Σ_{j<m} COND(finite(L(j)), &0, &t(j, 0))) ≤ " +
			"Π_{j<m} COND(finite(L(j)), &card(L(j)), &1 / (&1 - exp(-a)))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λj:num. COND(finite(L(j)), L(j), L(j) ∩ number_labels(n))"},
			{Name: "choices", Text: "indexed_functions({j:num | j < m}, λj:num. λk:num. 0, «cut»)"},
		},
	}, func(
		arg *Argument,
		L *Arrow[Nat, Set[Fun[Nat, Nat]]],
		m, n *Expr[Nat],
		a *Expr[Real],
		positive Fact,
	) {
		legs := arg.TermAs[Set[Nat]]("{j:num | j < m}")
		choices := arg.TermAs[Set[Fun2[Nat, Nat, Nat]]]("«choices»")
		numberLabels := arg.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)")
		finiteCut := arg.Have(
			"there are finitely many legs, each with finitely many labels once cut",
			"finite({j:num | j < m}) ∧ (∀j:num. j ∈ {j:num | j < m} ⇒ finite(«cut»(j)))",
			SplitConjAll(
				Case(
					"finitely many legs",
					By(num_segment.FiniteBelowStrict.At(m))),
				Case(
					"a leg keeps finitely many labels",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Assume()
						b.Cases(b.TermAs[Bool]("finite(L(j))"))
						b.When(
							"a finite leg keeps its labels",
							func(c *Argument, finite Fact) {
								c.Show(
									"which are finitely many",
									By(finite))
							})
						b.Otherwise(
							"an infinite leg keeps those of the numbers below n",
							func(c *Argument, infinite Fact) {
								few := c.Have(
									"which are finitely many",
									"finite(L(j) ∩ number_labels(n))",
									BySets(
										site_tensor.NumberLabelsCard.At(n),
										At(finite_set.FiniteSubset, c.TermAs[Set[Fun[Nat, Nat]]]("L(j) ∩ number_labels(n)"), numberLabels)))
								c.Show(
									"so the cut leg has finitely many labels",
									By(few, infinite))
							})
					}))))
		products := arg.Have(
			"the weight of a choice is the product of the weights of its legs",
			"∀t:num → num → num. "+
				"    exp(-a * Σ_{j<m} COND(finite(L(j)), &0, &t(j, 0))) = "+
				"    Π_{j<m} exp(-a * COND(finite(L(j)), &0, &t(j)(0)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				b.Show(
					"a times a sum is the sum of a times the terms, and exp takes a finite sum to a product",
					By(
						finiteCut,
						At(
							real_sum.ScalarLeft,
							b.TermAs[Real]("-a"),
							b.TermAs[Fun[Nat, Real]]("λj:num. COND(finite(L(j)), &0, &t(j, 0))"),
							legs),
						At(
							real_exp_log.ProductExp,
							legs,
							b.TermAs[Fun[Nat, Real]]("λj:num. -a * COND(finite(L(j)), &0, &t(j, 0))"))))
			}))
		reweighted := arg.Have(
			"so the sum over the choices is the sum of the products",
			"Σ_{t∈«choices»} exp(-a * Σ_{j<m} COND(finite(L(j)), &0, &t(j, 0))) = "+
				"Σ_{t∈«choices»} Π_{j<m} exp(-a * COND(finite(L(j)), &0, &t(j)(0)))",
			By(
				products,
				At(
					real_sum.Congruence,
					choices,
					arg.TermAs[Fun[Fun2[Nat, Nat, Nat], Real]](
						"λt:num → num → num. exp(-a * Σ_{j<m} COND(finite(L(j)), &0, &t(j, 0)))"),
					arg.TermAs[Fun[Fun2[Nat, Nat, Nat], Real]](
						"λt:num → num → num. Π_{j<m} exp(-a * COND(finite(L(j)), &0, &t(j)(0)))"))))
		factored := arg.Have(
			"which is the product over the legs of the sums over their labels",
			"Σ_{t∈«choices»} exp(-a * Σ_{j<m} COND(finite(L(j)), &0, &t(j, 0))) = "+
				"Π_{j<m} Σ_{u∈«cut»(j)} exp(-a * COND(finite(L(j)), &0, &u(0)))",
			By(
				reweighted,
				finiteCut,
				At(
					real_product.IndexedProductsSum,
					legs,
					arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«cut»"),
					arg.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. λk:num. 0"),
					arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]](
						"λj:num. λu:num → num. exp(-a * COND(finite(L(j)), &0, &u(0)))"))))
		factors := arg.Have(
			"each leg's sum is nonnegative and at most its bound",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ {j:num | j < m}",
				},
				Conclusion: "&0 ≤ Σ_{u∈«cut»(j)} exp(-a * COND(finite(L(j)), &0, &u(0))) ∧ " +
					"Σ_{u∈«cut»(j)} exp(-a * COND(finite(L(j)), &0, &u(0))) ≤ " +
					"COND(finite(L(j)), &card(L(j)), &1 / (&1 - exp(-a)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				b.Cases(b.TermAs[Bool]("finite(L(j))"))
				b.When(
					"a finite leg's weights are one",
					func(c *Argument, finite Fact) {
						count := c.Have(
							"so its sum counts its labels",
							"Σ_{u∈«cut»(j)} exp(-a * COND(finite(L(j)), &0, &u(0))) = &card(L(j))",
							By(
								finite,
								At(real_sum.CardAsSum, c.TermAs[Set[Fun[Nat, Nat]]]("L(j)")),
								real_exp_log.ExpZero,
								real_ring.MulRightZero))
						c.Show(
							"which is its bound",
							ByArith(finite, count))
					})
				b.Otherwise(
					"an infinite leg keeps the labels of the numbers below n",
					func(c *Argument, infinite Fact) {
						labels := c.TermAs[Set[Fun[Nat, Nat]]]("L(j) ∩ number_labels(n)")
						weight := c.TermAs[Fun[Fun[Nat, Nat], Real]]("λu:num → num. exp(-a * &u(0))")
						cut := c.Have(
							"its weights are exp(−a·i) at the label of i",
							"Σ_{u∈«cut»(j)} exp(-a * COND(finite(L(j)), &0, &u(0))) = "+
								"Σ_{u∈L(j) ∩ number_labels(n)} exp(-a * &u(0))",
							By(infinite))
						weights := c.Have(
							"which are positive",
							"∀u:num → num. u ∈ L(j) ∩ number_labels(n) ⇒ &0 ≤ exp(-a * &u(0))",
							ByArith(real_exp_log.ExpPositive))
						geometric := c.Have(
							"so its sum is nonnegative and at most 1/(1 − exp(−a))",
							"&0 ≤ Σ_{u∈L(j) ∩ number_labels(n)} exp(-a * &u(0)) ∧ "+
								"Σ_{u∈L(j) ∩ number_labels(n)} exp(-a * &u(0)) ≤ &1 / (&1 - exp(-a))",
							By(
								weights,
								positive,
								At(NumberLabelsGeometric, a, n, c.TermAs[Set[Fun[Nat, Nat]]]("L(j)")),
								At(real_sum.Nonneg, labels, weight)))
						c.Show(
							"which is its bound",
							ByArith(infinite, cut, geometric))
					})
			}))
		arg.Show(
			"so the sum is at most the product of the bounds",
			By(
				factors,
				factored,
				finiteCut,
				At(
					real_product.RealProductMonotone,
					legs,
					arg.TermAs[Fun[Nat, Real]]("λj:num. Σ_{u∈«cut»(j)} exp(-a * COND(finite(L(j)), &0, &u(0)))"),
					arg.TermAs[Fun[Nat, Real]]("λj:num. COND(finite(L(j)), &card(L(j)), &1 / (&1 - exp(-a)))"))))
	}),
})}

// ConeBackedCoefficientsBelow — under the decay of a context at a rate e ≥ 0 from the bound M,
// every nonzero coefficient of the tensor with rear taps of a truncation has ν at most M: it is
// the coefficient of a body at an assignment and a choice of labels, where ν is at most M less e
// times the indices of the choice on the infinite legs, none of them negative.
var ConeBackedCoefficientsBelow = coneBackedCoefficientsBelowThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedCoefficientsBelow",
	Key:  "prop_e6d0dba1cc8fff30",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀r e M:real. " +
			"∀n:num. " +
			"∀z:((num → real) → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"&0 ≤ e",
			"∀y:(num → num). ∀t:(num → num → num). " +
				"    y ∈ cone_assignments(C) ∧ C.body(y).coeff(t) ≠ K.zero ⇒ " +
				"    ν(C.body(y).coeff(t)) ≤ M - e * Σ_{j<C.legs} COND(finite(C.body(y).labels(j)), &0, &t(j, 0))",
			"«backed».coeff(z) ≠ K.zero",
		},
		Conclusion: "ν(«backed».coeff(z)) ≤ M",
		Abbrev: Abbrev{
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r, e, M *Expr[Real],
		n *Expr[Nat],
		z *Arrow2[Fun[Nat, Real], Nat, Nat],
		isField, context, eNonneg, decay, nonzero Fact,
	) {
		y, t, found := a.Obtain2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
			"the assignment y and the choice t of the truncated body's labels the coefficient comes from",
			"∃y:num → num. ∃t:num → num → num. "+
				"    y ∈ cone_assignments(C) ∧ "+
				"    t ∈ indexed_functions({j:num | j < C.legs}, λj:num. λk:num. 0, «truncated»(n, y).labels) ∧ "+
				"    «truncated»(n, y).coeff(t) ≠ K.zero ∧ "+
				"    z = "+
				"    (λs:(num → real). "+
				"        label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), "+
				"            cone_rear_word(C, r, y, s))) ∧ "+
				"    «backed».coeff(z) = «truncated»(n, y).coeff(t)",
			By(isField, context, nonzero, At(ConeBackedCoefficient, K, ν, C, r, n, z)))
		parts := a.Conjuncts(
			found,
			"y is an assignment",
			"t is a choice of the truncated body's labels",
			"the truncated body is not zero at t",
			"z is the tap of y and t",
			"the coefficient at z is the truncated body's at t")
		kept := a.Have(
			"where the truncation is not zero it keeps the body's coefficient",
			"«truncated»(n, y).coeff(t) = C.body(y).coeff(t) ∧ C.body(y).coeff(t) ≠ K.zero",
			By(
				parts[2],
				At(
					tensor_family.SiteTruncateCoeff,
					a.TermAs[RingOps[A]]("field_ring(K)"),
					n,
					a.TermAs[SiteTensor[A, Nat]]("C.body(y)"),
					t)))
		decayed := a.Have(
			"so ν at z is at most M less e times the indices of t on the infinite legs",
			"ν(«backed».coeff(z)) ≤ M - e * Σ_{j<C.legs} COND(finite(C.body(y).labels(j)), &0, &t(j, 0))",
			By(decay.At(y, t), parts[0], parts[4], kept))
		indices := a.Have(
			"which add up to a nonnegative sum",
			"&0 ≤ Σ_{j<C.legs} COND(finite(C.body(y).labels(j)), &0, &t(j, 0))",
			ByArith(real_sum.Nonneg))
		a.Show(
			"e being nonnegative, ν at z is at most M",
			ByArith(decayed, indices, eNonneg))
	}),
})}

// ConeBackedSupportSum — under the decay of a context at the rate e from the bound M, the sum of
// exp((ν − M) / w) over the nonzero coefficients of the tensor with rear taps of a truncation,
// w > 0, is at most the number of assignments times the product over the legs of the number of
// labels of a finite leg and 1/(1 − exp(−e/w)) for an infinite one, at every level n. Each nonzero coefficient is the body's at an assignment y and a choice t
// of the cut labels and sits at their tap; the decay bounds its term by the weight of t; so the
// sum is at most the sum of the weights over the pairs, which is the number of assignments times
// the sum of the weights over the choices, bounded leg by leg.
var ConeBackedSupportSum = coneBackedSupportSumThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedSupportSum",
	Key:  "prop_1958fbd277838040",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀r e M w:real. " +
			"∀n:num. " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"&0 < e",
			"&0 < w",
			"x ∈ cone_assignments(C)",
			"∀y:(num → num). ∀t:(num → num → num). " +
				"    y ∈ cone_assignments(C) ∧ C.body(y).coeff(t) ≠ K.zero ⇒ " +
				"    ν(C.body(y).coeff(t)) ≤ M - e * Σ_{j<C.legs} COND(finite(C.body(y).labels(j)), &0, &t(j, 0))",
		},
		Conclusion: "Σ_{z∈«support»} exp((ν(«backed».coeff(z)) - M) / w) ≤ " +
			"&card(cone_assignments(C)) * " +
			"Π_{j<C.legs} COND(finite(C.body(x).labels(j)), &card(C.body(x).labels(j)), &1 / (&1 - exp(-(e / w))))",
		Abbrev: Abbrev{
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "support", Text: "{z:(num → real) → num → num | «backed».coeff(z) ≠ K.zero}"},
			{Name: "cut", Text: "λj:num. " +
				"    COND(finite(C.body(x).labels(j)), " +
				"        C.body(x).labels(j), " +
				"        C.body(x).labels(j) ∩ number_labels(n))"},
			{Name: "choices", Text: "indexed_functions({j:num | j < C.legs}, λj:num. λk:num. 0, «cut»)"},
			{Name: "tap", Text: "λy:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, y, s))"},
			{Name: "weight", Text: "λt:(num → num → num). " +
				"    exp(-(e / w) * Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &t(j, 0)))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r, e, M, w *Expr[Real],
		n *Expr[Nat],
		x *Arrow[Nat, Nat],
		isField Fact,
		context cone_context.ConeContextFact[on.K],
		ePositive, wPositive, xAssignment, decay Fact,
	) {
		format := cone_context.ConeOneFormat.Read(context)
		F := arg.TermAs[RingOps[A]]("field_ring(K)")
		assignments := arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		choices := arg.TermAs[Set[Fun2[Nat, Nat, Nat]]]("«choices»")
		crossed := arg.TermAs[Set[Prod[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]]]](
			"set_cross(cone_assignments(C), «choices»)")
		taps := arg.TermAs[Fun[Prod[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]], Fun2[Fun[Nat, Real], Nat, Nat]]](
			"λp:prod(num → num, num → num → num). «tap»(fst(p), snd(p))")
		support := arg.TermAs[Set[Fun2[Fun[Nat, Real], Nat, Nat]]]("«support»")
		tapped := arg.TermAs[Set[Fun2[Fun[Nat, Real], Nat, Nat]]](
			"image(λp:prod(num → num, num → num → num). «tap»(fst(p), snd(p)), " +
				"    set_cross(cone_assignments(C), «choices»))")
		covered := arg.Have(
			"a nonzero coefficient sits at the tap of an assignment "+
				"and a choice of the cut labels whose weight bounds its term",
			Statement{
				Binders: "∀z:(num → real) → num → num.",
				Hypotheses: []string{
					"z ∈ «support»",
				},
				Conclusion: "∃p:prod(num → num, num → num → num). " +
					"    p ∈ set_cross(cone_assignments(C), «choices») ∧ " +
					"    «tap»(fst(p), snd(p)) = z ∧ " +
					"    exp((ν(«backed».coeff(z)) - M) / w) ≤ «weight»(snd(p))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("z")
				inSupport := b.Assume()
				y, t, found := b.Obtain2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
					"the assignment y and the choice t of the truncated body's labels the coefficient comes from",
					"∃y:num → num. ∃t:num → num → num. "+
						"    y ∈ cone_assignments(C) ∧ "+
						"    t ∈ indexed_functions({j:num | j < C.legs}, λj:num. λk:num. 0, «truncated»(n, y).labels) ∧ "+
						"    «truncated»(n, y).coeff(t) ≠ K.zero ∧ "+
						"    z = «tap»(y, t) ∧ "+
						"    «backed».coeff(z) = «truncated»(n, y).coeff(t)",
					By(isField, context, inSupport, At(ConeBackedCoefficient, K, ν, C, r, n, z)))
				parts := b.Conjuncts(
					found,
					"y is an assignment",
					"t is a choice of the truncated body's labels",
					"the truncated body is not zero at t",
					"z is the tap of y and t",
					"the coefficient at z is the truncated body's at t")
				body := b.TermAs[SiteTensor[A, Nat]]("C.body(y)")
				same := b.Have(
					"the body at y has the labels of the body at x",
					"C.body(y).labels = C.body(x).labels",
					By(format.At(y, x), parts[0], xAssignment))
				kept := b.Have(
					"truncation keeps the body's coefficient where it is not zero",
					"«truncated»(n, y).coeff(t) = C.body(y).coeff(t)",
					By(parts[2], At(tensor_family.SiteTruncateCoeff, F, n, body, t)))
				cutLabels := b.Have(
					"the truncated body's labels are x's labels cut at n",
					"«truncated»(n, y).labels = «cut»",
					By(same, At(tensor_family.SiteTruncateDef, F, n, body), site_tensor.SiteLabelsDef))
				choice := b.Have(
					"so t is a choice of the cut labels",
					"t ∈ «choices»",
					By(parts[1], cutLabels))
				decayed := b.Have(
					"the coefficient decays along the infinite legs of t",
					"ν(«backed».coeff(z)) ≤ M - e * Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &t(j, 0))",
					By(Normalized, parts[2], decay.At(y, t), parts[4], parts[0], same, kept))
				scaled := b.Have(
					"dividing by w > 0",
					"(ν(«backed».coeff(z)) - M) / w ≤ "+
						"-(e / w) * Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &t(j, 0))",
					ByArith(decayed, wPositive))
				weighted := b.Have(
					"and exp keeps the order: the term is at most the weight of t",
					"exp((ν(«backed».coeff(z)) - M) / w) ≤ «weight»(t)",
					ByArith(
						scaled,
						real_exp_log.ExpLessIff.At(
							b.TermAs[Real]("-(e / w) * Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &t(j, 0))"),
							b.TermAs[Real]("(ν(«backed».coeff(z)) - M) / w"))))
				b.Take(b.TermAs[Prod[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]]]("(y, t)"))
				b.Show(
					"y is an assignment, t a choice, and z their tap",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(parts[3], weighted, choice, parts[0], set_product.InCross.At(assignments, choices, y, t)))
			}))
		bodyX := arg.TermAs[SiteTensor[A, Nat]]("C.body(x)")
		cutFinite := arg.Have(
			"each leg keeps finitely many of x's labels once cut, as the truncation of the body at x does",
			"∀j:num. j ∈ {j:num | j < C.legs} ⇒ finite(«cut»(j))",
			By(
				At(tensor_family.SiteTruncateLabelsFinite, F, n, bodyX),
				At(tensor_family.SiteTruncateDef, F, n, bodyX),
				site_tensor.SiteLabelsDef))
		finitely := arg.Have(
			"so there are finitely many choices of the cut labels, and finitely many assignments",
			"finite(«choices») ∧ finite(cone_assignments(C))",
			ByIndex(
				cutFinite,
				context,
				At(cone_context.ConeAssignmentsFinite, K, ν, C),
				num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("C.legs"))))
		finitePairs := arg.Have(
			"and finitely many pairs of them",
			"finite(set_cross(cone_assignments(C), «choices»))",
			By(finitely, At(finite_set.FiniteProduct, assignments, choices)))
		inImage := arg.Have(
			"every nonzero coefficient sits at the tap of a pair",
			Statement{
				Binders: "∀z:(num → real) → num → num.",
				Hypotheses: []string{
					"z ∈ «support»",
				},
				Conclusion: "z ∈ " +
					"image(λp:prod(num → num, num → num → num). «tap»(fst(p), snd(p)), " +
					"    set_cross(cone_assignments(C), «choices»))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("z")
				member := b.Assume()
				p, pair := b.ObtainAs[Prod[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]]](
					"the pair p",
					"∃p:prod(num → num, num → num → num). "+
						"    p ∈ set_cross(cone_assignments(C), «choices») ∧ "+
						"    «tap»(fst(p), snd(p)) = z ∧ "+
						"    exp((ν(«backed».coeff(z)) - M) / w) ≤ «weight»(snd(p))",
					By(covered.At(z), member))
				b.Do(Simp(Fwd(set_basic.InImage.Inst(
					TypeBinder.BindA[Prod[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]]](),
					TypeBinder.BindB[Fun2[Fun[Nat, Real], Nat, Nat]]()))))
				b.Take(p)
				b.Show(
					"so z is the tap of p, a pair",
					By(pair))
			}))
		included := arg.Have(
			"so the nonzero coefficients lie among the taps of the pairs",
			"«support» ⊆ "+
				"image(λp:prod(num → num, num → num → num). «tap»(fst(p), snd(p)), "+
				"    set_cross(cone_assignments(C), «choices»))",
			BySets(inImage))
		finiteSupport := arg.Have(
			"and are finitely many",
			"finite(«support»)",
			By(
				included,
				finitePairs,
				At(finite_set.FiniteImage, taps, crossed),
				At(finite_set.FiniteSubset, support, tapped)))
		weights := arg.Have(
			"the weights are positive",
			Statement{
				Binders: "∀p:prod(num → num, num → num → num).",
				Hypotheses: []string{
					"p ∈ set_cross(cone_assignments(C), «choices»)",
				},
				Conclusion: "&0 ≤ «weight»(snd(p))",
			},
			ByArith(real_exp_log.ExpPositive))
		dominated := arg.Have(
			"so the sum over the nonzero coefficients is at most the sum of the weights over the pairs",
			"Σ_{z∈«support»} exp((ν(«backed».coeff(z)) - M) / w) ≤ "+
				"Σ_{p∈set_cross(cone_assignments(C), «choices»)} «weight»(snd(p))",
			By(
				finiteSupport,
				covered,
				weights,
				finitePairs,
				At(
					real_sum.Covered,
					support,
					crossed,
					taps,
					arg.TermAs[Fun[Fun2[Fun[Nat, Real], Nat, Nat], Real]](
						"λz:(num → real) → num → num. exp((ν(«backed».coeff(z)) - M) / w)"),
					arg.TermAs[Fun[Prod[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]], Real]](
						"λp:prod(num → num, num → num → num). «weight»(snd(p))"))))
		factored := arg.Have(
			"which is the number of assignments times the sum of the weights over the choices",
			"Σ_{p∈set_cross(cone_assignments(C), «choices»)} «weight»(snd(p)) = "+
				"&card(cone_assignments(C)) * Σ_{t∈«choices»} «weight»(t)",
			ByArith(
				finitely,
				At(
					real_sum.ProductOfSums,
					assignments,
					choices,
					arg.TermAs[Fun[Fun[Nat, Nat], Real]]("λy:num → num. &1"),
					arg.TermAs[Fun[Fun2[Nat, Nat, Nat], Real]]("«weight»")),
				At(real_sum.CardAsSum, assignments)))
		rate := arg.Have(
			"the rate e / w is positive",
			"&0 < e / w",
			ByArith(ePositive, wPositive))
		perLeg := arg.Have(
			"and the sum over the choices is at most the product of the legs' bounds",
			"Σ_{t∈«choices»} «weight»(t) ≤ "+
				"Π_{j<C.legs} COND(finite(C.body(x).labels(j)), &card(C.body(x).labels(j)), &1 / (&1 - exp(-(e / w))))",
			By(
				rate,
				At(
					LegSumsBound,
					arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("C.body(x).labels"),
					arg.TermAs[Nat]("C.legs"),
					n,
					arg.TermAs[Real]("e / w"))))
		arg.Show(
			"the sum, a nonnegative count of assignments times the bounded sum over the choices",
			ByArith(
				factored,
				dominated,
				perLeg,
				real_order_ring.LessEqMulLeft.At(
					arg.TermAs[Real]("&card(cone_assignments(C))"),
					arg.TermAs[Real]("Σ_{t∈«choices»} «weight»(t)"),
					arg.TermAs[Real](
						"Π_{j<C.legs} COND(finite(C.body(x).labels(j)), &card(C.body(x).labels(j)), &1 / (&1 - exp(-(e / w))))"))))
	}),
})}

// ConeBackedValueBounded — at each radius the values of the truncations of a context at which
// every truncated term is nonzero are bounded above, whatever the level. The tensor with rear
// taps of such a truncation is a nonzero tensor on the sites of the legs, the rear points and the
// origin, a finite nonempty set of the plane, whose width w is not negative; a tensor functional
// is at most M plus w times the log of the sum of exp((ν − M) / w) over its nonzero coefficients,
// M the decay bound; for w > 0 that sum is at most the bound G of the decay, the same at every
// level, and for w = 0 the log does not count. The value is p less the rear reference, the same
// at every level.
var ConeBackedValueBounded = coneBackedValueBoundedThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedValueBounded",
	Key:  "prop_81e47429091d29b5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "∃B:real. ∀n:num. " +
			"    (∀x:(num → num). " +
			"        x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x))) ⇒ " +
			"    cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ B",
		Abbrev: Abbrev{
			{Name: "backed", Text: "λn:num. cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "support", Text: "λn:num. {z:(num → real) → num → num | «backed»(n).coeff(z) ≠ K.zero}"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
	) {
		F := arg.TermAs[RingOps[A]]("field_ring(K)")
		sites := arg.TermAs[Set[Fun[Nat, Real]]]("cone_sites(C, r)")
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		e, M, decaying := arg.Unpack2As[Real, Real](cone_context.ConeDecay.Read(context), "e", "M")
		decay := arg.Have(
			"the decay at the rate e from M",
			"&0 < e ∧ "+
				"(∀y:num → num. ∀t:num → num → num. "+
				"    y ∈ cone_assignments(C) ∧ C.body(y).coeff(t) ≠ K.zero ⇒ "+
				"    ν(C.body(y).coeff(t)) ≤ M - e * Σ_{j<C.legs} COND(finite(C.body(y).labels(j)), &0, &t(j, 0)))",
			By(Read(cone_context.ConeDecaysRate, decaying), Read(cone_context.ConeDecaysBound, decaying)))
		x, xAssignment := arg.ObtainAs[Fun[Nat, Nat]](
			"an assignment x",
			"∃x:num → num. x ∈ cone_assignments(C)",
			BySets(context, At(cone_context.ConeAssignmentsFinite, K, ν, C)))
		plane := arg.Have(
			"the sites form a nonempty set of the plane",
			"cone_sites(C, r) ⊆ vec_plane ∧ cone_sites(C, r) ≠ ∅",
			By(Read(ConeSitesFinite, context).At(r)))
		G, GDef := arg.LetAs[Real](
			"G",
			"&card(cone_assignments(C)) * "+
				"Π_{j<C.legs} COND(finite(C.body(x).labels(j)), &card(C.body(x).labels(j)), &1 / (&1 - exp(-(e / plane_width(cone_sites(C, r))))))")
		arg.Take(arg.TermAs[Real]("M + plane_width(cone_sites(C, r)) * log(G) - cone_rear_reference(C, r)"))
		arg.Show(
			"at every level whose truncated terms are nonzero",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				nonzero := b.Assume()
				backed := b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(n)")
				σ, σDef := b.LetAs[Real](
					"σ", "Σ_{z∈«support»(n)} exp((ν(«backed»(n).coeff(z)) - M) / plane_width(cone_sites(C, r)))")
				level := b.Have(
					"each truncated term is a nonzero one: n is a level of C",
					"cone_level(K, C, n)",
					By(Read(cone_context.ConeLevelIffNonzero, context).At(n), nonzero))
				onSites := b.Conjuncts(
					b.Have(
						"so the tensor with rear taps is a nonzero tensor on the sites",
						"site_tensor_on(field_ring(K), cone_sites(C, r), «backed»(n)) ∧ "+
							"site_nonzero(field_ring(K), «backed»(n))",
						By(isField, level, context, At(ConeBackedOnSites, K, ν, C, n, r))),
					"a tensor on the sites",
					"a nonzero one")
				below := b.Have(
					"its nonzero coefficients have ν at most M",
					"∀z:(num → real) → num → num. «backed»(n).coeff(z) ≠ K.zero ⇒ ν(«backed»(n).coeff(z)) ≤ M",
					ByArith(isField, decay, context, At(ConeBackedCoefficientsBelow, K, ν, C, r, e, M, n)))
				bound := b.Have(
					"so p is at most M plus the width times the log of the sum σ over its nonzero coefficients",
					"p(«backed»(n)) ≤ M + plane_width(cone_sites(C, r)) * log(σ)",
					By(
						σDef,
						below,
						plane,
						onSites[0],
						onSites[1],
						functional,
						At(tensor_functional.FunctionalSoftBound, K, ν, p, sites, backed, M)))
				support := b.Conjuncts(
					b.Have(
						"its nonzero coefficients are finitely many, and at least one",
						"finite(«support»(n)) ∧ «support»(n) ≠ ∅",
						By(onSites[0], onSites[1], At(site_tensor.SiteSupportFinite, F, sites, backed))),
					"finitely many",
					"at least one")
				wide := b.Have(
					"the width of the sites is not negative",
					"&0 ≤ plane_width(cone_sites(C, r))",
					By(
						functional,
						plane,
						site_tensor.OnFinite.Read(onSites[0]),
						At(tensor_functional.PlaneWidthNonneg, K, ν, p, sites)))
				widthLog := b.Have(
					"the width times the log of the sum is at most the width times the log of G",
					"plane_width(cone_sites(C, r)) * log(σ) ≤ plane_width(cone_sites(C, r)) * log(G)",
					Derive(func(c *Argument) {
						c.Cases(c.TermAs[Bool]("plane_width(cone_sites(C, r)) = &0"))
						c.When(
							"at width zero both sides vanish",
							func(d *Argument, zero Fact) {
								d.Show(
									"both are zero",
									ByArith(zero))
							})
						c.Otherwise(
							"at a positive width the sum is at most G",
							func(d *Argument, nonzeroWidth Fact) {
								positive := d.Have(
									"the width is positive",
									"&0 < plane_width(cone_sites(C, r))",
									ByArith(nonzeroWidth, wide))
								bounded := d.Have(
									"by the decay, whatever the level",
									"σ ≤ G",
									By(
										σDef,
										isField,
										GDef,
										positive,
										xAssignment,
										decay,
										context,
										At(ConeBackedSupportSum, K, ν, C, r, e, M, d.TermAs[Real]("plane_width(cone_sites(C, r))"), n, x)))
								positiveSum := d.Have(
									"and positive, a finite nonempty sum of exponentials",
									"&0 < σ",
									By(σDef, support[0], support[1], real_sum.PositiveAll, real_exp_log.ExpPositive))
								logs := d.Have(
									"so its log is at most that of G",
									"log(σ) ≤ log(G)",
									ByArith(bounded, positiveSum, real_exp_log.LogLessIff.At(G, σ)))
								d.Show(
									"and multiplying by w > 0 keeps the order",
									ByArith(
										logs,
										positive,
										real_order_ring.LessEqMulLeft.At(
											d.TermAs[Real]("plane_width(cone_sites(C, r))"),
											d.TermAs[Real]("log(σ)"),
											d.TermAs[Real]("log(G)"))))
							})
					}))
				b.Show(
					"so the value is at most the bound",
					ByArith(At(ConeBackedValueTruncation, K, p, C, n, r), bound, widthLog))
			}))
	}),
})}
