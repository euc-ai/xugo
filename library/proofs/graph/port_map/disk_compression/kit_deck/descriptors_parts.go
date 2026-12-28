package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationParts — a finite set T of records named apart, whose parts are descriptors, is cut
// by its parts and summed over them: when every descriptor x is listed one-to-one by ρ(x) on its
// finite window U(x), with a leader whose name is the part of each of its records, and every part
// of T — the records of T sharing the part of one of them — is a descriptor, the set of the parts
// of T is the one way to cut T into disjoint descriptors; it is a finite set of descriptors; every
// sum over T, of numbers or of integers, is the sum over the parts of the sums over their windows;
// and the vertices of the windows of the parts whose record has a property are as many as the
// records of T that have it. A descriptor is its own record set, so DescriptorDecomposition applies
// with the parts it names; the parts are the image of T under the part of a record; PartsSums
// gives the sums; and a count is the sum of an indicator (CountByIndicator).
var ConfigurationParts = configurationPartsThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationParts",
	Key:  "prop_a9f535eb5f8a97de",
	Reading: "X₀ are the descriptors, sets of records, U(x) the window of " +
		"x and ρ(x, u) the record at its vertex u; name and part are the name " +
		"and the part of a record, and «parts» is the set of the parts of T.",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(set(A)). " +
			"∀U:(set(A) → set(num)). " +
			"∀ρ:(set(A) → num → A). " +
			"∀name part:(A → B). " +
			"∀T:set(A).",
		Hypotheses: []string{
			"finite(T)",
			"injective_on(T, name)",
			"∀x:set(A). " +
				"    x ∈ X₀ ⇒ " +
				"    finite(U(x)) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    image(ρ(x), U(x)) = x ∧ " +
				"    (∃u:num. u ∈ U(x) ∧ (∀v:num. v ∈ U(x) ⇒ part(ρ(x, v)) = name(ρ(x, u))))",
			"∀r:A. r ∈ T ⇒ {j:A | j ∈ T ∧ part(j) = part(r)} ∈ X₀",
		},
		Conclusion: "(∀G:set(set(A)). " +
			"    G ⊆ X₀ ∧ " +
			"    (∀x z:set(A). x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
			"    ⋃image(λx:set(A). image(ρ(x), U(x)), G) = T ⇔ " +
			"    G = «parts») ∧ " +
			"finite(«parts») ∧ " +
			"«parts» ⊆ X₀ ∧ " +
			"(∀g:(A → num). Σ_{j∈T} g(j) = Σ_{x∈«parts»} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
			"(∀g:(A → int). Σ_{j∈T} g(j) = Σ_{x∈«parts»} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
			"(∀Q:(A → bool). Σ_{x∈«parts»} card({u:num | u ∈ U(x) ∧ Q(ρ(x, u))}) = card({j:A | j ∈ T ∧ Q(j)}))",
		Abbrev: Abbrev{
			{Name: "parts", Text: "{D:set(A) | ∃r:A. r ∈ T ∧ D = {j:A | j ∈ T ∧ part(j) = part(r)}}"},
		},
	}, func(
		arg *Argument,
		X0 *Expr[Set[Set[A]]],
		U *Arrow[Set[A], Set[Nat]],
		ρ *Arrow2[Set[A], Nat, A],
		name, part *Arrow[A, B],
		T *Expr[Set[A]],
		finiteT, named, listed, classes Fact,
	) {
		rows := arg.TermAs[Fun[Set[A], Set[A]]]("λx:set(A). image(ρ(x), U(x))")
		parts := arg.TermAs[Set[Set[A]]]("«parts»")
		own := arg.Have(
			"a descriptor is the set of the records its window lists",
			"∀x:set(A). x ∈ X₀ ⇒ image(ρ(x), U(x)) = x",
			By(listed))
		leaders := arg.Have(
			"so it has a leader, a record of it whose name is the part of each of its records",
			Statement{
				Binders:    "∀x:set(A).",
				Hypotheses: []string{"x ∈ X₀"},
				Conclusion: "∃r:A. r ∈ image(ρ(x), U(x)) ∧ (∀a:A. a ∈ image(ρ(x), U(x)) ⇒ part(a) = name(r))",
			},
			BySets(listed))
		distinct := arg.Have(
			"distinct descriptors hold distinct records",
			"injective_on(X₀, λx:set(A). image(ρ(x), U(x)))",
			By(own, functions.InjectiveOnDef))
		covered := arg.Have(
			"and every part of T is the record set of a descriptor, itself",
			"∀r:A. r ∈ T ⇒ ∃x:set(A). x ∈ X₀ ∧ image(ρ(x), U(x)) = {a:A | a ∈ T ∧ part(a) = part(r)}",
			By(own, classes))
		pointwise := arg.Have(
			"a descriptor whose records are a part of T is that part, and a part of T is such a descriptor",
			"∀x:set(A). "+
				"    x ∈ X₀ ∧ (∃r:A. r ∈ T ∧ image(ρ(x), U(x)) = {a:A | a ∈ T ∧ part(a) = part(r)}) ⇔ x ∈ «parts»",
			By(own, classes))
		same := arg.Have(
			"so the descriptors whose records are a part of T are the parts of T",
			"{x:set(A) | x ∈ X₀ ∧ ∃r:A. r ∈ T ∧ image(ρ(x), U(x)) = {a:A | a ∈ T ∧ part(a) = part(r)}} = "+
				"«parts»",
			BySets(pointwise))
		decomposition := arg.Have(
			"and the parts are the one way to cut T into disjoint descriptors (DescriptorDecomposition)",
			"∀G:set(set(A)). "+
				"    G ⊆ X₀ ∧ "+
				"    (∀x z:set(A). x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ "+
				"    ⋃image(λx:set(A). image(ρ(x), U(x)), G) = T ⇔ "+
				"    G = «parts»",
			Derive(func(b *Argument) {
				G := b.FixAs[Set[Set[A]]]("G")
				b.Show(
					"every descriptor has a leader, distinct descriptors "+
						"differ, T is named apart and its parts are descriptors",
					By(
						leaders,
						distinct,
						named,
						covered,
						same,
						At(knit_window.DescriptorDecomposition, X0, rows, name, part, T, G)))
			}))
		partOf := arg.TermAs[Fun[A, Set[A]]]("λr:A. {j:A | j ∈ T ∧ part(j) = part(r)}")
		asImage := arg.Have(
			"the parts are the image of T under the part of a record",
			"«parts» = image(λr:A. {j:A | j ∈ T ∧ part(j) = part(r)}, T)",
			BySets())
		finiteParts := arg.Have(
			"so they are finitely many",
			"finite(«parts»)",
			By(finiteT, asImage, finite_set.FiniteImage.At(partOf, T)))
		cutByParts := arg.Have(
			"the parts are disjoint descriptors that cover T",
			"«parts» ⊆ X₀ ∧ "+
				"(∀x z:set(A). "+
				"    x ∈ «parts» ∧ z ∈ «parts» ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ "+
				"⋃image(λx:set(A). image(ρ(x), U(x)), «parts») = T",
			By(decomposition.At(parts)))
		cut := arg.Conjuncts(
			cutByParts,
			"the parts are descriptors",
			"distinct parts are disjoint",
			"and the parts cover T")
		partsAreDescriptors := cut[0]
		windows := arg.Have(
			"the window of a part is finite and lists its records one-to-one",
			"∀x:set(A). x ∈ «parts» ⇒ finite(U(x)) ∧ injective_on(U(x), ρ(x))",
			BySets(listed, partsAreDescriptors))
		sums := arg.Have(
			"a sum over T is the sum over the parts of the sums over their windows (PartsSums)",
			"(∀g:(A → num). Σ_{j∈T} g(j) = Σ_{x∈«parts»} Σ_{u∈U(x)} g(ρ(x, u))) ∧ "+
				"(∀g:(A → int). Σ_{j∈T} g(j) = Σ_{x∈«parts»} Σ_{u∈U(x)} g(ρ(x, u)))",
			By(finiteParts, cutByParts, windows, At(PartsSums, U, ρ, T, parts)))
		sumsOf := arg.Conjuncts(
			sums,
			"sums of numbers",
			"and sums of integers")
		natSums, intSums := sumsOf[0], sumsOf[1]
		counts := arg.Have(
			"the vertices of the windows of the parts whose record has "+
				"a property Q are as many as the records of T that have Q",
			"∀Q:(A → bool). Σ_{x∈«parts»} card({u:num | u ∈ U(x) ∧ Q(ρ(x, u))}) = card({j:A | j ∈ T ∧ Q(j)})",
			Derive(func(b *Argument) {
				Q := b.FixAs[Fun[A, Bool]]("Q")
				perWindow := b.Have(
					"on the finite window of a part, the vertices whose record has Q are counted by the indicator of Q",
					Statement{
						Binders:    "∀x:set(A).",
						Hypotheses: []string{"x ∈ «parts»"},
						Conclusion: "card({u:num | u ∈ U(x) ∧ Q(ρ(x, u))}) = Σ_{u∈U(x)} COND(Q(ρ(x, u)), 1, 0)",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Set[A]]("x")
						isPart := c.Assume()
						c.Show(
							"a count over a finite set is the sum of the indicator (CountByIndicator)",
							By(
								isPart,
								windows.At(x),
								nat_sum.CountByIndicator.At(
									c.TermAs[Set[Nat]]("U(x)"),
									c.TermAs[Fun[Nat, Bool]]("λu:num. Q(ρ(x, u))"))))
					}))
				overParts := b.Have(
					"so, summed over the parts, they are the sums of the indicator over the windows",
					"Σ_{x∈«parts»} card({u:num | u ∈ U(x) ∧ Q(ρ(x, u))}) = "+
						"Σ_{x∈«parts»} Σ_{u∈U(x)} COND(Q(ρ(x, u)), 1, 0)",
					By(
						perWindow,
						nat_sum.Congruence.At(
							parts,
							b.TermAs[Fun[Set[A], Nat]]("λx:set(A). card({u:num | u ∈ U(x) ∧ Q(ρ(x, u))})"),
							b.TermAs[Fun[Set[A], Nat]]("λx:set(A). Σ_{u∈U(x)} COND(Q(ρ(x, u)), 1, 0)"))))
				overT := b.Have(
					"the records of T that have Q are counted by the same indicator",
					"card({j:A | j ∈ T ∧ Q(j)}) = Σ_{j∈T} COND(Q(j), 1, 0)",
					By(finiteT, nat_sum.CountByIndicator.At(T, Q)))
				b.Show(
					"and the sum of the indicator over T is its sum over the windows of the parts",
					By(overParts, overT, natSums))
			}))
		arg.Show(
			"the parts cut T in the one way, are finitely many "+
				"descriptors, and carry the sums and the counts of T",
			SplitConjAll(
				Case(
					"the parts are the one way to cut T into disjoint descriptors",
					By(decomposition)),
				Case(
					"they are finitely many",
					By(finiteParts)),
				Case(
					"they are descriptors",
					By(partsAreDescriptors)),
				Case(
					"a sum of numbers over T is the sum over the parts of the sums over their windows",
					By(natSums)),
				Case(
					"and so is a sum of integers",
					By(intSums)),
				Case(
					"the vertices of the windows whose record has a "+
						"property are as many as the records of T that have it",
					By(counts))))
	}),
})}
