package real_ordered_instance

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ordered_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// RealOrderedField — the reals with their strict order form an ordered
// field on the whole line. The field is ℝ's own, read on its universe
// carrier; each order axiom is the matching law of ℝ's order.
var RealOrderedField = realOrderedFieldThm{family.Add(registry.ProofEntry{
	Name: "RealOrderedField",
	Key:  "prop_7ee32895f07cb589",
	Build: family.Instance(ordered_field.OrderedFieldOn, "ordered_field_on(real_field_ops, real_lt)",
		Case(
			"ℝ is a field on the whole line",
			Cite(real_field.FieldOn)),
		Case(
			"no real lies below itself",
			By(real_order_ring.LessThanIrrefl)),
		Case(
			"the strict order is transitive",
			By(real_order_ring.LessThanTrans)),
		Case(
			"any two reals are comparable",
			By(real_order_ring.LessThanTrichotomy)),
		Case(
			"adding a real on the right preserves the order",
			By(real_order_ring.LessThanAddRight)),
		Case(
			"a product of positive reals is positive",
			By(real_order_ring.MulPos))),
})}

// RealOrderedLe — the weak order of the real strict order is ≤.
var RealOrderedLe = realOrderedLeThm{family.Add(registry.ProofEntry{
	Name: "RealOrderedLe",
	Key:  "prop_fd87f7a743407266",
	Build: family.Theorem(
		"∀a b:real. ordered_le(real_lt, a, b) ⇔ a ≤ b",
		func(arg *Argument, a, b *Expr[Real]) {
			arg.Show(
				"equal or less is at most",
				By(Normalized, ordered_field.OrderedLeDef, real_order_ring.LessEqSplit.At(a, b)))
		}),
})}

// FiniteIncreasingListing — a finite set of reals lying between two of its elements l < h is
// listed in strictly increasing order from l to h: an increasing enumeration of the set
// starts at its least element l and is cut off at the place of h.
var FiniteIncreasingListing = finiteIncreasingListingThm{family.Add(registry.ProofEntry{
	Name: "FiniteIncreasingListing",
	Key:  "prop_8a2c50c186ebcda7",
	Build: family.Theorem(Statement{
		Binders: "∀C:set(real). ∀l h:real.",
		Hypotheses: []string{
			"finite(C)",
			"l ∈ C",
			"h ∈ C",
			"l < h",
			"∀t:real. t ∈ C ⇒ l ≤ t ∧ t ≤ h",
		},
		Conclusion: "∃n:num. ∃a:(num → real). " +
			"    0 < n ∧ " +
			"    a(0) = l ∧ " +
			"    a(n) = h ∧ " +
			"    (∀i:num. i ≤ n ⇒ a(i) ∈ C) ∧ " +
			"    (∀i j:num. i < j ∧ j ≤ n ⇒ a(i) < a(j)) ∧ " +
			"    (∀t:real. t ∈ C ⇒ ∃i:num. i ≤ n ∧ t = a(i))",
	}, func(
		a *Argument,
		C *Expr[Set[Real]],
		l, h *Expr[Real],
		finite, lowIn, highIn, ordered, between Fact,
	) {
		realSet := a.Have(
			"the set lies in the carrier of the real field",
			"C ⊆ real_field_ops.carrier",
			Simp(Fwd(real_field.RealFieldOpsDef)),
			BySets())
		_, r, listing := a.Obtain2As[Nat, Fun[Nat, Real]](
			"list the finite set in strictly increasing order",
			"∃k:num. ∃r:(num → real). "+
				"    (∀i:num. i < k ⇒ r(i) ∈ C) ∧ "+
				"    (∀i j:num. i < j ∧ j < k ⇒ r(i) < r(j)) ∧ "+
				"    (∀t:real. t ∈ C ⇒ ∃i:num. i < k ∧ t = r(i))",
			By(realSet, finite, ordered_field.IncreasingEnumeration.Read(RealOrderedField).At(C)))
		listed := a.Conjuncts(
			listing,
			"every entry is in the set",
			"the entries increase strictly",
			"every element of the set is an entry")
		first := a.TermAs[Nat]("0")
		_, lowIndex := a.ObtainAs[Nat](
			"locate l in the list",
			"∃m:num. m < k ∧ l = r(m)",
			By(lowIn, listed[2].At(l)))
		p, highIndex := a.ObtainAs[Nat](
			"locate h in the list",
			"∃p:num. p < k ∧ h = r(p)",
			By(highIn, listed[2].At(h)))
		nonempty := a.Have(
			"the list is not empty",
			"0 < k",
			ByArith(lowIndex))
		firstAbove := a.Have(
			"the first entry is an element of the set, so at least l",
			"l ≤ r(0)",
			By(nonempty, listed[0].At(first), between.At(a.TermAs[Real]("r(0)"))))
		lowFirst := a.Have(
			"so l, the least element, is the first entry",
			"m = 0",
			ByArith(lowIndex, firstAbove, listed[1].At(first, a.TermAs[Nat]("m"))))
		ends := a.Have(
			"the list starts at l and reaches h at a later place",
			"0 < p ∧ r(0) = l ∧ r(p) = h",
			ByArith(lowIndex, lowFirst, highIndex, ordered))
		inSet := a.Have(
			"every entry up to the place of h is in the set",
			"∀i:num. i ≤ p ⇒ r(i) ∈ C",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				upTo := b.Assume()
				within := b.Have(
					"a place up to that of h is a place of the list",
					"i < k",
					ByArith(upTo, highIndex))
				b.Show(
					"so its entry is in the set",
					By(within, listed[0].At(i)))
			}))
		increasing := a.Have(
			"the entries up to the place of h increase strictly",
			"∀i j:num. i < j ∧ j ≤ p ⇒ r(i) < r(j)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				order := b.Assume()
				b.Show(
					"they are entries of the increasing list",
					ByArith(order, highIndex, listed[1].At(i, j)))
			}))
		covered := a.Have(
			"every element of the set is listed no later than h",
			"∀t:real. t ∈ C ⇒ ∃i:num. i ≤ p ∧ t = r(i)",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				inC := b.Assume()
				i, index := b.ObtainAs[Nat](
					"locate the element in the list",
					"∃i:num. i < k ∧ t = r(i)",
					By(inC, listed[2].At(t)))
				b.Take(i)
				b.Show(
					"a place after that of h would put the element above h",
					ByArith(inC, index, highIndex, between.At(t), listed[1].At(p, i)))
			}))
		a.Take(p)
		a.Take(r)
		a.Show(
			"the list cut off at h runs from l to h through the whole set",
			By(ends, inSet, increasing, covered))
	}),
})}
