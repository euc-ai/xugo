package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	fs "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	sb "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartPinCoordinates — a distinguished coordinate and an indexed
// family of chart functions are one finite set of pinned addresses.
// The same lookup works for every point evaluation.
var ChartPinCoordinates = chartPinCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ChartPinCoordinates",
	Key:  "prop_e365e39e0bb3e6b9",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "J", Text: "insert(o,image(h,E))"},
	}, Binders: "∀U E:set(A). ∀t:A. ∀n o:num. ∀h:(A→num).",
		Hypotheses: []string{
			"finite(E)",
			"E⊆U",
			"t∈U",
			"o<n",
			"injective_on(E,h)",
			"∀e:A. e∈E ⇒ h(e)<n ∧ h(e)≠o",
		},
		Conclusion: "finite(«J») ∧ " +
			"(∀j:num. j∈«J» ⇒ j<n) ∧ " +
			"∃ξ:(num→A). " +
			"    (∀j:num. ξ(j)∈U) ∧ " +
			"    (∀v:(num→A). ∀ev:(A→A). " +
			"        (ev(t)=v(o) ∧ (∀e:A. e∈E ⇒ ev(e)=v(h(e)))) ⇔ (∀j:num. j∈«J» ⇒ v(j)=ev(ξ(j))))",
	}, func(
		a *Argument,
		U, E *Expr[Set[A]],
		t *Expr[A],
		n, o *Expr[Nat],
		h *Arrow[A, Nat],
		finite, chart, coord, base, inj, slots Fact,
	) {
		type env = Fun[Nat, A]
		image := a.TermAs[Set[Nat]]("image(h,E)")
		active := a.Have(
			"a pinned address is the distinguished one or an index of the family",
			"∀j:num. j∈«J» ⇔ j=o ∨ (∃e:A. e∈E ∧ h(e)=j)",
			Derive(func(z *Argument) {
				j := z.FixAs[Nat]("j")
				z.Show(
					"read the insertion and its image",
					By(sb.InInsert.At(image, o, j), sb.InImage.At(h, E, j)))
			}))
		size := a.Have(
			"the set of pinned addresses is finite",
			"finite(«J»)",
			By(finite, fs.FiniteImage.At(h, E), At(fs.FiniteRules, o, image)))
		below := a.Have(
			"every pinned address lies in the given prefix",
			"∀j:num. j∈«J» ⇒ j<n",
			Derive(func(z *Argument) {
				j := z.FixAs[Nat]("j")
				in := z.Assume()
				z.Cases(z.Term("j=o"))
				z.When(
					"use the distinguished address",
					func(y *Argument, eq Fact) {
						y.Show(
							"it is inside the prefix",
							By(eq, base))
					})
				z.Otherwise(
					"read an address of the indexed family",
					func(y *Argument, non Fact) {
						e, found := y.ObtainAs[A](
							"choose the indexed element",
							"∃e:A. e∈E ∧ h(e)=j",
							By(in, non, active.At(j)),
							Named("e"))
						y.Show(
							"its address is inside the prefix",
							By(found, slots.At(e)))
					})
			}))
		distinct := a.Have(
			"the end of the prefix may serve as an unused second address",
			"o≠n ∧ (∀e:A. e∈E ⇒ h(e)≠o ∧ h(e)≠n ∧ e∈U)",
			Derive(func(z *Argument) {
				outside := z.Have(
					"the endpoint is not any indexed address",
					"∀e:A. e∈E ⇒ h(e)≠n",
					Derive(func(y *Argument) {
						e := y.FixAs[A]("e")
						in := y.Assume()
						y.Show(
							"the address is strictly before the endpoint",
							ByArith(in, slots.At(e)))
					}))
				diff := z.Have(
					"the endpoint differs from the distinguished address",
					"o≠n",
					ByArith(base))
				z.Show(
					"all the indexed values lie in the chart",
					BySets(outside, diff, slots, chart))
			}))
		xi, lookup := a.ObtainAs[env](
			"choose chart-valued coordinates with the distinguished value t",
			"∃ξ:(num→A). (∀j:num. ξ(j)∈U) ∧ ξ(o)=t ∧ ξ(n)=t ∧ (∀e:A. e∈E ⇒ ξ(h(e))=e)",
			By(
				distinct,
				coord,
				inj,
				functions.TwoReservedTupleValues.At(E, U, h, a.TermAs[Fun[A, A]]("λe:A. e"), t, t, o, n)),
			Named("ξ"))
		eq := a.Have(
			"one set of pins imposes both kinds of required evaluation",
			"∀v:(num→A). ∀ev:(A→A). "+
				"    (ev(t)=v(o) ∧ (∀e:A. e∈E ⇒ ev(e)=v(h(e)))) ⇔ (∀j:num. j∈«J» ⇒ v(j)=ev(ξ(j)))",
			Derive(func(z *Argument) {
				z.FixAs[env]("v")
				z.FixAs[Fun[A, A]]("ev")
				z.Iff()
				z.Forward(
					"read either kind of pinned address",
					func(y *Argument, pins Fact) {
						j := y.FixAs[Nat]("j")
						in := y.Assume()
						y.Cases(y.Term("j=o"))
						y.When(
							"read the value at t",
							func(b *Argument, at Fact) {
								b.Show(
									"the distinguished pin is the evaluation of t",
									By(at, pins, lookup))
							})
						y.Otherwise(
							"read an indexed evaluation",
							func(b *Argument, elsewhere Fact) {
								_, hit := b.ObtainAs[A](
									"take an element with this address",
									"∃e:A. e∈E ∧ h(e)=j",
									By(in, elsewhere, active.At(j)),
									Named("e"))
								b.Show(
									"its lookup value is the indexed chart function",
									By(hit, pins, lookup))
							})
					})
				z.Backward(
					"the finite pins include the distinguished and all indexed coordinates",
					func(y *Argument, pins Fact) {
						base := y.Have(
							"the distinguished pin is present",
							"o∈«J»",
							By(active.At(o)))
						on := y.Have(
							"every indexed pin is present",
							"∀e:A. e∈E ⇒ h(e)∈«J»",
							Derive(func(b *Argument) {
								e := b.FixAs[A]("e")
								in := b.Assume()
								eq := b.Have(
									"the indexed element witnesses its own image",
									"∃e':A. e'∈E ∧ h(e')=h(e)",
									Witness(e),
									By(in))
								b.Show(
									"include its address",
									By(eq, active.At(h.Apply(e))))
							}))
						entries := y.Have(
							"all indexed entries are fixed at their evaluations",
							"∀e:A. e∈E ⇒ ev(e)=v(h(e))",
							Derive(func(b *Argument) {
								e := b.FixAs[A]("e")
								in := b.Assume()
								b.Show(
									"read this pin and its lookup",
									By(in, on.At(e), lookup, pins.At(h.Apply(e))))
							}))
						y.Show(
							"add the distinguished evaluation",
							By(base, pins.At(o), lookup, entries))
					})
			}))
		exists := a.Have(
			"the single lookup provides chart functions and exactly the required pins",
			"∃ξ:(num→A). "+
				"    (∀j:num. ξ(j)∈U) ∧ "+
				"    (∀v:(num→A). ∀ev:(A→A). "+
				"        (ev(t)=v(o) ∧ (∀e:A. e∈E ⇒ ev(e)=v(h(e)))) ⇔ (∀j:num. j∈«J» ⇒ v(j)=ev(ξ(j))))",
			Witness(xi),
			By(lookup, eq))
		a.Show(
			"the finite subset and its lookup give the coordinate table",
			By(size, below, exists))
	}),
})}
