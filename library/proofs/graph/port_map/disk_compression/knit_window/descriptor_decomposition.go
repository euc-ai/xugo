package knit_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// DescriptorDecomposition — the parts of T, the sets of the records of T that share a part, are the
// one way to cut T into disjoint descriptors, when every descriptor has a leader whose name is the
// part of each of its records, distinct descriptors hold distinct records, the names are one-to-one
// on T and every part of T is the record set of a descriptor. In a decomposition D of T a record
// lies in one descriptor of D. Two descriptors of D whose leaders carry one name share their
// leader, the names being one-to-one, so the records of T in the part of the leader of x lie in x,
// and x is that part. A part is the descriptor of D that holds its records, distinct descriptors
// having distinct records. Conversely two parts sharing a record are one, and the parts cover T.
var DescriptorDecomposition = descriptorDecompositionThm{family.Add(registry.ProofEntry{
	Name: "DescriptorDecomposition",
	Key:  "prop_fe1c6002568b5622",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). ∀rows:(C → set(A)). ∀name part:(A → B). ∀T:set(A). ∀D:set(C).",
		Hypotheses: []string{
			"∀x:C. x ∈ X₀ ⇒ ∃r:A. r ∈ rows(x) ∧ (∀a:A. a ∈ rows(x) ⇒ part(a) = name(r))",
			"injective_on(X₀, rows)",
			"injective_on(T, name)",
			"∀r:A. r ∈ T ⇒ ∃x:C. x ∈ X₀ ∧ rows(x) = {a:A | a ∈ T ∧ part(a) = part(r)}",
		},
		Conclusion: "D ⊆ X₀ ∧ " +
			"(∀x z:C. x ∈ D ∧ z ∈ D ∧ x ≠ z ⇒ disjoint(rows(x), rows(z))) ∧ " +
			"⋃image(rows, D) = T ⇔ " +
			"D = «parts»",
		Abbrev: Abbrev{
			{Name: "parts", Text: "{x:C | x ∈ X₀ ∧ ∃r:A. r ∈ T ∧ rows(x) = {a:A | a ∈ T ∧ part(a) = part(r)}}"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			rows *Arrow[C, Set[A]],
			name, part *Arrow[A, B],
			T *Expr[Set[A]],
			D *Expr[Set[C]],
			leaders, distinct, named, covered Fact,
		) {
			a.Iff()
			a.Forward(
				"a decomposition of T into disjoint descriptors is the set of the parts of T",
				func(b *Argument, decomposed Fact) {
					given := b.Conjuncts(
						decomposed,
						"D is a set of descriptors",
						"distinct descriptors of D are disjoint",
						"and they cover T")
					descriptorsD, disjointD, coversT := given[0], given[1], given[2]
					alone := b.Have(
						"a record lies in one descriptor of D",
						"∀x z:C. ∀a:A. x ∈ D ∧ z ∈ D ∧ a ∈ rows(x) ∧ a ∈ rows(z) ⇒ x = z",
						BySets(disjointD))
					isPart := b.Have(
						"each descriptor of D is the part of T of its leader",
						"∀x:C. x ∈ D ⇒ ∃r:A. r ∈ T ∧ rows(x) = {a:A | a ∈ T ∧ part(a) = part(r)}",
						Derive(func(c *Argument) {
							x := c.FixAs[C]("x")
							inD := c.Assume()
							r, leader := c.ObtainAs[A](
								"x has a leader r, whose name is the part of every record of x",
								"∃r:A. r ∈ rows(x) ∧ (∀a:A. a ∈ rows(x) ⇒ part(a) = name(r))",
								BySets(leaders.At(x), inD, descriptorsD))
							whole := c.Have(
								"every record of T in the part of r lies in x",
								"∀a:A. a ∈ T ∧ part(a) = part(r) ⇒ a ∈ rows(x)",
								Derive(func(d *Argument) {
									d.FixAs[A]("a")
									inPart := d.Assume()
									z, held := d.ObtainAs[C](
										"a lies in a descriptor z of D",
										"∃z:C. z ∈ D ∧ a ∈ rows(z)",
										BySets(coversT, inPart))
									_, other := d.ObtainAs[A](
										"z has a leader s, whose name is the part of every record of z",
										"∃s:A. s ∈ rows(z) ∧ (∀b:A. b ∈ rows(z) ⇒ part(b) = name(s))",
										BySets(leaders.At(z), held, descriptorsD))
									same := d.Have(
										"the leaders s and r both carry the name part(a), so they are one record",
										"s = r",
										BySets(named, inPart, leader, other, held, coversT, inD, functions.InjectiveOnDef))
									d.Show(
										"so r lies in z and in x, and z = x holds a",
										By(alone.At(x, z, r), same, inD, leader, other, held))
								}))
							c.Take(r)
							c.Show(
								"x is the part of r, its records lying in T",
								BySets(whole, leader, coversT, inD))
						}))
					partsIn := b.Have(
						"each part of T is a descriptor of D",
						"∀x:C. ∀r:A. x ∈ X₀ ∧ r ∈ T ∧ rows(x) = {a:A | a ∈ T ∧ part(a) = part(r)} ⇒ x ∈ D",
						Derive(func(c *Argument) {
							c.FixAs[C]("x")
							c.FixAs[A]("r")
							givenPart := c.Assume()
							z, held := c.ObtainAs[C](
								"r lies in a descriptor z of D",
								"∃z:C. z ∈ D ∧ r ∈ rows(z)",
								BySets(coversT, givenPart))
							sameRows := c.Have(
								"z is the part of r, as x is",
								"rows(z) = rows(x)",
								BySets(isPart.At(z), held, givenPart))
							inX := c.Have(
								"z is a descriptor",
								"z ∈ X₀",
								BySets(held, descriptorsD))
							same := c.Have(
								"distinct descriptors hold distinct records, so z = x",
								"z = x",
								By(sameRows, distinct, inX, givenPart, functions.InjectiveOnDef))
							c.Show(
								"so x lies in D",
								By(Normalized, same, held))
						}))
					b.Show(
						"so D is the set of the parts of T",
						BySets(partsIn, isPart, descriptorsD))
				})
			a.Backward(
				"the parts of T are disjoint descriptors covering T",
				func(b *Argument, isParts Fact) {
					b.Do(isParts.Rw())
					apart := b.Have(
						"distinct parts are disjoint",
						"∀x z:C. x ∈ «parts» ∧ z ∈ «parts» ∧ x ≠ z ⇒ disjoint(rows(x), rows(z))",
						Derive(func(c *Argument) {
							c.FixAs[C]("x")
							c.FixAs[C]("z")
							pair := c.Assume()
							_, _, onParts := c.Obtain2As[A, A](
								"x and z are the parts of records r and s of T",
								"∃r s:A. "+
									"    r ∈ T ∧ "+
									"    s ∈ T ∧ "+
									"    rows(x) = {a:A | a ∈ T ∧ part(a) = part(r)} ∧ "+
									"    rows(z) = {a:A | a ∈ T ∧ part(a) = part(s)}",
								By(pair))
							c.Cases(c.TermAs[Bool]("part(r) = part(s)"))
							c.When(
								"r and s lie in one part",
								func(e *Argument, same Fact) {
									sameRows := e.Have(
										"then x and z hold the same records",
										"rows(x) = rows(z)",
										BySets(same, onParts))
									one := e.Have(
										"so x = z, distinct descriptors holding distinct records",
										"x = z",
										By(sameRows, pair, distinct, functions.InjectiveOnDef))
									e.Show(
										"impossible, x and z being distinct",
										By(one, pair))
								})
							c.Otherwise(
								"r and s lie in different parts",
								func(e *Argument, differ Fact) {
									e.Show(
										"then no record lies in both",
										BySets(differ, onParts))
								})
						}))
					b.Show(
						"the parts are descriptors, disjoint and covering T",
						BySets(covered, apart))
				})
		}),
})}
