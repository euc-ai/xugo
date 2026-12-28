package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

// TrimRecords — the trimmed records are disk records: at the last round let the slabs of the
// batch have terminals within an area A ≤ 2^W and records with exponents and charges within a
// cap Z ≤ 2^H, and replace the records by the copies of TrimCopies, each with the exponent of
// its record and its charges, the exponent appended at the coordinate d. Then the copies, with
// the letters of their coded sockets and of their terminals, are disk records of width W and
// height H with a gate of d + 1 coordinates, once the height holds the d + 1 coordinates and is
// at least 9. A slab has at most A terminals and at most 2^W copies; a copy weighs at most 1,
// its exponent and its charges are those of a record, at most Z in size; and a copy has four
// distinct sockets coded one-to-one beside their reverses, so its letters are at most 1 in size
// and at most nine of them are not zero (LetterBounds).
var TrimRecords = trimRecordsThm{family.Add(registry.ProofEntry{
	Name: "TrimRecords",
	Key:  "prop_d42400fee87fd087",
	Reading: "The slabs q ∈ I have s(q) terminals and the kits Φ(q) of a stage, and d is " +
		"the number of coordinates of its gate; m, π, γ, ℓ, ν are the copies of TrimCopies " +
		"at every slab. The copy j of the slab q has the exponent Φ(q).exponent(π(q, j)), " +
		"the weight γ(q, j), the socket letters «socket letters» and the terminal letters " +
		"«terminal letters», and the charges of its record followed by its exponent.",
	Build: family.Theorem(Statement{
		Binders: "∀W H Z A:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀d:num. " +
			"∀Φ:(num → disk_slab_kit). " +
			"∀m:(num → num). " +
			"∀π:(num → num → num). " +
			"∀γ:(num → num → int). " +
			"∀ℓ:(num → num → num → num). " +
			"∀ν:(num → prod(prod(num, num), prod(num, num)) → num).",
		Hypotheses: []string{
			"Z ≤ 2 ^ H",
			"A ≤ 2 ^ W",
			"d + 1 ≤ H",
			"9 ≤ H",
			"∀q:num. q ∈ I ⇒ s(q) ≤ A",
			"∀q j:num. " +
				"    q ∈ I ∧ j < Φ(q).size ⇒ " +
				"    |Φ(q).exponent(j)| ≤ int_of_num(Z) ∧ (∀k:num. |Φ(q).charge(j, k)| ≤ int_of_num(Z))",
			"∀q:num. " +
				"    q ∈ I ⇒ " +
				"    «trimmed»(W, " +
				"        Φ(q).size, " +
				"        s(q), " +
				"        Φ(q).terminal, " +
				"        Φ(q).socket, " +
				"        Φ(q).weight, " +
				"        m(q), " +
				"        π(q), " +
				"        γ(q), " +
				"        ℓ(q), " +
				"        ν(q))",
		},
		Conclusion: "disk_records(W, " +
			"    H, " +
			"    d + 1, " +
			"    I, " +
			"    s, " +
			"    m, " +
			"    λq:num. λj:num. Φ(q).exponent(π(q, j)), " +
			"    γ, " +
			"    «socket letters»(Φ, π, ℓ, ν), " +
			"    «terminal letters»(Φ, π), " +
			"    «copy charges»(Φ, π, d))",
	},
		func(
			arg *Argument,
			W, H, Z, A *Expr[Nat],
			I *Expr[Set[Nat]],
			s *Arrow[Nat, Nat],
			d *Expr[Nat],
			Φ Term,
			m *Arrow[Nat, Nat],
			π *Arrow2[Nat, Nat, Nat],
			γ *Arrow2[Nat, Nat, Int],
			ℓ *Expr[Fun3[Nat, Nat, Nat, Nat]],
			ν *Arrow2[Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat],
			cap, area, gateFits, tall, fits, bounded, slabs Fact,
		) {
			bounds := arg.Have(
				"the gate fits the height, and every slab has bounded records with few letters",
				"d + 1 ≤ H ∧ "+
					"(∀i:num. "+
					"    i ∈ I ⇒ "+
					"    s(i) ≤ 2 ^ W ∧ "+
					"    m(i) ≤ 2 ^ W ∧ "+
					"    (∀j:num. "+
					"        j < m(i) ⇒ "+
					"        |γ(i, j)| ≤ int_of_num(1) ∧ "+
					"        |Φ(i).exponent(π(i, j))| ≤ int_of_num(2 ^ H) ∧ "+
					"        (∀k:num. "+
					"            |«copy charges»(Φ, π, d, i, j, k)| ≤ int_of_num(2 ^ H) ∧ "+
					"            |«socket letters»(Φ, π, ℓ, ν, i, j, k)| ≤ int_of_num(1) ∧ "+
					"            |«terminal letters»(Φ, π, i, j, k)| ≤ int_of_num(1)) ∧ "+
					"        card({k:num | k < 2 ^ W ∧ «socket letters»(Φ, π, ℓ, ν, i, j, k) ≠ int_of_num(0)}) + "+
					"        card({k:num | k < 2 * s(i) ∧ «terminal letters»(Φ, π, i, j, k) ≠ int_of_num(0)}) ≤ "+
					"        H))",
				SplitConj(
					Case(
						"the gate with its appended coordinate fits the height",
						By(gateFits)),
					Case(
						"the terminals and the copies of a slab fit the width, and each copy is bounded",
						Derive(func(p *Argument) {
							q := p.FixAs[Nat]("q")
							slabIn := p.Assume()
							slab := slabCopies(p, slabIn, slabs.At(q))
							p.Show(
								"the terminals and the copies fit the width, and each copy is bounded",
								SplitConjAll(
									Case(
										"the terminals fit the area, which fits the width",
										ByArith(slabIn, fits.At(q), area)),
									Case(
										"the copies fit the width",
										By(slab.room)),
									Case(
										"a copy is bounded and has few letters",
										Derive(func(u *Argument) {
											j := u.FixAs[Nat]("j")
											below := u.Assume()
											lying := u.Conjuncts(
												GroupPremises(below, slab.over.At(j)),
												"the copy lies over a record",
												"and weighs at most 1")
											lies, light := lying[0], lying[1]
											record := u.Conjuncts(
												GroupPremises(slabIn, lies, bounded.At(q, π.Apply(q, j))),
												"the record has an exponent within the cap",
												"and charges within the cap")
											exponent, charges := record[0], record[1]
											letters := u.Conjuncts(
												u.Have(
													"a copy with four distinct sockets, coded one-to-one beside their "+
														"reverses, has small letters, few of them not zero (LetterBounds)",
													"(∀k:num. |«socket letters»(Φ, π, ℓ, ν, q, j, k)| ≤ int_of_num(1)) ∧ "+
														"(∀k:num. |«terminal letters»(Φ, π, q, j, k)| ≤ int_of_num(1)) ∧ "+
														"card({k:num | k < 2 ^ W ∧ «socket letters»(Φ, π, ℓ, ν, q, j, k) ≠ int_of_num(0)}) + "+
														"card({k:num | k < 2 * s(q) ∧ «terminal letters»(Φ, π, q, j, k) ≠ int_of_num(0)}) ≤ "+
														"9",
													By(
														below,
														slab.distinct.At(j),
														slab.oneToOne,
														At(
															LetterBounds,
															W,
															s.Apply(q),
															m.Apply(q),
															u.Term("λi:num. Φ(q).terminal(π(q, i))"),
															u.Term("λi:num. Φ(q).bit(π(q, i))"),
															u.Term("«socket»(Φ(q).socket, π(q), ℓ(q))"),
															u.Term("ν(q)"),
															j))),
												"its socket letters are at most 1 in size",
												"so are its terminal letters",
												"and at most nine letters are not zero")
											socketLetters, terminalLetters, fewLetters := letters[0], letters[1], letters[2]
											charged := u.Have(
												"its charges are within the cap: those of its record below d, the exponent after",
												"∀k:num. |«copy charges»(Φ, π, d, q, j, k)| ≤ int_of_num(2 ^ H)",
												Derive(func(v *Argument) {
													k := v.FixAs[Nat]("k")
													v.Cases(v.TermAs[Bool]("k < d"))
													v.When(
														"below d the charge is that of the record",
														func(w *Argument, early Fact) {
															w.Show(
																"within the cap",
																ByArith(early, disk_knit.DiskCoordinateAppendDef, charges.At(k), cap))
														})
													v.Otherwise(
														"from d on it is the exponent",
														func(w *Argument, late Fact) {
															w.Show(
																"within the cap",
																ByArith(late, disk_knit.DiskCoordinateAppendDef, exponent, cap))
														})
												}))
											u.Show(
												"the copy is bounded and has few letters",
												SplitConjAll(
													Case(
														"it weighs at most 1",
														By(light)),
													Case(
														"its exponent is that of its record, within the cap",
														ByArith(exponent, cap)),
													Case(
														"its charges and its letters are bounded",
														Derive(func(v *Argument) {
															k := v.FixAs[Nat]("k")
															v.Show(
																"the charge and the two letters at k",
																By(charged.At(k), socketLetters.At(k), terminalLetters.At(k)))
														})),
													Case(
														"at most nine letters are not zero, and the height is at least 9",
														ByArith(fewLetters, tall))))
										}))))
						}))))
			arg.Show(
				"which is what disk records of width W and height H are",
				By(
					bounds,
					At(
						DiskRecordsDef,
						W,
						H,
						arg.TermAs[Nat]("d + 1"),
						I,
						s,
						m,
						arg.Term("λq:num. λj:num. Φ(q).exponent(π(q, j))"),
						γ,
						arg.Term("«socket letters»(Φ, π, ℓ, ν)"),
						arg.Term("«terminal letters»(Φ, π)"),
						arg.Term("«copy charges»(Φ, π, d)"))))
		}),
})}
