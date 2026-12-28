// convolution_origin_rows.go — the origin basis of a block and the rows
// built on it: the label sets of the truncated input and attached terms as
// packed sets, the three slots of each input query read off a packed origin
// label, the convolution coefficient of residue letters, the column of a row
// of exponents as a label of the attached term at the origin, and the finite
// integral row at the origin.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// PackedBasis — the label set of the truncated attached term at
// a site is the packed set of the words on the legs at that site with
// letters in the alphabet of each leg, and the origin basis of the input
// list is the packed set at the origin of its legs: the legs, sites and
// alphabets of the two lists are read off their query lists and packed
// site by site.
var PackedBasis = packedBasisThm{family.Add(registry.ProofEntry{
	Name: "PackedBasis",
	Key:  "prop_f93416de2f76e0ee",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀l L:num. " +
			"∀Yz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀Lz:set(num → num).",
		Hypotheses: []string{
			"finite(window_group(S, z).carrier)",
			"Yz = " +
				"λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x)",
			"Lz = " +
				"cone_term(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «inputs»), " +
				"    εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))",
		},
		Conclusion: "(∀e:(num → num). ∀v:(num → real). " +
			"    Yz(e).labels(v) = " +
			"    {label_pack(y) | " +
			"        y:num → num → num | " +
			"        y ∈ " +
			"        indexed_functions({i:num | «site»(i) = v}, " +
			"            λj:num. λc:num. 0, " +
			"            «attachedAlphabet»(L))}) ∧ " +
			"Lz = " +
			"{label_pack(y) | " +
			"    y:num → num → num | " +
			"    y ∈ " +
			"    indexed_functions({i:num | «inputSite»(i) = depth_site(&0)}, " +
			"        λj:num. λc:num. 0, " +
			"        «inputAlphabet»(l))}",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			// The site of each leg of the attached list: the taps and the
			// coefficient legs at the origin, the power leg of each query at
			// the depth of its line.
			{Name: "site", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 1, " +
				"                    conv_depth(g, rem(div(i - conv_leg_count(k, s), 3), s)), " +
				"                    depth_site(&0)), " +
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 1, " +
				"                        conv_depth(g, rem(div(i - «auxiliaryStart», 3), s)), " +
				"                        depth_site(&0)), " +
				"                    depth_site(&0)))))"},
			{Name: "inputSite", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            depth_site(&0)))"},
			// The alphabet of each leg at the level n: residues on the taps and
			// the coefficient legs, the exponents below n on the power legs.
			{Name: "inputAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            {λj:num. 0}))"},
			{Name: "attachedAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 0, «residues», number_labels(n)), " +
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 0, «residues», number_labels(n)), " +
				"                    {λj:num. 0}))))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
		l, L *Expr[Nat],
		Yz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		Lz *Expr[Set[Fun[Nat, Nat]]],
		finiteGroup, targetTerms, originBasis Fact,
	) {
		K := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
		inputs := a.TermAs[ConeContext[blockScalar]]("«inputs»")
		attached := a.TermAs[ConeContext[blockScalar]]("«attached»")
		legs := a.Conjuncts(
			GroupPremises(finiteGroup, At(QueryLegs, S, z, U, W, I1, I2, k, s, g, l, L)),
			"Count the legs of the input list",
			"Locate the legs of the input list",
			"Read the alphabets of the truncated input list",
			"Count the legs of the attached list",
			"Locate the legs of the attached list",
			"Read the alphabets of the truncated attached list")
		a.Do(SplitConj(Case(
			"At every site the labels of the truncated attached term pack the alphabets of its legs",
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				v := b.FixAs[Fun[Nat, Real]]("v")
				b.Do(Simp(Fwd(targetTerms)))
				b.Show(
					"Pack the legs of the attached list at the site",
					By(
						legs[4],
						legs[5].At(e),
						At(
							QueryLabels,
							K,
							attached,
							L,
							a.Term("«site»"),
							a.Term("«attachedAlphabet»(L)"),
							e,
							v)))
			})), Case(
			"The origin basis packs the alphabets of the input legs at the origin",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(originBasis)))
				b.Show(
					"Pack the legs of the input list at the origin",
					By(
						legs[1],
						legs[2].At(a.Term("εx:(num → num). x ∈ cone_assignments(«inputs»)")),
						At(
							QueryLabels,
							K,
							inputs,
							l,
							a.Term("«inputSite»"),
							a.Term("«inputAlphabet»(l)"),
							a.Term("εx:(num → num). x ∈ cone_assignments(«inputs»)"),
							a.Term("depth_site(&0)"))))
			}))))
	}),
})}

// OriginLabels — a packed origin label of the input list, read
// at a leg of an input query, carries a residue on the tap leg, an exponent
// below the level on the coefficient leg, and zero on the power leg: the
// power leg sits at the depth of its line, away from the origin, so the
// packed word is the default there, and the other two legs are at the
// origin with their alphabets.
var OriginLabels = originLabelsThm{family.Add(registry.ProofEntry{
	Name: "OriginLabels",
	Key:  "prop_f69d7c3c4d35f92c",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀k s l:num. " +
			"∀g:real. " +
			"∀Lz:set(num → num). " +
			"∀u:(num → num). " +
			"∀i:num.",
		Hypotheses: []string{
			"Lz = " +
				"{label_pack(y) | " +
				"    y:num → num → num | " +
				"    y ∈ " +
				"    indexed_functions({slot:num | «inputSite»(slot) = depth_site(&0)}, " +
				"        λj:num. λc:num. 0, " +
				"        «inputAlphabet»(l))}",
			"&0 < g",
			"u ∈ Lz",
			"2 * k ≤ i",
			"i < conv_leg_count(k, s)",
		},
		Conclusion: "(rem(i - 2 * k, 3) = 0 ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier) ∧ " +
			"(rem(i - 2 * k, 3) = 2 ⇒ u(num_pair(i, 0)) < l) ∧ " +
			"(rem(i - 2 * k, 3) = 1 ⇒ u(num_pair(i, 0)) = 0)",
		Abbrev: Abbrev{
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			{Name: "inputSite", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            depth_site(&0)))"},
			{Name: "inputAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            {λj:num. 0}))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		k, s, l *Expr[Nat],
		g *Expr[Real],
		Lz *Expr[Set[Fun[Nat, Nat]]],
		u *Arrow[Nat, Nat],
		i *Expr[Nat],
		packed, positive, label, afterTaps, beforeOutputs Fact,
	) {
		preimage := a.Have(
			"The label packs a word on the legs at the origin",
			"∃y:(num → num → num). "+
				"    y ∈ "+
				"    indexed_functions({slot:num | «inputSite»(slot) = depth_site(&0)}, "+
				"        λj:num. λc:num. 0, "+
				"        «inputAlphabet»(l)) ∧ "+
				"    u = label_pack(y)",
			BySets(label, packed))
		y, packedWord := a.UnpackAs[Fun2[Nat, Nat, Nat]](preimage, "y")
		word := a.Conjuncts(
			packedWord,
			"The word lies in the indexed family of the legs at the origin",
			"The label packs the word")
		family := a.Simplified(word[0], Fwd(indexed_functions.IndexedFunctionsDef))
		later := a.Have(
			"The leg is past the input taps",
			"¬(i < 2 * k)",
			ByArith(afterTaps))
		value := a.Have(
			"The number at the leg is the first entry of its word",
			"u(num_pair(i, 0)) = y(i, 0)",
			By(Normalized, word[1], At(index_placement.LabelPackEval, y, i, a.TermAs[Nat]("0"))))
		apart := a.Have(
			"The depth of a line lies apart from the origin",
			"conv_depth(g, rem(div(i - 2 * k, 3), s + 1)) ≠ depth_site(&0)",
			By(positive, ConvDepthDef, At(PositiveSites, g, a.Term("rem(div(i - 2 * k, 3), s + 1)"))))
		support := a.Have(
			"The word is in the leg's alphabet when the leg sits at the origin and the default otherwise",
			"(«inputSite»(i) = depth_site(&0) ⇒ y(i) ∈ «inputAlphabet»(l, i)) ∧ "+
				"(«inputSite»(i) ≠ depth_site(&0) ⇒ y(i) = λc:num. 0)",
			By(family))
		entries := a.Have(
			"At the origin the word carries a letter of the leg's alphabet, elsewhere the default",
			"(rem(i - 2 * k, 3) ≠ 1 ⇒ y(i) ∈ «inputAlphabet»(l, i)) ∧ "+
				"(rem(i - 2 * k, 3) = 1 ⇒ y(i) = λc:num. 0)",
			By(later, apart, beforeOutputs, support))
		components := a.Conjuncts(
			entries,
			"Use the alphabet at the origin",
			"Use the default away from the origin")
		a.Do(SplitConj(Case(
			"The two legs at the origin carry a residue and an exponent",
			Derive(func(b *Argument) {
				b.Do(SplitConj(Case(
					"The tap leg carries a residue",
					Derive(func(c *Argument) {
						tap := c.Assume()
						input := c.Have(
							"The word carries a residue label at the tap",
							"y(i) ∈ «residues»",
							ByArith(later, beforeOutputs, components[0], tap))
						representative := c.Have(
							"Choose the residue the label encodes",
							"∃a:num. a ∈ S.ring(z).carrier ∧ y(i) = number_label(a)",
							BySets(input))
						letter, isLetter := c.UnpackAs[Nat](representative, "a")
						c.Show(
							"The first entry of a residue label is the residue",
							By(isLetter, value, At(site_tensor.NumberLabelDef, letter, a.TermAs[Nat]("0"))))
					})), Case(
					"The coefficient leg carries an exponent below the level",
					Derive(func(c *Argument) {
						coefficient := c.Assume()
						bounded := c.Have(
							"The word carries a truncated exponent label at the coefficient leg",
							"y(i) ∈ number_labels(l)",
							ByArith(later, beforeOutputs, components[0], coefficient))
						exponent := c.Have(
							"Choose the exponent the label encodes",
							"∃a:num. a < l ∧ y(i) = number_label(a)",
							BySets(bounded))
						power, isPower := c.UnpackAs[Nat](exponent, "a")
						c.Show(
							"The first entry of an exponent label is the exponent",
							By(isPower, value, At(site_tensor.NumberLabelDef, power, a.TermAs[Nat]("0"))))
					}))))
			})), Case(
			"The power leg lies off the origin and carries zero",
			Derive(func(b *Argument) {
				power := b.Assume()
				b.Show(
					"The default word has zero as its first entry",
					By(value, power, components[0], components[1]))
			}))))
	}),
})}

// OutputResidue — the convolution coefficient of a word of
// residues is a residue: it is a finite sum over the diagonal of products
// of two letters of the word, each a residue.
var OutputResidue = outputResidueThm{family.Add(registry.ProofEntry{
	Name: "OutputResidue",
	Key:  "prop_4502a9cf878d5367",
	Build: family.Theorem(Statement{
		Binders:    "∀S:window_system(D). ∀z:D. ∀k m:num. ∀y:(num → num).",
		Hypotheses: []string{"comm_ring_on(S.ring(z))", "∀i:num. i < 2 * k ⇒ y(i) ∈ S.ring(z).carrier"},
		Conclusion: "conv_coeff(S.ring(z), k, m, y) ∈ S.ring(z).carrier",
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		k, m *Expr[Nat],
		y *Arrow[Nat, Nat],
		ring, letters Fact,
	) {
		a.Do(Simp(Fwd(ConvCoeffDef), Fwd(ConvDiagDef)))
		diagonal := a.Have(
			"The diagonal is a finite set of input positions",
			"finite({i:num | i < k ∧ i ≤ m ∧ m - i < k})",
			BySets(
				At(num_segment.FiniteBelowStrict, k),
				At(
					finite_set.FiniteSubset,
					a.Term("{i:num | i < k ∧ i ≤ m ∧ m - i < k}"),
					a.Term("{j:num | j < k}"))))
		products := a.Have(
			"Each term is a product of two letters of the word",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < k ∧ i ≤ m ∧ m - i < k}"},
				Conclusion: "S.ring(z).mul(y(i), y(k + (m - i))) ∈ S.ring(z).carrier",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				point := b.Assume()
				limits := b.Have(
					"Both positions are among the 2k inputs",
					"i < 2 * k ∧ k + (m - i) < 2 * k",
					ByArith(point))
				b.Show(
					"The product of two residues is a residue",
					By(
						limits,
						letters.At(i),
						letters.At(b.Term("k + (m - i)")),
						At(comm_ring.MulIn.Read(ring), b.Term("y(i)"), b.Term("y(k + (m - i))"))))
			}))
		a.Show(
			"A finite sum of residues is a residue",
			By(
				diagonal,
				products,
				At(
					finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ring)),
					a.Term("{i:num | i < k ∧ i ≤ m ∧ m - i < k}"),
					a.Term("λi:num. S.ring(z).mul(y(i), y(k + (m - i)))"))))
	}),
})}

// PackedRow — the column of a row of exponents over an origin
// label is a label of the truncated attached term at the origin: at each
// leg at the origin the column carries a letter of the leg's alphabet, a
// residue on a tap or coefficient leg and an exponent below the level on
// a power leg, and the default word elsewhere; the tap letters are read off
// the origin label, the output coefficients are their convolutions, and the
// auxiliary queries read zero and the input exponents.
var PackedRow = packedRowThm{family.Add(registry.ProofEntry{
	Name: "PackedRow",
	Key:  "prop_58df43ccad9dcd81",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀l L:num. " +
			"∀Lz:set(num → num). " +
			"∀Yz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀u d e:(num → num).",
		Hypotheses: []string{
			"finite(window_group(S, z).carrier)",
			"window_ring_on(S, z)",
			"0 < s",
			"&0 < g",
			"0 < L",
			"l ≤ L",
			"Lz = " +
				"cone_term(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «inputs»), " +
				"    εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))",
			"Yz = " +
				"λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x)",
			"u ∈ Lz",
			"∀r:num. r < conv_output_count(k, s) ⇒ d(r) < L",
		},
		Conclusion: "«column»(u, d) ∈ Yz(e).labels(depth_site(&0))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			{Name: "residues", Text: "{number_label(a) | a:num | a ∈ S.ring(z).carrier}"},
			{Name: "site", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 1, " +
				"                    conv_depth(g, rem(div(i - conv_leg_count(k, s), 3), s)), " +
				"                    depth_site(&0)), " +
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 1, " +
				"                        conv_depth(g, rem(div(i - «auxiliaryStart», 3), s)), " +
				"                        depth_site(&0)), " +
				"                    depth_site(&0)))))"},
			{Name: "inputSite", Text: "λi:num. " +
				"    COND(i < 2 * k, " +
				"        depth_site(&0), " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 1, " +
				"                conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"                depth_site(&0)), " +
				"            depth_site(&0)))"},
			{Name: "inputAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            {λj:num. 0}))"},
			{Name: "attachedAlphabet", Text: "λn:num. λi:num. " +
				"    COND(i < 2 * k, " +
				"        «residues», " +
				"        COND(i < conv_leg_count(k, s), " +
				"            COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(n)), " +
				"            COND(i < «auxiliaryStart», " +
				"                COND(rem(i - conv_leg_count(k, s), 3) = 0, «residues», number_labels(n)), " +
				"                COND(i < «attachedLegs», " +
				"                    COND(rem(i - «auxiliaryStart», 3) = 0, «residues», number_labels(n)), " +
				"                    {λj:num. 0}))))"},
			// The letter of the column at the leg i: the tap letters of the
			// origin label, its input queries with the active coefficient legs
			// cleared, the output queries at the convolution coefficients and
			// the exponents of the row, the auxiliary queries at zero and the
			// input exponents.
			{Name: "columnValue", Text: "λu exponents:(num → num). λi:num. " +
				"    number_label(COND(i < 2 * k, " +
				"            u(num_pair(i, 0)), " +
				"            COND(i < conv_leg_count(k, s), " +
				"                COND(rem(i - 2 * k, 3) = 2 ∧ rem(div(i - 2 * k, 3), s + 1) < s, " +
				"                    0, " +
				"                    u(num_pair(i, 0))), " +
				"                COND(i < «auxiliaryStart», " +
				"                    COND(rem(i - conv_leg_count(k, s), 3) = 0, " +
				"                        conv_coeff(S.ring(z), " +
				"                            k, " +
				"                            div(div(i - conv_leg_count(k, s), 3), s), " +
				"                            λa:num. u(num_pair(a, 0))), " +
				"                        COND(rem(i - conv_leg_count(k, s), 3) = 2, " +
				"                            exponents(div(i - conv_leg_count(k, s), 3)), " +
				"                            0)), " +
				"                    COND(i < «attachedLegs», " +
				"                        COND(rem(i - «auxiliaryStart», 3) = 0, " +
				"                            S.ring(z).zero, " +
				"                            COND(rem(i - «auxiliaryStart», 3) = 2, " +
				"                                u(num_pair(conv_leg(k, " +
				"                                            s, " +
				"                                            div(div(i - «auxiliaryStart», 3), s), " +
				"                                            rem(div(i - «auxiliaryStart», 3), s)) + " +
				"                                        2, " +
				"                                        0)), " +
				"                                0)), " +
				"                        0)))))"},
			{Name: "column", Text: "λu exponents:(num → num). label_pack(«columnValue»(u, exponents))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A letter of one of the three slots of a query: a residue at the tap,
		// zero at the power leg and an exponent below the level at the
		// coefficient leg; its number label lies in the alphabet of the slot
		// when the slot sits at the origin and is the default word otherwise.
		querySlots := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀L t x:num. ∀v:(num → real).",
			Hypotheses: []string{
				"0 < L",
				"t < 3",
				"(t = 0 ⇒ x ∈ S.ring(z).carrier) ∧ (t = 1 ⇒ x = 0) ∧ (t = 2 ⇒ x < L)",
			},
			Conclusion: "(COND(t = 1, v, depth_site(&0)) = depth_site(&0) ⇒ " +
				"    number_label(x) ∈ COND(t = 0, «residues», number_labels(L))) ∧ " +
				"(COND(t = 1, v, depth_site(&0)) ≠ depth_site(&0) ⇒ number_label(x) = λc:num. 0)",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			L, t, x *Expr[Nat],
			v *Arrow[Nat, Real],
			positive, slot, letter Fact,
		) {
			zero := a.Have(
				"The label of zero is the default word",
				"number_label(0) = λc:num. 0",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(site_tensor.NumberLabelDef)))
					b.Do(Funext())
					b.Fix()
					b.Show(
						"Both sides vanish at every index",
						ByArith())
				}))
			kept := a.Have(
				"Zero is an exponent below the level",
				"number_label(0) ∈ number_labels(L)",
				BySets(positive))
			residue := a.Have(
				"At the tap the letter is a residue label",
				"t = 0 ⇒ number_label(x) ∈ «residues»",
				BySets(letter))
			bounded := a.Have(
				"At the coefficient leg the letter is an exponent below the level",
				"t = 2 ⇒ number_label(x) ∈ number_labels(L)",
				BySets(letter, At(site_tensor.NumberLabelsDef, L)))
			alternatives := a.Have(
				"The slot is one of the three",
				"t = 0 ∨ t = 1 ∨ t = 2",
				ByArith(slot))
			a.Show(
				"Read the letter in each of the three slots",
				By(alternatives, zero, kept, residue, bounded, letter))
		})
		// The legs of an input query: the column reads the origin label
		// there, with the coefficient leg of an active line cleared to zero.
		inputSlot := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀k s l L:num. ∀g:real. ∀u:(num → num). ∀i:num.",
			Hypotheses: []string{
				"l ≤ L",
				"0 < L",
				"∀i:num. " +
					"    2 * k ≤ i ∧ i < conv_leg_count(k, s) ⇒ " +
					"    (rem(i - 2 * k, 3) = 0 ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier) ∧ " +
					"    (rem(i - 2 * k, 3) = 2 ⇒ u(num_pair(i, 0)) < l) ∧ " +
					"    (rem(i - 2 * k, 3) = 1 ⇒ u(num_pair(i, 0)) = 0)",
				"2 * k ≤ i",
				"i < conv_leg_count(k, s)",
			},
			Conclusion: "(COND(rem(i - 2 * k, 3) = 1, " +
				"        conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), " +
				"        depth_site(&0)) = " +
				"    depth_site(&0) ⇒ " +
				"    number_label(«inputValue»(i)) ∈ " +
				"    COND(rem(i - 2 * k, 3) = 0, «residues», number_labels(L))) ∧ " +
				"(COND(rem(i - 2 * k, 3) = 1, conv_depth(g, rem(div(i - 2 * k, 3), s + 1)), depth_site(&0)) ≠ " +
				"    depth_site(&0) ⇒ " +
				"    number_label(«inputValue»(i)) = λc:num. 0)",
			Abbrev: Abbrev{
				{Name: "inputValue", Text: "λi:num. " +
					"    COND(rem(i - 2 * k, 3) = 2 ∧ rem(div(i - 2 * k, 3), s + 1) < s, 0, u(num_pair(i, 0)))"},
			},
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			k, s, l, L *Expr[Nat],
			g *Expr[Real],
			u *Arrow[Nat, Nat],
			i *Expr[Nat],
			cutoffs, positive, slots, afterTaps, beforeOutputs Fact,
		) {
			index := a.Have(
				"The leg is one of the three slots of its query",
				"rem(i - 2 * k, 3) < 3",
				ByArith())
			valid := a.Have(
				"The letter of the column at the leg fits its slot",
				"(rem(i - 2 * k, 3) = 0 ⇒ «inputValue»(i) ∈ S.ring(z).carrier) ∧ "+
					"(rem(i - 2 * k, 3) = 1 ⇒ «inputValue»(i) = 0) ∧ "+
					"(rem(i - 2 * k, 3) = 2 ⇒ «inputValue»(i) < L)",
				ByArith(slots.At(i), beforeOutputs, positive, cutoffs, afterTaps))
			a.Show(
				"Read the letter in its slot",
				By(
					At(
						querySlots,
						S,
						z,
						L,
						a.Term("rem(i - 2 * k, 3)"),
						a.Term("«inputValue»(i)"),
						a.Term("conv_depth(g, rem(div(i - 2 * k, 3), s + 1))")),
					positive,
					index,
					valid))
		})
		// The legs of an output query: the convolution coefficient of the tap
		// letters, the exponent of the row and zero at the power leg.
		outputSlot := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀k s L:num. ∀g:real. ∀u d:(num → num). ∀i:num.",
			Hypotheses: []string{
				"0 < L",
				"∀r:num. r < conv_output_count(k, s) ⇒ d(r) < L",
				"∀r:num. conv_coeff(S.ring(z), k, div(r, s), λa:num. u(num_pair(a, 0))) ∈ S.ring(z).carrier",
				"conv_leg_count(k, s) ≤ i",
				"i < «auxiliaryStart»",
			},
			Conclusion: "(COND(rem(i - conv_leg_count(k, s), 3) = 1, " +
				"        conv_depth(g, rem(div(i - conv_leg_count(k, s), 3), s)), " +
				"        depth_site(&0)) = " +
				"    depth_site(&0) ⇒ " +
				"    number_label(«outputValue»(i)) ∈ " +
				"    COND(rem(i - conv_leg_count(k, s), 3) = 0, «residues», number_labels(L))) ∧ " +
				"(COND(rem(i - conv_leg_count(k, s), 3) = 1, " +
				"        conv_depth(g, rem(div(i - conv_leg_count(k, s), 3), s)), " +
				"        depth_site(&0)) ≠ " +
				"    depth_site(&0) ⇒ " +
				"    number_label(«outputValue»(i)) = λc:num. 0)",
			Abbrev: Abbrev{
				{Name: "outputValue", Text: "λi:num. " +
					"    COND(rem(i - conv_leg_count(k, s), 3) = 0, " +
					"        conv_coeff(S.ring(z), " +
					"            k, " +
					"            div(div(i - conv_leg_count(k, s), 3), s), " +
					"            λa:num. u(num_pair(a, 0))), " +
					"        COND(rem(i - conv_leg_count(k, s), 3) = 2, d(div(i - conv_leg_count(k, s), 3)), 0))"},
			},
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			k, s, L *Expr[Nat],
			g *Expr[Real],
			u, d *Arrow[Nat, Nat],
			i *Expr[Nat],
			positive, bounded, coefficients, afterInputs, beforeAuxiliary Fact,
		) {
			index := a.Have(
				"The leg is one of the three slots of its query",
				"rem(i - conv_leg_count(k, s), 3) < 3",
				ByArith())
			valid := a.Have(
				"The letter of the column at the leg fits its slot",
				"(rem(i - conv_leg_count(k, s), 3) = 0 ⇒ «outputValue»(i) ∈ S.ring(z).carrier) ∧ "+
					"(rem(i - conv_leg_count(k, s), 3) = 1 ⇒ «outputValue»(i) = 0) ∧ "+
					"(rem(i - conv_leg_count(k, s), 3) = 2 ⇒ «outputValue»(i) < L)",
				Derive(func(b *Argument) {
					query := b.Have(
						"The leg belongs to one of the output queries",
						"div(i - conv_leg_count(k, s), 3) < conv_output_count(k, s)",
						ByArith(beforeAuxiliary, afterInputs))
					b.Show(
						"The coefficient is a residue and the exponent lies below the level",
						ByArith(
							positive,
							query,
							bounded.At(a.Term("div(i - conv_leg_count(k, s), 3)")),
							coefficients.At(a.Term("div(i - conv_leg_count(k, s), 3)"))))
				}))
			a.Show(
				"Read the letter in its slot",
				By(
					At(
						querySlots,
						S,
						z,
						L,
						a.Term("rem(i - conv_leg_count(k, s), 3)"),
						a.Term("«outputValue»(i)"),
						a.Term("conv_depth(g, rem(div(i - conv_leg_count(k, s), 3), s))")),
					positive,
					index,
					valid))
		})
		// The legs of an auxiliary query of a ratio: zero at the tap, the
		// exponent of the input query of its variable on its line at the
		// coefficient leg, and zero at the power leg.
		seedSlot := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀k s l L:num. ∀g:real. ∀u:(num → num). ∀i:num.",
			Hypotheses: []string{
				"0 < L",
				"l ≤ L",
				"0 < s",
				"∀i:num. " +
					"    2 * k ≤ i ∧ i < conv_leg_count(k, s) ⇒ " +
					"    (rem(i - 2 * k, 3) = 0 ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier) ∧ " +
					"    (rem(i - 2 * k, 3) = 2 ⇒ u(num_pair(i, 0)) < l) ∧ " +
					"    (rem(i - 2 * k, 3) = 1 ⇒ u(num_pair(i, 0)) = 0)",
				"S.ring(z).zero ∈ S.ring(z).carrier",
				"«auxiliaryStart» ≤ i",
				"i < «attachedLegs»",
			},
			Conclusion: "(COND(rem(i - «auxiliaryStart», 3) = 1, " +
				"        conv_depth(g, rem(div(i - «auxiliaryStart», 3), s)), " +
				"        depth_site(&0)) = " +
				"    depth_site(&0) ⇒ " +
				"    number_label(«auxiliaryValue»(i)) ∈ " +
				"    COND(rem(i - «auxiliaryStart», 3) = 0, «residues», number_labels(L))) ∧ " +
				"(COND(rem(i - «auxiliaryStart», 3) = 1, " +
				"        conv_depth(g, rem(div(i - «auxiliaryStart», 3), s)), " +
				"        depth_site(&0)) ≠ " +
				"    depth_site(&0) ⇒ " +
				"    number_label(«auxiliaryValue»(i)) = λc:num. 0)",
			Abbrev: Abbrev{
				{Name: "variable", Text: "div(div(i - «auxiliaryStart», 3), s)"},
				{Name: "line", Text: "rem(div(i - «auxiliaryStart», 3), s)"},
				{Name: "auxiliaryValue", Text: "λi:num. " +
					"    COND(rem(i - «auxiliaryStart», 3) = 0, " +
					"        S.ring(z).zero, " +
					"        COND(rem(i - «auxiliaryStart», 3) = 2, " +
					"            u(num_pair(conv_leg(k, " +
					"                        s, " +
					"                        div(div(i - «auxiliaryStart», 3), s), " +
					"                        rem(div(i - «auxiliaryStart», 3), s)) + " +
					"                    2, " +
					"                    0)), " +
					"            0))"},
			},
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			k, s, l, L *Expr[Nat],
			g *Expr[Real],
			u *Arrow[Nat, Nat],
			i *Expr[Nat],
			positive, cutoffs, lines, slots, zero, afterOutputs, beforeEnd Fact,
		) {
			index := a.Have(
				"The leg is one of the three slots of its query",
				"rem(i - «auxiliaryStart», 3) < 3",
				ByArith())
			valid := a.Have(
				"The letter of the column at the leg fits its slot",
				"(rem(i - «auxiliaryStart», 3) = 0 ⇒ «auxiliaryValue»(i) ∈ S.ring(z).carrier) ∧ "+
					"(rem(i - «auxiliaryStart», 3) = 1 ⇒ «auxiliaryValue»(i) = 0) ∧ "+
					"(rem(i - «auxiliaryStart», 3) = 2 ⇒ «auxiliaryValue»(i) < L)",
				Derive(func(b *Argument) {
					query := b.Have(
						"The leg belongs to one of the 2k · s auxiliary queries",
						"div(i - «auxiliaryStart», 3) < 2 * k * s",
						ByArith(beforeEnd, afterOutputs))
					parts := b.Have(
						"The query belongs to one of the 2k variables on one of the s active lines",
						"«variable» < 2 * k ∧ «line» < s",
						ByArith(lines, query))
					position := b.Have(
						"The coefficient leg of the input query of that variable on that line is one of the input legs",
						"2 * k ≤ conv_leg(k, s, «variable», «line») + 2 ∧ "+
							"conv_leg(k, s, «variable», «line») + 2 < conv_leg_count(k, s) ∧ "+
							"rem(conv_leg(k, s, «variable», «line») + 2 - 2 * k, 3) = 2",
						Derive(func(c *Argument) {
							next := c.Have(
								"The next variable is still among the 2k",
								"«variable» + 1 ≤ 2 * k",
								ByArith(parts))
							period := c.Have(
								"Scale by the s + 1 lines of the input list",
								"(«variable» + 1) * (s + 1) ≤ 2 * k * (s + 1)",
								ByArith(next))
							offset := c.Have(
								"Past the taps the leg is two more than a multiple of three",
								"conv_leg(k, s, «variable», «line») + 2 - 2 * k = («variable» * (s + 1) + «line») * 3 + 2",
								ByArith(At(ConvLegDef, k, s, c.Term("«variable»"), c.Term("«line»"))))
							c.Show(
								"The leg lies in the input range with the remainder of a coefficient leg",
								ByArith(
									parts,
									period,
									offset,
									At(ConvLegDef, k, s, c.Term("«variable»"), c.Term("«line»")),
									At(ConvLegCountDef, k, s),
									At(nat_div_mod.DivModMultAdd, c.Term("3"), c.Term("2"), c.Term("«variable» * (s + 1) + «line»"))))
						}))
					exponent := b.Have(
						"The input exponent at that leg lies below the input level",
						"u(num_pair(conv_leg(k, s, «variable», «line») + 2, 0)) < l",
						By(slots.At(a.Term("conv_leg(k, s, «variable», «line») + 2")), position))
					b.Show(
						"Zero is a residue and the input exponent lies below the level",
						ByArith(exponent, cutoffs, zero, positive))
				}))
			a.Show(
				"Read the letter in its slot",
				By(
					At(
						querySlots,
						S,
						z,
						L,
						a.Term("rem(i - «auxiliaryStart», 3)"),
						a.Term("«auxiliaryValue»(i)"),
						a.Term("conv_depth(g, rem(div(i - «auxiliaryStart», 3), s))")),
					positive,
					index,
					valid))
		})
		// At every leg the letter of the column lies in the alphabet of the
		// leg when the leg sits at the origin, and is the default word
		// otherwise.
		labelComponents := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀k s l L:num. ∀g:real. ∀u d:(num → num). ∀i:num.",
			Hypotheses: []string{
				"∀i:num. i < 2 * k ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier",
				"0 < L",
				"l ≤ L",
				"0 < s",
				"∀i:num. " +
					"    2 * k ≤ i ∧ i < conv_leg_count(k, s) ⇒ " +
					"    (rem(i - 2 * k, 3) = 0 ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier) ∧ " +
					"    (rem(i - 2 * k, 3) = 2 ⇒ u(num_pair(i, 0)) < l) ∧ " +
					"    (rem(i - 2 * k, 3) = 1 ⇒ u(num_pair(i, 0)) = 0)",
				"∀r:num. r < conv_output_count(k, s) ⇒ d(r) < L",
				"∀r:num. conv_coeff(S.ring(z), k, div(r, s), λa:num. u(num_pair(a, 0))) ∈ S.ring(z).carrier",
				"S.ring(z).zero ∈ S.ring(z).carrier",
			},
			Conclusion: "(«site»(i) = depth_site(&0) ⇒ «columnValue»(u, d, i) ∈ «attachedAlphabet»(L, i)) ∧ " +
				"(«site»(i) ≠ depth_site(&0) ⇒ «columnValue»(u, d, i) = λc:num. 0)",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			k, s, l, L *Expr[Nat],
			g *Expr[Real],
			u, d *Arrow[Nat, Nat],
			i *Expr[Nat],
			letters, positive, cutoffs, lines, slots, bounded, coefficients, zero Fact,
		) {
			a.Cases(a.TermAs[Bool]("i < 2 * k"))
			a.When(
				"A tap carries a letter of the origin label",
				func(b *Argument, tap Fact) {
					residue := b.Have(
						"The letter is a residue label",
						"number_label(u(num_pair(i, 0))) ∈ «residues»",
						BySets(letters.At(i), tap))
					b.Show(
						"The tap sits at the origin with the residues as its alphabet",
						By(residue, tap))
				})
			a.Otherwise(
				"Past the taps the leg belongs to a query or lies beyond the list",
				func(b *Argument, pastTaps Fact) {
					b.Cases(b.TermAs[Bool]("i < conv_leg_count(k, s)"))
					b.When(
						"A leg of an input query",
						func(c *Argument, inputRange Fact) {
							afterTaps := c.Have(
								"The leg is past the taps",
								"2 * k ≤ i",
								ByArith(pastTaps))
							c.Show(
								"Read the slot of the input query",
								By(
									pastTaps,
									inputRange,
									cutoffs,
									positive,
									slots,
									afterTaps,
									At(inputSlot, S, z, k, s, l, L, g, u, i)))
						})
					b.Otherwise(
						"Past the input queries",
						func(c *Argument, pastInputs Fact) {
							c.Cases(c.TermAs[Bool]("i < «auxiliaryStart»"))
							c.When(
								"A leg of an output query",
								func(d1 *Argument, outputRange Fact) {
									afterInputs := d1.Have(
										"The leg is past the input queries",
										"conv_leg_count(k, s) ≤ i",
										ByArith(pastInputs))
									d1.Show(
										"Read the slot of the output query",
										By(
											pastTaps,
											pastInputs,
											outputRange,
											positive,
											bounded,
											coefficients,
											afterInputs,
											At(outputSlot, S, z, k, s, L, g, u, d, i)))
								})
							c.Otherwise(
								"Past the output queries",
								func(d1 *Argument, pastOutputs Fact) {
									d1.Cases(d1.TermAs[Bool]("i < «attachedLegs»"))
									d1.When(
										"A leg of an auxiliary query",
										func(d2 *Argument, auxiliaryRange Fact) {
											afterOutputs := d2.Have(
												"The leg is past the output queries",
												"«auxiliaryStart» ≤ i",
												ByArith(pastOutputs))
											d2.Show(
												"Read the slot of the auxiliary query",
												By(
													pastTaps,
													pastInputs,
													pastOutputs,
													auxiliaryRange,
													positive,
													cutoffs,
													lines,
													slots,
													zero,
													afterOutputs,
													At(seedSlot, S, z, k, s, l, L, g, u, i)))
										})
									d1.Otherwise(
										"Beyond the last leg the column carries the default word",
										func(d2 *Argument, pastEnd Fact) {
											defaultWord := d2.Have(
												"The label of zero is the default word",
												"number_label(0) = λc:num. 0",
												Derive(func(d3 *Argument) {
													d3.Do(Simp(Fwd(site_tensor.NumberLabelDef)))
													d3.Do(Funext())
													d3.Fix()
													d3.Show(
														"Both sides vanish at every index",
														ByArith())
												}))
											defaultLabel := d2.Have(
												"The default word is the one label of a leg beyond the list",
												"number_label(0) ∈ {λj:num. 0}",
												BySets(defaultWord))
											d2.Show(
												"Beyond the list every leg is at the origin with the default alphabet",
												By(pastTaps, pastInputs, pastOutputs, pastEnd, defaultLabel))
										})
								})
						})
				})
		})
		// A word whose letter at each leg at the origin lies in the leg's
		// alphabet, and is the default elsewhere, packs to a label of the
		// packed set.
		packComponents := ctx.Lemma(Statement{
			Binders: "∀T:(num → num → real). ∀P:(num → set(num → num)). ∀F:(num → num → num).",
			Hypotheses: []string{
				"∀i:num. (T(i) = depth_site(&0) ⇒ F(i) ∈ P(i)) ∧ (T(i) ≠ depth_site(&0) ⇒ F(i) = λc:num. 0)",
			},
			Conclusion: "label_pack(F) ∈ " +
				"{label_pack(y) | " +
				"    y:num → num → num | " +
				"    y ∈ indexed_functions({i:num | T(i) = depth_site(&0)}, λj:num. λc:num. 0, P)}",
		}, func(
			a *Argument,
			T *Arrow[Nat, Fun[Nat, Real]],
			P *Arrow[Nat, Set[Fun[Nat, Nat]]],
			F *Arrow[Nat, Fun[Nat, Nat]],
			components Fact,
		) {
			legsAtOrigin := a.Let("origins", a.Term("{i:num | T(i) = depth_site(&0)}"))
			indexed := a.Have(
				"The word is an indexed family over the legs at the origin",
				"F ∈ indexed_functions(origins, λj:num. λc:num. 0, P)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(indexed_functions.IndexedFunctionsDef)))
					b.Show(
						"Each letter is in its alphabet at the origin and the default elsewhere",
						BySets(components, legsAtOrigin))
				}))
			a.Show(
				"The packed word is the pack of a member of the family",
				BySets(indexed))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s *Expr[Nat],
			g *Expr[Real],
			l, L *Expr[Nat],
			Lz *Expr[Set[Fun[Nat, Nat]]],
			Yz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			u, d, e *Arrow[Nat, Nat],
			finiteGroup, ringOn, lines, positiveG, positiveL, cutoffs, originBasis, targetTerms, label, bounded Fact,
		) {
			letters := a.Have(
				"The tap letters of the origin label are residues",
				"∀i:num. i < 2 * k ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier",
				a.ForEach(func(i *Expr[Nat]) Action {
					return By(originBasis, label, At(OriginTapLabel, S, z, U, I1, I2, k, s, g, l, Lz, u, i))
				}))
			bases := a.Conjuncts(
				GroupPremises(
					finiteGroup,
					targetTerms,
					originBasis,
					At(PackedBasis, S, z, U, W, I1, I2, k, s, g, l, L, Yz, Lz)),
				"The labels of the truncated attached term at each site pack the alphabets of its legs",
				"The origin basis packs the alphabets of the input legs at the origin")
			residues := a.Have(
				"The letters of the block form a commutative ring",
				"comm_ring_on(S.ring(z))",
				By(ringOn, At(tensor_window.WindowRingOnDef, S, z)))
			zero := a.Have(
				"Zero is a letter",
				"S.ring(z).zero ∈ S.ring(z).carrier",
				By(comm_ring.ZeroIn.Read(residues)))
			slots := a.Have(
				"The three slots of each input query read off the origin label",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"2 * k ≤ i", "i < conv_leg_count(k, s)"},
					Conclusion: "(rem(i - 2 * k, 3) = 0 ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier) ∧ " +
						"(rem(i - 2 * k, 3) = 2 ⇒ u(num_pair(i, 0)) < l) ∧ " +
						"(rem(i - 2 * k, 3) = 1 ⇒ u(num_pair(i, 0)) = 0)",
				},
				a.ForEach(func(i *Expr[Nat]) Action {
					return By(bases[1], positiveG, label, At(OriginLabels, S, z, k, s, l, g, Lz, u, i))
				}))
			coefficients := a.Have(
				"The convolution coefficients of the tap letters are residues",
				"∀r:num. conv_coeff(S.ring(z), k, div(r, s), λa:num. u(num_pair(a, 0))) ∈ S.ring(z).carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("r")
					b.Show(
						"The coefficient is a convolution of residues",
						By(
							residues,
							letters,
							At(
								OutputResidue,
								S,
								z,
								k,
								b.Term("div(r, s)"),
								b.Term("λa:num. u(num_pair(a, 0))"))))
				}))
			components := a.Have(
				"At each leg the column carries a letter of the leg's "+
					"alphabet at the origin and the default elsewhere",
				"∀i:num. "+
					"    («site»(i) = depth_site(&0) ⇒ «columnValue»(u, d, i) ∈ «attachedAlphabet»(L, i)) ∧ "+
					"    («site»(i) ≠ depth_site(&0) ⇒ «columnValue»(u, d, i) = λc:num. 0)",
				a.ForEach(func(i *Expr[Nat]) Action {
					return By(
						letters,
						positiveL,
						cutoffs,
						lines,
						slots,
						bounded,
						coefficients,
						zero,
						At(labelComponents, S, z, k, s, l, L, g, u, d, i))
				}))
			packed := a.Have(
				"The column is a packed word of the alphabets at the origin",
				"«column»(u, d) ∈ "+
					"{label_pack(y) | "+
					"    y:num → num → num | "+
					"    y ∈ "+
					"    indexed_functions({i:num | «site»(i) = depth_site(&0)}, "+
					"        λj:num. λc:num. 0, "+
					"        «attachedAlphabet»(L))}",
				By(
					components,
					At(
						packComponents, a.Term("«site»"), a.Term("«attachedAlphabet»(L)"), a.Term("«columnValue»(u, d)"))))
			a.Show(
				"The packed set at the origin is the label set of the truncated attached term there",
				By(bases[0].At(e, a.Term("depth_site(&0)")), packed))
		})
	}),
})}

// OriginRows — the row of an origin label is finite, its weights
// are integral, and its columns are labels of the attached term at the
// origin: the row is the set of choices of an exponent below the level at
// each output query, a weight is a product of powers of the integral
// discrepancies, and a column is the packed column of its choice.
var OriginRows = originRowsThm{family.Add(registry.ProofEntry{
	Name: "OriginRows",
	Key:  "prop_5e3405fab60a7a6",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀l L:num. " +
			"∀Lz:set(num → num). " +
			"∀Δ:((num → num) → num → rational_function(complex)). " +
			"∀Rz:((num → num) → set(num → num)). " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀wz:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Yz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀u:(num → num).",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"0 < k",
			"0 < s",
			"&0 < g",
			"k * l < L",
			"Lz = " +
				"cone_term(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «inputs»), " +
				"    εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))",
			"∀x:(num → num). ∀j:num. " +
				"    x ∈ Lz ∧ j < conv_output_count(k, s) ⇒ " +
				"    Δ(x, j) ∈ window_field(S, z).carrier ∧ " +
				"    (Δ(x, j) = window_field(S, z).zero ∨ window_valuation(S, z)(Δ(x, j)) ≤ &0)",
			"Rz = " +
				"λx:(num → num). " +
				"    indexed_functions({j:num | j < conv_output_count(k, s)}, λj:num. 0, λj:num. {i:num | i < L})",
			"Φ = «column»",
			"wz = " +
				"λx d:(num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < conv_output_count(k, s)}, " +
				"        λj:num. monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(x, j), d(j)))",
			"Yz = " +
				"λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x)",
			"u ∈ Lz",
		},
		Conclusion: "finite(Rz(u)) ∧ " +
			"(∀d:(num → num). " +
			"    d ∈ Rz(u) ⇒ " +
			"    wz(u, d) ∈ «integral» ∧ " +
			"    (∀e:(num → num). e ∈ cone_assignments(«inputs») ⇒ Φ(u, d) ∈ Yz(e).labels(depth_site(&0))))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			// The integral elements of the field of the block.
			{Name: "integral", Text: "{ξ:rational_function(complex) | " +
				"    ξ ∈ window_field(S, z).carrier ∧ " +
				"    (ξ = window_field(S, z).zero ∨ window_valuation(S, z)(ξ) ≤ &0)}"},
			{Name: "column", Text: "λu exponents:(num → num). " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    u(num_pair(i, 0)), " +
				"                    COND(i < conv_leg_count(k, s), " +
				"                        COND(rem(i - 2 * k, 3) = 2 ∧ rem(div(i - 2 * k, 3), s + 1) < s, " +
				"                            0, " +
				"                            u(num_pair(i, 0))), " +
				"                        COND(i < «auxiliaryStart», " +
				"                            COND(rem(i - conv_leg_count(k, s), 3) = 0, " +
				"                                conv_coeff(S.ring(z), " +
				"                                    k, " +
				"                                    div(div(i - conv_leg_count(k, s), 3), s), " +
				"                                    λa:num. u(num_pair(a, 0))), " +
				"                                COND(rem(i - conv_leg_count(k, s), 3) = 2, " +
				"                                    exponents(div(i - conv_leg_count(k, s), 3)), " +
				"                                    0)), " +
				"                            COND(i < «attachedLegs», " +
				"                                COND(rem(i - «auxiliaryStart», 3) = 0, " +
				"                                    S.ring(z).zero, " +
				"                                    COND(rem(i - «auxiliaryStart», 3) = 2, " +
				"                                        u(num_pair(conv_leg(k, " +
				"                                                    s, " +
				"                                                    div(div(i - «auxiliaryStart», 3), s), " +
				"                                                    rem(div(i - «auxiliaryStart», 3), s)) + " +
				"                                                2, " +
				"                                                0)), " +
				"                                        0)), " +
				"                                0))))))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
		l, L *Expr[Nat],
		Lz *Expr[Set[Fun[Nat, Nat]]],
		Δ *Arrow2[Fun[Nat, Nat], Nat, blockScalar],
		Rz *Arrow[Fun[Nat, Nat], Set[Fun[Nat, Nat]]],
		Φ *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]],
		wz *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
		Yz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		u *Arrow[Nat, Nat],
		block, positiveK, lines, positiveG, truncation, originBasis, integral, rows, column, weights Fact,
		targetTerms, label Fact,
	) {
		local := a.Conjuncts(
			a.Unfolded(block, WindowBlockOnDef),
			"The price of the block is a tensor functional",
			"The ring of the block is a window ring",
			"The group of the block is finite",
			"The group of the block is abelian",
			"The lifts of the block lift its letters at the valuation")
		functional, ringOn, finiteGroup := local[0], local[1], local[2]
		a.Do(SplitConj(Case(
			"The row is finite",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(rows)))
				b.Show(
					"Finitely many choices of an exponent below the level at each output query",
					By(
						At(num_segment.FiniteBelowStrict, a.Term("conv_output_count(k, s)")),
						At(num_segment.FiniteBelowStrict, L),
						At(
							indexed_functions.IndexedFunctionsFinite,
							a.Term("{j:num | j < conv_output_count(k, s)}"),
							a.Term("λj:num. 0"),
							a.Term("λj:num. {i:num | i < L}"))))
			})), Case(
			"Each column of the row has an integral weight and is a label at the origin",
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Nat]]("d")
				choice := b.Assume()
				b.Do(SplitConj(Case(
					"The weight is integral",
					Derive(func(c *Argument) {
						absolute := c.Have(
							"The valuation of the block is an ultrametric log-absolute value",
							"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
							By(tensor_functional.TensorFunctionalValuation.Read(functional)))
						ring := c.Have(
							"The integral elements form a ring",
							"comm_ring_on(restrict_ring(field_ring(window_field(S, z)), «integral»))",
							By(ultrametric_log_abs.IntegralElementsRing.Read(absolute)))
						powers := c.Have(
							"Each power of a discrepancy is integral",
							Statement{
								Binders:    "∀r:num.",
								Hypotheses: []string{"r ∈ {j:num | j < conv_output_count(k, s)}"},
								Conclusion: "monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, r), d(r)) ∈ " +
									"«integral»",
							},
							Derive(func(d1 *Argument) {
								slot := d1.FixAs[Nat]("r")
								query := d1.Assume()
								factor := d1.Have(
									"The discrepancy at the query is integral",
									"Δ(u, r) ∈ «integral»",
									BySets(label, query, integral.At(u, slot)))
								d1.Show(
									"A power of an integral element is integral",
									By(
										factor,
										At(
											comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring)),
											d1.Term("Δ(u, r)"),
											d1.Term("d(r)"))))
							}))
						c.Show(
							"A finite product of integral elements is integral",
							By(
								At(num_segment.FiniteBelowStrict, a.Term("conv_output_count(k, s)")),
								powers,
								weights,
								At(
									finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(ring)),
									a.Term("{j:num | j < conv_output_count(k, s)}"),
									c.Term(
										"λr:num. monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, r), d(r))"))))
					})), Case(
					"The column is a label of the attached term at the origin",
					Derive(func(c *Argument) {
						e := c.FixAs[Fun[Nat, Nat]]("e")
						c.Assume()
						levels := c.Have(
							"The input level lies below the level, which is positive",
							"l ≤ L ∧ 0 < L",
							ByArith(positiveK, truncation))
						exponents := c.Simplified(choice, Fwd(rows), Fwd(indexed_functions.IndexedFunctionsDef))
						bounded := c.Have(
							"Each exponent of the choice lies below the level",
							"∀r:num. r < conv_output_count(k, s) ⇒ d(r) < L",
							BySets(exponents))
						c.Show(
							"The packed column of the choice is a label at the origin",
							By(
								column,
								finiteGroup,
								ringOn,
								lines,
								positiveG,
								levels,
								originBasis,
								targetTerms,
								label,
								bounded,
								At(PackedRow, S, z, U, W, I1, I2, k, s, g, l, L, Lz, Yz, u, d, e)))
					}))))
			}))))
	}),
})}
