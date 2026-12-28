// tap_defect.go — the directed defect of a tap given another tap.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeTapDefect — the directed defect of the tap at b given the tap at a is the increase of the
// width in the sector from {a} to {a, b}, times the logarithm of the group's order. The join reads
// the tap at b at the port of the tap at a: one variable, a leg at a and a leg at b, and at an
// assignment the two words of its letter side by side, which is the word of the letter on two legs
// (SiteJuxtaposeWords), so the join is the port tapped at both sites. Both taps have seed value zero
// (cone_probe.ProbeTapOn), so the join has seed value zero (ProbeJoinOn), and its length is the value of the
// port tapped at both sites, the width of {a, b} times the logarithm (ConeLabelValue), while the
// tap at a has length the width of {a} times it.
var ProbeTapDefect = probeTapDefectThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapDefect",
	Key:  "prop_9366a0f84aff6060",
	Reading: "The directed defect of the tap at b given the tap at a is the increase of " +
		"the width in the sector from {a} to {a, b}, times the logarithm of the group's order.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
		},
		Conclusion: "probe_defect(K, p, probe_tap(K, X, I, b), probe_tap(K, X, I, a)) = " +
			"(sector_width(I, {a, b}) - sector_width(I, {a})) * log(&card(X.carrier))",
		Abbrev: Abbrev{
			{Name: "tap a", Text: "probe_tap(K, X, I, a)"},
			{Name: "tap b", Text: "probe_tap(K, X, I, b)"},
			{Name: "join", Text: "probe_join(K, «tap a», «tap b»)"},
			{Name: "both", Text: "cone_label(K, X.carrier, I, 2, λj:num. COND(j < 1, a, b))"},
			{Name: "word", Text: "λz:(num → num). λj:num. COND(j < 1, number_label(z(0)), λn:num. 0)"},
			{Name: "pairWord", Text: "λz w:(num → num). λj:num. COND(j < 1, «word»(z, j), «word»(w, j - 1))"},
			{Name: "bothLetters", Text: "λj:num. " +
				"    COND(j < 2, {number_label(c) | c | c ∈ X.carrier}, {λn:num. 0})"},
			{Name: "bothWord", Text: "λz:(num → num). λj:num. COND(j < 2, number_label(z(0)), λn:num. 0)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		a, b *Arrow[Nat, Real],
		functional, abelian, finiteGroup, sector, aInPlane, bInPlane Fact,
	) {
		ring := field.RingOn.Read(
			ultrametric_log_abs.LogAbsField.Read(tensor_functional.TensorFunctionalValuation.Read(functional)))
		seed := arg.Have(
			"both taps are probes of seed value zero, so their join has seed value zero",
			"probe_seed_value(K, p, «join») = &0",
			ByArith(
				functional,
				abelian,
				finiteGroup,
				sector,
				aInPlane,
				bInPlane,
				cone_probe.ProbeTapOn.At(K, ν, p, X, I, a),
				cone_probe.ProbeTapOn.At(K, ν, p, X, I, b),
				ProbeJoinOn.At(
					K, ν, p, X, I, arg.TermAs[ConeProbe[A]]("«tap a»"), arg.TermAs[ConeProbe[A]]("«tap b»"))))
		context := arg.Have(
			"the join is the port tapped at both sites",
			"«join».context = «both»",
			Simp(
				Fwd(ProbeJoinDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_probe.ProbeTapDef),
				Fwd(cone_probe.ProbeAttachDef),
				Fwd(cone_context.ConeAssignmentPullDef),
				Fwd(cone_translation.ConeLabelDef),
				Fwd(cone_context.ConeContextData.Inj)),
			SplitConj(
				Case(
					"one variable with the letters of X and the sector I, and two legs, at a and at b",
					ByArith()),
				Case(
					"at an assignment the two words of its letter side by side are its word on two legs",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Nat]]("x")
						port := d.Have(
							"the old part reads the letter of x at the port",
							"COND(0 < 1, x(0), 0) = x(0)",
							ByArith())
						beyond := d.Have(
							"past the first leg the word reads the label of zero",
							"∀j:num. 1 ≤ j ⇒ «word»(x, j) = (λk:num. 0)",
							ByArith())
						legs := d.Have(
							"leg by leg, the two copies of the one leg are the legs below 2",
							"∀j:num. «pairLetters»(j) = «bothLetters»(j) ∧ «pairWord»(x, x, j) = «bothWord»(x, j)",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("j")
								e.Cases(e.Term("j < 1"))
								e.When(
									"the first leg is the first copy's",
									func(f *Argument, first Fact) {
										f.Show(
											"which carries the letter",
											ByArith(first))
									})
								e.Otherwise(
									"a later leg j is the second copy's leg j - 1",
									func(f *Argument, later Fact) {
										f.Show(
											"which carries the letter at j = 1 and the label of zero past it",
											ByArith(later))
									})
							}))
						letters := d.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«letters»")
						word := d.TermAs[Op[Nat]]("«word»(x)")
						d.Show(
							"by the words side by side",
							port.Rw(),
							By(
								beyond,
								legs,
								At(Read(tensor_family.SiteJuxtaposeWords, ring), d.TermAs[Nat]("1"), letters, letters, word, word)))
					}))))
		value := arg.Have(
			"the port tapped at both sites has the value the width of {a, b} times the logarithm of the order",
			"cone_value(K, p, «both») = sector_width(I, {a, b}) * log(&card(X.carrier))",
			Derive(func(d *Argument) {
				belowTwo := d.Have(
					"the numbers below 2 are 0 and 1",
					"{j:num | j < 2} = {0, 1}",
					Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInsert), Fwd(set_basic.NotInEmpty)),
					ByArith())
				sites := d.Have(
					"so the two legs stand at a and at b",
					"{COND(j < 1, a, b) | j:num | j < 2} = {a, b}",
					Simp(Fwd(set_image.SimpleImageGen)),
					belowTwo.Rw(),
					Simp(Fwd(set_image.ImageClauses)),
					ByArith())
				alphabet := d.Have(
					"the identity is a letter, and both sites lie in the plane",
					"X.carrier ≠ ∅ ∧ (∀j:num. j < 2 ⇒ COND(j < 1, a, b) ∈ vec_plane)",
					By(
						Normalized,
						group.OneIn.Read(abelian_group.GroupOn.Read(abelian)),
						set_basic.MemberNotEmpty.At(d.TermAs[Set[Nat]]("X.carrier")),
						aInPlane,
						bInPlane))
				d.Show(
					"by the value of a variable tapped at two sites",
					By(
						functional,
						finiteGroup,
						sector,
						alphabet,
						sites,
						cone_translation.ConeLabelValue.At(
							K,
							ν,
							p,
							d.TermAs[Set[Nat]]("X.carrier"),
							I,
							d.TermAs[Nat]("2"),
							d.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. COND(j < 1, a, b)"))))
			}))
		arg.Show(
			"so the defect is the width of {a, b} less the width of {a}, times the logarithm",
			ByArith(
				context,
				value,
				seed,
				functional,
				abelian,
				finiteGroup,
				sector,
				aInPlane,
				cone_probe.ProbeTapOn.At(K, ν, p, X, I, a),
				ProbeDefectDef,
				cone_probe.ProbeLengthDef))
	}),
})}
