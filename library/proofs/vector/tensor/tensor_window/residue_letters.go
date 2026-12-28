package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RescaledResidueLetters — the local systems admit all integral letters
// simultaneously on a large set. Take their slices in the iterated filter.
var RescaledResidueLetters = rescaledResidueLettersThm{family.Add(registry.ProofEntry{
	Name: "RescaledResidueLetters",
	Key:  "prop_3266cb904b4559ab",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex).",
		Hypotheses: []string{"rescaled_limit_system(H, p, t, V, Z)", "nf_host(K)"},
		Conclusion: "«letters» ∈ rescaled_system(V, Z).filter",
		Abbrev: Abbrev{
			{Name: "letters", Text: "{z:prod(num, D) | " +
				"    ∀x:complex. " +
				"        x ∈ nf_integers(K).carrier ⇒ " +
				"        window_residue(rescaled_system(V, Z), " +
				"            z, " +
				"            window_constant(rescaled_system(V, Z), z, x)) ∈ " +
				"        window_group(rescaled_system(V, Z), z).carrier}"},
			{Name: "fibres", Text: "{z:prod(num, D) | " +
				"    ∀x:complex. " +
				"        x ∈ nf_integers(K).carrier ⇒ " +
				"        window_residue(Z(fst(z)), snd(z), window_constant(Z(fst(z)), snd(z), x)) ∈ " +
				"        window_group(Z(fst(z)), snd(z)).carrier}"},
			{Name: "localLetters", Text: "λb:num. " +
				"    {i:D | " +
				"        ∀x:complex. " +
				"            x ∈ nf_integers(K).carrier ⇒ " +
				"            window_residue(Z(b), i, window_constant(Z(b), i, x)) ∈ " +
				"            window_group(Z(b), i).carrier}"},
			{Name: "good", Text: "{b:num | «localLetters»(b) ∈ Z(b).filter}"},
			{Name: "locals", Text: "{b:num | local_limit_system(H, p, t(b), Z(b))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		slices := ctx.Lemma("∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀K:field_ops(complex). "+
			"    «letters» ∈ rescaled_system(V, Z).filter ⇔ «good» ∈ V",
			func(
				a *Argument,
				V *Expr[Set[Set[Nat]]],
				Z *Arrow[Nat, WindowSystem[D]],
				K *Expr[FieldOps[Complex]],
			) {
				residues := a.Have(
					"the residue at a pair is computed in its inner system",
					"«letters» = «fibres»",
					Simp(
						Fwd(WindowResidueDef),
						Fwd(WindowCongruentDef),
						Fwd(WindowValuationDef),
						Fwd(WindowFieldDef),
						Fwd(WindowGroupDef),
						Fwd(WindowConstantDef),
						Fwd(RescaledSystemDef)),
					Refl())
				filter := a.Have(
					"the rescaled filter iterates the local filters",
					"rescaled_system(V, Z).filter = ultra_iterate(V, λb:num. Z(b).filter)",
					Simp(Fwd(RescaledSystemDef)),
					Refl())
				a.Do(filter.Rw(), residues.Rw(), Simp(Fwd(probe_limit.UltraIterateDef)))
				slice := a.Have(
					"each slice admits precisely the local letters",
					"∀b:num. {i:D | (b, i) ∈ «fibres»} = «localLetters»(b)",
					Derive(func(b *Argument) {
						b.FixAs[Nat]()
						b.Show(
							"the projections recover both indices",
							BySets(
								pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[D]()),
								pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[D]())))
					}))
				iterated := a.Have(
					"membership tests the set of large slices",
					"«fibres» ∈ {S:set(prod(num, D)) | {b:num | {i:D | (b, i) ∈ S} ∈ Z(b).filter} ∈ V} ⇔ "+
						"{b:num | {i:D | (b, i) ∈ «fibres»} ∈ Z(b).filter} ∈ V",
					BySets())
				a.Show(
					"replace every slice by the local event",
					iterated.Rw(),
					Simp(Fwd(slice)),
					Refl())
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[D]],
			K *Expr[FieldOps[Complex]],
			limit, host Fact,
		) {
			conditions := a.Conjuncts(
				a.Unfolded(limit, RescaledLimitSystemDef),
				"the outer ultrafilter",
				"cofinality",
				"local systems almost everywhere",
				"the scale bound")
			included := a.Have(
				"every local system has a large slice",
				"«locals» ⊆ «good»",
				Unfold(set_basic.SubsetDef),
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]()
					local := b.Assume()
					b.Show(
						"apply the local residue law at this index",
						By(host, local, At(WindowResidueLetters, H, p, t.Apply(n), Z.Apply(n), K)))
				}))
			ultra := a.Unfolded(conditions[0], ultrafilter.UltraOnDef)
			good := a.Have(
				"the large slices form a large set",
				"«good» ∈ V",
				By(conditions[2], included, ultra))
			a.Show(
				"take the iterated filter",
				By(good, At(slices, V, Z, K)))
		})
	}),
})}
