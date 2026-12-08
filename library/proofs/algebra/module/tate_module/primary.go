package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// TateModulePrimaryPart — restricting an abelian group to its l-primary
// part, a subgroup, keeps it abelian and keeps each l^j-torsion layer, which
// lies in the part, and so keeps the l-torsion and the Tate module, the
// inverse limit of the layers.
var TateModulePrimaryPart = tateModulePrimaryPartThm{family.Add(registry.ProofEntry{
	Name: "TateModulePrimaryPart",
	Key:  "prop_7e2787b604f7cf92",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{"abelian_group_on(G)"},
		Conclusion: "abelian_group_on(«part») ∧ " +
			"group_torsion(«part», l) = group_torsion(G, l) ∧ " +
			"tate_module(«part», l) = tate_module(G, l)",
		Abbrev: Abbrev{
			{Name: "part", Text: "restrict_group(G, group_primary_part(G, l))"},
		},
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		abelian abelian_group.AbelianGroupFact[on.G],
	) {
		primary := a.TermAs[Set[A]]("group_primary_part(G, l)")
		equal := a.Have(
			"restriction keeps the entire torsion tower",
			"∀j:num. group_torsion(«part», l ^ j) = group_torsion(G, l ^ j)",
			Cite(abelian_torsion.PrimaryTorsionLayer))
		first := a.Have(
			"the first power of l is l",
			"group_torsion(«part», l) = group_torsion(G, l)",
			By(Normalized, equal.At(a.TermAs[Nat]("1")), nat_arith.PowOne.At(l)))
		a.Do(SplitConjAll(Case(
			"the primary part, a subgroup, is an abelian group",
			By(
				abelian_torsion.GroupPrimaryPartSubgroup.Read(abelian).At(l),
				abelian_group.SubgroupAbelian.Read(abelian).At(primary))), Case(
			"it has the same l-torsion",
			By(first)), Case(
			"the Tate module restricts to each torsion layer, so the larger carrier of the part is never read",
			Simp(
				Fwd(TateModuleDef),
				Fwd(equal),
				Fwd(GroupIntegerModuleDef),
				Fwd(module_record.RestrictModuleDef)),
			Refl())))
	}),
})}
