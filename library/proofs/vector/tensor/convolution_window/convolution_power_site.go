package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerSite — attaching a power query from the origin to the
// depth b adds the one site b to the sites of the context: of its three legs
// the tap and the coefficient index sit at the origin, which the context
// already has, and the power index at b.
var PowerSite = powerSiteThm{family.Add(registry.ProofEntry{
	Name: "PowerSite",
	Key:  "prop_af7747a7cb78246e",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀r:real. " +
			"∀C:cone_context(rational_function(complex)). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → rational_function(complex)). " +
			"∀u:rational_function(complex). " +
			"∀b:(num → real). " +
			"∀f:((num → num) → num).",
		Conclusion: "cone_sites(probe_attach(window_field(S, z), " +
			"        C, " +
			"        power_query(window_field(S, z), " +
			"            window_group(S, z), " +
			"            I, " +
			"            τ, " +
			"            u, " +
			"            S.modulus(z), " +
			"            depth_site(&0), " +
			"            b), " +
			"        f), " +
			"    r) = " +
			"cone_sites(C, r) ∪ {b}",
		Abbrev: Abbrev{
			{Name: "leg", Text: "λj:num. COND(j < C.legs, C.site(j), COND(j - C.legs = 1, b, depth_site(&0)))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		r *Expr[Real],
		C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Expr[Prod[Real, Real]],
		τ *Arrow[Nat, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		u *Expr[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		b *Arrow[Nat, Real],
		f *Arrow[Fun[Nat, Nat], Nat],
	) {
		a.Do(Simp(
			Fwd(cone_probe.ProbeAttachDef),
			Fwd(power_query.PowerQueryDef),
			Fwd(cone_probe.ProbeContextDef),
			Fwd(cone_value.ConeSitesDef),
			Fwd(cone_value.ConeRearSitesDef),
			Fwd(cone_context.ConeArityDef),
			Fwd(cone_context.ConeSectorDef),
			Fwd(cone_context.ConeLegsDef),
			Fwd(cone_context.ConeSiteDef)))
		origin := a.Have(
			"The depth at zero is the origin",
			"depth_site(&0) = (λk:num. &0)",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(plane_sector.DepthSiteDef)))
				a.Do(Basic())
			}))
		variables := a.Have(
			"A unary probe keeps every original sector",
			"∀i:num. "+
				"    (i < C.arity + (1 - 1) ⇔ i < C.arity) ∧ "+
				"    (i < C.arity ⇒ COND(i < C.arity, C.sector(i), I) = C.sector(i))",
			ByArith())
		old := a.Have(
			"Each old leg retains its site",
			"∀j:num. j < C.legs ⇒ (j < C.legs + 3 ∧ «leg»(j) = C.site(j))",
			ByArith())
		middle := a.Have(
			"The middle new leg realizes the query depth",
			"C.legs + 1 < C.legs + 3 ∧ "+
				"COND((C.legs + 1) < C.legs, "+
				"    C.site((C.legs + 1)), "+
				"    COND((C.legs + 1) - C.legs = 1, b, depth_site(&0))) = "+
				"b",
			ByArith())
		rear := a.Have(
			"The rear sites therefore agree",
			"{v:num → real | "+
				"    ∃i:num. "+
				"        i < C.arity + (1 - 1) ∧ v ∈ sector_rear_points(COND(i < C.arity, C.sector(i), I), r)} = "+
				"{v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)}",
			BySets(variables))
		upper := a.Have(
			"Every output site belongs to the enlarged set",
			"({«leg»(j) | j:num | j < C.legs + 3} ∪ {depth_site(&0)}) ⊆ "+
				"({C.site(j) | j:num | j < C.legs} ∪ {depth_site(&0)} ∪ {b})",
			BySets())
		lower := a.Have(
			"The output realizes every site of this set",
			"({C.site(j) | j:num | j < C.legs} ∪ {depth_site(&0)} ∪ {b}) ⊆ "+
				"({«leg»(j) | j:num | j < C.legs + 3} ∪ {depth_site(&0)})",
			BySets(old, middle))
		union := a.Have(
			"Combine the leg inclusions with the common rear sites",
			Statement{
				Binders:    "∀L M P Q:set(num → real). ∀o o₀ y:(num → real).",
				Hypotheses: []string{"P = Q", "o = o₀", "L ∪ {o} ⊆ M ∪ {o} ∪ {y}", "M ∪ {o} ∪ {y} ⊆ L ∪ {o}"},
				Conclusion: "L ∪ (P ∪ {o₀}) = (M ∪ (Q ∪ {o₀})) ∪ {y}",
			},
			Derive(func(a *Argument) {
				a.Fix()
				a.Fix()
				a.Fix()
				a.Fix()
				a.Fix()
				a.Fix()
				a.Fix()
				inclusions := a.Assume()
				a.Do(BySets(inclusions))
			}))
		a.Do(By(
			At(
				union,
				a.Term("{«leg»(j) | j:num | j < C.legs + 3}"),
				a.Term("{C.site(j) | j:num | j < C.legs}"),
				a.Term(
					"{v:num → real | "+
						"    ∃i:num. "+
						"        i < C.arity + (1 - 1) ∧ v ∈ sector_rear_points(COND(i < C.arity, C.sector(i), I), r)}"),
				a.Term("{v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)}"),
				a.Term("depth_site(&0)"),
				a.Term("λk:num. &0"),
				b),
			rear,
			origin,
			upper,
			lower))
	}),
})}
