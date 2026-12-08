package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

type kummerClass = Set[Prod[Prod[Set[A], Set[A]], A]]
type picardClass = Set[Prod[Set[A], Set[A]]]

// KummerTateModule — The inverse limit of the Kummer classes of the levels ℓ^j of the geometric curve is the
// Tate module of its classes of degree zero, compatibly with the Frobenius: projecting a Kummer class to its
// class of pairs is, level by level, an isomorphism onto the ℓ^j-torsion that turns the transitions into the
// ℓ-th power, and an isomorphism of towers is one of their inverse limits; the Frobenius keeps each level and
// commutes with the transitions and with the projection, so it acts on the limit coordinate by coordinate.
var KummerTateModule = kummerTateModuleThm{family.Add(registry.ProofEntry{
	Name: "KummerTateModule",
	Key:  "prop_52eb9c91c420a3a1",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"0 < l",
		},
		Conclusion: "module_isomorphism(adic_integer_ring(l), «kummerLimit», «tate», «project») ∧ " +
			"(∀s:(num → set(prod(prod(set(A), set(A)), A))). " +
			"    s ∈ «kummerLimit».carrier ⇒ " +
			"    tate_module_map(«frobeniusOnKummer», s) ∈ «kummerLimit».carrier ∧ " +
			"    «project»(tate_module_map(«frobeniusOnKummer», s)) = «frobeniusOnTate»(«project»(s)))",
		Abbrev: Abbrev{
			{Name: "level", Text: "λj:num. «geometricKummer»(l ^ j)"},
			{Name: "torsionGroup", Text: "λj:num. «geometricPicZeroTorsion»(l ^ j)"},
			{Name: "bond", Text: "λj:num. «geometricKummerTransition»(l ^ j, l)"},
			{Name: "modules", Text: "λj:num. group_integer_module(«level»(j))"},
			{Name: "tate", Text: "tate_module(«geometricPicZero», l)"},
			{Name: "project", Text: "tate_module_map(image(fst))"},
			{Name: "power", Text: "λY:set(prod(set(A), set(A))). " +
				"    monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Y, l)"},
			{Name: "kummerLimit", Text: "adic_limit_module(«modules», «bond»)"},
		},
	}, func(
		a *Argument,
		x Fact,
		l *Expr[Nat],
		positive Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		level := a.TermAs[Fun[Nat, group.GroupOps[kummerClass]]]("«level»")
		bond := a.TermAs[Fun2[Nat, kummerClass, kummerClass]]("«bond»")
		successor := a.Have(
			"the level above l ^ j is l · l ^ j",
			"∀j:num. l ^ (j + 1) = l * l ^ j",
			a.ForEach(func(_ *Expr[Nat]) Action { return ByArith(nat_arith.PowAdd, nat_arith.PowOne) }))
		a.Do(SplitConj(Case(
			"projection identifies the inverse limits",
			Derive(func(b *Argument) {
				iso := b.Have(
					"projection is an isomorphism at every level",
					"∀j:num. group_isomorphism(«level»(j), «torsionGroup»(j), image(fst))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						n := c.TermAs[Nat]("l ^ j")
						nPos := c.Have(
							"every power of l is positive",
							"0 < l ^ j",
							ByArith(positive))
						c.Show(
							"apply the geometric Kummer comparison at this level",
							By(closed, sub, curve, nPos, kummer_pair.GeometricKummerPic.Read(x).At(n)))
					}))
				geometric := b.Conjuncts(
					GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
					"the geometric function field is a subfield of M",
					"a field under the operations of M",
					"its charts present a curve over the line",
					"its overlap lies in it",
					"and its charts are biaffine")
				geomField, overlapIn, biaffine := geometric[1], geometric[3], geometric[4]
				ringG := field.RestrictFieldRing.At(
					b.TermAs[FieldOps[A]]("X.ambient"), b.TermAs[Set[A]]("«geometricField»"))
				C0 := b.TermAs[Set[A]]("«geometricChart0»")
				C1 := b.TermAs[Set[A]]("«geometricChart1»")
				C01 := b.TermAs[Set[A]]("«geometricOverlap»")
				abelian := b.Have(
					"every Kummer level is abelian",
					"∀j:num. abelian_group_on(«level»(j))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Show(
							"Kummer classes form an abelian group",
							By(
								ringG,
								overlapIn,
								biaffine,
								kummer_pair.KummerClassGroup.Read(geomField).AsFact().At(C0, C1, C01, t, c.TermAs[Nat]("l ^ j"))))
					}))
				transition := b.Have(
					"each transition is a homomorphism, which projection turns into the l-th power",
					"∀j:num. "+
						"    group_homomorphism(«level»(j + 1), «level»(j), «bond»(j)) ∧ "+
						"    (∀C:set(prod(prod(set(A), set(A)), A)). "+
						"        C ∈ «level»(j + 1).carrier ⇒ image(fst, «bond»(j, C)) = «power»(image(fst, C)))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"the Kummer transition from the level l · l ^ j",
							successor.At(j).Rw(),
							By(
								ringG,
								overlapIn,
								biaffine,
								kummer_pair.KummerTransition.Read(geomField).AsFact().At(
									C0, C1, C01, t, c.TermAs[Nat]("l ^ j"), l)))
					}))
				killed := b.Have(
					"l ^ j kills the j-th torsion group",
					"∀j:num. «torsionGroup»(j).carrier ⊆ group_torsion(«torsionGroup»(j), l ^ j)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						n := c.TermAs[Nat]("l ^ j")
						c.Show(
							"the restricted group has the operations of the classes",
							BySets(
								abelian_torsion.GroupTorsionDef.At(c.TermAs[group.GroupOps[picardClass]]("«torsionGroup»(j)"), n),
								abelian_torsion.GroupTorsionDef.At(c.TermAs[group.GroupOps[picardClass]]("«geometricPicZero»"), n)))
					}))
				limit := b.Have(
					"the Tate module is the limit of the torsion groups, read as modules over the integers",
					"«tate» = adic_limit_module(λj:num. group_integer_module(«torsionGroup»(j)), λj:num. «power»)",
					Unfold(tate_module.TateModuleDef),
					Simp(
						Fwd(module_record.RestrictModuleDef),
						Fwd(tate_module.GroupIntegerModuleDef),
						Fwd(group.RestrictGroupDef)),
					Refl())
				b.Show(
					"an isomorphism of towers is one of their inverse limits",
					By(
						positive,
						abelian,
						transition,
						iso,
						killed,
						limit,
						tate_module.AdicLimitIsomorphism.At(
							level,
							bond,
							b.TermAs[Fun[Nat, group.GroupOps[picardClass]]]("«torsionGroup»"),
							b.TermAs[Fun2[Nat, picardClass, picardClass]]("λj:num. «power»"),
							b.TermAs[Fun[kummerClass, picardClass]]("image(fst)"),
							l)))
			})), Case(
			"Frobenius acts on the limit and commutes with projection",
			Derive(func(b *Argument) {
				frobenius := b.Have(
					"Frobenius is an automorphism of every level, commuting with "+
						"the projection and with the transition from the level above",
					"∀j:num. "+
						"    group_isomorphism(«level»(j), «level»(j), «frobeniusOnKummer») ∧ "+
						"    (∀C:set(prod(prod(set(A), set(A)), A)). "+
						"        C ∈ «level»(j).carrier ⇒ "+
						"        image(fst, «frobeniusOnKummer»(C)) = «frobeniusOnClasses»(image(fst, C))) ∧ "+
						"    (∀C:set(prod(prod(set(A), set(A)), A)). "+
						"        C ∈ «level»(j + 1).carrier ⇒ "+
						"        «frobeniusOnKummer»(«bond»(j, C)) = «bond»(j, «frobeniusOnKummer»(C)))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"the Frobenius on the Kummer classes of the levels l ^ j and l · l ^ j",
							successor.At(j).Rw(),
							By(closed, sub, curve, kummer_pair.KummerFrobenius.Read(x).At(c.TermAs[Nat]("l ^ j"), l)))
					}))
				into := b.Have(
					"so Frobenius keeps every level",
					Statement{
						Binders:    "∀j:num. ∀C:set(prod(prod(set(A), set(A)), A)).",
						Hypotheses: []string{"C ∈ «level»(j).carrier"},
						Conclusion: "«frobeniusOnKummer»(C) ∈ «level»(j).carrier",
					},
					By(frobenius, group_homomorphism.IsomorphismHomomorphism, group_homomorphism.MapIn))
				s := b.FixAs[Fun[Nat, kummerClass]]("s")
				sIn := b.Assume()
				inLevels := b.Have(
					"the coordinates of s lie in their levels",
					"∀j:num. s(j) ∈ «level»(j).carrier",
					By(sIn, tate_module.AdicLimitCarrier.At(level, bond, s)))
				b.Do(SplitConj(Case(
					"Frobenius carries s into the limit",
					By(
						sIn,
						into,
						frobenius,
						tate_module.AdicLimitMapInto.At(
							level,
							bond,
							level,
							bond,
							b.TermAs[Fun[kummerClass, kummerClass]]("«frobeniusOnKummer»"),
							s))), Case(
					"projection commutes with Frobenius coordinate by coordinate",
					Funext(),
					Simp(Fwd(tate_module.TateModuleMapDef)),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						atLevel := c.Conjuncts(
							frobenius.At(j),
							"Frobenius is an automorphism of the j-th level",
							"projection commutes with it there",
							"and so does the transition from the level above")
						c.Show(
							"s(j) lies in the j-th level",
							By(inLevels.At(j), atLevel[1].At(c.TermAs[kummerClass]("s(j)"))))
					}))))
			}))))
	}),
	Reading: "The left side is the inverse limit of H¹ of the ℓ^j-th roots of unity in the " +
		"model of lattice pairs; no hypothesis on ℓ and the characteristic is needed for the " +
		"comparison, only for the rank. At ℓ = 1 both sides are the zero module over the zero ring.",
})}
