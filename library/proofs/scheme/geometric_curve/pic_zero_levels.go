// The classes of degree zero of the finite levels, and the classes of degree
// zero of the geometric curve as the union of their images.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve_riemann_roch"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type picZeroClass = Set[Prod[Set[A], Set[A]]]

// LevelPicZeroFinite — at every positive level the classes of degree zero form
// a finite abelian group: the level is a smooth curve over a finite field.
var LevelPicZeroFinite = levelPicZeroFiniteThm{family.Add(registry.ProofEntry{
	Name: "LevelPicZeroFinite",
	Key:  "prop_70ceeab41538d1db",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "abelian_group_on(«levelPicZero»(r)) ∧ finite(«levelPicZero»(r).carrier)",
	}, func(
		a *Argument,
		x Fact,
		r *Expr[Nat],
		positive Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		levelField := a.TermAs[Set[A]]("«levelField»(r)")
		levelRing := field.RestrictFieldRing.At(a.TermAs[FieldOps[A]]("X.ambient"), levelField)
		constants, chart0, chart1, overlap :=
			a.TermAs[Set[A]]("«levelConstants»(r)"),
			a.TermAs[Set[A]]("«levelChart0»(r)"),
			a.TermAs[Set[A]]("«levelChart1»(r)"),
			a.TermAs[Set[A]]("«levelOverlap»(r)")
		level := a.Have(
			"the level is a smooth curve over its finite constants",
			"subfield(X.ambient, «levelField»(r)) ∧ «levelCurve»(r)",
			By(closed, fieldK, smooth, positive, curve_constant_extension.ConstantExtensionCurve.Read(x).At(r)))
		L := a.Have(
			"its function field is a field under the operations of M",
			"field_on(restrict_field(X.ambient, «levelField»(r)))",
			By(level, field.SubfieldFieldOn.Read(M).At(levelField)))
		finite := a.Have(
			"a smooth curve over a finite field has finitely many classes of degree zero",
			"finite(«levelPicZero»(r).carrier)",
			Simp(Fwd(curve_degree.CurvePicZeroGroupDef)),
			By(
				level,
				levelRing,
				smooth_curve_riemann_roch.DegreeZeroClassGroupFinite.Read(L).At(
					constants, chart0, chart1, overlap, t)))
		a.Show(
			"the classes of degree zero of a curve over the line form an abelian group",
			By(
				level,
				finite,
				levelRing,
				smooth_curve.SmoothCurveOverLine.Read(L).At(constants, chart0, chart1, overlap, t),
				curve_degree.PicZeroAbelian.Read(L).At(constants, chart0, chart1, overlap, t)))
	}),
})}

// GeometricPicZeroUnion — the classes of degree zero of the geometric curve
// are the union of the images of those of the positive levels, and each has
// finite order. A class of degree zero is the class of an invertible pair of
// degree zero, which descends with its degree to a level; the class of the
// descended pair has degree zero there and extends to the given class, and the
// group of the level is finite, so the class is killed by the order of its
// lift.
var GeometricPicZeroUnion = geometricPicZeroUnionThm{family.Add(registry.ProofEntry{
	Name: "GeometricPicZeroUnion",
	Key:  "prop_8cc506cfa1cbbddb",
	Reading: "The exponent n depends on the class: the statement bounds the " +
		"order of each class, not of the group. Level 0 is left out of the union.",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "unionOfImages", Text: "⋃{image(«toGeometricClass», «levelPicZero»(r).carrier) | " +
				"    r:num | " +
				"    0 < r}"},
			{Name: "fromLevel", Text: "λC:set(prod(set(A), set(A))). ∃r:num. ∃Y:set(prod(set(A), set(A))). " +
				"    0 < r ∧ Y ∈ «levelPicZero»(r).carrier ∧ C = «toGeometricClass»(Y)"},
			{Name: "levelHom", Text: "λr:num. " +
				"    group_homomorphism(«levelPicZero»(r), «geometricPicZero», «toGeometricClass»)"},
			{Name: "fromPair", Text: "λC:set(prod(set(A), set(A))). ∃P:prod(set(A), set(A)). " +
				"    «geometricInvertible»(P) ∧ «geometricDegree»(P) = &0 ∧ C = «geometricClass»(P)"},
			{Name: "fromLevelPair", Text: "λr:num. λC:set(prod(set(A), set(A))). ∃P:prod(set(A), set(A)). " +
				"    «levelInvertible»(r, P) ∧ «levelDegree»(r, P) = &0 ∧ C = «levelClass»(r, P)"},
		},
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "«geometricPicZero».carrier = «unionOfImages» ∧ " +
			"(∀C:set(prod(set(A), set(A))). " +
			"    C ∈ «geometricPicZero».carrier ⇒ " +
			"    (∃n:num. " +
			"        0 < n ∧ " +
			"        monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, C, n) = " +
			"        «geometricPicZero».one))",
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		data := readGeometricCurve(a, x)
		fieldG, ringG, overLine := data.field, data.ring, data.line
		levels := a.Have(
			"the positive levels are smooth finite curves",
			"∀r:num. 0 < r ⇒ subfield(X.ambient, «levelField»(r)) ∧ «levelCurve»(r)",
			By(curve_constant_extension.ConstantExtensionCurve.Read(x)))
		geomReps := a.Have(
			"the geometric classes of degree zero are the classes of invertible pairs of degree zero",
			"∀C:set(prod(set(A), set(A))). C ∈ «geometricPicZero».carrier ⇔ «fromPair»(C)",
			Derive(func(b *Argument) {
				C := b.FixAs[picZeroClass]("C")
				b.Show(
					"read degree-zero classes in the geometric field",
					Simp(Fwd(curve_degree.CurvePicZeroGroupDef)),
					By(
						ringG,
						overLine,
						curve_degree.InPicZero.Read(fieldG).At(
							b.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
							b.TermAs[Set[A]]("«geometricChart0»"),
							b.TermAs[Set[A]]("«geometricChart1»"),
							b.TermAs[Set[A]]("«geometricOverlap»"),
							t,
							C)))
			}))
		levelReps := a.Have(
			"the classes of degree zero of a positive level are "+
				"the classes of its invertible pairs of degree zero",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"0 < r"},
				Conclusion: "∀C:set(prod(set(A), set(A))). C ∈ «levelPicZero»(r).carrier ⇔ «fromLevelPair»(r, C)",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				positive := b.Assume()
				C := b.FixAs[picZeroClass]("C")
				levelField := b.TermAs[Set[A]]("«levelField»(r)")
				L := b.Have(
					"the field of this level",
					"field_on(restrict_field(X.ambient, «levelField»(r)))",
					By(levels.At(r), positive, field.SubfieldFieldOn.Read(M).At(levelField)))
				constants, chart0, chart1, overlap :=
					b.TermAs[Set[A]]("«levelConstants»(r)"),
					b.TermAs[Set[A]]("«levelChart0»(r)"),
					b.TermAs[Set[A]]("«levelChart1»(r)"),
					b.TermAs[Set[A]]("«levelOverlap»(r)")
				b.Show(
					"read degree-zero classes in the level field",
					Simp(Fwd(curve_degree.CurvePicZeroGroupDef)),
					By(
						levels.At(r),
						positive,
						smooth_curve.SmoothCurveOverLine.Read(L).At(constants, chart0, chart1, overlap, t),
						field.RestrictFieldRing.At(b.TermAs[FieldOps[A]]("X.ambient"), levelField),
						curve_degree.InPicZero.Read(L).At(constants, chart0, chart1, overlap, t, C)))
			}))
		extends := a.Have(
			"extension is a homomorphism and takes a class to that of the extended pair",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"0 < r"},
				Conclusion: "«levelHom»(r) ∧ " +
					"(∀P:prod(set(A), set(A)). " +
					"    «levelInvertible»(r, P) ⇒ " +
					"    «toGeometricClass»(«levelClass»(r, P)) = «geometricClass»(«toGeometricPair»(P)))",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				positive := b.Assume()
				b.Show(
					"extend from this level",
					By(closed, sub, curve, positive, PicZeroExtensionInjective.Read(x).At(r)))
			}))
		union := a.Have(
			"membership in the union means coming from a class of one level",
			"∀C:set(prod(set(A), set(A))). C ∈ «unionOfImages» ⇔ «fromLevel»(C)",
			Derive(func(b *Argument) {
				C := b.FixAs[picZeroClass]("C")
				unionSets := b.Have(
					"membership in a union indexed by the positive integers",
					"∀B:(num → set(set(prod(set(A), set(A))))). ∀Z:set(prod(set(A), set(A))). "+
						"    Z ∈ ⋃{B(r) | r:num | 0 < r} ⇔ ∃r:num. 0 < r ∧ Z ∈ B(r)",
					BySets())
				indexed := b.Have(
					"C lies in the union exactly when it lies in the image of one level",
					"C ∈ «unionOfImages» ⇔ ∃r:num. 0 < r ∧ C ∈ image(«toGeometricClass», «levelPicZero»(r).carrier)",
					By(unionSets.At(
						b.TermAs[Fun[Nat, Set[picZeroClass]]](
							"λr:num. image(«toGeometricClass», «levelPicZero»(r).carrier)"),
						C)))
				inImage := b.Have(
					"a member of the image of a level is the image of a member of that level",
					"∀r:num. "+
						"    C ∈ image(«toGeometricClass», «levelPicZero»(r).carrier) ⇔ "+
						"    ∃Y:set(prod(set(A), set(A))). C = «toGeometricClass»(Y) ∧ Y ∈ «levelPicZero»(r).carrier",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("r")
						c.Show(
							"unfold the image",
							By(set_basic.InImage.At(
								c.TermAs[Fun[picZeroClass, picZeroClass]]("«toGeometricClass»"),
								c.TermAs[Set[picZeroClass]]("«levelPicZero»(r).carrier"),
								C)))
					}))
				b.Iff()
				b.Forward(
					"a member of the union is the image of a class of one level",
					func(c *Argument, member Fact) {
						r, hit := c.ObtainAs[Nat](
							"choose the level whose image contains C",
							"∃r:num. 0 < r ∧ C ∈ image(«toGeometricClass», «levelPicZero»(r).carrier)",
							By(member, indexed))
						Y, preimage := c.ObtainAs[picZeroClass](
							"choose a class of that level extending to C",
							"∃Y:set(prod(set(A), set(A))). C = «toGeometricClass»(Y) ∧ Y ∈ «levelPicZero»(r).carrier",
							By(hit, inImage.At(r)))
						c.Take(r)
						c.Take(Y)
						c.Show(
							"the level and its class witness the descent",
							By(hit, preimage))
					})
				b.Backward(
					"the image of a class of one level lies in the union",
					func(c *Argument, lifted Fact) {
						r, _, atLevel := c.Unpack2As[Nat, picZeroClass](lifted, "r", "Y")
						hit := c.Have(
							"C lies in the image of that level",
							"0 < r ∧ C ∈ image(«toGeometricClass», «levelPicZero»(r).carrier)",
							By(atLevel, inImage.At(r)))
						c.Show(
							"so C lies in the union",
							By(indexed, hit))
					})
			}))
		descent := a.Have(
			"a geometric class of degree zero comes from a finite level",
			"∀C:set(prod(set(A), set(A))). C ∈ «geometricPicZero».carrier ⇒ «fromLevel»(C)",
			Derive(func(b *Argument) {
				C := b.FixAs[picZeroClass]("C")
				member := b.Assume()
				_, representative := b.ObtainAs[Prod[Set[A], Set[A]]](
					"choose an invertible representative of degree zero",
					"«fromPair»(C)",
					By(member, geomReps.At(C)))
				r, Q, overLevel := b.Obtain2As[Nat, Prod[Set[A], Set[A]]](
					"descend the pair with its degree to a level",
					"∃r:num. ∃Q:prod(set(A), set(A)). "+
						"    0 < r ∧ "+
						"    «levelInvertible»(r, Q) ∧ "+
						"    P = «toGeometricPair»(Q) ∧ "+
						"    «geometricDegree»(P) = «levelDegree»(r, Q)",
					By(representative, closed, sub, curve, GeometricCurveFiniteLevel.Read(x)))
				Y := b.TermAs[picZeroClass]("«levelClass»(r, Q)")
				atLevel := b.Have(
					"the descended pair represents a class of degree zero",
					"«fromLevelPair»(r, «levelClass»(r, Q))",
					Derive(func(c *Argument) {
						c.Take(Q)
						c.Show(
							"the degree is unchanged",
							By(representative, overLevel))
					}))
				b.Take(r)
				b.Take(Y)
				b.Show(
					"the class of the descended pair extends to C",
					By(representative, overLevel, atLevel, levelReps.At(r, Y), extends.At(r)))
			}))
		a.Do(SplitConj(Case(
			"the geometric carrier is the union of the level images",
			Derive(func(b *Argument) {
				into := b.Have(
					"every level image belongs to the geometric group",
					"∀C:set(prod(set(A), set(A))). «fromLevel»(C) ⇒ C ∈ «geometricPicZero».carrier",
					Derive(func(c *Argument) {
						c.FixAs[picZeroClass]("C")
						r, Y, lift := c.Unpack2As[Nat, picZeroClass](c.Assume(), "r", "Y")
						hom := c.Have(
							"extension from this level is a homomorphism",
							"«levelHom»(r)",
							By(lift, extends.At(r)))
						c.Show(
							"the image of the lift lies in the target",
							By(lift, group_homomorphism.MapIn.Read(hom).AsFact().At(Y)))
					}))
				equivalent := b.Have(
					"the two carriers have the same members",
					"∀C:set(prod(set(A), set(A))). C ∈ «geometricPicZero».carrier ⇔ C ∈ «unionOfImages»",
					Derive(func(c *Argument) {
						C := c.FixAs[picZeroClass]("C")
						c.Show(
							"use the common description by descent",
							By(union.At(C), into.At(C), descent.At(C)))
					}))
				b.Show(
					"identify the two sets",
					By(
						equivalent,
						set_basic.Extension.At(
							b.TermAs[Set[picZeroClass]]("«geometricPicZero».carrier"),
							b.TermAs[Set[picZeroClass]]("«unionOfImages»"))))
			})), Case(
			"a geometric class is killed by the order of its lift to a finite level",
			Derive(func(b *Argument) {
				C := b.FixAs[picZeroClass]("C")
				member := b.Assume()
				r, Y, lift := b.Obtain2As[Nat, picZeroClass](
					"choose a lift to a positive level",
					"«fromLevel»(C)",
					By(member, descent.At(C)))
				hom := b.Have(
					"extension preserves powers and the identity",
					"«levelHom»(r)",
					By(lift, extends.At(r)))
				groupOn := b.Have(
					"the level is a group",
					"group_on(«levelPicZero»(r))",
					By(group_homomorphism.Source.Read(hom)))
				order := b.TermAs[Nat]("group_element_order(«levelPicZero»(r), Y)")
				b.Take(order)
				b.Show(
					"extend a positive period of the lift",
					By(
						closed,
						sub,
						curve,
						lift,
						LevelPicZeroFinite.Read(x).At(r),
						cyclic_group.FiniteOrderPositive.Read(groupOn).AsFact().At(Y),
						cyclic_group.PowOrderIsOne.At(b.TermAs[group.GroupOps[picZeroClass]]("«levelPicZero»(r)"), Y),
						group_homomorphism.MapPow.Read(hom).AsFact().At(Y, order),
						group_homomorphism.MapOne.Read(hom)))
			}))))
	}),
})}
