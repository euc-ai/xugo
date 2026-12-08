// coefficient_maps.go — isomorphic modules of the Galois group of the
// separable closure have isomorphic Galois cohomology, through the cochain
// map composing with the isomorphism (GaloisCoefficientCochainMap).

package galois_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GaloisCohomologyIsomorphism — isomorphic modules of the Galois group of the
// separable closure of K have isomorphic Galois cohomology in every degree:
// composing with f and with its inverse are cochain maps inverse to each
// other on the cocycles, so the induced map on cohomology is a linear
// bijection of the classes.
var GaloisCohomologyIsomorphism = galoisCohomologyIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "GaloisCohomologyIsomorphism",
	Key:  "prop_85663028148f2704",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀X:module_ops(C, B). " +
			"∀a:(permutation(A) → B → B). " +
			"∀Y:module_ops(C, D). " +
			"∀b:(permutation(A) → D → D). " +
			"∀f:(B → D). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module_homomorphism(R, «G», X, a, Y, b, f)",
			"module_isomorphism(R, X, Y, f)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    galois_cohomology(R, M, K, X, a, n), " +
			"    galois_cohomology(R, M, K, Y, b, n), " +
			"    cohomology_map(galois_cochain_complex(R, M, K, Y, b), " +
			"        λk:num. λc:((num → permutation(A)) → B). λt:(num → permutation(A)). f(c(t)), " +
			"        n))",
		Abbrev: Abbrev{
			{Name: "QX", Text: "galois_cochain_complex(R, M, K, X, a)"},
			{Name: "QY", Text: "galois_cochain_complex(R, M, K, Y, b)"},
			{Name: "f cochain", Text: "λk:num. λc:((num → permutation(A)) → B). λt:(num → permutation(A)). " +
				"    f(c(t))"},
			{Name: "g cochain", Text: "λk:num. λc:((num → permutation(A)) → D). λt:(num → permutation(A)). " +
				"    inverse_on(X.carrier, f, c(t))"},
		},
	}, func(
		arg *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		X *Expr[ModuleOps[C, B]],
		a *Arrow2[Permutation[A], B, B],
		Y *Expr[ModuleOps[C, D]],
		b *Arrow2[Permutation[A], D, D],
		f *Arrow[B, D],
		n *Expr[Nat],
		closed, subK, hom, iso Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		type CochainX = Fun[Tuple, B]
		type CochainY = Fun[Tuple, D]
		ambient := arg.TermAs[FieldOps[A]]("M")
		QX := arg.TermAs[ComplexOps[C, CochainX]]("«QX»")
		QY := arg.TermAs[ComplexOps[C, CochainY]]("«QY»")
		forwardMap := arg.TermAs[Fun2[Nat, CochainX, CochainY]]("«f cochain»")
		tuples := arg.TermAs[Set[Tuple]]("group_tuples(«G», n)")
		carrierX := arg.TermAs[Set[B]]("X.carrier")
		parts := arg.Conjuncts(
			arg.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
			"f is linear",
			"f is one-to-one on X",
			"f maps X onto Y")
		injective, onto := parts[1], parts[2]
		complexX := arg.Have(
			"the cochains of X seen at finite levels form a complex",
			"cochain_complex(R, «QX»)",
			By(
				M,
				closed,
				subK,
				group_module.GroupModuleHomSource.Read(hom),
				GaloisCochainComplex.At(ambient, K, R, X, a)))
		complexY := arg.Have(
			"and so do those of Y",
			"cochain_complex(R, «QY»)",
			By(
				M,
				closed,
				subK,
				group_module.GroupModuleHomTarget.Read(hom),
				GaloisCochainComplex.At(ambient, K, R, Y, b)))
		forward := arg.Have(
			"composing with f is a cochain map",
			"cochain_map(R, «QX», «QY», «f cochain»)",
			By(M, closed, subK, hom, GaloisCoefficientCochainMap))
		backward := arg.Have(
			"so is composing with the inverse of f, which is "+
				"again a homomorphism of modules of the Galois group",
			"cochain_map(R, «QY», «QX», «g cochain»)",
			By(
				M,
				closed,
				subK,
				hom,
				iso,
				group_module.GroupModuleIsomorphismInverse,
				GaloisCoefficientCochainMap))
		undoesF := arg.Have(
			"the inverse undoes f on each cocycle of X",
			Statement{
				Binders: "∀u:((num → permutation(A)) → B).",
				Hypotheses: []string{
					"u ∈ cocycles(«QX», n)",
				},
				Conclusion: "(λt:(num → permutation(A)). inverse_on(X.carrier, f, f(u(t)))) = u",
			},
			Derive(func(d *Argument) {
				d.FixAs[CochainX]("u")
				cocycle := d.Assume()
				cochain := d.Have(
					"u is a cochain of X seen at a finite level",
					"u ∈ galois_cochains(M, K, X, a, n)",
					BySets(cocycle, cochain_complex.CocyclesDef.At(QX, n)))
				values := d.Have(
					"u takes its values in X",
					"∀t:(num → permutation(A)). u(t) ∈ X.carrier",
					BySets(
						cochain,
						GaloisCochainsDef.At(ambient, K, X, a, n),
						function_module.FunModuleDef.At(d.TermAs[B]("X.zero"), carrierX, tuples)))
				d.Do(Funext())
				t := d.FixAs[Tuple]("t")
				d.Show(
					"value by value, the inverse undoes f on X",
					By(injective, values.At(t), functions.InverseOnLeft.At(carrierX, f, d.TermAs[B]("u(t)"))))
			}))
		undoesInverse := arg.Have(
			"f undoes the inverse on each cocycle of Y",
			Statement{
				Binders: "∀v:((num → permutation(A)) → D).",
				Hypotheses: []string{
					"v ∈ cocycles(«QY», n)",
				},
				Conclusion: "(λt:(num → permutation(A)). f(inverse_on(X.carrier, f, v(t)))) = v",
			},
			Derive(func(d *Argument) {
				d.FixAs[CochainY]("v")
				cocycle := d.Assume()
				cochain := d.Have(
					"v is a cochain of Y seen at a finite level",
					"v ∈ galois_cochains(M, K, Y, b, n)",
					BySets(cocycle, cochain_complex.CocyclesDef.At(QY, n)))
				values := d.Have(
					"v takes its values in Y",
					"∀t:(num → permutation(A)). v(t) ∈ Y.carrier",
					BySets(
						cochain,
						GaloisCochainsDef.At(ambient, K, Y, b, n),
						function_module.FunModuleDef.At(d.TermAs[D]("Y.zero"), d.TermAs[Set[D]]("Y.carrier"), tuples)))
				d.Do(Funext())
				t := d.FixAs[Tuple]("t")
				d.Show(
					"value by value, f undoes the inverse on Y, the image of X",
					By(Normalized, onto, values.At(t), functions.InverseOnRight.At(carrierX, f, d.TermAs[D]("v(t)"))))
			}))
		bijective := arg.Have(
			"so the map on cohomology is a bijection of the classes",
			"image(cohomology_map(«QY», «f cochain», n), cohomology(«QX», n)) = cohomology(«QY», n) ∧ "+
				"injective_on(cohomology(«QX», n), cohomology_map(«QY», «f cochain», n))",
			By(
				complexX,
				complexY,
				forward,
				backward,
				undoesF,
				undoesInverse,
				cochain_complex.CohomologyMapBijective))
		linear := arg.Have(
			"and it is linear",
			"module_homomorphism(R, "+
				"    cohomology_module(«QX», n), "+
				"    cohomology_module(«QY», n), "+
				"    cohomology_map(«QY», «f cochain», n))",
			Unfold(cochain_complex.CohomologyModuleDef),
			By(cochain_complex.CohomologyMapHom.Read(complexX).At(QY, forwardMap, n), complexY, forward))
		arg.Show(
			"a linear bijection of the classes, the carriers of the cohomology modules, is an isomorphism",
			Simp(
				Fwd(GaloisCohomologyDef),
				Fwd(module_homomorphism.ModuleIsomorphismDef),
				Fwd(cochain_complex.CohomologyClassCarrier)),
			By(bijective, linear))
	}),
})}
