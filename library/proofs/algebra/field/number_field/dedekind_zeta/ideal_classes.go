package dedekind_zeta

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_class_group"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// IdealClassMemberIff — an invertible ideal J lies in the class of an
// invertible ideal I exactly when the two classes are equal: the classes are
// the cosets of the principal ideals in the group of invertible ideals.
var IdealClassMemberIff = idealClassMemberIffThm{family.Add(registry.ProofEntry{
	Name: "IdealClassMemberIff",
	Key:  "prop_217a8237a96dab4",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S I J:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"invertible_fractional(field_ring(L), S, I)",
			"invertible_fractional(field_ring(L), S, J)",
		},
		Conclusion: "J ∈ ideal_class(field_ring(L), S, I) ⇔ " +
			"ideal_class(field_ring(L), S, I) = ideal_class(field_ring(L), S, J)",
		Abbrev: Abbrev{
			{Name: "Invertibles", Text: "mk_group(fractional_mul(field_ring(L), S), " +
				"    S, " +
				"    fractional_inverse(field_ring(L), S), " +
				"    invertible_ideals(field_ring(L), S))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S, I, J *Expr[Set[A]],
		subring, iInvertible, jInvertible Fact,
	) {
		abelian := a.Have(
			"the invertible ideals form an abelian group",
			"abelian_group_on(«Invertibles»)",
			By(subring, ideal_class_group.InvertibleIdealsAbelianGroup.Read(L).At(S)))
		ideals := abelian_group.GroupOn.Read(abelian)
		principal := a.Have(
			"in which the principal ideals form a subgroup",
			"subgroup(«Invertibles», principal_fractional_ideals(field_ring(L), S))",
			By(subring, ideal_class_group.PrincipalIdealsSubgroup.Read(L).At(S)))
		members := a.Have(
			"I and J belong to that group",
			"I ∈ «Invertibles».carrier ∧ J ∈ «Invertibles».carrier",
			BySets(iInvertible, jInvertible, ideal_class_group.InvertibleIdealsDef))
		principalSet := a.TermAs[Set[Set[A]]]("principal_fractional_ideals(field_ring(L), S)")
		cosets := a.Have(
			"J lies in the principal coset of I exactly when the cosets of I and J are equal",
			"J ∈ left_coset(«Invertibles».mul, I, principal_fractional_ideals(field_ring(L), S)) ⇔ "+
				"left_coset(«Invertibles».mul, I, principal_fractional_ideals(field_ring(L), S)) = "+
				"left_coset(«Invertibles».mul, J, principal_fractional_ideals(field_ring(L), S))",
			By(
				members,
				principal,
				group.SubgroupSubset.Read(principal),
				group.InLeftCosetOn.Read(ideals).AsFact().At(I, J, principalSet),
				group.LeftCosetEqOn.Read(ideals).AsFact().At(I, J, principalSet)))
		a.Show(
			"and those cosets are the ideal classes",
			By(
				cosets,
				group.GroupMulDef,
				At(
					ideal_class_group.IdealClassDef.Inst[A](),
					a.Term("field_ring(L)"),
					S,
					I),
				At(
					ideal_class_group.IdealClassDef.Inst[A](),
					a.Term("field_ring(L)"),
					S,
					J)))
	}),
})}

// IdealClassEqIffUnitMultiple — two invertible ideals have the same class
// exactly when the second is a unit multiple of the first: the units of the
// field are its nonzero elements, so this is the scaling criterion for equal
// classes read in the field's unit group.
var IdealClassEqIffUnitMultiple = idealClassEqIffUnitMultipleThm{family.Add(registry.ProofEntry{
	Name: "IdealClassEqIffUnitMultiple",
	Key:  "prop_a7e121f63cfdd476",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S I J:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"invertible_fractional(field_ring(L), S, I)",
			"invertible_fractional(field_ring(L), S, J)",
		},
		Conclusion: "(∃a:A. a ∈ field_units(L).carrier ∧ J = image(L.mul(a), I)) ⇔ " +
			"ideal_class(field_ring(L), S, I) = ideal_class(field_ring(L), S, J)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S, I, J *Expr[Set[A]],
		subring, iInvertible, jInvertible Fact,
	) {
		scaling := a.Have(
			"the classes of J and I are equal exactly when J is a nonzero multiple of I",
			"ideal_class(field_ring(L), S, J) = ideal_class(field_ring(L), S, I) ⇔ "+
				"∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ J = image(L.mul(a), I)",
			By(subring, iInvertible, jInvertible, ideal_class_group.IdealClassEqIffScale.Read(L).At(S, J, I)))
		a.Show(
			"and the units of L are its nonzero elements, so the two conditions agree",
			BySets(scaling))
	}),
})}

// ClassSectionBijection — a class section meets each ideal class exactly once:
// the class map is one to one on it, two of its members of one class being
// unit multiples of each other and so equal, and its classes are the classes
// of all invertible ideals, each invertible ideal being a unit multiple of a
// member.
var ClassSectionBijection = classSectionBijectionThm{family.Add(registry.ProofEntry{
	Name: "ClassSectionBijection",
	Key:  "prop_a930783fe9dc8784",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀T:set(set(complex)).",
		Hypotheses: []string{"nf_host(K)", "nf_class_section(K, T)"},
		Conclusion: "injective_on(T, «idealClass») ∧ " +
			"image(«idealClass», T) = image(«idealClass», «invertibles»)",
		Abbrev: Abbrev{
			{Name: "idealClass", Text: "λI:set(complex). " +
				"    ideal_class(field_ring(K), nf_integers(K).carrier, I)"},
			{Name: "idealInvertible", Text: "λI:set(complex). " +
				"    invertible_fractional(field_ring(K), nf_integers(K).carrier, I)"},
			{Name: "invertibles", Text: "invertible_ideals(field_ring(K), nf_integers(K).carrier)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], T *Expr[Set[Set[Complex]]], host, section Fact) {
		integers := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		classOf := a.TermAs[Fun2[Set[Complex], Set[Complex], Bool]]("«idealClass»")
		invertibles := a.TermAs[Set[Set[Complex]]]("«invertibles»")
		parts := a.Conjuncts(
			a.Unfolded(section, NfClassSectionDef),
			"T is finite",
			"T consists of invertible ideals",
			"every invertible ideal is a unit multiple of a member of T",
			"of only one member of T")
		inInvertibles, covers, onlyOne := parts[1], parts[2], parts[3]
		field := a.Have(
			"K is a field with its integers a subring",
			"field_on(K) ∧ subring(field_ring(K), nf_integers(K).carrier)",
			By(host, number_field_places.IntegersSubring))
		invertibleMembers := a.Have(
			"each member of T is invertible",
			"∀I:set(complex). I ∈ T ⇒ «idealInvertible»(I)",
			BySets(inInvertibles, ideal_class_group.InvertibleIdealsDef))
		oneEach := a.Have(
			"two members of T of one class are equal, one being a unit multiple of the other",
			"∀I J:set(complex). I ∈ T ∧ J ∈ T ∧ «idealClass»(I) = «idealClass»(J) ⇒ I = J",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[Complex]]("I")
				J := b.FixAs[Set[Complex]]("J")
				given := b.Assume()
				_, multiple := b.ObtainAs[Complex](
					"J is a unit multiple a·I",
					"∃a:complex. a ∈ field_units(K).carrier ∧ J = image(K.mul(a), I)",
					By(given, field, invertibleMembers, IdealClassEqIffUnitMultiple.At(K, integers, I, J)),
					Named("a"))
				b.Show(
					"so J is I, T meeting each class once",
					By(given, multiple, onlyOne))
			}))
		injective := a.Have(
			"so the class map is one to one on T",
			"injective_on(T, «idealClass»)",
			By(
				oneEach,
				At(
					functions.InjectiveOnDef.Inst(
						TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Set[Complex]]]()),
					T,
					classOf)))
		represented := a.Have(
			"the class of an invertible ideal is the class of a member of T",
			"∀J:set(complex). J ∈ «invertibles» ⇒ «idealClass»(J) ∈ image(«idealClass», T)",
			Derive(func(b *Argument) {
				J := b.FixAs[Set[Complex]]("J")
				jIn := b.Assume()
				I, _, multiple := b.Obtain2As[Set[Complex], Complex](
					"J is a unit multiple of a member I of T",
					"∃I:set(complex). ∃a:complex. I ∈ T ∧ a ∈ field_units(K).carrier ∧ J = image(K.mul(a), I)",
					By(jIn, covers),
					Named("I", "a"))
				invertible := b.Have(
					"I and J are invertible",
					"«idealInvertible»(I) ∧ «idealInvertible»(J)",
					BySets(jIn, multiple, inInvertibles, ideal_class_group.InvertibleIdealsDef))
				sameClass := b.Have(
					"so they have one class",
					"«idealClass»(I) = «idealClass»(J)",
					By(multiple, field, invertible, IdealClassEqIffUnitMultiple.At(K, integers, I, J)))
				b.Show(
					"which is the class of the member I of T",
					By(
						sameClass,
						multiple,
						At(
							set_image.FunInImage.Inst(TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Set[Complex]]]()),
							classOf,
							T,
							I)))
			}))
		covering := a.Have(
			"so the classes of the invertible ideals are classes of members of T",
			"image(«idealClass», «invertibles») ⊆ image(«idealClass», T)",
			BySets(represented))
		inside := a.Have(
			"and the classes of T are classes of invertible ideals",
			"image(«idealClass», T) ⊆ image(«idealClass», «invertibles»)",
			By(
				inInvertibles,
				At(
					set_image.ImageSubset.Inst(TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Set[Complex]]]()),
					classOf,
					T,
					invertibles)))
		a.Show(
			"so T maps one to one onto the ideal classes",
			By(
				injective,
				inside,
				covering,
				At(
					set_order.SubsetAntisym.Inst[Set[Set[Complex]]](),
					a.TermAs[Set[Set[Set[Complex]]]]("image(«idealClass», T)"),
					a.TermAs[Set[Set[Set[Complex]]]]("image(«idealClass», «invertibles»)"))))
	}),
})}

// ClassSectionSum — sums over two class sections agree when the summands agree
// on members of one class: through the class map, which carries each section one
// to one onto the ideal classes, both sums are the sum over the classes of the
// value of g at the member of U of that class.
var ClassSectionSum = classSectionSumThm{family.Add(registry.ProofEntry{
	Name: "ClassSectionSum",
	Key:  "prop_44283bb44f019af9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀T U:set(set(complex)). ∀f g:(set(complex) → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_class_section(K, T)",
			"nf_class_section(K, U)",
			"∀I J:set(complex). I ∈ T ∧ J ∈ U ∧ «idealClass»(I) = «idealClass»(J) ⇒ f(I) = g(J)",
		},
		Conclusion: "module_sum(complex_add, &0, T, f) = module_sum(complex_add, &0, U, g)",
		Abbrev: Abbrev{
			{Name: "idealClass", Text: "λI:set(complex). " +
				"    ideal_class(field_ring(K), nf_integers(K).carrier, I)"},
			{Name: "classSummand", Text: "λC:set(set(complex)). g(inverse_on(U, «idealClass», C))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		T, U *Expr[Set[Set[Complex]]],
		f, g *Arrow[Set[Complex], Complex],
		host, sectionT, sectionU, compatible Fact,
	) {
		classOf := a.TermAs[Fun2[Set[Complex], Set[Complex], Bool]]("«idealClass»")
		summand := a.TermAs[Fun[Set[Set[Complex]], Complex]]("«classSummand»")
		throughClass := a.TermAs[Fun[Set[Complex], Complex]](
			"λI:set(complex). «classSummand»(«idealClass»(I))")
		add := a.TermAs[Op[Complex]]("complex_add")
		zero := a.TermAs[Complex]("complex_of_real(&0)")
		additive := finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn))
		bijectionT := a.Have(
			"T maps one to one onto the ideal classes",
			"injective_on(T, «idealClass») ∧ "+
				"image(«idealClass», T) = "+
				"image(«idealClass», invertible_ideals(field_ring(K), nf_integers(K).carrier))",
			By(host, sectionT, At(ClassSectionBijection, K, T)))
		bijectionU := a.Have(
			"and so does U",
			"injective_on(U, «idealClass») ∧ "+
				"image(«idealClass», U) = "+
				"image(«idealClass», invertible_ideals(field_ring(K), nf_integers(K).carrier))",
			By(host, sectionU, At(ClassSectionBijection, K, U)))
		finite := a.Have(
			"T and U are finite",
			"finite(T) ∧ finite(U)",
			By(sectionT, sectionU, At(NfClassSectionDef, K, T), At(NfClassSectionDef, K, U)))
		sameClasses := a.Have(
			"so T and U have the same classes",
			"image(«idealClass», T) = image(«idealClass», U)",
			By(bijectionT, bijectionU))
		onT := a.Have(
			"at a member I of T the summand at its class is f(I), "+
				"the member of U of that class having g-value f(I)",
			"∀I:set(complex). I ∈ T ⇒ «classSummand»(«idealClass»(I)) = f(I)",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[Complex]]("I")
				iIn := b.Assume()
				classOfI := b.TermAs[Set[Set[Complex]]]("«idealClass»(I)")
				inT := b.Have(
					"the class of I is a class of T",
					"«idealClass»(I) ∈ image(«idealClass», T)",
					By(
						iIn,
						At(
							set_image.FunInImage.Inst(TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Set[Complex]]]()),
							classOf,
							T,
							I)))
				representative := b.Have(
					"so a member of U has that class",
					"inverse_on(U, «idealClass», «idealClass»(I)) ∈ U ∧ "+
						"«idealClass»(inverse_on(U, «idealClass», «idealClass»(I))) = «idealClass»(I)",
					By(
						inT,
						sameClasses,
						At(
							functions.InverseOnIn.Inst(TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Set[Complex]]]()),
							U,
							classOf,
							classOfI),
						At(
							functions.InverseOnRight.Inst(
								TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Set[Complex]]]()),
							U,
							classOf,
							classOfI)))
				b.Show(
					"and g there is f(I)",
					By(iIn, representative, compatible))
			}))
		onU := a.Have(
			"at a member I of U the summand at its class is g(I), I being the member of U of its class",
			"∀I:set(complex). I ∈ U ⇒ «classSummand»(«idealClass»(I)) = g(I)",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[Complex]]("I")
				iIn := b.Assume()
				b.Show(
					"the class map is one to one on U",
					By(
						iIn,
						bijectionU,
						At(
							functions.InverseOnLeft.Inst(
								TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Set[Complex]]]()),
							U,
							classOf,
							I)))
			}))
		inUniverse := a.Have(
			"every summand is a complex number",
			"∀I:set(complex). «classSummand»(«idealClass»(I)) ∈ 𝕌",
			BySets())
		sumOverT := a.Have(
			"so the sum of f over T is the sum of the summand at the classes of its members",
			"module_sum(complex_add, &0, T, f) = "+
				"module_sum(complex_add, &0, T, λI:set(complex). «classSummand»(«idealClass»(I)))",
			By(
				onT,
				At(
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Set[Complex]]()),
					add,
					zero,
					T,
					throughClass,
					f)))
		sumOverU := a.Have(
			"and that of g over U likewise",
			"module_sum(complex_add, &0, U, g) = "+
				"module_sum(complex_add, &0, U, λI:set(complex). «classSummand»(«idealClass»(I)))",
			By(
				onU,
				At(
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Set[Complex]]()),
					add,
					zero,
					U,
					throughClass,
					g)))
		reindexT := a.Have(
			"the class map being one to one on T, that sum is the sum of the summand over the classes of T",
			"module_sum(complex_add, &0, image(«idealClass», T), «classSummand») = "+
				"module_sum(complex_add, &0, T, λI:set(complex). «classSummand»(«idealClass»(I)))",
			By(
				finite,
				bijectionT,
				inUniverse,
				At(additive, T, classOf, summand),
				complex_field.ComplexRingDef,
				module_record.RingAddDef,
				module_record.RingZeroDef,
				module_record.RingCarrierDef))
		reindexU := a.Have(
			"and likewise over the classes of U",
			"module_sum(complex_add, &0, image(«idealClass», U), «classSummand») = "+
				"module_sum(complex_add, &0, U, λI:set(complex). «classSummand»(«idealClass»(I)))",
			By(
				finite,
				bijectionU,
				inUniverse,
				At(additive, U, classOf, summand),
				complex_field.ComplexRingDef,
				module_record.RingAddDef,
				module_record.RingZeroDef,
				module_record.RingCarrierDef))
		a.Show(
			"T and U having the same classes, the two sums agree",
			By(sumOverT, sumOverU, reindexT, reindexU, sameClasses))
	}),
})}

// TraceDualIdealClass — the trace dual respects ideal classes: invertible
// ideals of one class have trace duals of one class, since the dual of a
// member of the class of I lies in the class of the dual of I.
var TraceDualIdealClass = traceDualIdealClassThm{family.Add(registry.ProofEntry{
	Name: "TraceDualIdealClass",
	Key:  "prop_fdee19e5a42a7f5d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I J:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"«idealInvertible»(I)",
			"«idealInvertible»(J)",
			"«idealClass»(I) = «idealClass»(J)",
		},
		Conclusion: "«idealClass»(«dual»(I)) = «idealClass»(«dual»(J))",
		Abbrev: Abbrev{
			{Name: "idealClass", Text: "λI:set(complex). " +
				"    ideal_class(field_ring(K), nf_integers(K).carrier, I)"},
			{Name: "idealInvertible", Text: "λI:set(complex). " +
				"    invertible_fractional(field_ring(K), nf_integers(K).carrier, I)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I, J *Expr[Set[Complex]],
		host, iInvertible, jInvertible, sameClass Fact,
	) {
		integers := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		memberIff := a.Ctx().AtTypeVars(a.Ctx().Dep(IdealClassMemberIff), TypeBinder.BindA[Complex]())
		field := a.Have(
			"K is a field with its integers a subring",
			"field_on(K) ∧ subring(field_ring(K), nf_integers(K).carrier)",
			By(host, number_field_places.IntegersSubring))
		jInClass := a.Have(
			"J lies in the class of I",
			"J ∈ «idealClass»(I)",
			By(sameClass, field, iInvertible, jInvertible, At(memberIff, K, integers, I, J)))
		dualInClass := a.Have(
			"so the dual of J lies in the class of the dual of I",
			"«dual»(J) ∈ «idealClass»(«dual»(I))",
			By(host, iInvertible, jInClass, At(number_field_lattice.TraceIdealDual, K, I)))
		dualsInvertible := a.Have(
			"both duals are invertible",
			"«idealInvertible»(«dual»(I)) ∧ «idealInvertible»(«dual»(J))",
			By(
				host,
				iInvertible,
				jInvertible,
				At(number_field_lattice.TraceIdealDual, K, I),
				At(number_field_lattice.TraceIdealDual, K, J)))
		a.Show(
			"so the classes of the two duals are equal",
			By(
				field,
				dualInClass,
				dualsInvertible,
				At(
					memberIff, K, integers, a.TermAs[Set[Complex]]("«dual»(I)"), a.TermAs[Set[Complex]]("«dual»(J)"))))
	}),
})}

// TraceDualClassSection — the trace duals of a class section form a class
// section: duality preserves invertibility and is an involution compatible
// with ideal classes, so the dual of the representative of the class of the
// dual of J represents the class of J, and two duals of one class come from
// representatives of one class.
var TraceDualClassSection = traceDualClassSectionThm{family.Add(registry.ProofEntry{
	Name: "TraceDualClassSection",
	Key:  "prop_b6687eb23d7be850",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀T:set(set(complex)).",
		Hypotheses: []string{"nf_host(K)", "nf_class_section(K, T)"},
		Conclusion: "nf_class_section(K, image(«dual», T))",
		Abbrev: Abbrev{
			{Name: "idealClass", Text: "λI:set(complex). " +
				"    ideal_class(field_ring(K), nf_integers(K).carrier, I)"},
			{Name: "idealInvertible", Text: "λI:set(complex). " +
				"    invertible_fractional(field_ring(K), nf_integers(K).carrier, I)"},
			{Name: "invertibles", Text: "invertible_ideals(field_ring(K), nf_integers(K).carrier)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], T *Expr[Set[Set[Complex]]], host, section Fact) {
		integers := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		unitMultiple := a.Ctx().AtTypeVars(
			a.Ctx().Dep(IdealClassEqIffUnitMultiple), TypeBinder.BindA[Complex]())
		parts := a.Conjuncts(
			a.Unfolded(section, NfClassSectionDef),
			"T is finite",
			"T consists of invertible ideals",
			"every invertible ideal is a unit multiple of a member of T",
			"of only one member of T")
		finiteT, inInvertibles, covers, onlyOne := parts[0], parts[1], parts[2], parts[3]
		field := a.Have(
			"K is a field with its integers a subring",
			"field_on(K) ∧ subring(field_ring(K), nf_integers(K).carrier)",
			By(host, number_field_places.IntegersSubring))
		finiteImage := a.Have(
			"the duals of T are finitely many",
			"finite(image(«dual», T))",
			By(finiteT, finite_set.FiniteImage))
		invertibleMembers := a.Have(
			"each member of T is invertible",
			"∀I:set(complex). I ∈ T ⇒ «idealInvertible»(I)",
			BySets(inInvertibles, ideal_class_group.InvertibleIdealsDef))
		invertibleDuals := a.Have(
			"so is its dual",
			"∀I:set(complex). I ∈ T ⇒ «idealInvertible»(«dual»(I))",
			By(host, invertibleMembers, number_field_lattice.TraceIdealDual))
		dualsInvertible := a.Have(
			"so the duals of T are invertible ideals",
			"image(«dual», T) ⊆ «invertibles»",
			BySets(invertibleDuals, ideal_class_group.InvertibleIdealsDef))
		covered := a.Have(
			"every invertible ideal is a unit multiple of a dual",
			Statement{
				Binders:    "∀J:set(complex).",
				Hypotheses: []string{"J ∈ «invertibles»"},
				Conclusion: "∃I:set(complex). ∃a:complex. " +
					"    I ∈ image(«dual», T) ∧ a ∈ field_units(K).carrier ∧ J = image(K.mul(a), I)",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[Set[Complex]]("J")
				jIn := b.Assume()
				jInvertible := b.Have(
					"J is invertible",
					"«idealInvertible»(J)",
					BySets(jIn, ideal_class_group.InvertibleIdealsDef))
				dualJ := b.Have(
					"so is its dual, whose dual is J",
					"«idealInvertible»(«dual»(J)) ∧ «dual»(«dual»(J)) = J",
					By(host, jInvertible, At(number_field_lattice.TraceIdealDual, K, J)))
				dualJIn := b.Have(
					"so the dual of J is an invertible ideal",
					"«dual»(J) ∈ «invertibles»",
					BySets(dualJ, ideal_class_group.InvertibleIdealsDef))
				I, _, multiple := b.Obtain2As[Set[Complex], Complex](
					"the dual of J is a unit multiple of a member I of T",
					"∃I:set(complex). ∃a:complex. I ∈ T ∧ a ∈ field_units(K).carrier ∧ «dual»(J) = image(K.mul(a), I)",
					By(dualJIn, covers),
					Named("I", "c"))
				iInvertible := b.Have(
					"I is invertible",
					"«idealInvertible»(I)",
					By(multiple, invertibleMembers))
				dualJ0 := b.TermAs[Set[Complex]]("«dual»(J)")
				sameClass := b.Have(
					"so I and the dual of J have the same class",
					"«idealClass»(I) = «idealClass»(«dual»(J))",
					By(field, iInvertible, dualJ, multiple, At(unitMultiple, K, integers, I, dualJ0)))
				dualSameClass := b.Have(
					"so the dual of I and J have the same class",
					"«idealClass»(«dual»(I)) = «idealClass»(J)",
					By(host, iInvertible, dualJ, sameClass, At(TraceDualIdealClass, K, I, dualJ0)))
				dualIInvertible := b.Have(
					"the dual of I is invertible",
					"«idealInvertible»(«dual»(I))",
					By(multiple, invertibleDuals))
				dualIIn := b.Have(
					"and is one of the duals",
					"«dual»(I) ∈ image(«dual», T)",
					BySets(multiple))
				dualI := b.TermAs[Set[Complex]]("«dual»(I)")
				b.Take(dualI)
				b.Show(
					"so J is a unit multiple of the dual of I",
					By(
						field,
						dualIInvertible,
						jInvertible,
						dualSameClass,
						dualIIn,
						At(unitMultiple, K, integers, dualI, J)))
			}))
		unique := a.Have(
			"a unit multiple of a dual that is itself a dual is that dual",
			Statement{
				Binders: "∀I J:set(complex). ∀a:complex.",
				Hypotheses: []string{
					"I ∈ image(«dual», T)",
					"J ∈ image(«dual», T)",
					"a ∈ field_units(K).carrier",
					"J = image(K.mul(a), I)",
				},
				Conclusion: "I = J",
			},
			Derive(func(b *Argument) {
				I := b.FixAs[Set[Complex]]("I")
				J := b.FixAs[Set[Complex]]("J")
				b.FixAs[Complex]("a")
				given := b.Assume()
				both := b.Have(
					"I and J are invertible",
					"«idealInvertible»(I) ∧ «idealInvertible»(J)",
					BySets(given, dualsInvertible, ideal_class_group.InvertibleIdealsDef))
				L, fromL := b.ObtainAs[Set[Complex]](
					"I is the dual of a member L of T",
					"∃L:set(complex). L ∈ T ∧ I = «dual»(L)",
					BySets(given),
					Named("L"))
				M, fromM := b.ObtainAs[Set[Complex]](
					"J is the dual of a member M of T",
					"∃M:set(complex). M ∈ T ∧ J = «dual»(M)",
					BySets(given),
					Named("M"))
				sameClass := b.Have(
					"I and J have the same class",
					"«idealClass»(I) = «idealClass»(J)",
					By(field, both, given, At(unitMultiple, K, integers, I, J)))
				representativesInvertible := b.Have(
					"L and M are invertible",
					"«idealInvertible»(L) ∧ «idealInvertible»(M)",
					By(invertibleMembers, fromL, fromM))
				dualsBack := b.Have(
					"the duals of I and J are L and M",
					"«dual»(I) = L ∧ «dual»(J) = M",
					By(
						Normalized,
						host,
						representativesInvertible,
						fromL,
						fromM,
						At(number_field_lattice.TraceIdealDual, K, L),
						At(number_field_lattice.TraceIdealDual, K, M)))
				representativesClass := b.Have(
					"so L and M have the same class",
					"«idealClass»(L) = «idealClass»(M)",
					By(Normalized, host, both, dualsBack, sameClass, At(TraceDualIdealClass, K, I, J)))
				c, multiple := b.ObtainAs[Complex](
					"so M is a unit multiple of L",
					"∃c:complex. c ∈ field_units(K).carrier ∧ M = image(K.mul(c), L)",
					By(field, representativesInvertible, representativesClass, At(unitMultiple, K, integers, L, M)),
					Named("c"))
				b.Show(
					"so L = M, as T meets each class once, and I = J",
					By(onlyOne.At(L, M, c), fromL, fromM, multiple))
			}))
		a.Show(
			"so the duals of T form a class section",
			By(finiteImage, dualsInvertible, covered, unique, NfClassSectionDef))
	}),
})}

// TraceDualInjectiveOnSection — the trace dual is one-to-one on a class
// section: its members are invertible, and an invertible ideal is the dual of
// its dual.
var TraceDualInjectiveOnSection = traceDualInjectiveOnSectionThm{family.Add(registry.ProofEntry{
	Name: "TraceDualInjectiveOnSection",
	Key:  "prop_5d7ceaef60a96fbd",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀T:set(set(complex)).",
		Hypotheses: []string{"nf_host(K)", "nf_class_section(K, T)"},
		Conclusion: "injective_on(T, «dual»)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], T *Expr[Set[Set[Complex]]], host, section Fact) {
		invertibles := a.Have(
			"T consists of invertible ideals",
			"T ⊆ invertible_ideals(field_ring(K), nf_integers(K).carrier)",
			By(section, NfClassSectionDef))
		equalDuals := a.Have(
			"members of T with equal duals are equal",
			"∀I J:set(complex). I ∈ T ∧ J ∈ T ∧ «dual»(I) = «dual»(J) ⇒ I = J",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[Complex]]("I")
				J := b.FixAs[Set[Complex]]("J")
				given := b.Assume()
				both := b.Have(
					"I and J are invertible",
					"invertible_fractional(field_ring(K), nf_integers(K).carrier, I) ∧ "+
						"invertible_fractional(field_ring(K), nf_integers(K).carrier, J)",
					BySets(given, invertibles, ideal_class_group.InvertibleIdealsDef))
				b.Show(
					"each is the dual of its dual",
					By(
						host,
						both,
						given,
						At(number_field_lattice.TraceIdealDual, K, I),
						At(number_field_lattice.TraceIdealDual, K, J)))
			}))
		a.Show(
			"so duality is one-to-one on T",
			By(equalDuals, functions.InjectiveOnDef))
	}),
})}

// TraceDualOfMultiple — for a nonzero a in K, the trace dual of the multiple
// aI, multiplied by a, is the trace dual of I: a point z of K lies in the dual
// of aI exactly when az lies in the dual of I, since Tr(z·av) = Tr(az·v), and
// multiplication by a carries K onto K.
var TraceDualOfMultiple = traceDualOfMultipleThm{family.Add(registry.ProofEntry{
	Name: "TraceDualOfMultiple",
	Key:  "prop_55540fc6c39bfca",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀I:set(complex). ∀a:complex.",
		Hypotheses: []string{"nf_host(K)", "a ∈ K.carrier", "a ≠ &0"},
		Conclusion: "image(λx:complex. a * x, «dual»(image(λx:complex. a * x, I))) = «dual»(I)",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		a *Expr[Complex],
		host, aInK, nonzero Fact,
	) {
		scale := arg.TermAs[Fun[Complex, Complex]]("λx:complex. a * x")
		rationals := arg.TermAs[Set[Complex]]("rational_image(K)")
		integers := arg.TermAs[Set[Complex]]("integer_image(field_ring(K))")
		fieldK := arg.Have(
			"K is a field",
			"field_on(K) ∧ subring(field_ring(K), nf_integers(K).carrier)",
			By(host, number_field_places.IntegersSubring.At(K)))
		operations := arg.Have(
			"K multiplies as ℂ does, with zero 0",
			"K.mul = complex_mul ∧ K.zero = complex_of_real(&0)",
			By(host, number_field_places.HostOperations.At(K)))
		onto := arg.Have(
			"multiplication by the nonzero a carries K onto K",
			"image(λx:complex. a * x, K.carrier) = K.carrier",
			By(aInK, nonzero, fieldK, operations, field.MulBijective.At(K, a)))
		membership := arg.Have(
			"a point of the trace dual of Y is a point of K whose traces against Y are integers",
			"∀Y:set(complex). ∀z:complex. "+
				"    z ∈ «dual»(Y) ⇔ "+
				"    z ∈ K.carrier ∧ "+
				"    (∀v:complex. v ∈ Y ⇒ field_trace(K, rational_image(K), z * v) ∈ integer_image(field_ring(K)))",
			Derive(func(b *Argument) {
				Y := b.FixAs[Set[Complex]]("Y")
				b.FixAs[Complex]("z")
				b.Show(
					"the definition of the trace dual",
					BySets(operations, trace_dual.TraceDualDef.At(K, rationals, Y, integers)))
			}))
		transport := arg.Have(
			"a point z of K lies in the dual of aI exactly when az lies in the dual of I",
			"∀z:complex. z ∈ K.carrier ⇒ (z ∈ «dual»(image(λx:complex. a * x, I)) ⇔ a * z ∈ «dual»(I))",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("z")
				zInK := b.Assume()
				azInK := b.Have(
					"az lies in K",
					"a * z ∈ K.carrier",
					BySets(zInK, onto))
				dualOfMultiple := b.Have(
					"z lies in the dual of aI when its traces against aI are integers",
					"z ∈ «dual»(image(λx:complex. a * x, I)) ⇔ "+
						"z ∈ K.carrier ∧ "+
						"(∀v:complex. "+
						"    v ∈ image(λx:complex. a * x, I) ⇒ "+
						"    field_trace(K, rational_image(K), z * v) ∈ integer_image(field_ring(K)))",
					By(membership))
				dualOfI := b.Have(
					"az lies in the dual of I when its traces against I are integers",
					"a * z ∈ «dual»(I) ⇔ "+
						"a * z ∈ K.carrier ∧ "+
						"(∀v:complex. v ∈ I ⇒ field_trace(K, rational_image(K), a * z * v) ∈ integer_image(field_ring(K)))",
					By(membership))
				traces := b.Have(
					"the traces of z against aI are the traces of az against I",
					"(∀v:complex. "+
						"    v ∈ image(λx:complex. a * x, I) ⇒ "+
						"    field_trace(K, rational_image(K), z * v) ∈ integer_image(field_ring(K))) ⇔ "+
						"(∀v:complex. v ∈ I ⇒ field_trace(K, rational_image(K), a * z * v) ∈ integer_image(field_ring(K)))",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"integral traces against aI give integral traces of az against I",
							func(d *Argument, againstMultiple Fact) {
								d.FixAs[Complex]("v")
								vIn := d.Assume()
								multipleIn := d.Have(
									"av lies in aI",
									"a * v ∈ image(λx:complex. a * x, I)",
									BySets(vIn))
								trace := d.Have(
									"so the trace of z·av is an integer",
									"field_trace(K, rational_image(K), z * (a * v)) ∈ integer_image(field_ring(K))",
									By(againstMultiple, multipleIn))
								regroup := d.Have(
									"z·av = az·v",
									"z * (a * v) = a * z * v",
									ByArith())
								d.Show(
									"which is the trace of az·v",
									By(Normalized, trace, regroup))
							})
						c.Backward(
							"integral traces of az against I give integral traces against aI",
							func(d *Argument, againstI Fact) {
								d.FixAs[Complex]("v")
								vIn := d.Assume()
								_, xParts := d.ObtainAs[Complex](
									"v is a times a point x of I",
									"∃x:complex. v = a * x ∧ x ∈ I",
									By(vIn, set_basic.InImage.At(scale, I, d.TermAs[Complex]("v"))),
									Named("x"))
								trace := d.Have(
									"the trace of az·x is an integer",
									"field_trace(K, rational_image(K), a * z * x) ∈ integer_image(field_ring(K))",
									By(againstI, xParts))
								regroup := d.Have(
									"z·v = az·x",
									"z * v = a * z * x",
									ByArith(xParts))
								d.Show(
									"which is the trace of z·v",
									By(Normalized, regroup, trace))
							})
					}))
				b.Show(
					"both memberships read as the same trace condition",
					By(traces, dualOfMultiple, dualOfI, zInK, azInK))
			}))
		arg.Show(
			"so a times the dual of aI is the dual of I",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
			Derive(func(b *Argument) {
				y := b.FixAs[Complex]("y")
				b.Iff()
				b.Forward(
					"a times a point x of the dual of aI lies in the dual of I",
					func(c *Argument, multiple Fact) {
						_, xParts := c.UnpackAs[Complex](multiple, "x")
						xInK := c.Have(
							"x lies in K",
							"x ∈ K.carrier",
							BySets(membership, xParts))
						image := c.Have(
							"so ax lies in the dual of I",
							"a * x ∈ «dual»(I)",
							By(transport, xInK, xParts))
						c.Show(
							"and y = ax",
							BySets(image, xParts))
					})
				b.Backward(
					"a point y of the dual of I is a times a point of the dual of aI",
					func(c *Argument, yIn Fact) {
						yInK := c.Have(
							"y lies in K",
							"y ∈ K.carrier",
							BySets(membership, yIn))
						x, xParts := c.ObtainAs[Complex](
							"y = ax for a point x of K",
							"∃x:complex. y = a * x ∧ x ∈ K.carrier",
							By(onto, yInK, set_basic.InImage.At(scale, c.TermAs[Set[Complex]]("K.carrier"), y)),
							Named("x"))
						c.Take(x)
						xIn := c.Have(
							"ax = y lies in the dual of I, so x lies in the dual of aI",
							"x ∈ «dual»(image(λx:complex. a * x, I))",
							By(transport, xParts, yIn))
						c.Show(
							"so x serves",
							By(xParts, xIn))
					})
			}))
	}),
})}
