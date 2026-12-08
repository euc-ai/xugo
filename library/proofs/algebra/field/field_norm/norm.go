package field_norm

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// regularModuleRecords — the records the norm is read through: the regular
// module of L has L's carrier and multiplication, the field K keeps L's
// operations on the carrier K, and at L's whole carrier the extension is the
// regular module, finite when it is finite-dimensional, of degree its
// dimension.
var regularModuleRecords = regularModuleRecordsThm{family.Add(registry.ProofEntry{
	Name: "regularModuleRecords",
	Key:  "prop_5a44f7253c750dd5",
	Build: family.Theorem("∀L:field_ops(A). ∀K:set(A). "+
		"    regular_module(field_ring(L)).carrier = L.carrier ∧ "+
		"    regular_module(field_ring(L)).smul = L.mul ∧ "+
		"    field_ring(L).mul = L.mul ∧ "+
		"    restrict_field(L, K).carrier = K ∧ "+
		"    restrict_field(L, K).mul = L.mul ∧ "+
		"    restrict_field(L, K).one = L.one ∧ "+
		"    (finite_extension(L, K, L.carrier) ⇔ "+
		"        finite_dimensional(field_ring(restrict_field(L, K)), regular_module(field_ring(L)))) ∧ "+
		"    extension_degree(L, K, L.carrier) = "+
		"    module_dim(field_ring(restrict_field(L, K)), regular_module(field_ring(L)))",
		func(a *Argument, L *Expr[FieldOps[A]], K *Expr[Set[A]]) {
			fields := a.Have(
				"the regular module and the restricted field keep L's operations",
				"regular_module(field_ring(L)).carrier = L.carrier ∧ "+
					"regular_module(field_ring(L)).smul = L.mul ∧ "+
					"field_ring(L).mul = L.mul ∧ "+
					"restrict_field(L, K).carrier = K ∧ "+
					"restrict_field(L, K).mul = L.mul ∧ "+
					"restrict_field(L, K).one = L.one",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingMulDef),
					Fwd(field.RestrictFieldDef),
					Fwd(field.FieldCarrierDef),
					Fwd(field.FieldMulDef),
					Fwd(field.FieldOneDef)),
				Basic())
			whole := a.Have(
				"restricting the regular module to L's carrier leaves it unchanged",
				"restrict_module(regular_module(field_ring(L)), L.carrier) = regular_module(field_ring(L))",
				By(
					fields,
					module_record.RestrictModuleCarrier.At(
						a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"))))
			a.Show(
				"so the extension at L's carrier is the regular module over the field K",
				Simp(Fwd(field_extension.FiniteExtensionDef), Fwd(field_extension.ExtensionDegreeDef), Fwd(whole)),
				Simp(Fwd(field.RestrictFieldRing)),
				By(fields))
		}),
})}

// FieldNormFromBasis — the norm of a is the determinant of the matrix of
// multiplication by a in any indexed basis of L over K, and lies in K: over
// the field K the determinant of a linear map is that of its matrix in a
// basis (LinearDeterminantFromBasis).
var FieldNormFromBasis = fieldNormFromBasisThm{family.Add(registry.ProofEntry{
	Name: "FieldNormFromBasis",
	Key:  "prop_edfcf41405bf3e2b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀a:A. ∀n:num. ∀e:(num → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"a ∈ L.carrier",
			"indexed_module_basis(restrict_ring(field_ring(L), K), regular_module(field_ring(L)), n, e)",
		},
		Conclusion: "field_norm(field_ring(L), K, a) = " +
			"determinant(restrict_ring(field_ring(L), K), " +
			"    n, " +
			"    module_basis_matrix(restrict_ring(field_ring(L), K), " +
			"        regular_module(field_ring(L)), " +
			"        n, " +
			"        e, " +
			"        L.mul(a))) ∧ " +
			"field_norm(field_ring(L), K, a) ∈ K",
	},
		func(
			arg *Argument,
			L field.FieldFact[on.L],
			K *Expr[Set[A]],
			a *Expr[A],
			n *Expr[Nat],
			e *Vec[A, DimN],
			hypotheses Fact,
		) {
			given := arg.Conjuncts(
				hypotheses,
				"K is a subfield of L",
				"a lies in L",
				"e is an indexed basis of L over K")
			subK, aInL, indexed := given[0], arg.MemberOf[on.L](a, given[1]), given[2]
			regular := arg.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
			fieldK := arg.Have(
				"K is a field under L's operations",
				"field_on(restrict_field(L, K))",
				By(subK, field.SubfieldFieldOn.Read(L).At(K)))
			moduleK := arg.Have(
				"L is a module over the ring of the field K",
				"module_on(field_ring(restrict_field(L, K)), regular_module(field_ring(L)))",
				Simp(Rev(field.RestrictFieldRing)),
				By(subK, field_extension.SubfieldScalars.Read(L).At(K)))
			multiplication := arg.Have(
				"multiplication by a is linear over K",
				"module_homomorphism(field_ring(restrict_field(L, K)), "+
					"    regular_module(field_ring(L)), "+
					"    regular_module(field_ring(L)), "+
					"    L.mul(a))",
				Simp(Rev(field.RestrictFieldRing)),
				By(subK, aInL, field_extension.MultiplicationLinear.Read(L).At(K, aInL)))
			basis := arg.Simplified(indexed, Fwd(field.RestrictFieldRing))
			overK := arg.Have(
				"the indexed basis computes the determinant of multiplication by a over the field K, a scalar of K",
				"module_determinant(field_ring(restrict_field(L, K)), regular_module(field_ring(L)), L.mul(a)) = "+
					"determinant(field_ring(restrict_field(L, K)), "+
					"    n, "+
					"    module_basis_matrix(field_ring(restrict_field(L, K)), "+
					"        regular_module(field_ring(L)), "+
					"        n, "+
					"        e, "+
					"        L.mul(a))) ∧ "+
					"module_determinant(field_ring(restrict_field(L, K)), regular_module(field_ring(L)), L.mul(a)) ∈ "+
					"restrict_field(L, K).carrier",
				By(
					moduleK,
					multiplication,
					basis,
					linear_determinant.LinearDeterminantFromBasis.Read(fieldK).At(
						regular, arg.TermAs[Fun[A, A]]("L.mul(a)"), n, e)))
			arg.Show(
				"the determinant of multiplication by a over K is the field norm",
				Simp(Fwd(FieldNormDef), Fwd(field.RestrictFieldRing)),
				By(overK, regularModuleRecords.At(arg.TermAs[FieldOps[A]]("L"), K)))
		}),
})}

// FieldNormMultiplicative — the norm of a finite extension is
// multiplicative and takes one to one: multiplication by a product is the
// composite of the two multiplication maps, and multiplication by one is
// the identity on L.
var FieldNormMultiplicative = fieldNormMultiplicativeThm{family.Add(registry.ProofEntry{
	Name: "FieldNormMultiplicative",
	Key:  "prop_390be5edfb35f18",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀a b:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"a ∈ L.carrier",
			"b ∈ L.carrier",
		},
		Conclusion: "field_norm(field_ring(L), K, a * b) = " +
			"field_norm(field_ring(L), K, a) * field_norm(field_ring(L), K, b) ∧ " +
			"field_norm(field_ring(L), K, L.one) = L.one",
		Abbrev: Abbrev{
			{Name: "scalar", Text: "field_ring(restrict_field(L, K))"},
			{Name: "space", Text: "regular_module(field_ring(L))"},
		},
	}, func(arg *Argument, L field.FieldFact[on.L], K *Expr[Set[A]], a, b *Expr[A], given Fact) {
		h := arg.Conjuncts(
			given,
			"K is a subfield",
			"the extension is finite",
			"a lies in L",
			"b lies in L")
		l := arg.TermAs[FieldOps[A]]("L")
		R := arg.TermAs[RingOps[A]]("«scalar»")
		V := arg.TermAs[module_record.ModuleOps[A, A]]("«space»")
		f := arg.TermAs[Fun[A, A]]("L.mul(a)")
		g := arg.TermAs[Fun[A, A]]("L.mul(b)")
		ring := field.RingOn.Read(L)
		records := regularModuleRecords.At(l, K)
		scalars := arg.Have(
			"the restricted operations make K a field",
			"field_on(restrict_field(L, K))",
			By(h[0], field.SubfieldFieldOn.Read(L).At(K)))
		finite := arg.Have(
			"L is finite-dimensional over K",
			"finite_dimensional(«scalar», «space»)",
			By(h[1], records))
		space := arg.Have(
			"L is a vector space over K",
			"module_on(«scalar», «space»)",
			Simp(Rev(field.RestrictFieldRing)),
			By(h[0], field_extension.SubfieldScalars.Read(L).At(K)))
		linear := arg.Have(
			"multiplication by any member of L is linear over K",
			"∀z:A. z ∈ L.carrier ⇒ module_homomorphism(«scalar», «space», «space», L.mul(z))",
			Derive(func(p *Argument) {
				z := p.FixAs[A]("z")
				inside := p.Assume()
				p.Show(
					"multiplication is linear over the subfield",
					Simp(Rev(field.RestrictFieldRing)),
					By(h[0], inside, field_extension.MultiplicationLinear.Read(L).AsFact().At(K, z)))
			}))
		mul := comm_ring.MulMonoidOn.Read(ring)
		pointwise := arg.Have(
			"the product acts by the composite and one acts by the identity",
			"(∀x:A. x ∈ L.carrier ⇒ L.mul(a * b, x) = L.mul(a, L.mul(b, x))) ∧ "+
				"(∀x:A. x ∈ L.carrier ⇒ L.mul(L.one, x) = x)",
			By(h[2], h[3], comm_monoid.AssocOn.Read(mul), comm_monoid.LeftIdentityOn.Read(mul)))
		maps := arg.Have(
			"the two maps and their composite and identity are linear",
			"module_homomorphism(«scalar», «space», «space», L.mul(a)) ∧ "+
				"module_homomorphism(«scalar», «space», «space», L.mul(b)) ∧ "+
				"module_homomorphism(«scalar», «space», «space», λx:A. L.mul(a, L.mul(b, x))) ∧ "+
				"module_homomorphism(«scalar», «space», «space», λx:A. x)",
			By(
				Normalized,
				space,
				h[2],
				h[3],
				linear.At(a),
				linear.At(b),
				module_homomorphism.HomCompose.At(R, V, V, V, g, f),
				functions.ComposeApply,
				module_homomorphism.HomIdentity.At(R, V),
				functions.IdentityApply))
		replace := arg.Have(
			"the equal actions have equal determinants",
			"module_determinant(«scalar», «space», L.mul(a * b)) = "+
				"module_determinant(«scalar», «space», λx:A. L.mul(a, L.mul(b, x))) ∧ "+
				"module_determinant(«scalar», «space», L.mul(L.one)) = "+
				"module_determinant(«scalar», «space», λx:A. x)",
			By(
				h[2],
				h[3],
				pointwise,
				linear,
				maps,
				space,
				finite,
				records,
				comm_ring.MulIn.Read(ring),
				comm_ring.OneIn.Read(ring),
				linear_determinant.LinearDeterminantCongruence.Read(scalars).At(
					V, arg.TermAs[Fun[A, A]]("L.mul(a * b)"), arg.TermAs[Fun[A, A]]("λx:A. L.mul(a, L.mul(b, x))")),
				linear_determinant.LinearDeterminantCongruence.Read(scalars).At(
					V, arg.TermAs[Fun[A, A]]("L.mul(L.one)"), arg.TermAs[Fun[A, A]]("λx:A. x"))))
		compose := arg.Have(
			"the determinants multiply, and the identity determinant is one",
			"module_determinant(«scalar», «space», λx:A. L.mul(a, L.mul(b, x))) = "+
				"module_determinant(«scalar», «space», L.mul(a)) * "+
				"module_determinant(«scalar», «space», L.mul(b)) ∧ "+
				"module_determinant(«scalar», «space», λx:A. x) = L.one",
			By(
				space,
				finite,
				maps,
				records,
				linear_determinant.LinearDeterminantCompose.Read(scalars).At(V, f, g)))
		arg.Show(
			"the determinants of the multiplication maps are the norms",
			Simp(Fwd(FieldNormDef), Fwd(field.RestrictFieldRing)),
			By(replace, compose, records))
	}),
})}

// FieldNormScalar — the norm of a member a of the base is a to the power of
// the extension degree: multiplication by a is the scalar map a, whose
// determinant is a to the dimension.
var FieldNormScalar = fieldNormScalarThm{family.Add(registry.ProofEntry{
	Name: "FieldNormScalar",
	Key:  "prop_f477db9786265b9c",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀a:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"a ∈ K",
		},
		Conclusion: "field_norm(field_ring(L), K, a) = " +
			"monoid_pow(L.mul, L.one, a, extension_degree(L, K, L.carrier))",
	}, func(arg *Argument, L field.FieldFact[on.L], K *Expr[Set[A]], a *Expr[A], given Fact) {
		h := arg.Conjuncts(
			given,
			"K is a subfield",
			"the extension is finite",
			"a is in K")
		l := arg.TermAs[FieldOps[A]]("L")
		V := arg.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
		scalars := arg.Have(
			"K is a field under the restricted operations",
			"field_on(restrict_field(L, K))",
			By(h[0], field.SubfieldFieldOn.Read(L).At(K)))
		space := arg.Have(
			"L is a module over the field K",
			"module_on(field_ring(restrict_field(L, K)), regular_module(field_ring(L)))",
			Simp(Rev(field.RestrictFieldRing)),
			By(h[0], field_extension.SubfieldScalars.Read(L).At(K)))
		arg.Show(
			"the norm is the determinant of scaling by a, which is a raised to the dimension",
			Simp(Fwd(FieldNormDef)),
			By(
				h[1],
				h[2],
				space,
				regularModuleRecords.At(l, K),
				field.RestrictFieldRing.At(l, K),
				linear_determinant.LinearDeterminantScalar.Read(scalars).AsFact().At(V, a)))
	}),
})}

// FieldNormZeroIffZero — the norm of a member of L is zero exactly when the
// member is zero: the norm of zero vanishes because the degree is positive,
// and the norms of a nonzero member and of its inverse multiply to one.
var FieldNormZeroIffZero = fieldNormZeroIffZeroThm{family.Add(registry.ProofEntry{
	Name: "FieldNormZeroIffZero",
	Key:  "prop_f01b36ad1b2d670",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀a:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"a ∈ L.carrier",
		},
		Conclusion: "field_norm(field_ring(L), K, a) = L.zero ⇔ a = L.zero",
	}, func(arg *Argument, L field.FieldFact[on.L], K *Expr[Set[A]], a *Expr[A], given Fact) {
		h := arg.Conjuncts(
			given,
			"K is a subfield",
			"the extension is finite",
			"a lies in L")
		ring := field.RingOn.Read(L)
		f := arg.TermAs[FieldOps[A]]("L")
		carrier := arg.TermAs[Set[A]]("L.carrier")
		degree := arg.TermAs[Nat]("extension_degree(L, K, L.carrier)")
		inv := arg.TermAs[A]("L.inv(a)")
		invIn := arg.Have(
			"the inverse of a lies in L",
			"L.inv(a) ∈ L.carrier",
			By(h[2], field.InvIn.Read(L).AsFact().At(a)))
		multiply := arg.Have(
			"the norm preserves the product and one",
			"field_norm(field_ring(L), K, a * L.inv(a)) = "+
				"field_norm(field_ring(L), K, a) * field_norm(field_ring(L), K, L.inv(a)) ∧ "+
				"field_norm(field_ring(L), K, L.one) = L.one",
			By(given, invIn, FieldNormMultiplicative.Read(L).AsFact().At(K, a, inv)))
		degreePositive := arg.Have(
			"the degree of the field extension is positive",
			"0 < extension_degree(L, K, L.carrier)",
			By(
				h[0],
				h[1],
				field.CarrierSubfield.Read(L),
				field.SubfieldSubset.Read(h[0]),
				field_extension.ExtensionDegreePositive.Read(L).At(K, carrier)))
		zeroNorm := arg.Have(
			"the norm of zero is its positive power, hence zero",
			"field_norm(field_ring(L), K, L.zero) = L.zero",
			By(
				h[0],
				h[1],
				degreePositive,
				field.SubfieldZero.At(f, K),
				FieldNormScalar.Read(L).AsFact().At(K, arg.TermAs[A]("L.zero")),
				comm_ring.ZeroPowOn.Read(ring).At(degree)))
		R := arg.TermAs[RingOps[A]]("restrict_ring(field_ring(L), K)")
		V := arg.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
		n, e, basis := arg.Obtain2As[Nat, Fun[Nat, A]](
			"index a basis of the finite extension",
			"∃n:num. ∃e:(num → A). "+
				"    indexed_module_basis(restrict_ring(field_ring(L), K), regular_module(field_ring(L)), n, e)",
			By(
				h[1],
				regularModuleRecords.At(f, K),
				field.RestrictFieldRing.At(f, K),
				module_dimension.FiniteDimensionalDef.At(R, V),
				At(linear_independence.FiniteBasisIndexed, R, V)))
		normIn := arg.Have(
			"the norm of the inverse is a member of L",
			"field_norm(field_ring(L), K, L.inv(a)) ∈ L.carrier",
			BySets(
				h[0],
				invIn,
				basis,
				field.SubfieldSubset.Read(h[0]),
				FieldNormFromBasis.Read(L).AsFact().At(K, inv, n, e)))
		arg.Iff()
		arg.Forward(
			"a nonzero element has invertible norm",
			func(b *Argument, vanishes Fact) {
				nonzero := b.SupposeNot()
				b.Show(
					"a vanishing factor in the norm product would make one zero",
					By(
						Normalized,
						h[2],
						vanishes,
						nonzero,
						multiply,
						normIn,
						field.MulRightInverseOn.Read(L).AsFact().At(a),
						comm_ring.MulLeftZeroOn.Read(ring).AsFact().At(
							b.TermAs[A]("field_norm(field_ring(L), K, L.inv(a))")),
						field.OneNotZeroOn.Read(L)))
			})
		arg.Backward(
			"zero has zero norm",
			func(b *Argument, zero Fact) {
				b.Show(
					"substitute zero",
					By(Normalized, zero, zeroNorm))
			})
	}),
})}
