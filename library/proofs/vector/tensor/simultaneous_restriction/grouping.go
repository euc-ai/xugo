// grouping.go — placing the indices of a family of tensors at sites keeps a simultaneous
// restriction: a map at an index, once the indices are placed, is one map at the site of the
// index (index_placement.GroupMapAtSite), so the families grouped at their sites restrict
// simultaneously on the sites of the indices.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionGroup — a simultaneous integral restriction of two families of tensors on
// the numbered indices I, the family restricted from having one format, is, with the indices placed
// at sites by x, a simultaneous integral restriction of the grouped families on the sites of I. It
// is the form for families of index_placement.GroupRestriction. With no member of E there is
// nothing to restrict. Otherwise three facts pass back along the chain of maps from Y: the members
// are tensors on I, they have one format, and grouped they restrict from Y grouped. A map M at an
// index s of I applied to every member is, grouped, one map at the site x(s)
// (index_placement.GroupMapAtSite), with the labels there of the grouped mapped members, one set by
// the common format, and a matrix whose entries are entries of M or zero, integral as M is; so it
// is one more integral step.
var SimultaneousRestrictionGroup = simultaneousRestrictionGroupThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionGroup",
	Key:  "prop_8ef7ebd541986959",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀I:set(num). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀x:(num → B).",
		Hypotheses: []string{
			"field_on(K)",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ Y(d).labels = Y(e).labels",
			"simultaneous_restriction(K, ν, I, E, X, Y)",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    image(x, I), " +
			"    E, " +
			"    λe:D. site_group(field_ring(K), X(e), x), " +
			"    λe:D. site_group(field_ring(K), Y(e), x))",
		Abbrev: Abbrev{
			// M read on packed labels: where two packed labels agree at every index but i, the entry
			// of M at their labels at i; zero elsewhere.
			{Name: "packedMatrix", Text: "λR:ring_ops(A). " +
				"λi:num. " +
				"λM:((num → num) → (num → num) → A). " +
				"λv w:(num → num). " +
				"    COND(∀j:num. j ≠ i ⇒ «unpack»(v, j) = «unpack»(w, j), " +
				"        M(«unpack»(v, i), «unpack»(w, i)), " +
				"        R.zero)"},
			// The three facts carried along the chain: the members of V are tensors on I with one
			// format, and grouped they restrict from Y grouped.
			{Name: "carried", Text: "λV:(D → site_tensor(A, num)). " +
				"    (∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), I, V(e))) ∧ " +
				"    (∀d e:D. d ∈ E ∧ e ∈ E ⇒ V(d).labels = V(e).labels) ∧ " +
				"    simultaneous_restriction(K, " +
				"        ν, " +
				"        image(x, I), " +
				"        E, " +
				"        λe:D. site_group(field_ring(K), V(e), x), " +
				"        λe:D. site_group(field_ring(K), Y(e), x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		I *Expr[Set[Nat]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		sameLabels, restricted Fact,
	) {
		ring := field.RingOn.Read(isField)
		a.Cases(a.Term("∃c:D. c ∈ E"))
		a.Otherwise(
			"with no member of E there is nothing to restrict",
			func(b *Argument, empty Fact) {
				b.Show(
					"the grouped families agree on the empty index set",
					By(empty, SimultaneousRestrictionRefl))
			})
		a.When(
			"fix a member c of E: its labels are those of every member",
			func(b *Argument, some Fact) {
				c, inC := b.UnpackAs[D](some, "c")
				sourceOn := b.Have(
					"the members of Y are tensors on I",
					"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), I, Y(e))",
					By(restricted, SimultaneousRestrictionSourceOn))
				groupedOnY := b.Have(
					"grouped, they are tensors on the sites of I",
					"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), image(x, I), site_group(field_ring(K), Y(e), x))",
					By(sourceOn, index_placement.GroupOn.Read(ring)))
				groupedY := b.Have(
					"so grouped, Y restricts from itself",
					"simultaneous_restriction(K, "+
						"    ν, "+
						"    image(x, I), "+
						"    E, "+
						"    λe:D. site_group(field_ring(K), Y(e), x), "+
						"    λe:D. site_group(field_ring(K), Y(e), x))",
					By(groupedOnY, SimultaneousRestrictionRefl))
				agree := b.Have(
					"the three facts read a family on E alone",
					"∀U V:(D → site_tensor(A, num)). (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∧ «carried»(V) ⇒ «carried»(U)",
					Derive(func(d *Argument) {
						d.FixAs[Fun[D, SiteTensor[A, Nat]]]("U")
						d.FixAs[Fun[D, SiteTensor[A, Nat]]]("V")
						given := d.Conjuncts(
							d.Assume(),
							"U and V agree on E",
							"the members of V are tensors on I",
							"and carry one format",
							"and grouped restrict from Y grouped")
						agreeUV, onV, sameV, groupedV := given[0], given[1], given[2], given[3]
						groupedAgree := d.Have(
							"grouped, U and V agree on E",
							"∀e:D. e ∈ E ⇒ site_group(field_ring(K), U(e), x) = site_group(field_ring(K), V(e), x)",
							By(Normalized, agreeUV))
						groupedU := d.Have(
							"so grouped, U restricts from Y grouped as V does",
							"simultaneous_restriction(K, "+
								"    ν, "+
								"    image(x, I), "+
								"    E, "+
								"    λe:D. site_group(field_ring(K), U(e), x), "+
								"    λe:D. site_group(field_ring(K), Y(e), x))",
							By(groupedV, groupedAgree, SimultaneousRestrictionOnIndexSet))
						d.Show(
							"and on E the members of U are those of V",
							By(agreeUV, onV, sameV, groupedU))
					}))
				step := b.Have(
					"one integral map at an index of I applied to every member keeps the three facts",
					Statement{
						Binders: "∀V:(D → site_tensor(A, num)). " +
							"∀s:num. " +
							"∀L:set(num → num). " +
							"∀M:((num → num) → (num → num) → A).",
						Hypotheses: []string{
							"s ∈ I",
							"finite(L)",
							"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
							"«carried»(V)",
						},
						Conclusion: "«carried»(λe:D. site_map(field_ring(K), s, L, M, V(e)))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Fun[D, SiteTensor[A, Nat]]]("V")
						s := d.FixAs[Nat]("s")
						L := d.FixAs[Set[Fun[Nat, Nat]]]("L")
						M := d.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
						given := d.Conjuncts(
							d.Assume(),
							"s is an index of I",
							"L is finite",
							"M has integral entries",
							"the members of V are tensors on I",
							"and carry one format",
							"and grouped restrict from Y grouped")
						index, finiteL, integral, onV, sameV, groupedV :=
							given[0], given[1], given[2], given[3], given[4], given[5]
						onMapped := d.Have(
							"the map keeps every member a tensor on I",
							"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), I, site_map(field_ring(K), s, L, M, V(e)))",
							By(onV, index, finiteL, integral, site_tensor.MapOn.Read(ring)))
						sameMapped := d.Have(
							"and with one format: L at s and V's labels elsewhere",
							Statement{
								Binders:    "∀d e:D.",
								Hypotheses: []string{"d ∈ E", "e ∈ E"},
								Conclusion: "site_map(field_ring(K), s, L, M, V(d)).labels = " +
									"site_map(field_ring(K), s, L, M, V(e)).labels",
							},
							By(sameV, site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
						atSite := d.Have(
							"grouped, the map at s is one map at x(s), with the labels there of the grouped mapped c",
							Statement{
								Binders:    "∀e:D.",
								Hypotheses: []string{"e ∈ E"},
								Conclusion: "site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), x) = " +
									"site_map(field_ring(K), " +
									"    x(s), " +
									"    site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(c)), x).labels(x(s)), " +
									"    «packedMatrix»(field_ring(K), s, M), " +
									"    site_group(field_ring(K), V(e), x))",
							},
							Derive(func(f *Argument) {
								e := f.FixAs[D]("e")
								inE := f.Assume()
								sameAsC := f.Have(
									"the grouped mapped e carries the labels of the grouped mapped c",
									"site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), x).labels = "+
										"site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(c)), x).labels",
									By(sameMapped.At(e, c), inE, inC, index_placement.GroupSameLabels))
								mapAtSite := f.Have(
									"the map at an index, grouped, is the map at its site",
									"site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), x) = "+
										"site_map(field_ring(K), "+
										"    x(s), "+
										"    site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), x).labels(x(s)), "+
										"    «packedMatrix»(field_ring(K), s, M), "+
										"    site_group(field_ring(K), V(e), x))",
									By(
										onV.At(e),
										inE,
										index,
										finiteL,
										integral,
										index_placement.GroupMapAtSite.Read(ring).At(
											I,
											s,
											L,
											M,
											f.TermAs[SiteTensor[A, Nat]]("V(e)"),
											x)))
								f.Show(
									"with the labels of the grouped mapped c, which are e's",
									sameAsC.RwRev(),
									By(mapAtSite))
							}))
						integralMatrix := d.Have(
							"the matrix at x(s) is integral: each entry is an entry of M or zero",
							"∀u v:(num → num). "+
								"    «packedMatrix»(field_ring(K), s, M, u, v) ∈ K.carrier ∧ "+
								"    («packedMatrix»(field_ring(K), s, M, u, v) = K.zero ∨ "+
								"        ν(«packedMatrix»(field_ring(K), s, M, u, v)) ≤ &0)",
							By(
								integral,
								comm_ring.ZeroIn.Read(ring),
								field.FieldRingDef,
								module_record.RingZeroDef,
								module_record.RingCarrierDef))
						siteOf := d.Have(
							"x(s) is a site of the image of I",
							"x(s) ∈ image(x, I)",
							By(index, set_image.FunInImage.At(x, I, s)))
						onC := d.Have(
							"the mapped member c is a tensor on I",
							"site_tensor_on(field_ring(K), I, site_map(field_ring(K), s, L, M, V(c)))",
							By(onMapped, inC))
						groupedC := d.Have(
							"grouped, it is a tensor on the sites of I",
							"site_tensor_on(field_ring(K), "+
								"    image(x, I), "+
								"    site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(c)), x))",
							ByStructure(ring, onC))
						finiteNew := d.Have(
							"so it has finitely many labels at x(s)",
							"finite(site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(c)), x).labels(x(s)))",
							ByStructure(groupedC))
						restriction := d.Have(
							"grouped, the mapped family restricts from Y grouped: one more integral map, at x(s)",
							"simultaneous_restriction(K, "+
								"    ν, "+
								"    image(x, I), "+
								"    E, "+
								"    λe:D. site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), x), "+
								"    λe:D. site_group(field_ring(K), Y(e), x))",
							By(
								groupedV,
								siteOf,
								finiteNew,
								integralMatrix,
								atSite,
								At(
									SimultaneousRestrictionMap,
									K,
									ν,
									d.TermAs[Set[B]]("image(x, I)"),
									E,
									d.TermAs[B]("x(s)"),
									d.TermAs[Set[Fun[Nat, Nat]]](
										"site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(c)), x).labels(x(s))"),
									d.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«packedMatrix»(field_ring(K), s, M)"),
									d.TermAs[Fun[D, SiteTensor[A, B]]](
										"λe:D. site_group(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), x)"),
									d.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), V(e), x)"),
									d.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), Y(e), x)"))))
						d.Show(
							"the three facts hold for the mapped family",
							By(onMapped, sameMapped, restriction))
					}))
				b.Show(
					"the three facts pass from Y to X; the third is the claim",
					By(
						agree,
						step,
						restricted,
						sourceOn,
						sameLabels,
						groupedY,
						At(
							SimultaneousRestrictionInduction,
							K,
							ν,
							I,
							E,
							b.TermAs[Set[Fun[D, SiteTensor[A, Nat]]]]("«carried»"),
							X,
							Y)))
			})
	}),
})}
