// adic_first_cohomology_cech.go — the l-adic first cohomology of the roots of
// unity on the geometric curve is the l-adic limit of their first Čech
// cohomology, compatibly with every automorphism of the separable closure that
// keeps the two geometric charts.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicFirstCohomologyIsCech — for l prime to the characteristic, the l-adic
// limit of the first Godement cohomology of the l^j-th roots of unity is the
// l-adic limit of their first Čech cohomology through the comparisons level
// by level, and the comparison carries the action of an automorphism of the
// separable closure that keeps the two geometric charts on the one to its
// action on the other. Both sides are towers (RootsCohomologyTower,
// RootsOfUnityCechTower), each comparison is an isomorphism commuting with the
// l-th power maps (FirstCohomologyIsCech), and the roots of unity of level j,
// hence their cohomology, are killed by l^j (SheafCohomologyTorsion), so the
// limit of the comparisons is an isomorphism (AdicLimitLevelwiseIsomorphism);
// level by level the comparison commutes with that action
// (RootsOfUnityComparisonTransport).
var AdicFirstCohomologyIsCech = adicFirstCohomologyIsCechThm{family.Add(registry.ProofEntry{
	Name: "AdicFirstCohomologyIsCech",
	Key:  "prop_5d59a2d5252e781b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"«primeToCharacteristic»(l)",
		},
		Conclusion: "module_isomorphism(adic_integer_ring(l), " +
			"    «adicCohomology»(l, 1), " +
			"    «adicFirst»(l), " +
			"    «comparisons»(l)) ∧ " +
			"(∀p:permutation(A). " +
			"∀s:(num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    «chartAutomorphism»(p) ∧ s ∈ «adicCohomology»(l, 1).carrier ⇒ " +
			"    «comparisons»(l, «transportOnAdicCohomology»(p, l, 1, s)) = " +
			"    «transportOnAdicFirst»(p, l, «comparisons»(l, s)))",
	}, func(a *Argument, x Fact, l *Expr[Nat], prime Fact) {
		curveSite := a.Conjuncts(
			curve_etale_site.CurveEtaleSite.Read(x),
			"the coverage of the site is decomposable",
			"the geometric base is an object",
			"every object maps to the base by its inclusion alone",
			"the function field of the base is the geometric field",
			"the points of the base are the geometric closed points")
		cover := curve_etale_site.EtaleSiteCoverage.Read(x)
		conservative := curve_etale_site.EtalePlacesConservative.Read(x)
		points := site_points.ConservativePointsArePoints.Read(conservative).AsFact()
		positive := a.Have(
			"l is positive, its multiple of one being nonzero",
			"0 < l",
			By(prime, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
		siteTerms := func(c *Argument, roots TermLike) []TermLike {
			return []TermLike{
				c.Term("int_ring"),
				c.Term("«etaleSite»"),
				c.Term("«etaleCovers»"),
				c.Term("«places»"),
				c.Term("«placeLifts»"),
				c.Term("«liftImage»"),
				roots,
				c.Term("«pullback»"),
			}
		}
		sheafMaps := a.Have(
			"the l-th power maps the l^(j+1)-th roots of unity to the l^j-th",
			"∀j:num. "+
				"    site_sheaf_map(int_ring, "+
				"        «etaleSite», "+
				"        «roots»(l, j + 1), "+
				"        «pullback», "+
				"        «roots»(l, j), "+
				"        «pullback», "+
				"        «powerMap»(l))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				power := c.Have(
					"the next level is l times this one",
					"l ^ (j + 1) = l * l ^ j",
					By(nat_arith.NatPow, nat_arith.Add1))
				c.Show(
					"the l-th power is a map of sheaves between the levels",
					By(
						power,
						curve_etale_first_cohomology.RootsOfUnityPowerSheafMap.Read(x).At(c.TermAs[Nat]("l ^ j"), l)))
			}))
		comparisons := a.Have(
			"at each level the comparison is an isomorphism",
			"∀j:num. "+
				"    module_isomorphism(int_ring, "+
				"        «godementLevel»(l, 1, j), "+
				"        «cechLevel»(l, j), "+
				"        «comparison»(«roots»(l, j)))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the first Godement cohomology is the first Čech cohomology",
					By(
						curveSite[0],
						curveSite[1],
						conservative,
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(c.TermAs[Nat]("l ^ j")),
						At(
							sheaf_cech_comparison.FirstCohomologyIsCech,
							append(
								siteTerms(c, c.Term("«roots»(l, j)")),
								c.Term("«geometricBase»"))...)))
			}))
		squares := a.Have(
			"and the comparisons commute with the transitions",
			Statement{
				Binders: "∀j:num. " +
					"∀κ:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"κ ∈ «godementLevel»(l, 1, j + 1).carrier",
				},
				Conclusion: "«comparison»(«roots»(l, j), «godementStep»(l, 1, j, κ)) = " +
					"«cechStep»(l, j, «comparison»(«roots»(l, j + 1), κ))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				κ := c.FixAs[godementClass]("κ")
				class := c.Assume()
				natural := c.Conjuncts(
					GroupPremises(
						curveSite[0],
						curveSite[1],
						conservative,
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(c.TermAs[Nat]("l ^ (j + 1)")),
						At(
							sheaf_cech_comparison.FirstCohomologyIsCech,
							append(
								siteTerms(c, c.Term("«roots»(l, j + 1)")),
								c.Term("«geometricBase»"))...)),
					"the comparison is an isomorphism",
					"it is natural in maps of sheaves",
					"it carries the connecting map to the Čech connecting map")
				c.Show(
					"the comparison is natural in the l-th power",
					By(
						class,
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(c.TermAs[Nat]("l ^ j")),
						sheafMaps.At(j),
						natural[1].At(
							c.Term("«roots»(l, j)"),
							c.Term("«pullback»"),
							c.Term("«powerMap»(l)"),
							κ)))
			}))
		killed := a.Have(
			"the first Godement cohomology of level j is killed by l^j",
			Statement{
				Binders: "∀j:num. " +
					"∀κ:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"κ ∈ «godementLevel»(l, 1, j).carrier",
				},
				Conclusion: "«godementLevel»(l, 1, j).smul(int_pow(int_of_num(l), j), κ) = " +
					"«godementLevel»(l, 1, j).zero",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				κ := c.FixAs[godementClass]("κ")
				class := c.Assume()
				sections := c.Have(
					"the l^j-th roots of unity are killed by l^j",
					Statement{
						Binders: "∀V:prod(set(A), prod(set(A), set(A))). ∀s:A.",
						Hypotheses: []string{
							"V ∈ «etaleSite».objects",
							"s ∈ etale_roots_of_unity(«separableField», l ^ j, V).carrier",
						},
						Conclusion: "etale_roots_of_unity(«separableField», l ^ j, V).smul(int_pow(int_of_num(l), j), " +
							"    s) = " +
							"etale_roots_of_unity(«separableField», l ^ j, V).zero",
					},
					Derive(func(d *Argument) {
						d.FixAs[siteObject]("V")
						d.FixAs[A]("s")
						given := d.Conjuncts(
							d.Assume(),
							"V is an object",
							"s is a root of unity of level j")
						units := d.Simplified(
							given[1],
							Fwd(curve_etale_sheaves.RootsOfUnityTorsion),
							Fwd(module_record.RestrictModuleDef))
						d.Show(
							"the roots of unity of level j are the units l^j kills",
							Simp(
								Fwd(curve_etale_sheaves.RootsOfUnityTorsion),
								Fwd(module_record.RestrictModuleDef),
								Rev(int_pow.OfNumPow)),
							BySets(units))
					}))
				c.Show(
					"so is its cohomology",
					By(
						cover,
						points,
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(c.TermAs[Nat]("l ^ j")),
						At(
							site.ModuleSheafPresheaf,
							c.Term("int_ring"),
							c.Term("«etaleSite»"),
							c.Term("«etaleCovers»"),
							c.Term("«roots»(l, j)"),
							c.Term("«pullback»")),
						int_ring.IntegerRingCarrierUniversal,
						sections,
						curveSite[1],
						class,
						At(
							sheaf_cohomology.SheafCohomologyTorsion,
							append(siteTerms(c, c.Term("«roots»(l, j)")),
								c.Term("int_pow(int_of_num(l), j)"),
								c.Term("«geometricBase»"),
								c.Term("1"),
								κ)...)))
			}))
		isomorphism := a.Have(
			"so the limit of the comparisons is an isomorphism of l-adic modules",
			"module_isomorphism(adic_integer_ring(l), "+
				"    «adicCohomology»(l, 1), "+
				"    «adicFirst»(l), "+
				"    «comparisons»(l))",
			By(
				positive,
				RootsCohomologyTower.Read(x).At(l, a.TermAs[Nat]("1")),
				curve_etale_first_cohomology.RootsOfUnityCechTower.Read(x).At(l),
				killed,
				comparisons,
				squares,
				At(
					adic_integers.AdicLimitLevelwiseIsomorphism,
					a.Term("«godementLevel»(l, 1)"),
					a.Term("«cechLevel»(l)"),
					a.Term("«godementStep»(l, 1)"),
					a.Term("«cechStep»(l)"),
					a.Term("λj:num. «comparison»(«roots»(l, j))"),
					l)))
		action := a.Have(
			"level by level the comparison commutes with the action of an automorphism keeping the two charts",
			Statement{
				Binders: "∀p:permutation(A). " +
					"∀s:(num → " +
					"        set(num → " +
					"            set(prod(num, num → prod(set(A), A → A)) → " +
					"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))).",
				Hypotheses: []string{
					"«chartAutomorphism»(p)",
					"s ∈ «adicCohomology»(l, 1).carrier",
				},
				Conclusion: "«comparisons»(l, «transportOnAdicCohomology»(p, l, 1, s)) = " +
					"«transportOnAdicFirst»(p, l, «comparisons»(l, s))",
			},
			Derive(func(c *Argument) {
				p := c.FixAs[symmetric_group.Permutation[A]]("p")
				c.FixAs[Fun[Nat, godementClass]]("s")
				given := c.Conjuncts(
					c.Assume(),
					"p is an automorphism of the separable closure",
					"which maps the first chart onto itself",
					"and the second",
					"s is a compatible sequence of classes")
				levels := c.Have(
					"each coordinate of s is a first Godement class",
					"∀j:num. s(j) ∈ «godementLevel»(l, 1, j).carrier",
					By(
						given[3],
						At(
							adic_integers.AdicLimitModuleDef, c.Term("«godementLevel»(l, 1)"), c.Term("«godementStep»(l, 1)")),
						At(
							derived_limit.InverseLimitMembership,
							c.Term("«godementLevel»(l, 1)"),
							c.Term("«godementStep»(l, 1)"),
							c.Term("s"))))
				pointwise := c.Have(
					"at each level the comparison commutes with the transport along p",
					"∀j:num. "+
						"    «comparison»(«roots»(l, j), «transportOnCohomology»(p, «roots»(l, j), 1, s(j))) = "+
						"    «transportOnFirst»(p, «roots»(l, j), «comparison»(«roots»(l, j), s(j)))",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"the comparison commutes with the transport of the l^j-th roots of unity",
							By(
								given[0],
								given[1],
								given[2],
								levels.At(j),
								RootsOfUnityComparisonTransport.Read(x).At(
									d.TermAs[Nat]("l ^ j"), p, d.TermAs[godementClass]("s(j)"))))
					}))
				c.Show(
					"so the sequences agree",
					By(pointwise))
			}))
		a.Show(
			"the limit of the comparisons is the isomorphism",
			By(isomorphism, action))
	}),
})}
