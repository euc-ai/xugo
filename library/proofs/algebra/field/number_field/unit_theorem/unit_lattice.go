// unit_lattice.go — Dirichlet's unit theorem: the logarithms of the units
// form a full lattice in the weighted zero-sum hyperplane, the units are the
// roots of unity times the powers of r₁ + r₂ − 1 fundamental units, and the
// unit lattice has a Borel fundamental strip.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/real_discrete_subgroup"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitLogBasis — the places are listed as u(0), …, u(n − 1), and there are
// units ε(0), …, ε(n − 2) whose logarithm vectors, completed by the column 𝟙,
// form a nonsingular matrix, such that the logarithm vector of every unit is
// an integer combination of theirs. The logarithm vectors of the units are a
// subgroup of the weighted zero-sum hyperplane (UnitLogSum), finite in every
// box (UnitLogBox) and within a fixed distance of every point of it
// (UnitCover), so HyperplaneLatticeBasis gives the basis, each of whose
// vectors is the logarithm vector of a unit.
var UnitLogBasis = unitLogBasisThm{family.Add(registry.ProofEntry{
	Name: "UnitLogBasis",
	Key:  "prop_98a48d75f21963b4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃n:num. ∃u:(num → complex → complex). ∃ε:(num → complex). nf_unit_basis(K, n, u, ε)",
		Abbrev: Abbrev{
			{Name: "logs", Text: "{z:num → real | " +
				"    ∃x:complex. x ∈ nf_units(K) ∧ (∀i:num. z(i) = COND(i < n, log(|u(i, x)|), &0))}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		type place = Fun[Complex, Complex]
		n, u, chartFacts := a.Unpack2As[Nat, Fun[Nat, place]](
			GroupPremises(host, At(ArchEnumeration, K)), "n", "u")
		chart := a.Conjuncts(
			chartFacts,
			"u is a chart of the places",
			"there is a place",
			"no place is listed twice",
			"sums along the chart")
		a.Take(n)
		a.Take(u)
		places := a.Have(
			"the listed places are places, so embeddings",
			"∀i:num. i < n ⇒ u(i) ∈ nf_arch(K) ∧ u(i) ∈ nf_embeddings(K)",
			BySets(chart[0], NfArchChartDef, number_field_lattice.ArchPlaces.At(K)))
		listed := a.Have(
			"every place is listed",
			"∀w:(complex → complex). w ∈ nf_arch(K) ⇒ ∃i:num. i < n ∧ w = u(i)",
			BySets(chart[0], NfArchChartDef))
		weights := a.Have(
			"the weights are positive",
			"∀i:num. i < n ⇒ &0 < real_of_num(nf_mult(u(i)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				b.Show(
					"nf_mult is at least 1",
					ByArith(number_field_lattice.NfMultBounds.At(b.TermAs[place]("u(i)"))))
			}))
		logsOf := a.Have(
			"a point of «logs» is the logarithm vector of a unit",
			Statement{
				Binders: "∀z:(num → real).",
				Hypotheses: []string{
					"z ∈ «logs»",
				},
				Conclusion: "∃x:complex. x ∈ nf_units(K) ∧ (∀i:num. z(i) = COND(i < n, log(|u(i, x)|), &0))",
			},
			BySets())
		logsIn := a.Have(
			"the logarithm vector of a unit lies in «logs»",
			"∀x:complex. x ∈ nf_units(K) ⇒ (λi:num. COND(i < n, log(|u(i, x)|), &0)) ∈ «logs»",
			BySets())
		zero := a.Have(
			"0 is the logarithm vector of 1",
			"(λi:num. real_of_num(0)) ∈ «logs»",
			BySets(
				a.Have(
					"1 is a unit",
					"complex_of_real(&1) ∈ nf_units(K)",
					By(
						GroupPremises(
							host,
							a.Conjuncts(
								GroupPremises(chart[1], places.At(a.TermAs[Nat]("0"))),
								"u(0) is a place",
								"u(0) is an embedding")[1],
							At(UnitOne, K, a.TermAs[place]("u(0)"))))),
				a.Have(
					"log|u(i, 1)| = 0 at every listed place",
					"∀i:num. &0 = COND(i < n, log(|u(i, &1)|), &0)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Cases(b.Term("i < n"))
						b.When(
							"a listed place",
							func(c *Argument, lt Fact) {
								embedding := c.Conjuncts(
									GroupPremises(lt, places.At(i)),
									"u(i) is a place",
									"u(i) is an embedding")[1]
								c.Show(
									"an embedding keeps 1",
									By(lt, GroupPremises(host, embedding, At(UnitOne, K, c.TermAs[place]("u(i)")))))
							})
						b.Otherwise(
							"beyond the list",
							func(c *Argument, notLt Fact) {
								c.Show(
									"the vector is 0 there",
									By(notLt))
							})
					}))))
		differences := a.Have(
			"the logarithm vector of x y⁻¹ is the difference of those of x and y",
			"∀z₁ z₂:num → real. z₁ ∈ «logs» ∧ z₂ ∈ «logs» ⇒ (λi:num. z₁(i) - z₂(i)) ∈ «logs»",
			Derive(func(b *Argument) {
				z1 := b.FixAs[Fun[Nat, Real]]("z₁")
				z2 := b.FixAs[Fun[Nat, Real]]("z₂")
				both := b.Conjuncts(
					b.Assume(),
					"z₁ is a logarithm vector",
					"z₂ is a logarithm vector")
				x, xFacts := b.UnpackAs[Complex](GroupPremises(both[0], logsOf.At(z1)), "x")
				y, yFacts := b.UnpackAs[Complex](GroupPremises(both[1], logsOf.At(z2)), "y")
				xParts := b.Conjuncts(
					xFacts,
					"x is a unit",
					"z₁ is its logarithm vector")
				yParts := b.Conjuncts(
					yFacts,
					"y is a unit",
					"z₂ is its logarithm vector")
				xInv := b.Conjuncts(
					GroupPremises(host, xParts[0], At(UnitInverseIn, K, x)),
					"x lies in K",
					"x is not zero",
					"its inverse is a unit",
					"x x⁻¹ = 1")
				yInv := b.Conjuncts(
					GroupPremises(host, yParts[0], At(UnitInverseIn, K, y)),
					"y lies in K",
					"y is not zero",
					"its inverse is a unit",
					"y y⁻¹ = 1")
				inverse := b.TermAs[Complex]("K.inv(y)")
				inverseParts := b.Conjuncts(
					GroupPremises(host, yInv[2], At(UnitInverseIn, K, inverse)),
					"y⁻¹ lies in K",
					"y⁻¹ is not zero",
					"its inverse is a unit",
					"y⁻¹ y⁻¹⁻¹ = 1")
				quotient := b.Have(
					"x y⁻¹ is a unit",
					"x * K.inv(y) ∈ nf_units(K)",
					By(GroupPremises(host, xParts[0], yInv[2], At(UnitProduct, K, x, inverse))))
				coordinates := b.Have(
					"at each listed place log|u(x y⁻¹)| = log|u(x)| − log|u(y)|",
					"∀i:num. z₁(i) - z₂(i) = COND(i < n, log(|u(i, x * K.inv(y))|), &0)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.Term("i < n"))
						c.When(
							"a listed place",
							func(d *Argument, lt Fact) {
								embedding := d.Conjuncts(
									GroupPremises(lt, places.At(i)),
									"u(i) is a place",
									"u(i) is an embedding")[1]
								place := d.TermAs[place]("u(i)")
								d.Show(
									"log|u(i, ·)| turns the product into a sum, and the inverse into the opposite",
									ByArith(
										lt,
										xParts[1].At(i),
										yParts[1].At(i),
										GroupPremises(
											host,
											embedding,
											xInv[0],
											xInv[1],
											inverseParts[0],
											inverseParts[1],
											At(number_field_places.EmbeddingLogMul, K, place, x, inverse)),
										GroupPremises(host, embedding, yParts[0], At(UnitLogInverse, K, place, y))))
							})
						c.Otherwise(
							"beyond the list",
							func(d *Argument, notLt Fact) {
								d.Show(
									"both vectors are 0 there",
									ByArith(notLt, xParts[1].At(i), yParts[1].At(i)))
							})
					}))
				b.Show(
					"x y⁻¹ is the unit",
					BySets(quotient, coordinates))
			}))
		support := a.Have(
			"a logarithm vector vanishes from n on",
			"∀z:num → real. ∀i:num. z ∈ «logs» ∧ n ≤ i ⇒ z(i) = &0",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Real]]("z")
				i := b.FixAs[Nat]("i")
				given := b.Conjuncts(
					b.Assume(),
					"z is a logarithm vector",
					"i is at least n")
				_, xFacts := b.UnpackAs[Complex](GroupPremises(given[0], logsOf.At(z)), "x")
				b.Show(
					"the vector is 0 there",
					ByArith(
						given[1],
						b.Conjuncts(
							xFacts,
							"x is a unit",
							"z is its logarithm vector")[1].At(i)))
			}))
		hyperplane := a.Have(
			"a logarithm vector lies in the weighted hyperplane",
			"∀z:num → real. z ∈ «logs» ⇒ Σ_{i<n} real_of_num(nf_mult(u(i))) * z(i) = &0",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Real]]("z")
				in := b.Assume()
				x, xFacts := b.UnpackAs[Complex](GroupPremises(in, logsOf.At(z)), "x")
				xParts := b.Conjuncts(
					xFacts,
					"x is a unit",
					"z is its logarithm vector")
				along := b.Have(
					"below n, z is the logarithm vector of x",
					"Σ_{i<n} real_of_num(nf_mult(u(i))) * z(i) = Σ_{i<n} real_of_num(nf_mult(u(i))) * log(|u(i, x)|)",
					By(
						real_sum.Congruence.At(
							b.TermAs[Set[Nat]]("{i:num | i < n}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(nf_mult(u(i))) * z(i)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(nf_mult(u(i))) * log(|u(i, x)|)")),
						xParts[1]))
				b.Show(
					"the weighted logarithms of a unit sum to 0 over the places, listed along the chart",
					ByArith(
						along,
						chart[3].At(
							b.TermAs[Fun[place, Real]]("λw:complex → complex. real_of_num(nf_mult(w)) * log(|w(x)|)")),
						GroupPremises(host, xParts[0], At(UnitLogSum, K, x))))
			}))
		discrete := a.Have(
			"a box holds finitely many logarithm vectors",
			"∀ρ:real. finite({z:num → real | z ∈ «logs» ∧ (∀i:num. i < n ⇒ |z(i)| ≤ ρ)})",
			Derive(func(b *Argument) {
				ρ := b.FixAs[Real]("ρ")
				vectors := b.Have(
					"the logarithm vectors of the units in the logarithmic box are finitely many",
					"finite(image(λx:complex. λi:num. COND(i < n, log(|u(i, x)|), &0), "+
						"        {x:complex | "+
						"            x ∈ nf_units(K) ∧ (∀w:(complex → complex). w ∈ nf_arch(K) ⇒ |log(|w(x)|)| ≤ ρ)}))",
					By(GroupPremises(host, At(UnitLogBox, K, ρ)), finite_set.FiniteImage))
				inside := b.Have(
					"a logarithm vector in the box is that of a unit in the logarithmic box",
					"{z:num → real | z ∈ «logs» ∧ (∀i:num. i < n ⇒ |z(i)| ≤ ρ)} ⊆ "+
						"image(λx:complex. λi:num. COND(i < n, log(|u(i, x)|), &0), "+
						"    {x:complex | x ∈ nf_units(K) ∧ (∀w:(complex → complex). w ∈ nf_arch(K) ⇒ |log(|w(x)|)| ≤ ρ)})",
					Unfold(set_basic.SubsetDef),
					Derive(func(c *Argument) {
						z := c.FixAs[Fun[Nat, Real]]("z")
						given := c.Conjuncts(
							c.Have(
								"z is a logarithm vector in the box",
								"z ∈ «logs» ∧ (∀i:num. i < n ⇒ |z(i)| ≤ ρ)",
								BySets(c.Assume())),
							"z is a logarithm vector",
							"z lies in the box")
						_, xFacts := c.UnpackAs[Complex](GroupPremises(given[0], logsOf.At(z)), "x")
						xParts := c.Conjuncts(
							xFacts,
							"x is a unit",
							"z is its logarithm vector")
						bounded := c.Have(
							"every place is listed, so x is bounded at every place",
							"∀w:(complex → complex). w ∈ nf_arch(K) ⇒ |log(|w(x)|)| ≤ ρ",
							Derive(func(d *Argument) {
								w := d.FixAs[place]("w")
								in := d.Assume()
								i, at := d.UnpackAs[Nat](GroupPremises(in, listed.At(w)), "i")
								atParts := d.Conjuncts(
									at,
									"i < n",
									"w = u(i)")
								d.Show(
									"|log|u(i, x)|| = |z(i)| ≤ ρ",
									By(Normalized, atParts[1], GroupPremises(atParts[0], given[1].At(i)), xParts[1].At(i), atParts[0]))
							}))
						equal := c.Have(
							"z is the logarithm vector of x",
							"z = (λi:num. COND(i < n, log(|u(i, x)|), &0))",
							Funext(),
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								d.Show(
									"coordinate by coordinate",
									By(xParts[1].At(i)))
							}))
						c.Show(
							"x lies in the logarithmic box",
							BySets(equal, xParts[0], bounded))
					}))
				b.Show(
					"a subset of a finite set is finite",
					By(vectors, inside, finite_set.FiniteSubset))
			}))
		R, cover := a.UnpackAs[Real](GroupPremises(host, At(UnitCover, K)), "R")
		coverParts := a.Conjuncts(
			a.Unfolded(cover, NfCoverDef),
			"R is nonnegative",
			"every target is within R of a unit")
		dense := a.Have(
			"every point of the hyperplane is within R of a logarithm vector",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"Σ_{i<n} real_of_num(nf_mult(u(i))) * y(i) = &0",
				},
				Conclusion: "∃z:(num → real). z ∈ «logs» ∧ (∀i:num. i < n ⇒ |z(i) - y(i)| ≤ R)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				balanced := b.Assume()
				t, tDef := b.LetAs[Fun[place, Real]]("t", "λw:complex → complex. y(εi:num. i < n ∧ u(i) = w)")
				onChart := b.Have(
					"t reads y along the chart",
					"∀i:num. i < n ⇒ t(u(i)) = y(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						chosen := c.Have(
							"the chosen index lists u(i)",
							"(εj:num. j < n ∧ u(j) = u(i)) < n ∧ u(εj:num. j < n ∧ u(j) = u(i)) = u(i)",
							By(below))
						c.Show(
							"no place is listed twice, so the chosen index is i",
							By(tDef, chosen, below, chart[2], functions.InjectiveOnDef))
					}))
				alongChart := b.Have(
					"along the chart the weighted sum of t is that of y",
					"Σ_{i<n} real_of_num(nf_mult(u(i))) * t(u(i)) = Σ_{i<n} real_of_num(nf_mult(u(i))) * y(i)",
					By(
						real_sum.Congruence.At(
							b.TermAs[Set[Nat]]("{i:num | i < n}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(nf_mult(u(i))) * t(u(i))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(nf_mult(u(i))) * y(i)")),
						onChart))
				targetSum := b.Have(
					"t lies in the weighted hyperplane of the places",
					"Σ_{w∈nf_arch(K)} real_of_num(nf_mult(w)) * t(w) = &0",
					ByArith(
						balanced,
						chart[3].At(b.TermAs[Fun[place, Real]]("λw:complex → complex. real_of_num(nf_mult(w)) * t(w)")),
						alongChart))
				x, near := b.UnpackAs[Complex](GroupPremises(targetSum, coverParts[1].At(t)), "x")
				nearParts := b.Conjuncts(
					near,
					"x is a unit",
					"x is within R of t")
				b.Take(b.Term("λi:num. COND(i < n, log(|u(i, x)|), &0)"))
				b.Show(
					"at each listed place, |log|u(i, x)| − y(i)| ≤ R",
					By(Normalized, GroupPremises(nearParts[0], logsIn.At(x)), onChart, places, nearParts[1]))
			}))
		logs := a.TermAs[Set[Fun[Nat, Real]]]("«logs»")
		weightsOf := a.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(nf_mult(u(i)))")
		subgroup := a.Have(
			"so the logarithm vectors form a discrete subgroup of ℝⁿ",
			"real_discrete_subgroup(n, «logs»)",
			By(zero, differences, support, discrete, real_discrete_subgroup.RealDiscreteSubgroupDef))
		_, basis := a.UnpackAs[Fun2[Nat, Nat, Real]](
			GroupPremises(
				chart[1],
				weights,
				subgroup,
				hyperplane,
				dense,
				real_discrete_subgroup.HyperplaneLatticeBasis.At(n, weightsOf, logs, R)),
			"v")
		basisParts := a.Conjuncts(
			basis,
			"the v(j) are logarithm vectors",
			"with 𝟙 they are independent",
			"they span the logarithm vectors")
		liftable := a.Have(
			"each v(j) is the logarithm vector of a unit",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < n - 1",
				},
				Conclusion: "∃x:complex. x ∈ nf_units(K) ∧ (∀i:num. v(j, i) = COND(i < n, log(|u(i, x)|), &0))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"v(j) lies in «logs»",
					By(GroupPremises(
						GroupPremises(below, basisParts[0].At(j)), logsOf.At(b.TermAs[Fun[Nat, Real]]("v(j)")))))
			}))
		_, units := a.ObtainAs[Fun[Nat, Complex]](
			"choose such a unit ε(j) for every j",
			"∃ε:num → complex. ∀j:num. "+
				"    j < n - 1 ⇒ ε(j) ∈ nf_units(K) ∧ (∀i:num. v(j, i) = COND(i < n, log(|u(i, ε(j))|), &0))",
			By(liftable))
		a.Take(a.Term("ε"))
		inUnits := a.Have(
			"the ε(j) are units",
			"∀j:num. j < n - 1 ⇒ ε(j) ∈ nf_units(K)",
			By(units))
		nonsingular := a.Have(
			"the matrix of their logarithm vectors with 𝟙 is that of the v(j)",
			"determinant(real_ring, n, λi j:num. COND(j < n - 1, log(|u(i, ε(j))|), &1)) ≠ &0",
			By(
				basisParts[1],
				determinant.DeterminantSquareAgree.At(
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					n,
					a.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. COND(j < n - 1, log(|u(i, ε(j))|), &1)"),
					a.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. COND(j < n - 1, v(j, i), &1)")),
				units))
		represent := a.Have(
			"the logarithm vector of every unit is an integer combination of theirs",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ nf_units(K)",
				},
				Conclusion: "∃k:(num → int). ∀i:num. " +
					"    i < n ⇒ log(|u(i, x)|) = Σ_{j<n - 1} real_of_int(k(j)) * log(|u(i, ε(j))|)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				unit := b.Assume()
				k, combination := b.UnpackAs[Fun[Nat, Int]](
					GroupPremises(
						b.Have(
							"its logarithm vector lies in «logs»",
							"(λi:num. COND(i < n, log(|u(i, x)|), &0)) ∈ «logs»",
							By(unit, logsIn.At(x))),
						basisParts[2].At(b.TermAs[Fun[Nat, Real]]("λi:num. COND(i < n, log(|u(i, x)|), &0)"))),
					"k")
				b.Take(k)
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				same := b.Have(
					"at a listed place the v(j) are the logarithms of the ε(j)",
					"Σ_{j<n - 1} real_of_int(k(j)) * v(j, i) = Σ_{j<n - 1} real_of_int(k(j)) * log(|u(i, ε(j))|)",
					By(
						real_sum.Congruence.At(
							b.TermAs[Set[Nat]]("{j:num | j < n - 1}"),
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * v(j, i)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * log(|u(i, ε(j))|)")),
						b.Have(
							"termwise",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"j ∈ {j:num | j < n - 1}",
								},
								Conclusion: "real_of_int(k(j)) * v(j, i) = real_of_int(k(j)) * log(|u(i, ε(j))|)",
							},
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								lt := c.Have(
									"j < n − 1",
									"j < n - 1",
									BySets(c.Assume()))
								c.Show(
									"v(j) is the logarithm vector of ε(j)",
									ByArith(below, GroupPremises(lt, units.At(j))))
							}))))
				b.Show(
					"the combination at i",
					ByArith(GroupPremises(below, combination.At(i)), below, same))
			}))
		a.Show(
			"the chart, the units, their independence and their span",
			By(chart[0], chart[1], inUnits, nonsingular, represent, NfUnitBasisDef))
	}),
})}

// UnitGenerators — from a basis of the unit logarithms as UnitLogBasis gives
// it, the set B of the units ε(0), …, ε(n − 2) has n − 1 elements, one fewer
// than the places, and every unit is a root of unity times a product of
// signed powers of them. The ε(j) are distinct, since two equal ones would
// give the nonsingular matrix two equal columns. A unit x has logarithms
// Σ k(j)·log|u(i, ε(j))|, which are those of P = Π ε(j)^k(j) (UnitPowerProduct),
// so x·P⁻¹ is a unit of absolute value 1 at every place, a root of unity
// (UnitsOnCircleAreRoots).
var UnitGenerators = unitGeneratorsThm{family.Add(registry.ProofEntry{
	Name: "UnitGenerators",
	Key:  "prop_eaa7291caeebd767",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀ε:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_unit_basis(K, n, u, ε)",
		},
		Conclusion: "∃B:set(complex). " +
			"    finite(B) ∧ " +
			"    B ⊆ nf_units(K) ∧ " +
			"    suc(card(B)) = card(nf_arch(K)) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_units(K) ⇒ " +
			"        ∃a:(complex → int). ∃w:complex. " +
			"            w ∈ nf_roots(K) ∧ x = w * Π_{b∈B} group_zpow(field_units(K), b, a(b)))",
		Abbrev: Abbrev{
			{Name: "M", Text: "λi j:num. COND(j < n - 1, log(|u(i, ε(j))|), &1)"},
			{Name: "P", Text: "Π_{b∈image(ε, {j:num | j < n - 1})} group_zpow(field_units(K), b, a(b))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Expr[Fun[Nat, Fun[Complex, Complex]]],
		ε *Expr[Fun[Nat, Complex]],
		host, basis Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(basis, NfUnitBasisDef),
			"u lists the places",
			"there is a place",
			"the ε(j) below n − 1 are units",
			"their logarithm vectors with 𝟙 are independent",
			"they span the logarithm vectors of the units")
		chart, positive, units, nonsingular, represent := parts[0], parts[1], parts[2], parts[3], parts[4]
		type place = Fun[Complex, Complex]
		index := a.TermAs[Set[Nat]]("{j:num | j < n - 1}")
		places := a.Have(
			"the listed places are places, so embeddings, and every place is listed",
			"(∀i:num. i < n ⇒ u(i) ∈ nf_embeddings(K)) ∧ "+
				"(∀w:(complex → complex). w ∈ nf_arch(K) ⇒ ∃i:num. i < n ∧ w = u(i))",
			BySets(chart, NfArchChartDef, number_field_lattice.ArchPlaces.At(K)))
		placeParts := a.Conjuncts(
			places,
			"the listed places are embeddings",
			"every place is listed")
		M := a.TermAs[Fun2[Nat, Nat, Real]]("«M»")
		W, wDef := a.LetAs[Fun2[Nat, Nat, Real]]("W", "λi l:num. COND(i < n ∧ l < n, «M»(i, l), &0)")
		square := a.Have(
			"W, M cut to n × n, is a matrix over the reals",
			"matrix_over(real_ring, n, W)",
			By(
				wDef,
				determinant.MatrixOverTruncation.Read(real_ring.CommRingOn).At(n, M),
				real_ring.RealRingDef,
				module_record.RingZeroDef,
				module_record.RingCarrierDef,
				set_basic.InUniv))
		nonsingularW := a.Have(
			"det W = det M ≠ 0",
			"determinant(real_ring, n, W) ≠ &0",
			By(
				nonsingular,
				wDef,
				determinant.DeterminantSquareAgree.At(a.TermAs[module_record.RingOps[Real]]("real_ring"), n, W, M)))
		distinct := a.Have(
			"the ε(j) are distinct: equal ones would give M two equal columns",
			"injective_on({j:num | j < n - 1}, ε)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				k := b.FixAs[Nat]("k")
				given := b.Conjuncts(
					b.Have(
						"j and k index the ε, which agree there",
						"j < n - 1 ∧ k < n - 1 ∧ ε(j) = ε(k)",
						BySets(b.Assume())),
					"j < n − 1",
					"k < n − 1",
					"ε(j) = ε(k)")
				different := b.SupposeNot()
				bounds := b.Have(
					"j and k are columns of logarithms below n",
					"j < n - 1 ∧ k < n - 1 ∧ j < n ∧ k < n",
					ByArith(given[0], given[1]))
				columns := b.Have(
					"so the columns j and k of W agree",
					"transpose(W, j) = transpose(W, k)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("r")
						c.Show(
							"entry by entry, log|u(r, ε(j))| = log|u(r, ε(k))|",
							By(wDef, bounds, given[2], matrix.TransposeDef))
					}))
				b.Show(
					"but a matrix with two equal columns has determinant zero",
					By(
						nonsingularW,
						square,
						bounds,
						different,
						columns,
						determinant.DeterminantEqualColumns.Read(real_ring.CommRingOn).At(n, W, j, k),
						real_ring.RealRingDef))
			}))
		B := a.TermAs[Set[Complex]]("image(ε, {j:num | j < n - 1})")
		a.Take(B)
		finiteB := a.Have(
			"B is finite",
			"finite(image(ε, {j:num | j < n - 1}))",
			By(num_segment.FiniteBelowStrict, finite_set.FiniteImage))
		insideUnits := a.Have(
			"B consists of units",
			"image(ε, {j:num | j < n - 1}) ⊆ nf_units(K)",
			BySets(units))
		count := a.Have(
			"B has n − 1 elements, one fewer than the places",
			"suc(card(image(ε, {j:num | j < n - 1}))) = card(nf_arch(K))",
			ByArith(
				chart,
				NfArchChartDef,
				positive,
				GroupPremises(distinct, cardinality.CardImageInj.At(ε, index)),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("n - 1")),
				num_segment.CardBelowStrict.At(a.TermAs[Nat]("n - 1"))))
		generate := a.Have(
			"every unit is a root of unity times a product of signed powers of the ε(j)",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ nf_units(K)",
				},
				Conclusion: "∃a:(complex → int). ∃w:complex. " +
					"    w ∈ nf_roots(K) ∧ " +
					"    x = w * Π_{b∈image(ε, {j:num | j < n - 1})} group_zpow(field_units(K), b, a(b))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				unit := b.Assume()
				_, combination := b.UnpackAs[Fun[Nat, Int]](GroupPremises(unit, represent.At(x)), "k")
				exponent, exponentDef := b.LetAs[Fun[Complex, Int]](
					"a", "λb:complex. k(εj:num. j < n - 1 ∧ ε(j) = b)")
				atGenerators := b.Have(
					"a reads k off the ε(j)",
					"∀j:num. j < n - 1 ⇒ a(ε(j)) = k(j)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						below := c.Assume()
						chosen := c.Have(
							"the chosen index lists ε(j)",
							"(εl:num. l < n - 1 ∧ ε(l) = ε(j)) < n - 1 ∧ ε(εl:num. l < n - 1 ∧ ε(l) = ε(j)) = ε(j)",
							By(below))
						c.Show(
							"the ε are distinct, so the chosen index is j",
							By(exponentDef, chosen, below, distinct, functions.InjectiveOnDef))
					}))
				b.Take(exponent)
				P := b.TermAs[Complex]("Π_{b∈image(ε, {j:num | j < n - 1})} group_zpow(field_units(K), b, a(b))")
				identity := b.TermAs[Fun[Complex, Complex]]("λb:complex. b")
				generatorUnits := b.Have(
					"the elements of B are units",
					"∀b:complex. b ∈ image(ε, {j:num | j < n - 1}) ⇒ (λb:complex. b)(b) ∈ nf_units(K)",
					BySets(insideUnits))
				embedding0 := b.Simplified(GroupPremises(positive, placeParts[0].At(b.TermAs[Nat]("0"))))
				PUnit := b.Conjuncts(
					GroupPremises(
						host,
						embedding0,
						finiteB,
						generatorUnits,
						At(UnitPowerProduct, K, b.TermAs[place]("u(0)"), B, identity, exponent)),
					"P is a unit",
					"its logarithm at u(0)")[0]
				logP := b.Have(
					"at every listed place the logarithm of P is that of x",
					"∀i:num. i < n ⇒ log(|u(i, «P»)|) = log(|u(i, x)|)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						embedding := c.Simplified(GroupPremises(below, placeParts[0].At(i)))
						product := c.Conjuncts(
							GroupPremises(
								host,
								embedding,
								finiteB,
								generatorUnits,
								At(UnitPowerProduct, K, c.TermAs[place]("u(i)"), B, identity, exponent)),
							"P is a unit",
							"log|u(i, P)| = Σ a(b)·log|u(i, b)|")[1]
						reindexed := c.Have(
							"the sum over B is the sum over the indices of the ε(j)",
							"Σ_{b∈image(ε, {j:num | j < n - 1})} real_of_int(a(b)) * log(|u(i, b)|) = "+
								"Σ_{j<n - 1} real_of_int(a(ε(j))) * log(|u(i, ε(j))|)",
							By(
								GroupPremises(
									distinct,
									real_sum.Image.At(
										index, ε, c.TermAs[Fun[Complex, Real]]("λb:complex. real_of_int(a(b)) * log(|u(i, b)|)"))),
								functions.ComposeApply))
						readK := c.Have(
							"where a reads k",
							"Σ_{j<n - 1} real_of_int(a(ε(j))) * log(|u(i, ε(j))|) = "+
								"Σ_{j<n - 1} real_of_int(k(j)) * log(|u(i, ε(j))|)",
							By(
								real_sum.Congruence.At(
									index,
									c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(a(ε(j))) * log(|u(i, ε(j))|)"),
									c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * log(|u(i, ε(j))|)")),
								atGenerators))
						c.Show(
							"x is that combination",
							ByArith(product, reindexed, readK, GroupPremises(below, combination.At(i))))
					}))
				PParts := b.Conjuncts(
					GroupPremises(host, PUnit, At(UnitInverseIn, K, P)),
					"P lies in K",
					"P is not zero",
					"P⁻¹ is a unit",
					"P P⁻¹ = 1")
				xParts := b.Conjuncts(
					GroupPremises(host, unit, At(UnitInverseIn, K, x)),
					"x lies in K",
					"x is not zero",
					"x⁻¹ is a unit",
					"x x⁻¹ = 1")
				inverse := b.TermAs[Complex]("K.inv(«P»)")
				inverseParts := b.Conjuncts(
					GroupPremises(host, PParts[2], At(UnitInverseIn, K, inverse)),
					"P⁻¹ lies in K",
					"P⁻¹ is not zero",
					"P is a unit",
					"P⁻¹ P = 1")
				w := b.TermAs[Complex]("x * K.inv(«P»)")
				b.Take(w)
				wUnit := b.Have(
					"x P⁻¹ is a unit",
					"x * K.inv(«P») ∈ nf_units(K)",
					By(GroupPremises(host, unit, PParts[2], At(UnitProduct, K, x, inverse))))
				wParts := b.Conjuncts(
					GroupPremises(host, wUnit, At(UnitInverseIn, K, w)),
					"x P⁻¹ lies in K",
					"x P⁻¹ is not zero",
					"its inverse is a unit",
					"times its inverse it is 1")
				circle := b.Have(
					"x P⁻¹ has absolute value 1 at every place",
					"∀v:(complex → complex). v ∈ nf_arch(K) ⇒ |v(x * K.inv(«P»))| = &1",
					Derive(func(c *Argument) {
						v := c.FixAs[place]("v")
						in := c.Assume()
						i, at := c.UnpackAs[Nat](GroupPremises(in, placeParts[1].At(v)), "i")
						atParts := c.Conjuncts(
							at,
							"i < n",
							"v = u(i)")
						embedding := c.Simplified(GroupPremises(atParts[0], placeParts[0].At(i)))
						place := c.TermAs[place]("u(i)")
						logW := c.Have(
							"log|u(i, x P⁻¹)| = log|u(i, x)| − log|u(i, P)| = 0",
							"log(|u(i, x * K.inv(«P»))|) = &0",
							ByArith(
								GroupPremises(
									host,
									embedding,
									xParts[0],
									xParts[1],
									inverseParts[0],
									inverseParts[1],
									At(number_field_places.EmbeddingLogMul, K, place, x, inverse)),
								GroupPremises(host, embedding, PUnit, At(UnitLogInverse, K, place, P)),
								GroupPremises(atParts[0], logP.At(i))))
						c.Show(
							"a positive number with logarithm 0 is 1",
							By(
								atParts[1],
								logW,
								GroupPremises(
									host, embedding, wParts[0], wParts[1], At(number_field_places.EmbeddingAbsPositive, K, place, w)),
								real_exp_log.ExpLog.At(c.TermAs[Real]("|u(i, x * K.inv(«P»))|")),
								real_exp_log.ExpZero))
					}))
				root := b.Have(
					"so it is a root of unity",
					"x * K.inv(«P») ∈ nf_roots(K)",
					By(GroupPremises(host, wUnit, circle, At(UnitsOnCircleAreRoots, K, w))))
				b.Show(
					"and x = (x P⁻¹) P",
					By(
						root,
						b.Have(
							"x = (x P⁻¹) P",
							"x = x * K.inv(«P») * «P»",
							ByArith(Scaled(x, PParts[3])))))
			}))
		a.Show(
			"B",
			By(finiteB, insideUnits, count, generate))
	}),
})}

// UnitStrip — from a basis of the unit logarithms as UnitLogBasis gives it,
// the unit lattice has a Borel fundamental strip: with Q the inverse of the
// matrix M of the logarithm vectors of the ε(j) and the column 𝟙, the points
// whose first n − 1 coordinates Q·x lie in [0, 1) form a strip B. It is the
// preimage of a box under the linear map x ↦ Q·x, so Borel; a unit translate
// rounding the coordinates down reaches it; two of its points a unit apart
// differ by an integer combination with coefficients in (−1, 1), so by none;
// its points are combinations of the columns of M with bounded coefficients;
// and moving along 𝟙 does not change the coordinates.
var UnitStrip = unitStripThm{family.Add(registry.ProofEntry{
	Name: "UnitStrip",
	Key:  "prop_36bab53e8237bc71",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀ε:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_unit_basis(K, n, u, ε)",
		},
		Conclusion: "∃B:set(num → real). nf_unit_strip(K, n, u, nf_units(K), B)",
		Abbrev: Abbrev{
			{Name: "M", Text: "λi j:num. COND(j < n - 1, log(|u(i, ε(j))|), &1)"},
			{Name: "coordinates", Text: "λx:num → real. λj:num. COND(j < n - 1, Σ_{i<n} Q(j, i) * x(i), &0)"},
			{Name: "b", Text: "Π_{j∈{j:num | j < n - 1}} group_zpow(field_units(K), ε(j), int_of_real(-t(j)))"},
			{Name: "strip", Text: "{x:num → real | " +
				"    vec⟨n⟩(real_of_num(0), x) ∧ " +
				"    (∀j:num. j < n - 1 ⇒ &0 ≤ Σ_{i<n} Q(j, i) * x(i) ∧ Σ_{i<n} Q(j, i) * x(i) < &1)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Expr[Fun[Nat, Fun[Complex, Complex]]],
		ε *Expr[Fun[Nat, Complex]],
		host, basis Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(basis, NfUnitBasisDef),
			"u lists the places",
			"there is a place",
			"the ε(j) below n − 1 are units",
			"their logarithm vectors with 𝟙 are independent",
			"they span the logarithm vectors of the units")
		chart, positive, units, nonsingular, represent := parts[0], parts[1], parts[2], parts[3], parts[4]
		all := a.TermAs[Set[Nat]]("{i:num | i < n}")
		_, inverted := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"M has a two-sided inverse Q",
			"∃Q:num → num → real. "+
				"    (∀i j:num. i < n ∧ j < n ⇒ Σ_{k<n} «M»(i, k) * Q(k, j) = COND(i = j, &1, &0)) ∧ "+
				"    (∀i j:num. i < n ∧ j < n ⇒ Σ_{k<n} Q(i, k) * «M»(k, j) = COND(i = j, &1, &0))",
			By(At(determinant.RealMatrixInverse, n, a.TermAs[Fun2[Nat, Nat, Real]]("«M»")), nonsingular))
		inverse := a.Conjuncts(
			inverted,
			"MQ = I",
			"QM = I")
		shift := a.Have(
			"Q sends an integer combination of the first n − 1 columns of M to its coefficients",
			"∀c:num → real. ∀l:num. l < n - 1 ⇒ Σ_{i<n} Q(l, i) * Σ_{j<n - 1} c(j) * «M»(i, j) = c(l)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("c")
				l := b.FixAs[Nat]("l")
				below := b.Assume()
				first := b.TermAs[Set[Nat]]("{j:num | j < n - 1}")
				inner := b.Have(
					"Q(l, i) enters each inner sum",
					"Σ_{i<n} Q(l, i) * Σ_{j<n - 1} c(j) * «M»(i, j) = Σ_{i<n} Σ_{j<n - 1} Q(l, i) * (c(j) * «M»(i, j))",
					By(
						real_sum.CongruenceEverywhere.At(
							all,
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * Σ_{j<n - 1} c(j) * «M»(i, j)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Σ_{j<n - 1} Q(l, i) * (c(j) * «M»(i, j))")),
						real_sum.ScalarLeft))
				exchanged := b.Have(
					"exchange the two sums",
					"Σ_{i<n} Σ_{j<n - 1} Q(l, i) * (c(j) * «M»(i, j)) = "+
						"Σ_{j<n - 1} Σ_{i<n} Q(l, i) * (c(j) * «M»(i, j))",
					By(
						real_sum.Swap.At(
							all, first, b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. Q(l, i) * (c(j) * «M»(i, j))")),
						num_segment.FiniteBelowStrict))
				outer := b.Have(
					"c(j) comes out of each inner sum",
					"Σ_{j<n - 1} Σ_{i<n} Q(l, i) * (c(j) * «M»(i, j)) = Σ_{j<n - 1} c(j) * Σ_{i<n} Q(l, i) * «M»(i, j)",
					By(
						b.Have(
							"regroup each term",
							"∀j i:num. Q(l, i) * (c(j) * «M»(i, j)) = c(j) * (Q(l, i) * «M»(i, j))",
							StripQuant(),
							ByArith()),
						real_sum.CongruenceEverywhere,
						real_sum.ScalarLeft))
				swapped := b.Have(
					"so the coefficients come outside",
					"Σ_{i<n} Q(l, i) * Σ_{j<n - 1} c(j) * «M»(i, j) = Σ_{j<n - 1} c(j) * Σ_{i<n} Q(l, i) * «M»(i, j)",
					ByArith(inner, exchanged, outer))
				delta := b.Have(
					"QM = I picks out the coefficient at l",
					"Σ_{j<n - 1} c(j) * Σ_{i<n} Q(l, i) * «M»(i, j) = Σ_{j<n - 1} COND(j = l, c(l), &0)",
					By(
						real_sum.Congruence.At(
							first,
							b.TermAs[Fun[Nat, Real]]("λj:num. c(j) * Σ_{i<n} Q(l, i) * «M»(i, j)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. COND(j = l, c(l), &0)")),
						b.Have(
							"termwise",
							"∀j:num. j ∈ {j:num | j < n - 1} ⇒ c(j) * Σ_{i<n} Q(l, i) * «M»(i, j) = COND(j = l, c(l), &0)",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								lt := c.Have(
									"j < n − 1",
									"j < n - 1",
									BySets(c.Assume()))
								lRow := c.Have(
									"l < n",
									"l < n",
									ByArith(below))
								jColumn := c.Have(
									"j < n",
									"j < n",
									ByArith(lt))
								c.Show(
									"the entry (l, j) of QM",
									ByArith(GroupPremises(lRow, jColumn, inverse[1].At(l, j))))
							}))))
				b.Show(
					"which is c(l)",
					By(swapped, delta, real_sum.Delta.At(b.TermAs[Real]("c(l)"), first, l), below))
			}))
		a.Take(a.Term("«strip»"))
		F := a.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("«coordinates»")
		linear := a.Have(
			"x ↦ Q·x, cut to n − 1 coordinates, is linear",
			"vec_linear(real_add, real_mul, «coordinates»)",
			Unfold(vec_space.VecLinearDef),
			SplitConjAll(
				Case(
					"it adds",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("x")
						b.FixAs[Fun[Nat, Real]]("y")
						b.Show(
							"coordinate by coordinate",
							Funext(),
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								c.Show(
									"a sum of the two sums",
									Simp(Fwd(vec_space.VecAddDef)),
									ByArith(
										GroupPremises(
											num_segment.FiniteBelowStrict.At(n),
											real_sum.Add.At(
												c.TermAs[Fun[Nat, Real]]("λi:num. Q(j, i) * x(i)"),
												c.TermAs[Fun[Nat, Real]]("λi:num. Q(j, i) * y(i)"),
												all)),
										real_sum.CongruenceEverywhere.At(
											all,
											c.TermAs[Fun[Nat, Real]]("λi:num. Q(j, i) * (x(i) + y(i))"),
											c.TermAs[Fun[Nat, Real]]("λi:num. Q(j, i) * x(i) + Q(j, i) * y(i)")),
										c.Have(
											"termwise",
											"∀i:num. Q(j, i) * (x(i) + y(i)) = Q(j, i) * x(i) + Q(j, i) * y(i)",
											StripQuant(),
											ByArith())))
							}))
					})),
				Case(
					"it scales",
					Derive(func(b *Argument) {
						t := b.FixAs[Real]("t")
						b.FixAs[Fun[Nat, Real]]("x")
						b.Show(
							"coordinate by coordinate",
							Funext(),
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								c.Show(
									"t comes out of the sum",
									Simp(Fwd(vec_space.VecScalarMulDef)),
									ByArith(
										real_sum.ScalarLeft.At(t, c.TermAs[Fun[Nat, Real]]("λi:num. Q(j, i) * x(i)"), all),
										real_sum.CongruenceEverywhere.At(
											all,
											c.TermAs[Fun[Nat, Real]]("λi:num. Q(j, i) * (t * x(i))"),
											c.TermAs[Fun[Nat, Real]]("λi:num. t * (Q(j, i) * x(i))")),
										c.Have(
											"termwise",
											"∀i:num. Q(j, i) * (t * x(i)) = t * (Q(j, i) * x(i))",
											StripQuant(),
											ByArith())))
							}))
					}))))
		vectors := a.Have(
			"its values lie in ℝⁿ⁻¹",
			"∀x:num → real. vec⟨n - 1⟩(real_of_num(0), «coordinates»(x))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.Show(
					"they vanish from n − 1 on",
					By(vec_space.VecDef, nat_order.NotLessThan))
			}))
		maps := a.Have(
			"so it sends ℝⁿ into ℝⁿ⁻¹",
			"∀x:num → real. vec⟨n⟩(real_of_num(0), x) ⇒ vec⟨n - 1⟩(real_of_num(0), «coordinates»(x))",
			By(vectors))
		continuous := a.Have(
			"so it is continuous",
			"continuous_map(euclidean_topology(n), euclidean_topology(n - 1), «coordinates»)",
			By(At(euclidean_topology.LinearContinuous, n, a.TermAs[Nat]("n - 1"), F), linear, maps))
		borelMap := a.Have(
			"and Borel",
			"borel_map(euclidean_topology(n), euclidean_topology(n - 1), «coordinates»)",
			By(continuous, euclidean_topology.EuclideanTopology, borel_space.ContinuousMapBorel))
		box := a.Have(
			"the unit box of ℝⁿ⁻¹ is Borel",
			"euclidean_box⟨n - 1⟩(λj:num. &0, λj:num. &1) ∈ borel_sets(euclidean_topology(n - 1))",
			By(At(
				product_coordinates.BoxBorel,
				a.TermAs[Nat]("n - 1"),
				a.TermAs[Fun[Nat, Real]]("λj:num. &0"),
				a.TermAs[Fun[Nat, Real]]("λj:num. &1"))))
		preimage := a.Have(
			"so its preimage is Borel",
			"preimage_on(⋃euclidean_topology(n), "+
				"    «coordinates», "+
				"    euclidean_box⟨n - 1⟩(λj:num. &0, λj:num. &1)) ∈ "+
				"borel_sets(euclidean_topology(n))",
			By(borelMap, box, borel_space.BorelMapDef, measurable_space.MeasurableMapDef))
		borel := a.Have(
			"which is the strip",
			"«strip» ∈ borel_sets(euclidean_topology(n))",
			By(
				preimage,
				a.Have(
					"the preimage of the box is the strip",
					"preimage_on(⋃euclidean_topology(n), "+
						"    «coordinates», "+
						"    euclidean_box⟨n - 1⟩(λj:num. &0, λj:num. &1)) = "+
						"«strip»",
					Simp(Fwd(euclidean_topology.BoxDef)),
					BySets(euclidean_topology.EuclideanSpace.At(n), functions.PreimageOnDef, vectors))))
		first := a.TermAs[Set[Nat]]("{j:num | j < n - 1}")
		embedding0 := a.Have(
			"u(0) is an embedding",
			"u(0) ∈ nf_embeddings(K)",
			BySets(chart, positive, NfArchChartDef, number_field_lattice.ArchPlaces.At(K)))
		embeddings := a.Have(
			"the listed places are embeddings",
			"∀i:num. i < n ⇒ u(i) ∈ nf_embeddings(K)",
			BySets(chart, NfArchChartDef, number_field_lattice.ArchPlaces.At(K)))
		generatorUnits := a.Have(
			"the ε(j) below n − 1 are units",
			"∀j:num. j ∈ {j:num | j < n - 1} ⇒ ε(j) ∈ nf_units(K)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				lt := b.Have(
					"j < n − 1",
					"j < n - 1",
					BySets(b.Assume()))
				b.Show(
					"ε(j) is a unit",
					By(GroupPremises(lt, units.At(j))))
			}))
		columns := a.Have(
			"the first n − 1 columns of M are the logarithm vectors of the ε(j)",
			"∀k:(num → int). ∀i:num. "+
				"    Σ_{j<n - 1} real_of_int(k(j)) * log(|u(i, ε(j))|) = Σ_{j<n - 1} real_of_int(k(j)) * «M»(i, j)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Int]]("k")
				b.FixAs[Nat]("i")
				b.Show(
					"termwise below n − 1",
					By(
						real_sum.Congruence.At(
							first,
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * log(|u(i, ε(j))|)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * «M»(i, j)")),
						b.Have(
							"termwise",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"j ∈ {j:num | j < n - 1}",
								},
								Conclusion: "real_of_int(k(j)) * log(|u(i, ε(j))|) = real_of_int(k(j)) * «M»(i, j)",
							},
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								c.Show(
									"j < n − 1",
									BySets(c.Assume()))
							}))))
			}))
		translate := a.Have(
			"translating by the logarithm vector of a unit adds its exponents to the coordinates",
			Statement{
				Binders: "∀x:num → real. ∀b:complex. ∀k:(num → int). ∀l:num.",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ log(|u(i, b)|) = Σ_{j<n - 1} real_of_int(k(j)) * log(|u(i, ε(j))|)",
					"l < n - 1",
				},
				Conclusion: "Σ_{i<n} Q(l, i) * (x(i) + log(|u(i, b)|)) = " +
					"Σ_{i<n} Q(l, i) * x(i) + real_of_int(k(l))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Complex]("b")
				k := b.FixAs[Fun[Nat, Int]]("k")
				l := b.FixAs[Nat]("l")
				given := b.Conjuncts(
					b.Assume(),
					"the logarithms of b",
					"l < n − 1")
				combination := b.Have(
					"Q applied to the logarithm vector of b",
					"Σ_{i<n} Q(l, i) * log(|u(i, b)|) = Σ_{i<n} Q(l, i) * Σ_{j<n - 1} real_of_int(k(j)) * «M»(i, j)",
					By(
						real_sum.Congruence.At(
							all,
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * log(|u(i, b)|)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * Σ_{j<n - 1} real_of_int(k(j)) * «M»(i, j)")),
						given[0],
						columns.At(k)))
				b.Show(
					"is the exponent at l",
					ByArith(
						combination,
						GroupPremises(given[1], shift.At(b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))"), l)),
						GroupPremises(
							num_segment.FiniteBelowStrict.At(n),
							real_sum.Add.At(
								b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * x(i)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * log(|u(i, b)|)"),
								all)),
						real_sum.CongruenceEverywhere.At(
							all,
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * (x(i) + log(|u(i, b)|))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * x(i) + Q(l, i) * log(|u(i, b)|)")),
						b.Have(
							"termwise",
							"∀i:num. Q(l, i) * (x(i) + log(|u(i, b)|)) = Q(l, i) * x(i) + Q(l, i) * log(|u(i, b)|)",
							StripQuant(),
							ByArith())))
			}))
		cut := a.Have(
			"below n the cut translate is the translate",
			"∀x:num → real. ∀b:complex. ∀l:num. "+
				"    Σ_{i<n} Q(l, i) * COND(i < n, x(i) + log(|u(i, b)|), &0) = "+
				"    Σ_{i<n} Q(l, i) * (x(i) + log(|u(i, b)|))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Complex]("b")
				b.FixAs[Nat]("l")
				b.Show(
					"termwise below n",
					By(
						real_sum.Congruence.At(
							all,
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * COND(i < n, x(i) + log(|u(i, b)|), &0)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * (x(i) + log(|u(i, b)|))")),
						b.Have(
							"termwise",
							Statement{
								Binders: "∀i:num.",
								Hypotheses: []string{
									"i ∈ {i:num | i < n}",
								},
								Conclusion: "Q(l, i) * COND(i < n, x(i) + log(|u(i, b)|), &0) = Q(l, i) * (x(i) + log(|u(i, b)|))",
							},
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								lt := c.Have(
									"i < n",
									"i < n",
									BySets(c.Assume()))
								c.Show(
									"below n",
									ByArith(lt))
							}))))
			}))
		cover := a.Have(
			"a unit translate of every point lies in the strip",
			"∀x:num → real. ∃b:complex. "+
				"    b ∈ nf_units(K) ∧ (λi:num. COND(i < n, x(i) + log(|u(i, b)|), &0)) ∈ «strip»",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				_, floors := b.ObtainAs[Fun[Nat, Real]](
					"each coordinate has an integer part",
					"∃t:num → real. ∀j:num. "+
						"    integer(t(j)) ∧ t(j) ≤ Σ_{i<n} Q(j, i) * x(i) ∧ Σ_{i<n} Q(j, i) * x(i) < t(j) + &1",
					By(rational.IntegerPart))
				k := b.TermAs[Fun[Nat, Int]]("λj:num. int_of_real(-t(j))")
				cast := b.Have(
					"−t(j) is the integer int_of_real(−t(j))",
					"∀j:num. real_of_int(int_of_real(-t(j))) = -t(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"an integer is the real of its integer",
							By(
								c.Conjuncts(
									floors.At(j),
									"t(j) is an integer",
									"below",
									"above")[0],
								real_int.IntegerClosedUnderNeg,
								real_int.IntOfRealMembership))
					}))
				unitB := b.TermAs[Complex](
					"Π_{j∈{j:num | j < n - 1}} group_zpow(field_units(K), ε(j), int_of_real(-t(j)))")
				product := b.Conjuncts(
					GroupPremises(
						host,
						embedding0,
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("n - 1")),
						generatorUnits,
						At(UnitPowerProduct, K, b.TermAs[Fun[Complex, Complex]]("u(0)"), first, ε, k)),
					"the product is a unit",
					"its logarithm at u(0)")
				logs := b.Have(
					"its logarithms are the integer combination of those of the ε(j)",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < n",
						},
						Conclusion: "log(|u(i, «b»)|) = Σ_{j<n - 1} real_of_int(int_of_real(-t(j))) * log(|u(i, ε(j))|)",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"UnitPowerProduct at u(i)",
							By(GroupPremises(
								host,
								c.Simplified(GroupPremises(below, embeddings.At(i))),
								num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("n - 1")),
								generatorUnits,
								At(UnitPowerProduct, K, c.TermAs[Fun[Complex, Complex]]("u(i)"), first, ε, k))))
					}))
				b.Take(unitB)
				coordinates := b.Have(
					"the coordinates of the translate are those of x minus their integer parts",
					Statement{
						Binders: "∀l:num.",
						Hypotheses: []string{
							"l < n - 1",
						},
						Conclusion: "Σ_{i<n} Q(l, i) * COND(i < n, x(i) + log(|u(i, «b»)|), &0) = " +
							"Σ_{i<n} Q(l, i) * x(i) - t(l)",
					},
					Derive(func(c *Argument) {
						l := c.FixAs[Nat]("l")
						below := c.Assume()
						c.Show(
							"translate and cut",
							ByArith(cut.At(x, unitB, l), GroupPremises(logs, below, translate.At(x, unitB, k, l)), cast.At(l)))
					}))
				translateVector := b.Have(
					"the cut translate lies in ℝⁿ",
					"vec⟨n⟩(real_of_num(0), λi:num. COND(i < n, x(i) + log(|u(i, «b»)|), &0))",
					By(vec_space.VecDef, nat_order.NotLessThan))
				bounds := b.Have(
					"its coordinates lie in [0, 1)",
					Statement{
						Binders: "∀l:num.",
						Hypotheses: []string{
							"l < n - 1",
						},
						Conclusion: "&0 ≤ Σ_{i<n} Q(l, i) * COND(i < n, x(i) + log(|u(i, «b»)|), &0) ∧ " +
							"Σ_{i<n} Q(l, i) * COND(i < n, x(i) + log(|u(i, «b»)|), &0) < &1",
					},
					Derive(func(c *Argument) {
						l := c.FixAs[Nat]("l")
						below := c.Assume()
						c.Show(
							"a number minus its integer part",
							ByArith(GroupPremises(below, coordinates.At(l)), floors.At(l)))
					}))
				b.Show(
					"so it lies in the strip",
					BySets(product[0], translateVector, bounds))
			}))
		unique := a.Have(
			"two points of the strip a unit apart are equal",
			Statement{
				Binders: "∀x y:(num → real). ∀b:complex.",
				Hypotheses: []string{
					"x ∈ «strip»",
					"y ∈ «strip»",
					"b ∈ nf_units(K)",
					"∀i:num. i < n ⇒ x(i) = y(i) + log(|u(i, b)|)",
				},
				Conclusion: "x = y",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("x")
				y := c.FixAs[Fun[Nat, Real]]("y")
				unitB := c.FixAs[Complex]("b")
				given := c.Conjuncts(
					c.Assume(),
					"x lies in the strip",
					"y lies in the strip",
					"b is a unit",
					"x is y translated by b")
				xIn := c.Conjuncts(
					c.Have(
						"x in the strip",
						"vec⟨n⟩(real_of_num(0), x) ∧ "+
							"(∀j:num. j < n - 1 ⇒ &0 ≤ Σ_{i<n} Q(j, i) * x(i) ∧ Σ_{i<n} Q(j, i) * x(i) < &1)",
						BySets(given[0])),
					"x lies in ℝⁿ",
					"its coordinates lie in [0, 1)")
				yIn := c.Conjuncts(
					c.Have(
						"y in the strip",
						"vec⟨n⟩(real_of_num(0), y) ∧ "+
							"(∀j:num. j < n - 1 ⇒ &0 ≤ Σ_{i<n} Q(j, i) * y(i) ∧ Σ_{i<n} Q(j, i) * y(i) < &1)",
						BySets(given[1])),
					"y lies in ℝⁿ",
					"its coordinates lie in [0, 1)")
				k, exponents := c.UnpackAs[Fun[Nat, Int]](GroupPremises(given[2], represent.At(unitB)), "k")
				vanish := c.Have(
					"the exponents of b vanish: they are differences of numbers in [0, 1)",
					"∀l:num. l < n - 1 ⇒ real_of_int(k(l)) = &0",
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						below := d.Assume()
						translated := d.Have(
							"the coordinates of x are those of y plus k(l)",
							"Σ_{i<n} Q(l, i) * x(i) = Σ_{i<n} Q(l, i) * y(i) + real_of_int(k(l))",
							ByArith(
								GroupPremises(exponents, below, translate.At(y, unitB, k, l)),
								d.Have(
									"x is y translated",
									"Σ_{i<n} Q(l, i) * x(i) = Σ_{i<n} Q(l, i) * (y(i) + log(|u(i, b)|))",
									By(
										real_sum.Congruence.At(
											all,
											d.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * x(i)"),
											d.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * (y(i) + log(|u(i, b)|))")),
										given[3]))))
						d.Show(
							"an integer in (−1, 1) is 0",
							By(
								real_int.IntegerAbsLessOne.At(d.TermAs[Real]("real_of_int(k(l))")),
								real_int.RepresentativeIsInteger,
								d.Have(
									"|k(l)| < 1",
									"|real_of_int(k(l))| < &1",
									ByArith(translated, GroupPremises(below, xIn[1].At(l)), GroupPremises(below, yIn[1].At(l))))))
					}))
				zeroLogs := c.Have(
					"so b has logarithm 0 at every listed place",
					"∀i:num. i < n ⇒ log(|u(i, b)|) = &0",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						d.Show(
							"a combination with zero coefficients",
							By(
								GroupPremises(below, exponents.At(i)),
								real_sum.EqZero.At(
									first, d.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * log(|u(i, ε(j))|)")),
								vanish,
								real_ring.MulLeftZero))
					}))
				c.Show(
					"x and y agree below n, and both vanish from n on",
					Funext(),
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						d.Cases(d.Term("i < n"))
						d.When(
							"below n",
							func(e *Argument, lt Fact) {
								e.Show(
									"translated by 0",
									ByArith(GroupPremises(lt, given[3].At(i)), GroupPremises(lt, zeroLogs.At(i))))
							})
						d.Otherwise(
							"from n on",
							func(e *Argument, notLt Fact) {
								e.Show(
									"both are 0",
									By(notLt, xIn[0], yIn[0], vec_space.VecDef, nat_order.NotLessThan))
							})
					}))
			}))
		lastColumn := a.Have(
			"Q kills 𝟙 in the first n − 1 coordinates: 𝟙 is the last column of M",
			"∀l:num. l < n - 1 ⇒ Σ_{i<n} Q(l, i) = &0",
			Derive(func(c *Argument) {
				l := c.FixAs[Nat]("l")
				below := c.Assume()
				last := c.TermAs[Nat]("n - 1")
				lRow := c.Have(
					"l < n",
					"l < n",
					ByArith(below))
				lastBelow := c.Have(
					"n − 1 < n",
					"n - 1 < n",
					ByArith(positive))
				c.Show(
					"the entry (l, n − 1) of QM",
					ByArith(
						GroupPremises(lRow, lastBelow, inverse[1].At(l, last)),
						below,
						c.Have(
							"Q(l, ·) against the last column of M",
							"Σ_{k<n} Q(l, k) * «M»(k, n - 1) = Σ_{k<n} Q(l, k)",
							By(
								real_sum.Congruence.At(
									all,
									c.TermAs[Fun[Nat, Real]]("λk:num. Q(l, k) * «M»(k, n - 1)"),
									c.TermAs[Fun[Nat, Real]]("λk:num. Q(l, k)")),
								c.Have(
									"the last column is 𝟙",
									"∀k:num. k ∈ {i:num | i < n} ⇒ Q(l, k) * «M»(k, n - 1) = Q(l, k)",
									Derive(func(d *Argument) {
										d.FixAs[Nat]("k")
										d.Assume()
										d.Show(
											"n − 1 + 1 is not below n",
											ByArith(positive))
									}))))))
			}))
		diagonal := a.Have(
			"moving along 𝟙 keeps a point in the strip",
			"∀x:num → real. ∀r:real. x ∈ «strip» ⇒ (λj:num. COND(j < n, x(j) + r, &0)) ∈ «strip»",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("x")
				r := c.FixAs[Real]("r")
				xIn := c.Conjuncts(
					c.Have(
						"x in the strip",
						"vec⟨n⟩(real_of_num(0), x) ∧ "+
							"(∀j:num. j < n - 1 ⇒ &0 ≤ Σ_{i<n} Q(j, i) * x(i) ∧ Σ_{i<n} Q(j, i) * x(i) < &1)",
						BySets(c.Assume())),
					"x lies in ℝⁿ",
					"its coordinates lie in [0, 1)")
				same := c.Have(
					"the coordinates do not move",
					"∀l:num. l < n - 1 ⇒ Σ_{i<n} Q(l, i) * COND(i < n, x(i) + r, &0) = Σ_{i<n} Q(l, i) * x(i)",
					Derive(func(d *Argument) {
						l := d.FixAs[Nat]("l")
						below := d.Assume()
						d.Show(
							"r Σ Q(l, i) = 0",
							ByArith(
								GroupPremises(below, lastColumn.At(l)),
								real_sum.ScalarLeft.At(r, d.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i)"), all),
								GroupPremises(
									num_segment.FiniteBelowStrict.At(n),
									real_sum.Add.At(
										d.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * x(i)"),
										d.TermAs[Fun[Nat, Real]]("λi:num. r * Q(l, i)"),
										all)),
								d.Have(
									"termwise below n",
									"Σ_{i<n} Q(l, i) * COND(i < n, x(i) + r, &0) = Σ_{i<n} (Q(l, i) * x(i) + r * Q(l, i))",
									By(
										real_sum.Congruence.At(
											all,
											d.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * COND(i < n, x(i) + r, &0)"),
											d.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * x(i) + r * Q(l, i)")),
										d.Have(
											"termwise",
											"∀i:num. i ∈ {i:num | i < n} ⇒ Q(l, i) * COND(i < n, x(i) + r, &0) = Q(l, i) * x(i) + r * Q(l, i)",
											Derive(func(e *Argument) {
												e.FixAs[Nat]("i")
												lt := e.Have(
													"i < n",
													"i < n",
													BySets(e.Assume()))
												e.Show(
													"below n",
													ByArith(lt))
											}))))))
					}))
				moved := c.Have(
					"the moved point lies in ℝⁿ",
					"vec⟨n⟩(real_of_num(0), λj:num. COND(j < n, x(j) + r, &0))",
					By(vec_space.VecDef, nat_order.NotLessThan))
				c.Show(
					"so it lies in the strip",
					BySets(moved, same, xIn[1]))
			}))
		reconstruct := a.Have(
			"a vector is recovered from its coordinates by M",
			"∀x:num → real. ∀i:num. i < n ⇒ Σ_{l<n} «M»(i, l) * Σ_{k<n} Q(l, k) * x(k) = x(i)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				i := b.FixAs[Nat]("i")
				iBelow := b.Assume()
				inner := b.Have(
					"M(i, l) enters each inner sum",
					"Σ_{l<n} «M»(i, l) * Σ_{k<n} Q(l, k) * x(k) = Σ_{l<n} Σ_{k<n} «M»(i, l) * (Q(l, k) * x(k))",
					By(
						real_sum.CongruenceEverywhere.At(
							all,
							b.TermAs[Fun[Nat, Real]]("λl:num. «M»(i, l) * Σ_{k<n} Q(l, k) * x(k)"),
							b.TermAs[Fun[Nat, Real]]("λl:num. Σ_{k<n} «M»(i, l) * (Q(l, k) * x(k))")),
						real_sum.ScalarLeft))
				exchanged := b.Have(
					"exchange the two sums",
					"Σ_{l<n} Σ_{k<n} «M»(i, l) * (Q(l, k) * x(k)) = Σ_{k<n} Σ_{l<n} «M»(i, l) * (Q(l, k) * x(k))",
					By(
						real_sum.Swap.At(
							all, all, b.TermAs[Fun2[Nat, Nat, Real]]("λl:num. λk:num. «M»(i, l) * (Q(l, k) * x(k))")),
						num_segment.FiniteBelowStrict))
				collapsed := b.Have(
					"MQ = I leaves x(k) at k = i alone",
					"∀k:num. k ∈ {i:num | i < n} ⇒ Σ_{l<n} «M»(i, l) * (Q(l, k) * x(k)) = COND(k = i, x(i), &0)",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						kBelow := c.Have(
							"k < n",
							"k < n",
							BySets(c.Assume()))
						factored := c.Have(
							"x(k) factors out of the sum",
							"Σ_{l<n} «M»(i, l) * (Q(l, k) * x(k)) = (Σ_{l<n} «M»(i, l) * Q(l, k)) * x(k)",
							By(
								c.Have(
									"regroup each term",
									"∀l:num. «M»(i, l) * (Q(l, k) * x(k)) = «M»(i, l) * Q(l, k) * x(k)",
									StripQuant(),
									ByArith()),
								real_sum.CongruenceEverywhere.At(
									all,
									c.TermAs[Fun[Nat, Real]]("λl:num. «M»(i, l) * (Q(l, k) * x(k))"),
									c.TermAs[Fun[Nat, Real]]("λl:num. «M»(i, l) * Q(l, k) * x(k)")),
								real_sum.ScalarRight.At(
									c.TermAs[Real]("x(k)"), c.TermAs[Fun[Nat, Real]]("λl:num. «M»(i, l) * Q(l, k)"), all)))
						c.Show(
							"the entry (i, k) of MQ",
							ByArith(GroupPremises(iBelow, kBelow, inverse[0].At(i, k)), factored))
					}))
				delta := b.Have(
					"so the double sum is a sum of a Kronecker delta",
					"Σ_{l<n} «M»(i, l) * Σ_{k<n} Q(l, k) * x(k) = Σ_{k<n} COND(k = i, x(i), &0)",
					By(
						inner,
						exchanged,
						collapsed,
						real_sum.Congruence.At(
							all,
							b.TermAs[Fun[Nat, Real]]("λk:num. Σ_{l<n} «M»(i, l) * (Q(l, k) * x(k))"),
							b.TermAs[Fun[Nat, Real]]("λk:num. COND(k = i, x(i), &0)"))))
				b.Show(
					"which picks out x(i)",
					By(delta, iBelow, real_sum.Delta.At(b.TermAs[Real]("x(i)"), all, i)))
			}))
		succ := a.Have(
			"n is one more than n − 1",
			"n = suc(n - 1)",
			ByArith(positive))
		split := a.Have(
			"a sum below n is the sum below n − 1 and the last term",
			"∀f:num → real. Σ_{l<n} f(l) = Σ_{l<n - 1} f(l) + f(n - 1)",
			By(succ, real_sum.BelowClauses))
		lastOne := a.Have(
			"the last column of M is 𝟙",
			"∀i:num. «M»(i, n - 1) = &1",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"n − 1 + 1 is not below n",
					ByArith(positive))
			}))
		columnTotal := a.Have(
			"each entry of a column is at most the column's total",
			"∀i l:num. i < n ⇒ |«M»(i, l)| ≤ Σ_{p<n} |«M»(p, l)|",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("l")
				below := b.Assume()
				b.Show(
					"a term of a sum of absolute values",
					By(
						real_sum.TermBound.At(
							all, b.TermAs[Fun[Nat, Real]]("λp:num. |«M»(p, l)|"), b.TermAs[Real]("Σ_{p<n} |«M»(p, l)|"), i),
						num_segment.FiniteBelowStrict,
						real_sgn_abs.AbsNonneg,
						real_order_ring.LessEqRefl,
						below))
			}))
		spread := a.Have(
			"the strip has bounded spread",
			"∃R:real. ∀x:num → real. ∀i j:num. x ∈ «strip» ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			Derive(func(b *Argument) {
				b.Take(b.Term("Σ_{l<n - 1} &2 * Σ_{p<n} |«M»(p, l)|"))
				x := b.FixAs[Fun[Nat, Real]]("x")
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in the strip",
					"i < n",
					"j < n")
				xIn := b.Conjuncts(
					b.Have(
						"x in the strip",
						"vec⟨n⟩(real_of_num(0), x) ∧ "+
							"(∀l:num. l < n - 1 ⇒ &0 ≤ Σ_{k<n} Q(l, k) * x(k) ∧ Σ_{k<n} Q(l, k) * x(k) < &1)",
						BySets(given[0])),
					"x lies in ℝⁿ",
					"its coordinates lie in [0, 1)")
				difference := b.Have(
					"x(i) − x(j) is the combination of the differences "+
						"of the rows i and j of M, the last column cancelling",
					"x(i) - x(j) = Σ_{l<n - 1} («M»(i, l) - «M»(j, l)) * Σ_{k<n} Q(l, k) * x(k)",
					ByArith(
						GroupPremises(given[1], reconstruct.At(x, i)),
						GroupPremises(given[2], reconstruct.At(x, j)),
						split.At(b.TermAs[Fun[Nat, Real]]("λl:num. «M»(i, l) * Σ_{k<n} Q(l, k) * x(k)")),
						split.At(b.TermAs[Fun[Nat, Real]]("λl:num. «M»(j, l) * Σ_{k<n} Q(l, k) * x(k)")),
						lastOne.At(i),
						lastOne.At(j),
						GroupPremises(
							num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("n - 1")),
							real_sum.Sub.At(
								b.TermAs[Set[Nat]]("{l:num | l < n - 1}"),
								b.TermAs[Fun[Nat, Real]]("λl:num. «M»(i, l) * Σ_{k<n} Q(l, k) * x(k)"),
								b.TermAs[Fun[Nat, Real]]("λl:num. «M»(j, l) * Σ_{k<n} Q(l, k) * x(k)"))),
						real_sum.CongruenceEverywhere.At(
							b.TermAs[Set[Nat]]("{l:num | l < n - 1}"),
							b.TermAs[Fun[Nat, Real]](
								"λl:num. «M»(i, l) * Σ_{k<n} Q(l, k) * x(k) - «M»(j, l) * Σ_{k<n} Q(l, k) * x(k)"),
							b.TermAs[Fun[Nat, Real]]("λl:num. («M»(i, l) - «M»(j, l)) * Σ_{k<n} Q(l, k) * x(k)")),
						b.Have(
							"termwise",
							"∀l:num. "+
								"    «M»(i, l) * Σ_{k<n} Q(l, k) * x(k) - «M»(j, l) * Σ_{k<n} Q(l, k) * x(k) = "+
								"    («M»(i, l) - «M»(j, l)) * Σ_{k<n} Q(l, k) * x(k)",
							StripQuant(),
							ByArith())))
				dominated := b.Have(
					"coordinates in [0, 1) bound the combination by the total of the differences",
					"|Σ_{l<n - 1} («M»(i, l) - «M»(j, l)) * Σ_{k<n} Q(l, k) * x(k)| ≤ "+
						"Σ_{l<n - 1} |«M»(i, l) - «M»(j, l)|",
					By(
						real_sum.Dominated.At(
							first,
							b.TermAs[Fun[Nat, Real]]("λl:num. («M»(i, l) - «M»(j, l)) * Σ_{k<n} Q(l, k) * x(k)"),
							b.TermAs[Fun[Nat, Real]]("λl:num. |«M»(i, l) - «M»(j, l)|")),
						num_segment.FiniteBelowStrict,
						b.Have(
							"termwise",
							Statement{
								Binders: "∀l:num.",
								Hypotheses: []string{
									"l ∈ {j:num | j < n - 1}",
								},
								Conclusion: "|(«M»(i, l) - «M»(j, l)) * Σ_{k<n} Q(l, k) * x(k)| ≤ |«M»(i, l) - «M»(j, l)|",
							},
							Derive(func(c *Argument) {
								l := c.FixAs[Nat]("l")
								lt := c.Have(
									"l < n − 1",
									"l < n - 1",
									BySets(c.Assume()))
								d := c.TermAs[Real]("|«M»(i, l) - «M»(j, l)|")
								coordinate := c.TermAs[Real]("Σ_{k<n} Q(l, k) * x(k)")
								c.Show(
									"|d·c| = |d|·|c| ≤ |d|",
									ByArith(
										real_sgn_abs.AbsMul.At(c.TermAs[Real]("«M»(i, l) - «M»(j, l)"), coordinate),
										GroupPremises(lt, xIn[1].At(l)),
										real_order_ring.LessEqMul2.At(
											d, d, c.TermAs[Real]("|Σ_{k<n} Q(l, k) * x(k)|"), c.TermAs[Real]("&1")),
										real_sgn_abs.AbsNonneg))
							}))))
				totals := b.Have(
					"each difference is at most twice its column's total",
					"Σ_{l<n - 1} |«M»(i, l) - «M»(j, l)| ≤ Σ_{l<n - 1} &2 * Σ_{p<n} |«M»(p, l)|",
					By(
						real_sum.Monotone.At(
							first,
							b.TermAs[Fun[Nat, Real]]("λl:num. |«M»(i, l) - «M»(j, l)|"),
							b.TermAs[Fun[Nat, Real]]("λl:num. &2 * Σ_{p<n} |«M»(p, l)|")),
						num_segment.FiniteBelowStrict,
						b.Have(
							"termwise",
							"∀l:num. l ∈ {j:num | j < n - 1} ⇒ |«M»(i, l) - «M»(j, l)| ≤ &2 * Σ_{p<n} |«M»(p, l)|",
							Derive(func(c *Argument) {
								l := c.FixAs[Nat]("l")
								c.Assume()
								c.Show(
									"the triangle inequality",
									ByArith(
										real_sgn_abs.AbsTriangleSub.At(c.TermAs[Real]("«M»(i, l)"), c.TermAs[Real]("«M»(j, l)")),
										GroupPremises(given[1], columnTotal.At(i, l)),
										GroupPremises(given[2], columnTotal.At(j, l))))
							}))))
				b.Show(
					"chain the bounds",
					ByArith(difference, dominated, totals))
			}))
		a.Show(
			"the strip is a Borel fundamental domain of bounded spread, invariant along 𝟙",
			By(NfUnitStripDef, chart, borel, cover, unique, spread, diagonal))
	}),
})}

// UnitLattice — Dirichlet's unit theorem: the logarithms of the units come
// within a fixed radius of every point of the weighted zero-sum hyperplane;
// the units are the roots of unity times the products of signed powers of
// r₁ + r₂ − 1 of them; and the unit lattice has a Borel fundamental strip of
// bounded spread. UnitCover gives the radius; UnitLogBasis lists the places
// and gives units whose logarithms span the unit logarithms, from which
// UnitGenerators and UnitStrip read the fundamental units and the strip.
var UnitLattice = unitLatticeThm{family.Add(registry.ProofEntry{
	Name: "UnitLattice",
	Key:  "prop_dd34a9e58031cd6b",
	Reading: "Unit logarithms approximate every target in the weighted zero-sum " +
		"hyperplane within a fixed radius; the units are the roots of unity times " +
		"products of signed powers of r₁ + r₂ − 1 units; and the unit lattice has a " +
		"Borel fundamental strip of bounded spread. The independence of the r₁ + r₂ − 1 " +
		"units, which makes the lattice full of that rank, is not part of the conclusion.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "(∃R:real. nf_cover(K, R)) ∧ " +
			"(∃B:set(complex). " +
			"    finite(B) ∧ " +
			"    B ⊆ nf_units(K) ∧ " +
			"    suc(card(B)) = card(nf_arch(K)) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_units(K) ⇒ " +
			"        ∃a:(complex → int). ∃w:complex. " +
			"            w ∈ nf_roots(K) ∧ x = w * Π_{b∈B} group_zpow(field_units(K), b, a(b)))) ∧ " +
			"(∃n:num. ∃u:(num → complex → complex). ∃B:set(num → real). " +
			"    nf_unit_strip(K, n, u, nf_units(K), B))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		n, u, ε, basis := a.Unpack3As[Nat, Fun[Nat, Fun[Complex, Complex]], Fun[Nat, Complex]](
			GroupPremises(host, At(UnitLogBasis, K)),
			"n",
			"u",
			"ε")
		a.Show(
			"the covering radius, the fundamental units and the fundamental strip",
			By(
				Normalized,
				GroupPremises(host, UnitCover.At(K)),
				GroupPremises(host, basis, UnitGenerators.At(K, n, u, ε)),
				GroupPremises(host, basis, UnitStrip.At(K, n, u, ε))))
	}),
})}
