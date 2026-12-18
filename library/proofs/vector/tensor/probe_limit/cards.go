package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

var ProbeRestrictOn = probeRestrictOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeRestrictOn",
	Key:  "prop_faffdb54a866e0d2",
	Reading: "Restricting a probe to a sector of positive length gives " +
		"a probe with that port sector, with the same seeds and the same " +
		"attachment at every value: only the admissible arguments change.",
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I J:prod(real, real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, F)",
			"fst(J) < snd(J)",
		},
		Conclusion: "probe_on(K, ν, X, J, probe_restrict(F, J)) ∧ " +
			"probe_seeds(probe_restrict(F, J)) = probe_seeds(F) ∧ " +
			"(∀C:cone_context(A). ∀f:((num → num) → num). " +
			"    probe_attach(K, C, probe_restrict(F, J), f) = probe_attach(K, C, F, f))",
	},
		"The symmetries of a probe read the terms, the groups and the alphabets, never a sector, "+
			"and the context stays a context because the new port sector has positive length. The "+
			"seeds and the attachment of a reading read only the variables after the port."),
})}

var ProbeRestrictDefect = probeRestrictDefectThm{family.Add(registry.ProofEntry{
	Name:    "ProbeRestrictDefect",
	Key:     "prop_77ddef81d215936b",
	Reading: "Restriction to a sector within the port sector does not increase a directed defect.",
	Deps: []registry.EntryLike{
		ProbeRestrictOn,
		probe_lattice.ProbeDefectAttained,
		probe_lattice.ProbeDefectBound,
		probe_lattice.ProbeOccurrenceSupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I J:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"fst(J) < snd(J)",
			"sector_within(J, I)",
		},
		Conclusion: "probe_defect(K, p, probe_restrict(G, J), probe_restrict(F, J)) ≤ " +
			"probe_defect(K, p, G, F)",
	},
		"The defect of the restrictions is the cost of reading G at the port of the "+
			"restricted F in its own context. That port has type J, hence type I, and "+
			"the context has the body of F, so F occurs there at the port and is "+
			"supplied; the defect bound for the unrestricted probes gives the inequality."),
})}

var ProbeTranslateDefect = probeTranslateDefectThm{family.Add(registry.ProofEntry{
	Name: "ProbeTranslateDefect",
	Key:  "prop_6322b379ba3259a9",
	Reading: "Reading a probe translated by v beside the probe itself costs the width, " +
		"in the port sector, of the segment from the origin to v times the logarithm of " +
		"the group's order, and the other way the same with −v; so a probe is below its " +
		"translate by a vector whose temperature is at least zero across the sector.",
	Deps: []registry.EntryLike{
		probe_lattice.ProbeLengthTranslation,
		probe_lattice.ProbeDefectTriangle,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbeTapOn,
		cone_value.ConeValueConvex,
		cone_value.ConeValueTranslation,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"v ∈ vec_plane",
		},
		Conclusion: "probe_defect(K, p, probe_translate(F, v), F) = " +
			"sector_width(I, {λk:num. &0, v}) * log(&card(X.carrier)) ∧ " +
			"probe_defect(K, p, F, probe_translate(F, v)) = " +
			"sector_width(I, {λk:num. &0, λk:num. -v(k)}) * log(&card(X.carrier))",
	},
		"The defect u(v) of the translate given the probe is convex in v, the value after the "+
			"attachment being convex and the seed value affine, and subadditive by the triangle "+
			"inequality and invariance under a common translation; with u(0) = 0 this gives u(mv) = "+
			"m·u(v) for every positive integer m. The triangle inequality through a tap and its translate "+
			"bounds the difference between u and the same defect for the tap by the two defects between "+
			"probe and tap, whatever v; at mv, divided by m, the two agree, and the tap's is the tap "+
			"defect formula. The second identity is the first for the translate and the opposite vector."),
})}

var ProbeDepthDistance = probeDepthDistanceThm{family.Add(registry.ProofEntry{
	Name: "ProbeDepthDistance",
	Key:  "prop_60d52eeb36a0fcf8",
	Reading: "A probe is continuous in the depth: raising it by t ≥ 0 along the " +
		"vertical axis puts it above itself, at a directed defect of t times the " +
		"angular mass of the port sector times the logarithm of the group's order.",
	Deps: []registry.EntryLike{
		ProbeTranslateDefect,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀t:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"&0 ≤ t",
		},
		Conclusion: "probe_defect(K, p, probe_translate(F, depth_site(t)), F) = " +
			"t * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier)) ∧ " +
			"probe_defect(K, p, F, probe_translate(F, depth_site(t))) = &0",
	},
		"The point of the vertical axis at the height t has the temperature t at every "+
			"slope, so the width in the sector of the segment from the origin to it is t "+
			"times the angular mass, and the width of the segment to its opposite is zero."),
})}

var ProbeAngularAdditivity = probeAngularAdditivityThm{family.Add(registry.ProofEntry{
	Name: "ProbeAngularAdditivity",
	Key:  "prop_b1d30fb747baaa1d",
	Reading: "Cutting the port sector into finitely many pieces splits the length of a " +
		"probe, and the directed defect of two probes, into the sums over the pieces of those " +
		"of the restrictions; so order and equivalence of probes are tested on the pieces.",
	Deps: []registry.EntryLike{
		ProbeRestrictOn,
		ProbeRestrictDefect,
		ProbeTranslateDefect,
		probe_lattice.ProbeBetweenTaps,
		probe_lattice.ProbeTapOn,
		probe_lattice.ProbeLengthIncreasing,
		probe_lattice.ProbeDefectTriangle,
		probe_lattice.ProbeJoinOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A). " +
			"∀c:(num → real). " +
			"∀k:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"sector_cut(I, c, k)",
		},
		Conclusion: "probe_length(K, p, F) = " +
			"Σ_{j<k} probe_length(K, p, probe_restrict(F, sector_piece(c, j))) ∧ " +
			"probe_defect(K, p, G, F) = " +
			"Σ_{j<k} probe_defect(K, p, probe_restrict(G, sector_piece(c, j)), probe_restrict(F, sector_piece(c, j)))",
	},
		"For a cut into two pieces and F below G, show that the increase of length is at least the sum "+
			"of the increases on the pieces: translate a second copy by t times a vector that is colder on "+
			"the first piece and warmer on the second, and go from the join of F with its translate to that "+
			"of G with its translate in two steps; restriction bounds the first step below on the first "+
			"piece and the second on the second, with an error that is a defect between a tap and a far "+
			"translate of a tap and tends to zero with 1/t. Between two taps bounding F and G the increases "+
			"telescope and equality holds for taps, so it holds on every link. Induct on the number of "+
			"pieces; the defect formula is the length formula for the join, which commutes with restriction."),
})}

var ProbeRestrictLattice = probeRestrictLatticeThm{family.Add(registry.ProofEntry{
	Name: "ProbeRestrictLattice",
	Key:  "prop_4ab6b2d2f744f7b4",
	Reading: "Restriction to a sector within the port sector commutes with joins, and carries " +
		"the meet of two probes to a probe that is below and above the meet of their restrictions.",
	Deps: []registry.EntryLike{
		ProbeAngularAdditivity,
		ProbeRestrictDefect,
		probe_lattice.ProbeMeetLattice,
		probe_lattice.ProbeLengthIncreasing,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I J:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"fst(J) < snd(J)",
			"sector_within(J, I)",
		},
		Conclusion: "probe_restrict(probe_join(K, F, G), J) = " +
			"probe_join(K, probe_restrict(F, J), probe_restrict(G, J)) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_restrict(probe_meet(K, F, G), J), " +
			"    probe_meet(K, probe_restrict(F, J), probe_restrict(G, J))) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_meet(K, probe_restrict(F, J), probe_restrict(G, J)), " +
			"    probe_restrict(probe_meet(K, F, G), J))",
	},
		"The join attaches the second probe at the port of the first with fresh seeds, which reads no "+
			"port sector, and the first probe has a port. Restriction is monotone, so the restricted meet "+
			"is below the meet of the restrictions. On a cut of I that has J for a piece, the sums over the "+
			"pieces of the lengths of the two agree, by the valuation identity on I and on each piece and "+
			"the additivity of length; comparable probes of one length are below each other, on every piece."),
})}

var ProbeSpliceDecomposition = probeSpliceDecompositionThm{family.Add(registry.ProofEntry{
	Name: "ProbeSpliceDecomposition",
	Key:  "prop_51a78e5edce6d671",
	Reading: "The splice of probes given on the pieces of a cut is a probe on the whole sector " +
		"whose restriction to each piece is below the given probe; when the upper tap is above " +
		"every given probe on its piece, the restrictions are the given probes up to the order both " +
		"ways, the seed value of the splice is the sum of theirs plus the length of the upper tap, " +
		"and its length is the sum of their lengths. So restriction to the pieces identifies the " +
		"probes on the sector, up to the order both ways, with the families of probes on the pieces.",
	Deps: []registry.EntryLike{
		ProbeAngularAdditivity,
		ProbeRestrictOn,
		probe_lattice.ProbeConstantSupplied,
		probe_lattice.ProbeOrderSupply,
		probe_lattice.ProbeTapOn,
		probe_lattice.ProbeJoinOn,
		probe_lattice.ProbeLengthIncreasing,
		cone_value.ConeValueReindex,
		cone_value.ConeValueProduct,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀c:(num → real). " +
			"∀k:num. " +
			"∀G:(num → cone_probe(A)). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"sector_cut(I, c, k)",
			"∀j:num. j < k ⇒ probe_on(K, ν, X, sector_piece(c, j), G(j))",
			"b ∈ vec_plane",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_splice(K, X, I, b, G, k)) ∧ " +
			"(∀j:num. " +
			"    j < k ⇒ " +
			"    probe_below(K, " +
			"        p, " +
			"        probe_restrict(probe_splice(K, X, I, b, G, k), sector_piece(c, j)), " +
			"        G(j))) ∧ " +
			"((∀j:num. j < k ⇒ probe_below(K, p, G(j), probe_tap(K, X, sector_piece(c, j), b))) ⇒ " +
			"    (∀j:num. " +
			"        j < k ⇒ " +
			"        probe_below(K, " +
			"            p, " +
			"            G(j), " +
			"            probe_restrict(probe_splice(K, X, I, b, G, k), sector_piece(c, j)))) ∧ " +
			"    probe_seed_value(K, p, probe_splice(K, X, I, b, G, k)) = " +
			"    Σ_{j<k} probe_seed_value(K, p, G(j)) + probe_length(K, p, probe_tap(K, X, I, b)) ∧ " +
			"    probe_length(K, p, probe_splice(K, X, I, b, G, k)) = Σ_{j<k} probe_length(K, p, G(j)))",
	},
		"The splice is the transfer construction iterated, each witness with the sector of its piece; "+
			"the witnesses and the remainder determine the port, so the symmetries act. On an argument of "+
			"the type of one piece at which that piece's probe is supplied, take the argument itself for "+
			"that witness and the identity for the others: the remaining readings are at constants, which "+
			"gives the first comparison. Replacing the port by its product with the witnesses is a "+
			"triangular change of variables that separates the context into a product, so the cone value of "+
			"the splice is the sum of those of the given probes plus the length of the tap. At the identity "+
			"of the port, taps of all the witnesses at b give the tap of the remainder by an integral map, "+
			"which bounds the seed value above by the sum of the seed values and the tap length once the "+
			"tap is above each probe on its piece. The resulting lower bound for the length meets the upper "+
			"bound from the first comparison and the additivity of length, so equality holds on every piece."),
})}

var ProbeMaskFormulas = probeMaskFormulasThm{family.Add(registry.ProofEntry{
	Name: "ProbeMaskFormulas",
	Key:  "prop_11da5d786e79c7a4",
	Reading: "A mask is a probe on the whole sector. Its length is the sum over the pieces of " +
		"the width of the piece's site in the piece, times the logarithm of the group's order, and " +
		"the directed defect of one mask given another on the same cut is the sum over the pieces " +
		"of the increase of that width when the second site is adjoined, times the same logarithm.",
	Deps: []registry.EntryLike{
		ProbeSpliceDecomposition,
		ProbeAngularAdditivity,
		probe_lattice.ProbeTapOn,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbeDefectTriangle,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀c:(num → real). " +
			"∀k:num. " +
			"∀a g:(num → num → real). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"sector_cut(I, c, k)",
			"b ∈ vec_plane",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    a(j) ∈ vec_plane ∧ " +
				"    g(j) ∈ vec_plane ∧ " +
				"    (λn:num. a(j, n) - b(n)) ∈ sector_rear_cone(sector_piece(c, j)) ∧ " +
				"    (λn:num. g(j, n) - b(n)) ∈ sector_rear_cone(sector_piece(c, j))",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_mask(K, X, I, c, a, b, k)) ∧ " +
			"probe_length(K, p, probe_mask(K, X, I, c, a, b, k)) = " +
			"(Σ_{j<k} sector_width(sector_piece(c, j), {a(j)})) * log(&card(X.carrier)) ∧ " +
			"probe_defect(K, p, probe_mask(K, X, I, c, g, b, k), probe_mask(K, X, I, c, a, b, k)) = " +
			"(Σ_{j<k} (sector_width(sector_piece(c, j), {a(j), g(j)}) - sector_width(sector_piece(c, j), {a(j)}))) * " +
			"log(&card(X.carrier))",
	},
		"A site that is no warmer than b across a piece has its tap below the tap at b on "+
			"that piece, so the mask is a splice whose restriction to each piece is the tap of "+
			"that piece up to the order both ways. The length is the sum of the tap lengths. "+
			"The defect is the sum over the pieces of the defects of the restrictions, which "+
			"the triangle inequality identifies with the defects of the taps."),
})}

var ProbeMaskLattice = probeMaskLatticeThm{family.Add(registry.ProofEntry{
	Name: "ProbeMaskLattice",
	Key:  "prop_b5999537f5805882",
	Reading: "For two masks on one cut whose sites are comparable in " +
		"temperature across each piece, the join is the mask of the warmer sites " +
		"and the meet the mask of the colder sites, up to the order both ways.",
	Deps: []registry.EntryLike{
		ProbeMaskFormulas,
		ProbeAngularAdditivity,
		ProbeRestrictLattice,
		ProbeSpliceDecomposition,
		probe_lattice.ProbeMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀c:(num → real). " +
			"∀k:num. " +
			"∀a g hi lo:(num → num → real). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"sector_cut(I, c, k)",
			"b ∈ vec_plane",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    a(j) ∈ vec_plane ∧ " +
				"    g(j) ∈ vec_plane ∧ " +
				"    (λn:num. a(j, n) - b(n)) ∈ sector_rear_cone(sector_piece(c, j)) ∧ " +
				"    (λn:num. g(j, n) - b(n)) ∈ sector_rear_cone(sector_piece(c, j))",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    ((λn:num. a(j, n) - g(j, n)) ∈ sector_rear_cone(sector_piece(c, j)) ∧ " +
				"        hi(j) = g(j) ∧ " +
				"        lo(j) = a(j)) ∨ " +
				"    ((λn:num. g(j, n) - a(j, n)) ∈ sector_rear_cone(sector_piece(c, j)) ∧ " +
				"        hi(j) = a(j) ∧ " +
				"        lo(j) = g(j))",
		},
		Conclusion: "probe_below(K, " +
			"    p, " +
			"    probe_join(K, probe_mask(K, X, I, c, a, b, k), probe_mask(K, X, I, c, g, b, k)), " +
			"    probe_mask(K, X, I, c, hi, b, k)) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_mask(K, X, I, c, hi, b, k), " +
			"    probe_join(K, probe_mask(K, X, I, c, a, b, k), probe_mask(K, X, I, c, g, b, k))) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_meet(K, probe_mask(K, X, I, c, a, b, k), probe_mask(K, X, I, c, g, b, k)), " +
			"    probe_mask(K, X, I, c, lo, b, k)) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_mask(K, X, I, c, lo, b, k), " +
			"    probe_meet(K, probe_mask(K, X, I, c, a, b, k), probe_mask(K, X, I, c, g, b, k)))",
	},
		"Order is tested on the pieces, and restriction commutes with joins and with meets up to the "+
			"order. On a piece the two masks restrict to two taps of which one is below the other, so "+
			"their join is the warmer tap and their meet the colder one. A cut refined at the crossings of "+
			"two temperature functions that are affine on each piece makes them comparable on every piece."),
})}

var ProbeMaskTapped = probeMaskTappedThm{family.Add(registry.ProofEntry{
	Name: "ProbeMaskTapped",
	Key:  "prop_39f4542cb9acffdc",
	Reading: "A context in which a value of the sector's type is tapped at the " +
		"sites of a finite nonempty set supplies every mask whose temperature, at " +
		"each slope, is at most the greatest temperature of those sites.",
	Deps: []registry.EntryLike{
		ProbeMaskFormulas,
		ProbeAngularAdditivity,
		probe_lattice.ProbeJoinSupply,
		probe_lattice.ProbeOrderSupply,
		cone_value.ConeLabelValue,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀c:(num → real). " +
			"∀k:num. " +
			"∀a:(num → num → real). " +
			"∀b:(num → real). " +
			"∀Z:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"sector_cut(I, c, k)",
			"probe_argument(C, X, I, f)",
			"finite(Z)",
			"Z ≠ ∅",
			"Z ⊆ vec_plane",
			"∀z:(num → real). z ∈ Z ⇒ probe_supplied(K, ν, p, C, probe_tap(K, X, I, z), f)",
			"b ∈ vec_plane",
			"∀j:num. " +
				"    j < k ⇒ a(j) ∈ vec_plane ∧ (λn:num. a(j, n) - b(n)) ∈ sector_rear_cone(sector_piece(c, j))",
			"∀j:num. ∀s:real. " +
				"    j < k ∧ c(j) ≤ s ∧ s ≤ c(suc(j)) ⇒ " +
				"    ∃z:(num → real). z ∈ Z ∧ s * a(j, 0) + a(j, 1) ≤ s * z(0) + z(1)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, probe_mask(K, X, I, c, a, b, k), f)",
	},
		"The context supplies the join of the taps at the sites of Z. On each piece the mask "+
			"restricts to the tap at its site, and adjoining that tap to the taps at Z, restricted "+
			"to the piece, does not increase the width in the piece, because the greatest "+
			"temperature is unchanged; so the mask is below the join on every piece, hence below it."),
})}

var ProbeMaskHomomorphism = probeMaskHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ProbeMaskHomomorphism",
	Key:  "prop_4173f135c01d5046",
	Reading: "A mask supplied on a value is supplied, with the same sites, on the image of " +
		"the value under every homomorphism to a finite abelian group; and a mask supplied on " +
		"the images under finitely many homomorphisms that are jointly injective is supplied " +
		"on the value. So a mask on a tuple is the list of the masks on its coordinates.",
	Deps: []registry.EntryLike{
		ProbeMaskFormulas,
		ProbeAngularAdditivity,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbePullReading,
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbeLowTapSupplied,
		probe_lattice.ProbeOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀c:(num → real). " +
			"∀k:num. " +
			"∀a:(num → num → real). " +
			"∀b:(num → real). " +
			"∀Y:(num → group_ops(num)). " +
			"∀α:(num → num → num). " +
			"∀r:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"sector_cut(I, c, k)",
			"probe_argument(C, X, I, f)",
			"b ∈ vec_plane",
			"∀j:num. " +
				"    j < k ⇒ a(j) ∈ vec_plane ∧ (λn:num. a(j, n) - b(n)) ∈ sector_rear_cone(sector_piece(c, j))",
			"∀m:num. m < r ⇒ abelian_group_on(Y(m)) ∧ finite(Y(m).carrier) ∧ group_homomorphism(X, Y(m), α(m))",
		},
		Conclusion: "(probe_supplied(K, ν, p, C, probe_mask(K, X, I, c, a, b, k), f) ⇒ " +
			"    (∀m:num. " +
			"        m < r ⇒ " +
			"        probe_supplied(K, " +
			"            ν, " +
			"            p, " +
			"            C, " +
			"            probe_mask(K, Y(m), I, c, a, b, k), " +
			"            λx:(num → num). α(m, f(x))))) ∧ " +
			"(0 < r ∧ " +
			"    (∀x y:num. x ∈ X.carrier ∧ y ∈ X.carrier ∧ (∀m:num. m < r ⇒ α(m, x) = α(m, y)) ⇒ x = y) ∧ " +
			"    (∀m:num. " +
			"        m < r ⇒ " +
			"        probe_supplied(K, " +
			"            ν, " +
			"            p, " +
			"            C, " +
			"            probe_mask(K, Y(m), I, c, a, b, k), " +
			"            λx:(num → num). α(m, f(x)))) ⇒ " +
			"    probe_supplied(K, ν, p, C, probe_mask(K, X, I, c, a, b, k), f))",
	},
		"Take a scalar floor below the mask at which the value is tapped. The pull of the "+
			"mask on each target group along its homomorphism, at that floor, is below the mask "+
			"on X, and the join of the pulls is the mask on X when the homomorphisms are jointly "+
			"injective: both are tested on the pieces, where the mask is one tap, the images are "+
			"computed from the argument at the tap's site and a jointly injective tuple of images "+
			"determines it. On a value tapped at the floor a pull reads as the probe at the image."),
})}

var UltraClassOrder = ultraClassOrderThm{family.Add(registry.ProofEntry{
	Name: "UltraClassOrder",
	Key:  "prop_a019217f39cd7b9a",
	Reading: "Along an ultrafilter the classes of real sequences are totally ordered: " +
		"of two sequences one is below the other, two sequences have one class exactly " +
		"when each is below the other, and the order is transitive and is kept by adding " +
		"a sequence and by multiplying by a fixed real number that is at least zero.",
	Deps: []registry.EntryLike{
		ultrafilter.UltraFiniteMeet,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real). ∀t:real.",
		Hypotheses: []string{
			"ultra_on(U)",
		},
		Conclusion: "(ultra_below(U, a, b) ∨ ultra_below(U, b, a)) ∧ " +
			"(ultra_equal(U, a, b) ⇔ ultra_below(U, a, b) ∧ ultra_below(U, b, a)) ∧ " +
			"(ultra_below(U, a, b) ∧ ultra_below(U, b, c) ⇒ ultra_below(U, a, c)) ∧ " +
			"(ultra_below(U, a, b) ⇒ ultra_below(U, λi:D. a(i) + c(i), λi:D. b(i) + c(i))) ∧ " +
			"(&0 ≤ t ∧ ultra_below(U, a, b) ⇒ ultra_below(U, λi:D. t * a(i), λi:D. t * b(i)))",
	},
		"The set of indices at which a is at most b, or its complement, is large, which "+
			"gives one of the two comparisons. The other clauses intersect two large sets "+
			"at half the tolerance, or scale the tolerance; the whole index set is large."),
})}

var UltraClassBounded = ultraClassBoundedThm{family.Add(registry.ProofEntry{
	Name: "UltraClassBounded",
	Key:  "prop_2c19f0c2ee6c9f40",
	Reading: "A real sequence that lies between two real numbers on a large set has the class " +
		"of a constant, its limit along the ultrafilter, which lies between the same numbers.",
	Deps: []registry.EntryLike{
		ultrafilter.CompactLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). ∀a:(D → real). ∀lo hi:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | lo ≤ a(i) ∧ a(i) ≤ hi} ∈ U",
		},
		Conclusion: "∃l:real. lo ≤ l ∧ l ≤ hi ∧ ultra_equal(U, a, λi:D. l)",
	},
		"Replace the sequence off the large set by lo; the closed interval is compact "+
			"and Hausdorff, so the sequence has a limit along the ultrafilter in it, and "+
			"every open interval about the limit holds the sequence on a large set."),
})}

var ProbeLimitPointwiseSupplied = probeLimitPointwiseSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPointwiseSupplied",
	Key:  "prop_20853c2e1090bed3",
	Reading: "A reading that the contexts supply at each index of a large set is " +
		"supplied in the limit. The converse fails: the tap at height zero supplies in the " +
		"limit, on its own port, the taps at heights tending to zero, each at a positive cost.",
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | probe_supplied(K(i), ν(i), p(i), C(i), F(i), f(i))} ∈ U",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, F, f)",
	},
		"For a sequence of extensions, the cost is zero at every index at "+
			"which the context is extended and supplies the reading, a large set."),
})}

var ProbeLimitSupplyUniform = probeLimitSupplyUniformThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSupplyUniform",
	Key:  "prop_85c210399f8bb9a6",
	Reading: "Supply in the limit is a uniform estimate: for every " +
		"positive tolerance, on a large set of indices the cost of the reading " +
		"is below the tolerance in every extension of the context at that index.",
	Deps: []registry.EntryLike{
		probe_lattice.ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, F, f) ⇔ " +
			"(∀e:real. " +
			"    &0 < e ⇒ " +
			"    {i:D | " +
			"        ∀E:cone_context(A). ∀u:(num → num). " +
			"            cone_extension(K(i), ν(i), C(i), E, u) ⇒ " +
			"            probe_cost(K(i), " +
			"                p(i), " +
			"                E, " +
			"                F(i), " +
			"                λx:(num → num). f(i, cone_assignment_pull(C(i).arity, u, x))) < " +
			"            e} ∈ " +
			"    U)",
	},
		"If the estimate failed for some tolerance, the indices at which some extension violates it "+
			"would form a large set; choosing one violating extension at each gives a sequence of "+
			"extensions along which the cost does not tend to zero. Conversely a sequence of extensions "+
			"is an extension on a large set, where the cost is at least zero and below the tolerance."),
})}

var ProbeLimitSupplyExtension = probeLimitSupplyExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSupplyExtension",
	Key:  "prop_8b841f63389dbdf",
	Reading: "Supply in the limit persists in extensions: contexts that extend, on " +
		"a large set, contexts supplying a reading supply it at the value read in the " +
		"extension. So finitely many supplies are used together in any common extension.",
	Deps: []registry.EntryLike{
		cone_value.ConeExtensionCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
			"probe_limit_extension(U, K, ν, C, E, u)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, E, F, probe_limit_carry(C, u, f))",
	},
		"A sequence of extensions of the extensions is a sequence of extensions of the "+
			"original contexts along the composite renumberings, and the value read twice is the "+
			"value read along the composite, the first renumbering sending variables to variables."),
})}

var ProbeLimitCutRule = probeLimitCutRuleThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitCutRule",
	Key:  "prop_b766bd0c541d4c0c",
	Reading: "The cut rule holds in the limit: if the contexts supply F(f), and with F(f) attached " +
		"supply G(g) for a value g of the original contexts, then the original contexts supply G(g).",
	Deps: []registry.EntryLike{
		probe_lattice.ProbeCostNonneg,
		probe_lattice.ProbeListCostOrder,
		probe_lattice.ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I J:(D → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀F G:(D → cone_probe(A)). " +
			"∀f g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, Y, J, G)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_argument(U, C, Y, J, g)",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
			"probe_limit_supplied(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    λi:D. probe_attach(K(i), C(i), F(i), f(i)), " +
				"    G, " +
				"    probe_limit_carry(C, λi:D. λj:num. j, g))",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, G, g)",
	},
		"In a sequence of extensions attach the two readings in both orders: the joint "+
			"cost is the same. In the first order both costs tend to zero, the extension "+
			"with F(f) attached extending the contexts with F(f) attached; in the other "+
			"order the two costs are at least zero, so the cost of G(g) tends to zero."),
})}

var ProbeLimitSuppliedShift = probeLimitSuppliedShiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSuppliedShift",
	Key:  "prop_4bc9065b88419c05",
	Reading: "Where F(f) is supplied in the limit, the costs of F at an argument " +
		"g and at the product of g and f have one class; so the arguments at which " +
		"the contexts supply a probe in the limit are closed under quotients.",
	Deps: []registry.EntryLike{
		ProbeLimitSupplyExtension,
		probe_lattice.ProbeOccurrenceShift,
		probe_lattice.ProbeCostInverse,
		probe_lattice.ProbeAttachExtension,
		probe_lattice.ProbeListCostOrder,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_argument(U, C, X, I, g)",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
		},
		Conclusion: "ultra_equal(U, " +
			"    λi:D. probe_cost(K(i), p(i), C(i), F(i), λx:(num → num). X(i).mul(g(i, x), f(i, x))), " +
			"    λi:D. probe_cost(K(i), p(i), C(i), F(i), g(i))) ∧ " +
			"(probe_limit_supplied(U, K, ν, p, C, F, g) ⇒ " +
			"    probe_limit_supplied(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C, " +
			"        F, " +
			"        λi:D. λx:(num → num). X(i).mul(f(i, x), X(i).inv(g(i, x)))))",
	},
		"Attach F(f). There it occurs, and the shear gives the two costs equal at every index. Attaching "+
			"F(f) last instead costs nothing in the limit in either comparison, and the joint costs do not "+
			"depend on the order, so the two costs in the original contexts have one class. Apply this in "+
			"every sequence of extensions, with the invariance of the cost under inversion, for the quotient."),
})}

var ProbeLimitDefectBound = probeLimitDefectBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitDefectBound",
	Key:  "prop_cb7e6b9352dacfbf",
	Reading: "In contexts that supply F(f) in the limit, the cost " +
		"of G(f) is at most the directed defect of G given F, as classes.",
	Deps: []registry.EntryLike{
		probe_lattice.ProbeReplaceBound,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀F G:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, X, I, G)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
		},
		Conclusion: "ultra_below(U, " +
			"    λi:D. probe_cost(K(i), p(i), C(i), G(i), f(i)), " +
			"    λi:D. probe_defect(K(i), p(i), G(i), F(i)))",
	},
		"At each index the cost of G(f) is at most the cost of F(f) plus the "+
			"defect, and the cost of F(f) in the contexts themselves tends to zero."),
})}

var ProbeLimitOrderSupply = probeLimitOrderSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitOrderSupply",
	Key:  "prop_52c80dd127d9dd1b",
	Reading: "G is below F in the order of the limit exactly when all contexts of " +
		"the system that supply F in the limit at an admissible argument supply G at it.",
	Deps: []registry.EntryLike{
		ProbeLimitDefectBound,
		ProbeLimitSupplyExtension,
		ProbeLimitPointwiseSupplied,
		probe_lattice.ProbeDefectAttained,
		probe_lattice.ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F G:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, X, I, G)",
		},
		Conclusion: "probe_limit_below(U, K, p, G, F) ⇔ " +
			"(∀C:(D → cone_context(A)). ∀f:(D → (num → num) → num). " +
			"    probe_limit_context(U, K, ν, C) ∧ " +
			"    probe_limit_argument(U, C, X, I, f) ∧ " +
			"    probe_limit_supplied(U, K, ν, p, C, F, f) ⇒ " +
			"    probe_limit_supplied(U, K, ν, p, C, G, f))",
	},
		"Supply of F persists in every sequence of extensions, where the defect bound "+
			"and the nonnegativity of costs make the cost of G tend to zero. Conversely "+
			"the contexts of F supply F at the port at every index, so they supply G "+
			"there in the limit, and the cost of G at the port of F is the defect."),
})}

var ProbeLimitJoinSupply = probeLimitJoinSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitJoinSupply",
	Key:  "prop_e2e8ad01dcb503e6",
	Reading: "Contexts supply the join of two probes at an " +
		"argument in the limit exactly when they supply both.",
	Deps: []registry.EntryLike{
		ProbeLimitOrderSupply,
		ProbeLimitSupplyExtension,
		probe_lattice.ProbeJoinOn,
		probe_lattice.ProbeJoinSupply,
		probe_lattice.ProbeOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀F G:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, X, I, G)",
			"probe_limit_argument(U, C, X, I, f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, λi:D. probe_join(K(i), F(i), G(i)), f) ⇔ " +
			"probe_limit_supplied(U, K, ν, p, C, F, f) ∧ probe_limit_supplied(U, K, ν, p, C, G, f)",
	},
		"Each probe is below the join at every index. Conversely the reading of the join is the two "+
			"readings attached in turn, its seed value the sum of theirs, so its cost in an extension is "+
			"the cost of the first plus the cost of the second in the extension with the first attached."),
})}

var ProbeLimitMeetLattice = probeLimitMeetLatticeThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitMeetLattice",
	Key:  "prop_44ea7e0b8a10578a",
	Reading: "The lattice of probes passes to the order of the limit: the meet " +
		"is above every probe below both; for G below F the difference of the " +
		"lengths has the class of the defect of F given G, so comparable probes of " +
		"one length are below each other; and the modular law holds for F below H.",
	Deps: []registry.EntryLike{
		ProbeLimitOrderSupply,
		ProbeLimitCutRule,
		ProbeLimitSuppliedShift,
		ProbeLimitJoinSupply,
		probe_lattice.ProbeTransferAttached,
		probe_lattice.ProbeMeetLattice,
		probe_lattice.ProbeContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F G H:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, X, I, G)",
			"probe_limit_on(U, K, ν, X, I, H)",
		},
		Conclusion: "(probe_limit_below(U, K, p, H, F) ∧ probe_limit_below(U, K, p, H, G) ⇒ " +
			"    probe_limit_below(U, K, p, H, λi:D. probe_meet(K(i), F(i), G(i)))) ∧ " +
			"(probe_limit_below(U, K, p, G, F) ⇒ " +
			"    ultra_equal(U, " +
			"        λi:D. probe_length(K(i), p(i), F(i)) - probe_length(K(i), p(i), G(i)), " +
			"        λi:D. probe_defect(K(i), p(i), F(i), G(i)))) ∧ " +
			"(probe_limit_below(U, K, p, F, H) ⇒ " +
			"    probe_limit_below(U, " +
			"        K, " +
			"        p, " +
			"        λi:D. probe_join(K(i), F(i), probe_meet(K(i), G(i), H(i))), " +
			"        λi:D. probe_meet(K(i), probe_join(K(i), F(i), G(i)), H(i))) ∧ " +
			"    probe_limit_below(U, " +
			"        K, " +
			"        p, " +
			"        λi:D. probe_meet(K(i), probe_join(K(i), F(i), G(i)), H(i)), " +
			"        λi:D. probe_join(K(i), F(i), probe_meet(K(i), G(i), H(i)))))",
	},
		"With the meet attached at an argument, its witness is read by F and the quotient by G at every "+
			"index, so both are read by H in the limit, and so is the argument, by the subgroup of supplied "+
			"arguments; cut removes the attachment. At every index the difference of the lengths is the "+
			"difference of the two defects. For the modular law one comparison follows from the bounds of "+
			"join and meet, and the two sides have lengths of one class by the valuation identity."),
})}

var ProbeLimitPullReading = probeLimitPullReadingThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullReading",
	Key:  "prop_322d80de44b4a76d",
	Reading: "On an argument tapped at the floor in the limit, the " +
		"pull of a probe along homomorphisms and the probe at the image " +
		"of the argument have costs of one class and are supplied together.",
	Deps: []registry.EntryLike{
		ProbeLimitSupplyExtension,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbeListCostOrder,
		probe_lattice.ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀a:(D → num → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), α(i)) ∧ " +
				"    a(i) ∈ vec_plane} ∈ " +
				"U",
			"probe_limit_on(U, K, ν, Y, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), a(i)), f)",
		},
		Conclusion: "ultra_equal(U, " +
			"    λi:D. probe_cost(K(i), p(i), C(i), probe_pull(K(i), α(i), X(i), a(i), F(i)), f(i)), " +
			"    λi:D. probe_cost(K(i), p(i), C(i), F(i), λx:(num → num). α(i, f(i, x)))) ∧ " +
			"(probe_limit_supplied(U, K, ν, p, C, λi:D. probe_pull(K(i), α(i), X(i), a(i), F(i)), f) ⇔ " +
			"    probe_limit_supplied(U, K, ν, p, C, F, λi:D. λx:(num → num). α(i, f(i, x))))",
	},
		"At every index the reading of the pull is the tap of the argument at the floor and "+
			"the probe at the image attached together, with the seed value of the probe. Attached "+
			"in either order, the tap costs nothing in the limit, so the joint cost has the class "+
			"of the cost of the probe at the image. The same holds in every sequence of extensions."),
})}

var ProbeLimitTransferGreatest = probeLimitTransferGreatestThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTransferGreatest",
	Key:  "prop_1a06512f73d57728",
	Reading: "In the order of the limit the transfer of B under homomorphisms " +
		"with upper bound F is above every probe that is above the floor, below F " +
		"and whose pull is below B, also when these comparisons fail at every index.",
	Deps: []registry.EntryLike{
		ProbeLimitOrderSupply,
		ProbeLimitPullReading,
		ProbeLimitSuppliedShift,
		ProbeLimitCutRule,
		probe_lattice.ProbeTransferAttached,
		probe_lattice.ProbeTransferOn,
		probe_lattice.ProbePullOn,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀a:(D → num → real). " +
			"∀B F G:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | group_homomorphism(X(i), Y(i), α(i)) ∧ a(i) ∈ vec_plane} ∈ U",
			"probe_limit_on(U, K, ν, X, I, B)",
			"probe_limit_on(U, K, ν, Y, I, F)",
			"probe_limit_on(U, K, ν, Y, I, G)",
			"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), Y(i), I(i), a(i)), G)",
			"probe_limit_below(U, K, p, G, F)",
			"probe_limit_below(U, K, p, λi:D. probe_pull(K(i), α(i), X(i), a(i), G(i)), B)",
		},
		Conclusion: "probe_limit_below(U, K, p, G, λi:D. probe_transfer(K(i), α(i), B(i), F(i)))",
	},
		"In contexts that supply the transfer at an argument, attach it: at every index "+
			"the witness is read by B and the quotient of the argument by the witness's image "+
			"is read by F. The pull of G is then supplied at the witness in the limit, and "+
			"the witness is tapped at the floor because the tap is below every pull, so G is "+
			"supplied at the image of the witness; G is supplied at the quotient because it "+
			"is below F. Hence G is supplied at the argument, and cut removes the attachment."),
})}

var ProbeLimitAngular = probeLimitAngularThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitAngular",
	Key:  "prop_40d4372bd3acca54",
	Reading: "For cuts of the port sectors into a fixed number of " +
		"pieces, the pieces detect the order of the limit: G is below F " +
		"exactly when each restriction of G is below the restriction of F.",
	Deps: []registry.EntryLike{
		ProbeAngularAdditivity,
		ProbeRestrictOn,
		probe_lattice.ProbeDefectAttained,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀c:(D → num → real). " +
			"∀k:num. " +
			"∀F G:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, X, I, G)",
			"{i:D | sector_cut(I(i), c(i), k)} ∈ U",
		},
		Conclusion: "probe_limit_below(U, K, p, G, F) ⇔ " +
			"(∀j:num. " +
			"    j < k ⇒ " +
			"    probe_limit_below(U, " +
			"        K, " +
			"        p, " +
			"        λi:D. probe_restrict(G(i), sector_piece(c(i), j)), " +
			"        λi:D. probe_restrict(F(i), sector_piece(c(i), j))))",
	},
		"At every index the defect is the sum of the defects of the "+
			"restrictions, each at least zero, and a sum of a fixed number of "+
			"sequences that are at least zero tends to zero exactly when each does."),
})}

var ProbeLimitSplice = probeLimitSpliceThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSplice",
	Key:  "prop_3d799f3a24122122",
	Reading: "When the upper taps are above the given probes on their pieces only in the " +
		"order of the limit, the splices still restrict to the given probes up to that order, " +
		"their seed values have the class of the sum of the given seed values plus the length " +
		"of the upper tap, and their lengths the class of the sum of the given lengths.",
	Deps: []registry.EntryLike{
		ProbeSpliceDecomposition,
		ProbeAngularAdditivity,
		ProbeLimitMeetLattice,
		probe_lattice.ProbeJoinOn,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀c:(D → num → real). " +
			"∀k:num. " +
			"∀G:(D → num → cone_probe(A)). " +
			"∀b:(D → num → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    sector_cut(I(i), c(i), k) ∧ " +
				"    b(i) ∈ vec_plane ∧ " +
				"    (∀j:num. j < k ⇒ probe_on(K(i), ν(i), X(i), sector_piece(c(i), j), G(i, j)))} ∈ " +
				"U",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_limit_below(U, " +
				"        K, " +
				"        p, " +
				"        λi:D. G(i, j), " +
				"        λi:D. probe_tap(K(i), X(i), sector_piece(c(i), j), b(i)))",
		},
		Conclusion: "(∀j:num. " +
			"    j < k ⇒ " +
			"    probe_limit_below(U, " +
			"        K, " +
			"        p, " +
			"        λi:D. G(i, j), " +
			"        λi:D. " +
			"            probe_restrict(probe_splice(K(i), X(i), I(i), b(i), G(i), k), " +
			"                sector_piece(c(i), j)))) ∧ " +
			"ultra_equal(U, " +
			"    λi:D. probe_seed_value(K(i), p(i), probe_splice(K(i), X(i), I(i), b(i), G(i), k)), " +
			"    λi:D. " +
			"        Σ_{j<k} probe_seed_value(K(i), p(i), G(i, j)) + " +
			"        probe_length(K(i), p(i), probe_tap(K(i), X(i), I(i), b(i)))) ∧ " +
			"ultra_equal(U, " +
			"    λi:D. probe_length(K(i), p(i), probe_splice(K(i), X(i), I(i), b(i), G(i), k)), " +
			"    λi:D. Σ_{j<k} probe_length(K(i), p(i), G(i, j)))",
	},
		"The cone value of the splice and the lower bound for its seed value hold at every "+
			"index. The upper bound for the seed value uses only that the join of each given "+
			"probe with the tap has the length of the tap on the piece, which holds as classes. "+
			"The lengths then have the class of the sum, and the restrictions, below the given "+
			"probes at every index, are above them in the limit because a fixed number of "+
			"defects that are at least zero and whose sum tends to zero each tend to zero."),
})}

var ProbeLimitAcrossExists = probeLimitAcrossExistsThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitAcrossExists",
	Key:  "prop_1bd7368b1b15ab8f",
	Reading: "Every probe of a limit system on a sector J within a fixed sector I can be " +
		"read across J: some probe on I restricts to it on J and to the tap at a given site on " +
		"every sector of I that meets J in at most an end, up to the order of the limit both ways.",
	Deps: []registry.EntryLike{
		ProbeSpliceDecomposition,
		ProbeRestrictDefect,
		probe_lattice.ProbeBetweenTaps,
		probe_lattice.ProbeTapOn,
		probe_lattice.ProbeTapDefect,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(J) < snd(J)",
			"sector_within(J, I)",
			"a ∈ vec_plane",
			"probe_limit_on(U, K, ν, X, λi:D. J, F)",
		},
		Conclusion: "∃G:(D → cone_probe(A)). probe_limit_across(U, K, ν, p, X, I, J, a, F, G)",
	},
		"At each index cut I at the ends of J, omitting an end that is an end of I, and "+
			"splice the probe on J with the tap at a on the other pieces, under an upper tap high "+
			"enough for the probe and for a, which may depend on the index. The restrictions to "+
			"the pieces are the given probes at every index, and a sector that meets J in at most "+
			"an end lies in one of the other pieces, where restriction keeps the two comparisons."),
})}

var ProbeLimitComplete = probeLimitCompleteThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitComplete",
	Key:  "prop_86a3385ef2069917",
	Reading: "The probes of a limit system on given groups and sectors are complete for " +
		"the distance that is the limit along the ultrafilter of the sum of the two directed " +
		"defects: a sequence of them that is Cauchy converges to a sequence of actual probes.",
	Deps: []registry.EntryLike{
		UltraClassOrder,
		probe_lattice.ProbeDefectTriangle,
		probe_lattice.ProbeDefectAttained,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀Φ:(num → D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀j:num. probe_limit_on(U, K, ν, X, I, Φ(j))",
			"∀e:real. " +
				"    &0 < e ⇒ " +
				"    ∃N:num. ∀j k:num. " +
				"        N ≤ j ∧ N ≤ k ⇒ " +
				"        ultra_below(U, " +
				"            λi:D. " +
				"                probe_defect(K(i), p(i), Φ(j, i), Φ(k, i)) + " +
				"                probe_defect(K(i), p(i), Φ(k, i), Φ(j, i)), " +
				"            λi:D. e)",
		},
		Conclusion: "∃F:(D → cone_probe(A)). " +
			"    probe_limit_on(U, K, ν, X, I, F) ∧ " +
			"    (∀e:real. " +
			"        &0 < e ⇒ " +
			"        ∃N:num. ∀j:num. " +
			"            N ≤ j ⇒ " +
			"            ultra_below(U, " +
			"                λi:D. " +
			"                    probe_defect(K(i), p(i), Φ(j, i), F(i)) + " +
			"                    probe_defect(K(i), p(i), F(i), Φ(j, i)), " +
			"                λi:D. e))",
	},
		"Pass to a subsequence whose consecutive distances are below 2^(-j). Let E(n) be the "+
			"indices at which the sequence tending to infinity along the ultrafilter is at least n, "+
			"the first n + 1 terms are probes and the first n consecutive distances hold for the "+
			"defects at that index: these sets are large, decrease and have empty intersection. At "+
			"an index take the term numbered by the last n with the index in E(n). On E(j) its "+
			"distance from the j-th term is at most a tail of the geometric series by the triangle "+
			"inequality, so the subsequence converges to it, and with it the Cauchy sequence."),
})}

var ProbeLimitClosed = probeLimitClosedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitClosed",
	Key:  "prop_93dc3be077e2203d",
	Reading: "Order and supply are closed for the distance of probes: limits of " +
		"probes that are below one another are below one another, and a limit of " +
		"probes supplied at one value in one sequence of contexts is supplied at it.",
	Deps: []registry.EntryLike{
		ProbeLimitSupplyExtension,
		probe_lattice.ProbeDefectTriangle,
		probe_lattice.ProbeReplaceBound,
		probe_lattice.ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀Φ Γ:(num → D → cone_probe(A)). " +
			"∀F G:(D → cone_probe(A)). " +
			"∀C:(D → cone_context(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀j:num. probe_limit_on(U, K, ν, X, I, Φ(j)) ∧ probe_limit_on(U, K, ν, X, I, Γ(j))",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_on(U, K, ν, X, I, G)",
			"∀e:real. " +
				"    &0 < e ⇒ " +
				"    ∃N:num. ∀j:num. " +
				"        N ≤ j ⇒ " +
				"        ultra_below(U, " +
				"            λi:D. " +
				"                probe_defect(K(i), p(i), Φ(j, i), F(i)) + " +
				"                probe_defect(K(i), p(i), F(i), Φ(j, i)), " +
				"            λi:D. e)",
			"∀e:real. " +
				"    &0 < e ⇒ " +
				"    ∃N:num. ∀j:num. " +
				"        N ≤ j ⇒ " +
				"        ultra_below(U, " +
				"            λi:D. " +
				"                probe_defect(K(i), p(i), Γ(j, i), G(i)) + " +
				"                probe_defect(K(i), p(i), G(i), Γ(j, i)), " +
				"            λi:D. e)",
		},
		Conclusion: "((∀j:num. probe_limit_below(U, K, p, Φ(j), Γ(j))) ⇒ " +
			"    probe_limit_below(U, K, p, F, G)) ∧ " +
			"(probe_limit_context(U, K, ν, C) ∧ " +
			"    probe_limit_argument(U, C, X, I, f) ∧ " +
			"    (∀j:num. probe_limit_supplied(U, K, ν, p, C, Φ(j), f)) ⇒ " +
			"    probe_limit_supplied(U, K, ν, p, C, F, f))",
	},
		"The defect of F given G is at most the defect of F given a term, of the term given "+
			"its partner and of the partner given G, by the triangle inequality at every index. "+
			"In a sequence of extensions the costs of F and of a term at the value differ by at "+
			"most the greater of the two defects between them, and costs are at least zero."),
})}

var UltraIterateOn = ultraIterateOnThm{family.Add(registry.ProofEntry{
	Name: "UltraIterateOn",
	Key:  "prop_ebd363c47ba5bb6e",
	Reading: "The iterated ultrafilter of an outer ultrafilter and inner ultrafilters, " +
		"given on a large set of outer indices, is an ultrafilter on the pairs.",
	Build: family.Card(Statement{
		Binders: "∀V:set(set(B)). ∀W:(B → set(set(D))).",
		Hypotheses: []string{
			"ultra_on(V)",
			"{b:B | ultra_on(W(b))} ∈ V",
		},
		Conclusion: "ultra_on(ultra_iterate(V, W))",
	},
		"The inner indices of an intersection, of a larger set and of a complement of a set of pairs "+
			"are the intersection, a larger set and the complement of its inner indices, so each clause "+
			"holds at the outer indices of a large set on which the inner ultrafilters are ultrafilters."),
})}

var UltraIterateClass = ultraIterateClassThm{family.Add(registry.ProofEntry{
	Name: "UltraIterateClass",
	Key:  "prop_c5b14af667d36c3c",
	Reading: "An inequality of classes along the inner ultrafilters passes to the " +
		"iterated ultrafilter when its error is uniform in the outer index: if for every " +
		"positive tolerance, chosen before the outer index, the inner inequality holds up " +
		"to the tolerance on a large set of outer indices, the inequality holds along the " +
		"iterated ultrafilter. This covers an inner inequality on a large set of outer " +
		"indices and one with real errors tending to zero along the outer ultrafilter.",
	Build: family.Card(Statement{
		Binders: "∀V:set(set(B)). ∀W:(B → set(set(D))). ∀x y:(B → D → real).",
		Hypotheses: []string{
			"ultra_on(V)",
			"∀e:real. &0 < e ⇒ {b:B | ultra_below(W(b), x(b), λn:D. y(b, n) + e)} ∈ V",
		},
		Conclusion: "ultra_below(ultra_iterate(V, W), " +
			"    λz:prod(B, D). x(fst(z), snd(z)), " +
			"    λz:prod(B, D). y(fst(z), snd(z)))",
	},
		"For a tolerance e take the outer indices at which the inner inequality holds "+
			"up to e/2: there the inner indices at which x is below y + e hold those at "+
			"which it is below y + e/2 + e/2, a large set of the inner ultrafilter."),
})}

var ProbeLimitIterateSystem = probeLimitIterateSystemThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitIterateSystem",
	Key:  "prop_da5b9b86b6ed7969",
	Reading: "Limit systems on the inner indices, given for a large set of outer indices, " +
		"form a limit system on the pairs along the iterated ultrafilter: the final system.",
	Deps: []registry.EntryLike{
		UltraIterateOn,
	},
	Build: family.Card(Statement{
		Binders: "∀V:set(set(B)). " +
			"∀W:(B → set(set(D))). " +
			"∀K:(B → D → field_ops(A)). " +
			"∀ν:(B → D → A → real). " +
			"∀p:(B → D → site_tensor(A, num → real) → real).",
		Hypotheses: []string{
			"ultra_on(V)",
			"{b:B | probe_limit_system(W(b), K(b), ν(b), p(b))} ∈ V",
		},
		Conclusion: "probe_limit_system(ultra_iterate(V, W), " +
			"    λz:prod(B, D). K(fst(z), snd(z)), " +
			"    λz:prod(B, D). ν(fst(z), snd(z)), " +
			"    λz:prod(B, D). p(fst(z), snd(z)))",
	},
		"Choose at each outer index of the large set a sequence tending to infinity along the inner "+
			"ultrafilter; read at the pairs it tends to infinity along the iterated ultrafilter. The pairs "+
			"at which the data form a tensor functional have large inner sets at those outer indices."),
})}

var ProbeLimitIterateSupply = probeLimitIterateSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitIterateSupply",
	Key:  "prop_d3c9083dadbd2ecb",
	Reading: "Supply passes from the inner systems to the final system when the estimate is " +
		"uniform: if for every positive tolerance, chosen before the outer index, there is a large " +
		"set of outer indices at which the cost of the reading is at most the tolerance, as a class, " +
		"in every sequence of extensions of the inner contexts, then the contexts supply the reading " +
		"in the final system. In particular inner supply on a large set of outer indices gives final " +
		"supply; the converse fails for a cost that depends on the outer index alone and tends to zero.",
	Deps: []registry.EntryLike{
		UltraIterateOn,
		ProbeLimitIterateSystem,
		probe_lattice.ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀V:set(set(B)). " +
			"∀W:(B → set(set(D))). " +
			"∀K:(B → D → field_ops(A)). " +
			"∀ν:(B → D → A → real). " +
			"∀p:(B → D → site_tensor(A, num → real) → real). " +
			"∀X:(B → D → group_ops(num)). " +
			"∀I:(B → D → prod(real, real)). " +
			"∀C:(B → D → cone_context(A)). " +
			"∀F:(B → D → cone_probe(A)). " +
			"∀f:(B → D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(V)",
			"{b:B | " +
				"    probe_limit_system(W(b), K(b), ν(b), p(b)) ∧ " +
				"    probe_limit_on(W(b), K(b), ν(b), X(b), I(b), F(b)) ∧ " +
				"    probe_limit_argument(W(b), C(b), X(b), I(b), f(b))} ∈ " +
				"V",
			"∀e:real. " +
				"    &0 < e ⇒ " +
				"    {b:B | " +
				"        ∀E:(D → cone_context(A)). ∀u:(D → num → num). " +
				"            probe_limit_extension(W(b), K(b), ν(b), C(b), E, u) ⇒ " +
				"            ultra_below(W(b), " +
				"                λn:D. " +
				"                    probe_cost(K(b, n), " +
				"                        p(b, n), " +
				"                        E(n), " +
				"                        F(b, n), " +
				"                        probe_limit_carry(C(b), u, f(b), n)), " +
				"                λn:D. e)} ∈ " +
				"    V",
		},
		Conclusion: "probe_limit_supplied(ultra_iterate(V, W), " +
			"    λz:prod(B, D). K(fst(z), snd(z)), " +
			"    λz:prod(B, D). ν(fst(z), snd(z)), " +
			"    λz:prod(B, D). p(fst(z), snd(z)), " +
			"    λz:prod(B, D). C(fst(z), snd(z)), " +
			"    λz:prod(B, D). F(fst(z), snd(z)), " +
			"    λz:prod(B, D). f(fst(z), snd(z)))",
	},
		"A sequence of extensions in the final system is, at each outer index of a large set, a "+
			"sequence of extensions of the inner contexts. For a tolerance e intersect with the outer "+
			"indices of the hypothesis: there the inner indices at which the cost is at least zero "+
			"and below 2e form a large set, so the cost tends to zero along the iterated ultrafilter."),
})}

var ProbeLimitPullSurjective = probeLimitPullSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullSurjective",
	Key:  "prop_2db1337309bba963",
	Reading: "In a limit system let homomorphisms of finite abelian groups X(i) onto groups " +
		"Y(i) be given on a large set of indices. On probes on the Y(i) above the tap at a " +
		"floor, pull along them preserves the capacity above the floor and the directed defect " +
		"as classes, reflects the order of the limit, and preserves meets as it preserves joins.",
	Deps: []registry.EntryLike{
		probe_lattice.ProbePullOn,
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbePullContracts,
		probe_lattice.ProbePullSurjective,
		probe_lattice.ProbeTransferGreatest,
		probe_lattice.ProbeMeetLattice,
		probe_lattice.ProbeDefectTriangle,
		ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀α:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F G:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), α(i)) ∧ " +
				"    image(α(i), X(i).carrier) = Y(i).carrier} ∈ " +
				"U",
			"probe_limit_on(U, K, ν, Y, λi:D. I, F)",
			"probe_limit_on(U, K, ν, Y, λi:D. I, G)",
			"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), Y(i), I, depth_site(a)), F)",
			"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), Y(i), I, depth_site(a)), G)",
		},
		Conclusion: "ultra_equal(U, " +
			"    λi:D. probe_capacity(K(i), p(i), «first»(i), depth_site(a)), " +
			"    λi:D. probe_capacity(K(i), p(i), F(i), depth_site(a))) ∧ " +
			"ultra_equal(U, " +
			"    λi:D. probe_defect(K(i), p(i), «second»(i), «first»(i)), " +
			"    λi:D. probe_defect(K(i), p(i), G(i), F(i))) ∧ " +
			"(probe_limit_below(U, K, p, «second», «first») ⇔ probe_limit_below(U, K, p, G, F)) ∧ " +
			"probe_limit_below(U, " +
			"    K, " +
			"    p, " +
			"    λi:D. probe_meet(K(i), «first»(i), «second»(i)), " +
			"    λi:D. probe_pull(K(i), α(i), X(i), depth_site(a), probe_meet(K(i), F(i), G(i)))) ∧ " +
			"probe_limit_below(U, " +
			"    K, " +
			"    p, " +
			"    λi:D. probe_pull(K(i), α(i), X(i), depth_site(a), probe_meet(K(i), F(i), G(i))), " +
			"    λi:D. probe_meet(K(i), «first»(i), «second»(i)))",
		Abbrev: Abbrev{
			{Name: "first", Text: "λi:D. probe_pull(K(i), α(i), X(i), depth_site(a), F(i))"},
			{Name: "second", Text: "λi:D. probe_pull(K(i), α(i), X(i), depth_site(a), G(i))"},
		},
	},
		"The joins of F and G with the floor tap are above it at every index and have the classes "+
			"of F and G; pull preserves joins and contracts defects, so it is enough to argue at an "+
			"index with probes above the tap. There a section of the homomorphism writes a fresh "+
			"variable of X as a fresh variable of Y and one of the kernel, which cancels from the "+
			"cost: capacities and defects are preserved, and the order is reflected. The meet of two "+
			"pulls is the pull of the transfer of one under the homomorphism with the other for upper "+
			"bound, which is below both probes because the order is reflected, hence below their meet."),
})}

var ProbeLimitDescentCriterion = probeLimitDescentCriterionThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitDescentCriterion",
	Key:  "prop_2d34dd97706cce9e",
	Reading: "In a limit system let homomorphisms of finite abelian groups X(i) onto " +
		"finite abelian groups Y(i) be given on a large set of indices, and let F be a " +
		"probe on the X(i) between the taps at a floor a and at a height h. Then F " +
		"descends to the Y(i) exactly when every context supplies F on every value of its " +
		"type that lies in the kernels and is tapped at the floor. A probe through which " +
		"F descends is below the tap at h on the Y(i), and any two are below each other.",
	Deps: []registry.EntryLike{
		ProbeLimitPullSurjective,
		probe_lattice.ProbePullInterval,
		probe_lattice.ProbeTransferGreatest,
		probe_lattice.ProbeConstantSupplied,
		ProbeLimitPullReading,
		ProbeLimitSuppliedShift,
		ProbeLimitOrderSupply,
		ProbeLimitTransferGreatest,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀α:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), α(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    image(α(i), X(i).carrier) = Y(i).carrier} ∈ " +
				"U",
			"a ≤ h",
			"probe_limit_on(U, K, ν, X, λi:D. I, F)",
			"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), X(i), I, depth_site(a)), F)",
			"probe_limit_below(U, K, p, F, λi:D. probe_tap(K(i), X(i), I, depth_site(h)))",
		},
		Conclusion: "((∃G:(D → cone_probe(A)). probe_limit_descent(U, K, ν, p, X, Y, α, I, a, F, G)) ⇔ " +
			"    (∀C:(D → cone_context(A)). ∀f:(D → (num → num) → num). " +
			"        probe_limit_context(U, K, ν, C) ∧ " +
			"        probe_limit_argument(U, C, X, λi:D. I, f) ∧ " +
			"        {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ α(i, f(i, x)) = Y(i).one} ∈ U ∧ " +
			"        probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I, depth_site(a)), f) ⇒ " +
			"        probe_limit_supplied(U, K, ν, p, C, F, f))) ∧ " +
			"(∀G₁ G₂:(D → cone_probe(A)). " +
			"    probe_limit_descent(U, K, ν, p, X, Y, α, I, a, F, G₁) ∧ " +
			"    probe_limit_descent(U, K, ν, p, X, Y, α, I, a, F, G₂) ⇒ " +
			"    probe_limit_below(U, K, p, G₁, G₂) ∧ " +
			"    probe_limit_below(U, K, p, G₁, λi:D. probe_tap(K(i), Y(i), I, depth_site(h))))",
	},
		"A pull is supplied on a kernel value tapped at the floor because there it reads the probe at a "+
			"constant. Conversely let the kernel condition hold. Given the floor tap of a value x and the "+
			"tap at h of its image, a section s of the homomorphism gives the value s(α x), tapped at h, on "+
			"which F is supplied; x less it lies in the kernel and is tapped at the floor, so F is supplied "+
			"on it, and the supplied arguments are a subgroup: F is below the pull of the tap at h. Pull "+
			"preserves the capacity of that tap, by ProbeLimitPullSurjective, so the interval between the "+
			"two taps on Y corresponds to the interval between their pulls on X, the transfer of a probe "+
			"with the upper tap for bound being the inverse; this gives a probe between the taps through "+
			"which F descends. Two such probes have pulls of one class, and pull reflects the order."),
})}
