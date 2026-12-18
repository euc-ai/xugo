// definitions.go — the chapter's definitional layer: scalars that reduce into
// the rings of a window system and the inputs of a sensor; the context with a
// list of sensors; the potential of the bound of a sensor; the sensor with a
// lid: its fresh variables, its context, its tent, lid, window and rectangle,
// its baseline and the capacity above the lid; and, for windows on linear
// forms, the form as a value of the rings, the matrix of the forms with the
// coordinate rows, the selections of rows, the determinant maximum and the
// product of fresh variables.

package window_sensor

import (
	"github.com/euc-ai/xugo/library/registry"
)

// WindowReducesDef — the sequence c of scalars reduces into the rings of the
// window system: on a large set of indices c(i) is congruent, at the precision
// of the index, to the lift of a letter of the ring of the index.
var WindowReducesDef = windowReducesDefThm{family.Define(registry.DefEntry{
	Name:  "WindowReducesDef",
	Key:   "prop_622da4ae988a37f0",
	Const: "window_reduces",
	Type: "window_system(D) → " +
		"(D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). ∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    window_reduces(S, c) ⇔ " +
			"    {i:D | ∃y:num. y ∈ S.ring(i).carrier ∧ window_congruent(S, i, c(i), S.lift(i, y))} ∈ S.filter",
	},
	Reading: "Such a scalar is integral and acts on the rings by multiplication by " +
		"its residue. A multiplier of the system that reduces is a scalar of the system; a " +
		"formal variable of positive weight reduces only where the rings hold its residue.",
})}

// SensorInputDef — x is an input of a sensor of the sector I at the floor a,
// over the contexts C of the window system: a function of the assignments with
// values in the fields of the system that is, on a large set of indices, a
// function of a value of type I in a finite abelian group which the contexts
// tap at the depth a in the limit, and whose values there reduce into the ring
// of the index.
var SensorInputDef = sensorInputDefThm{family.Define(registry.DefEntry{
	Name:  "SensorInputDef",
	Key:   "prop_6a146c0e8b8ff3f0",
	Const: "sensor_input",
	Type: "window_system(D) → " +
		"(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"prod(real, real) → " +
		"real → " +
		"(D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀x:(D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    sensor_input(S, C, I, a, x) ⇔ " +
			"    ∃X:(D → group_ops(num)). " +
			"    ∃f:(D → (num → num) → num). " +
			"    ∃g:(D → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"        probe_limit_argument(S.filter, C, X, λi:D. I, f) ∧ " +
			"        probe_limit_supplied(S.filter, " +
			"            window_field(S), " +
			"            window_valuation(S), " +
			"            window_price(S), " +
			"            C, " +
			"            λi:D. probe_tap(window_field(S, i), X(i), I, depth_site(a)), " +
			"            f) ∧ " +
			"        {i:D | " +
			"            abelian_group_on(X(i)) ∧ " +
			"            finite(X(i).carrier) ∧ " +
			"            (∀y:(num → num). " +
			"                y ∈ cone_assignments(C(i)) ⇒ " +
			"                x(i, y) = g(i, f(i, y)) ∧ " +
			"                x(i, y) ∈ window_field(S, i).carrier ∧ " +
			"                (∃l:num. " +
			"                    l ∈ S.ring(i).carrier ∧ window_congruent(S, i, x(i, y), S.lift(i, l))))} ∈ " +
			"        S.filter",
	},
	Reading: "The values of x are integral, and its reduction λi. λy. " +
		"window_residue(S, i, x(i, y)) is a value of type I in the rings of the system that " +
		"the contexts tap at a. A lift chosen as a function of a value of the rings tapped " +
		"at a is an input, and so are sums and products of inputs and of scalars that reduce.",
})}

// SensorListContextDef — the context C with k sensors on inputs that are
// functions of the assignments of C: the sensor j has the sector I(j), the
// depth T(j), the multipliers u(j) and d(j), the input x(j) and the unit c(j),
// and its own seed over the alphabet Q; all the power legs have n entries.
var SensorListContextDef = sensorListContextDefThm{family.Define(registry.DefEntry{
	Name:  "SensorListContextDef",
	Key:   "prop_1e1d1d9b1e7ebb81",
	Const: "sensor_list_context",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"(num → prod(real, real)) → " +
		"(num → real) → " +
		"set(num) → " +
		"(num → A) → " +
		"(num → A) → " +
		"(num → A) → " +
		"(num → (num → num) → A) → " +
		"(num → (num → num) → A) → " +
		"num → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀I:(num → prod(real, real)). " +
			"∀T:(num → real). " +
			"∀Q:set(num). " +
			"∀w:(num → A). " +
			"∀u d:(num → A). " +
			"∀x c:(num → (num → num) → A). " +
			"∀n:num. " +
			"    sensor_list_context(K, C, I, T, Q, w, u, d, x, c, n, 0) = C",
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀I:(num → prod(real, real)). " +
			"∀T:(num → real). " +
			"∀Q:set(num). " +
			"∀w:(num → A). " +
			"∀u d:(num → A). " +
			"∀x c:(num → (num → num) → A). " +
			"∀n k:num. " +
			"    sensor_list_context(K, C, I, T, Q, w, u, d, x, c, n, suc(k)) = " +
			"    sensor_context(K, " +
			"        sensor_list_context(K, C, I, T, Q, w, u, d, x, c, n, k), " +
			"        I(k), " +
			"        T(k), " +
			"        Q, " +
			"        w, " +
			"        u(k), " +
			"        d(k), " +
			"        λy:(num → num). x(k, λi:num. COND(i < C.arity, y(i), 0)), " +
			"        λy:(num → num). c(k, λi:num. COND(i < C.arity, y(i), 0)), " +
			"        n)",
	},
	Reading: "The seed of the sensor j is the variable " +
		"C.arity + j, and no sensor reads the seed of another.",
})}

// SensorPotentialDef — the potential of the bound of a sensor at the depth T
// with the scores A and B and the floor a: with u = T − a and v = T + a it is
// u · log(u / A) + v · log(v / B) where the band of the tent is not empty, and
// 2T · log(2T / (A + B)) where it is.
var SensorPotentialDef = sensorPotentialDefThm{family.Define(registry.DefEntry{
	Name:  "SensorPotentialDef",
	Key:   "prop_19e924161930530c",
	Const: "sensor_potential",
	Type:  "real → real → real → real → real",
	Equations: []string{
		"∀T A B a:real. " +
			"    sensor_potential(T, A, B, a) = " +
			"    COND(A / (T - a) < B / (T + a), " +
			"        (T - a) * log((T - a) / A) + (T + a) * log((T + a) / B), " +
			"        &2 * T * log(&2 * T / (A + B)))",
	},
	Reading: "It is read at positive scores and −T < a < T, where it is continuous across the two " +
		"cases. Differences of the bound of a sensor at two triples of scores and floor tend, as the " +
		"rescaling index grows, to the angular mass of the sector times the difference of the potentials.",
})}

// LidSeedsDef — the context C with one fresh variable for each of the first k
// pieces of the cut: the variable of the piece j has the alphabet Q and the
// sector of the piece and is tapped at the depth h(j).
var LidSeedsDef = lidSeedsDefThm{family.Define(registry.DefEntry{
	Name:  "LidSeedsDef",
	Key:   "prop_f5cfcb4a92dcc18f",
	Const: "lid_seeds",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"set(num) → " +
		"(num → real) → " +
		"(num → real) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀Q:set(num). ∀cut h:(num → real). " +
			"    lid_seeds(K, C, Q, cut, h, 0) = C",
		"∀K:field_ops(A). ∀C:cone_context(A). ∀Q:set(num). ∀cut h:(num → real). ∀k:num. " +
			"    lid_seeds(K, C, Q, cut, h, suc(k)) = " +
			"    cone_product(K, " +
			"        lid_seeds(K, C, Q, cut, h, k), " +
			"        cone_label(K, Q, sector_piece(cut, k), 1, λj:num. depth_site(h(k))))",
	},
	Reading: "The variable of the piece j is the variable C.arity + j.",
})}

// LidContextDef — the context C with a sensor with a lid on the input x: one
// fresh variable for each of the k pieces of the cut of the sector I, tapped
// at the depth h(j) on the piece j; a seed of the sector I tapped at the depth
// −R; and one more leg at the depth T with the first n powers of u · (x + e ·
// (w₀ + … + w_{k−1}) + d · w), the w_j the numerical values of the variables
// of the pieces and w that of the seed.
var LidContextDef = lidContextDefThm{family.Define(registry.DefEntry{
	Name:  "LidContextDef",
	Key:   "prop_f1c71db5f14f3d6d",
	Const: "lid_context",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"real → " +
		"set(num) → " +
		"(num → A) → " +
		"A → " +
		"A → " +
		"A → " +
		"((num → num) → A) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀cut h:(num → real). " +
			"∀k:num. " +
			"∀R T:real. " +
			"∀Q:set(num). " +
			"∀w:(num → A). " +
			"∀u d e:A. " +
			"∀x:((num → num) → A). " +
			"∀n:num. " +
			"    lid_context(K, C, I, cut, h, k, R, T, Q, w, u, d, e, x, n) = " +
			"    power_send_first(K, " +
			"        cone_product(K, " +
			"            lid_seeds(K, C, Q, cut, h, k), " +
			"            cone_label(K, Q, I, 1, λj:num. depth_site(-R))), " +
			"        λy:(num → num). " +
			"            K.add(K.add(x(λi:num. COND(i < C.arity, y(i), 0)), " +
			"                    K.mul(e, " +
			"                        module_sum(K.add, " +
			"                            K.zero, " +
			"                            {j:num | j < k}, " +
			"                            λj:num. w(y(C.arity + j))))), " +
			"                K.mul(d, w(y(C.arity + k)))), " +
			"        u, " +
			"        depth_site(T), " +
			"        n)",
	},
	Deps: []registry.EntryLike{LidSeedsDef},
	Reading: "The seed is the variable C.arity + k. The multipliers u and d " +
		"set the two sides of the tent and the valuation of e moves the lid: with e " +
		"of rescaled valuation c the lid on the piece j has the height h(j) + c / r.",
})}

// LidTentDef — the tent between the depths −R and T with the scores A and B,
// not clipped: at the radius r the least of T − A / r and −R + B / r.
var LidTentDef = lidTentDefThm{family.Define(registry.DefEntry{
	Name:  "LidTentDef",
	Key:   "prop_b3d8357c04370d50",
	Const: "lid_tent",
	Type:  "real → real → real → real → (num → real) → real",
	Equations: []string{
		"∀R T A B:real. lid_tent(R, T, A, B) = λξ:(num → real). min(T - A / ξ(1), -R + B / ξ(1))",
	},
})}

// LidTopDef — the lid on the first k pieces of a cut with the heights h and
// the shift c: at a momentum of radius r whose slope lies in the piece j,
// from its lower cut up to its upper cut excluded, the height h(j) + c / r.
var LidTopDef = lidTopDefThm{family.Define(registry.DefEntry{
	Name:  "LidTopDef",
	Key:   "prop_989cfea2ea721c9e",
	Const: "lid_top",
	Type:  "(num → real) → (num → real) → num → real → (num → real) → real",
	Equations: []string{
		"∀cut h:(num → real). ∀k:num. ∀c:real. " +
			"    lid_top(cut, h, k, c) = " +
			"    λξ:(num → real). " +
			"        (Σ_{j<k} COND(cut(j) * ξ(1) ≤ ξ(0) ∧ ξ(0) < cut(suc(j)) * ξ(1), h(j), &0)) + c / ξ(1)",
	},
	Reading: "The slope of a momentum ξ of positive radius is ξ(0) / ξ(1). " +
		"On the last ray of the sector, a set of measure zero, the height is c / r.",
})}

// LidWindowDef — the tent cut by its lid, at the floor a: the greatest of a
// and the least of the tent and the lid.
var LidWindowDef = lidWindowDefThm{family.Define(registry.DefEntry{
	Name:  "LidWindowDef",
	Key:   "prop_1a4581a989c596bb",
	Const: "lid_window",
	Type: "real → " +
		"(num → real) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀a:real. ∀cut h:(num → real). ∀k:num. ∀R T A B c:real. " +
			"    lid_window(a, cut, h, k, R, T, A, B, c) = " +
			"    λξ:(num → real). max(a, min(lid_tent(R, T, A, B, ξ), lid_top(cut, h, k, c, ξ)))",
	},
	Deps: []registry.EntryLike{LidTentDef, LidTopDef},
	Reading: "With positive scores and −R < a it is a window at the floor a on the " +
		"sector of the cut, equal to a outside the radii from A / (T − a) to B / (a + R).",
})}

// LidRectangleDef — the rectangle under the lid on the radii from l to v, at
// the floor a: the greater of a and the lid there, and a elsewhere.
var LidRectangleDef = lidRectangleDefThm{family.Define(registry.DefEntry{
	Name:  "LidRectangleDef",
	Key:   "prop_aa37f66e259df3f4",
	Const: "lid_rectangle",
	Type:  "real → (num → real) → (num → real) → num → real → real → real → (num → real) → real",
	Equations: []string{
		"∀a:real. ∀cut h:(num → real). ∀k:num. ∀l v c:real. " +
			"    lid_rectangle(a, cut, h, k, l, v, c) = " +
			"    λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) ≤ v, max(a, lid_top(cut, h, k, c, ξ)), a)",
	},
	Deps: []registry.EntryLike{LidTopDef},
	Reading: "With shift zero it is the window of constant " +
		"top h(j) across the piece j on the frequencies from l to v.",
})}

// LidBaselineDef — the baseline of a sensor with a lid at the rescaling index
// b, with the total score s and an alphabet of n letters: the capacity of the
// query from the depth −R to the depth T at that score, plus log n times the
// sum of the depths of the taps of the fresh variables weighted by the
// angular masses of their sectors.
var LidBaselineDef = lidBaselineDefThm{family.Define(registry.DefEntry{
	Name:  "LidBaselineDef",
	Key:   "prop_74333076bf0940c6",
	Const: "lid_baseline",
	Type: "prod(real, real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"real → " +
		"real → " +
		"num → " +
		"num → " +
		"real",
	Equations: []string{
		"∀I:prod(real, real). ∀cut h:(num → real). ∀k:num. ∀R T s:real. ∀b n:num. " +
			"    lid_baseline(I, cut, h, k, R, T, s, b, n) = " +
			"    sensor_seed_capacity(I, (T + R) / &2, s, b) + " +
			"    ((Σ_{j<k} h(j) * sector_width(sector_piece(cut, j), {depth_site(&1)})) - " +
			"        R * sector_width(I, {depth_site(&1)})) * " +
			"    log(&n)",
	},
	Reading: "The second term is the sum of the cone values of the isolated taps " +
		"of the seed and of the variables of the pieces. Both terms may grow with b.",
})}

// LidExcessDef — the capacity of the part of the tent above its lid: the
// integral, against the measure of windows over the sector, of the positive
// part of the tent less the lid.
var LidExcessDef = lidExcessDefThm{family.Define(registry.DefEntry{
	Name:  "LidExcessDef",
	Key:   "prop_5ecab87fa286c16",
	Const: "lid_excess",
	Type: "prod(real, real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"real",
	Equations: []string{
		"∀I:prod(real, real). ∀cut h:(num → real). ∀k:num. ∀R T A B c:real. " +
			"    lid_excess(I, cut, h, k, R, T, A, B, c) = " +
			"    window_integral(I, " +
			"        λξ:(num → real). max(lid_tent(R, T, A, B, ξ) - lid_top(cut, h, k, c, ξ), &0))",
	},
	Deps: []registry.EntryLike{LidTentDef, LidTopDef},
})}

// WindowLinearFormDef — the linear form with the coefficients c(j) on the
// values x(j), j < n, as a value of the rings of the system: at each index the
// sum, in the ring of the index, of the residues of the coefficients times the
// values.
var WindowLinearFormDef = windowLinearFormDefThm{family.Define(registry.DefEntry{
	Name:  "WindowLinearFormDef",
	Key:   "prop_b3bbf0059297e6f6",
	Const: "window_linear_form",
	Type: "window_system(D) → " +
		"num → " +
		"(num → D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"(num → D → (num → num) → num) → " +
		"D → " +
		"(num → num) → " +
		"num",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀n:num. " +
			"∀c:(num → D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀x:(num → D → (num → num) → num). " +
			"    window_linear_form(S, n, c, x) = " +
			"    λi:D. λy:(num → num). " +
			"        module_sum(S.ring(i).add, " +
			"            S.ring(i).zero, " +
			"            {j:num | j < n}, " +
			"            λj:num. S.ring(i).mul(window_residue(S, i, c(j, i)), x(j, i, y)))",
	},
	Reading: "It is read at coefficients that reduce into the rings, zero among them.",
})}

// LinearReadingMatrixDef — the matrix of m linear forms in n coordinates with
// the coordinate rows appended: the row i < m holds the coefficients c(i, j)
// of the form i, and the row m + j is the coordinate j.
var LinearReadingMatrixDef = linearReadingMatrixDefThm{family.Define(registry.DefEntry{
	Name:  "LinearReadingMatrixDef",
	Key:   "prop_98ef8376a904bb15",
	Const: "linear_reading_matrix",
	Type:  "field_ops(A) → num → (num → num → A) → num → num → A",
	Equations: []string{
		"∀K:field_ops(A). ∀m:num. ∀c:(num → num → A). " +
			"    linear_reading_matrix(K, m, c) = " +
			"    λi:num. λj:num. COND(i < m, c(i, j), COND(i = m + j, K.one, K.zero))",
	},
})}

// DeterminantRowsDef — the selections of n rows among the first N: the
// strictly increasing sequences of n numbers below N, continued by zero.
var DeterminantRowsDef = determinantRowsDefThm{family.Define(registry.DefEntry{
	Name:  "DeterminantRowsDef",
	Key:   "prop_ffbb88b463dc9bfd",
	Const: "determinant_rows",
	Type:  "num → num → set(num → num)",
	Equations: []string{
		"∀n N:num. " +
			"    determinant_rows(n, N) = " +
			"    {σ:num → num | " +
			"        (∀i:num. i < n ⇒ σ(i) < N) ∧ " +
			"        (∀i j:num. i < j ∧ j < n ⇒ σ(i) < σ(j)) ∧ " +
			"        (∀i:num. n ≤ i ⇒ σ(i) = 0)}",
	},
	Reading: "The set is finite. A selection σ names " +
		"the square matrix of the rows σ(0), …, σ(n − 1).",
})}

// DeterminantMaximumDef — the determinant maximum of window readings: at the
// momentum ξ of radius r the greatest, over the selections σ of the set F, of
// the sum of the heights t(σ(i), ξ) of the n rows of σ less κ(σ) / r, κ(σ)
// the rescaled valuation of the determinant of those rows.
var DeterminantMaximumDef = determinantMaximumDefThm{family.Define(registry.DefEntry{
	Name:  "DeterminantMaximumDef",
	Key:   "prop_5a699e6d369a4c00",
	Const: "determinant_maximum",
	Type: "num → " +
		"(num → (num → real) → real) → " +
		"((num → num) → real) → " +
		"set(num → num) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀n:num. ∀t:(num → (num → real) → real). ∀κ:((num → num) → real). ∀F:set(num → num). " +
			"    determinant_maximum(n, t, κ, F) = " +
			"    λξ:(num → real). sup({(Σ_{i<n} t(σ(i), ξ)) - κ(σ) / ξ(1) | σ:(num → num) | σ ∈ F})",
	},
	Reading: "F holds the selections whose determinant has a finite rescaled " +
		"valuation; a selection of infinite valuation, a zero determinant among them, " +
		"does not compete. The coordinate rows have the determinant one, so F is not empty.",
})}

// ConeLabelProductDef — the product of n fresh variables of the sector I: the
// variable j has the alphabet Q(j) and only its tap at the depth h(j).
var ConeLabelProductDef = coneLabelProductDefThm{family.Define(registry.DefEntry{
	Name:  "ConeLabelProductDef",
	Key:   "prop_4c611e964dc34659",
	Const: "cone_label_product",
	Type: "field_ops(A) → " +
		"(num → set(num)) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀Q:(num → set(num)). ∀I:prod(real, real). ∀h:(num → real). " +
			"    cone_label_product(K, Q, I, h, 0) = " +
			"    cone_context_of(0, " +
			"        λi:num. Q(0), " +
			"        λi:num. I, " +
			"        0, " +
			"        λj:num. depth_site(h(0)), " +
			"        λx:(num → num). site_unit⟨A:A, B:num⟩(field_ring(K)))",
		"∀K:field_ops(A). ∀Q:(num → set(num)). ∀I:prod(real, real). ∀h:(num → real). ∀n:num. " +
			"    cone_label_product(K, Q, I, h, suc(n)) = " +
			"    cone_product(K, " +
			"        cone_label_product(K, Q, I, h, n), " +
			"        cone_label(K, Q(n), I, 1, λj:num. depth_site(h(n))))",
	},
	Reading: "The value of the variable j is λy. y(j), and the variables are independent.",
})}
