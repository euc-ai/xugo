// raw_slot_data.go — the predicates that name the data of a raw slot tree
// at a prime: the finite quotient of the batch vectors in which the digits
// are read, its grades and truncations, the layers and the digits of the
// letters of a leaf; the codes of vectors over the residue field with their
// convolution gates; the grades of a slot tree, its leaf groups and its
// geometry; and the fresh inputs with the letters a leaf reads off them.

package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// DigitQuotientDef — Q with the map f is the digit quotient of the batch
// vectors of length N over the number field E at the prime P with the
// uniformizer δ: E is a host, P a prime of E, N is positive, δ a nonzero
// integer of E of order one at P, Q a finite abelian group whose carrier is
// the image of the batch vectors under f, and f carries the sum of two
// batch vectors to the product of their images.
var DigitQuotientDef = digitQuotientDefThm{family.Define(registry.DefEntry{
	Name:  "DigitQuotientDef",
	Key:   "prop_9c7ecc11b18248cd",
	Const: "digit_quotient",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"complex → " +
		"group_ops(num) → " +
		"((num → complex) → num) → " +
		"bool",
	Deps: []registry.EntryLike{BatchVectorsDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀Q:group_ops(num). " +
			"∀f:((num → complex) → num). " +
			"    digit_quotient(E, P, N, δ, Q, f) ⇔ " +
			"    nf_host(E) ∧ " +
			"    nf_prime(E, P) ∧ " +
			"    N ≠ 0 ∧ " +
			"    δ ∈ nf_integers(E).carrier ∧ " +
			"    δ ≠ &0 ∧ " +
			"    nf_order(E, P, δ) = 1 ∧ " +
			"    abelian_group_on(Q) ∧ " +
			"    finite(Q.carrier) ∧ " +
			"    Q.carrier = image(f, batch_vectors(E, N)) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
			"        f(λi:num. v(i) + w(i)) = Q.mul(f(v), f(w)))",
	},
	Reading: "The quotient is the batch ring modulo a power of the prime, read additively. " +
		"Its filtration by the digit ideals is the subject of the grades and the truncations.",
})}

// DigitGradesDef — the levels A₁ grade the product β of the digit quotient
// Q through the degree h, with the leading coefficients π in F: every level
// A₁(i), i ≤ h, is a finite abelian subgroup of Q with the operations of Q
// whose carrier is the image under f of the digit ideal of degree i; β takes
// the levels i and j with i + j ≤ h into the level i + j; and the leading
// coefficient of a product of degree below h is the product of the leading
// coefficients.
var DigitGradesDef = digitGradesDefThm{family.Define(registry.DefEntry{
	Name:  "DigitGradesDef",
	Key:   "prop_57a6e194f8fd8790",
	Const: "digit_grades",
	Type: "num → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"((num → complex) → num) → " +
		"group_ops(num) → " +
		"(num → num → num) → " +
		"(num → group_ops(num)) → " +
		"field_ops(num) → " +
		"(num → num → num) → " +
		"bool",
	Deps: []registry.EntryLike{BatchDigitIdealDef},
	Equations: []string{
		"∀h:num. " +
			"∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀f:((num → complex) → num). " +
			"∀Q:group_ops(num). " +
			"∀β:(num → num → num). " +
			"∀A₁:(num → group_ops(num)). " +
			"∀F:field_ops(num). " +
			"∀π:(num → num → num). " +
			"    digit_grades(h, E, P, N, f, Q, β, A₁, F, π) ⇔ " +
			"    (∀i:num. " +
			"        i ≤ h ⇒ " +
			"        abelian_group_on(A₁(i)) ∧ " +
			"        finite(A₁(i).carrier) ∧ " +
			"        group_homomorphism(A₁(i), Q, λz:num. z) ∧ " +
			"        A₁(i).mul = Q.mul ∧ " +
			"        A₁(i).one = Q.one ∧ " +
			"        A₁(i).carrier = image(f, batch_digit_ideal(E, P, N, i))) ∧ " +
			"    (∀i j x z:num. " +
			"        i + j ≤ h ∧ x ∈ A₁(i).carrier ∧ z ∈ A₁(j).carrier ⇒ β(x, z) ∈ A₁(i + j).carrier) ∧ " +
			"    (∀i j x z:num. " +
			"        i + j < h ∧ x ∈ A₁(i).carrier ∧ z ∈ A₁(j).carrier ⇒ " +
			"        π(i + j, β(x, z)) = F.mul(π(i, x), π(j, z)))",
	},
	Reading: "The grades are those of the raw slot tree at the prime: h is twice " +
		"the length of the near leaf, the degree of the output. They are read at a " +
		"prime, where the levels are the images of the digit ideals; slot_grades is " +
		"the same grading of an abstract quotient, bounded by the lengths of the slots.",
})}

// DigitTruncationsDef — the truncations τ of the digit quotient Q at the
// degrees below h: for each j < h, τ(j) is an additive map of Q onto the
// finite abelian group Y(j); on the level A₁(j) it factors as the injection
// ι(j) of the residue field F after the leading coefficient π(j), an
// additive map of A₁(j) to F; it kills every level above j through h; and
// the leading coefficient of the monomial lift of an integer c of E at the
// degree j is the residue θ(c).
var DigitTruncationsDef = digitTruncationsDefThm{family.Define(registry.DefEntry{
	Name:  "DigitTruncationsDef",
	Key:   "prop_a4ca270f2840c9be",
	Const: "digit_truncations",
	Type: "num → " +
		"field_ops(complex) → " +
		"num → " +
		"complex → " +
		"((num → complex) → num) → " +
		"group_ops(num) → " +
		"field_ops(num) → " +
		"(complex → num) → " +
		"(num → group_ops(num)) → " +
		"(num → group_ops(num)) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"bool",
	Equations: []string{
		"∀h:num. " +
			"∀E:field_ops(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num). " +
			"∀Q:group_ops(num). " +
			"∀F:field_ops(num). " +
			"∀θ:(complex → num). " +
			"∀A₁ Y:(num → group_ops(num)). " +
			"∀π τ ι:(num → num → num). " +
			"    digit_truncations(h, E, N, δ, f, Q, F, θ, A₁, Y, π, τ, ι) ⇔ " +
			"    ∀j:num. " +
			"        j < h ⇒ " +
			"        abelian_group_on(Y(j)) ∧ " +
			"        finite(Y(j).carrier) ∧ " +
			"        group_homomorphism(Q, Y(j), τ(j)) ∧ " +
			"        group_homomorphism(A₁(j), additive_group(field_ring(F)), π(j)) ∧ " +
			"        injective_on(F.carrier, ι(j)) ∧ " +
			"        (∀x:num. x ∈ A₁(j).carrier ⇒ τ(j, x) = ι(j, π(j, x))) ∧ " +
			"        (∀l x:num. j < l ∧ l ≤ h ∧ x ∈ A₁(l).carrier ⇒ τ(j, x) = Y(j).one) ∧ " +
			"        (∀c:complex. c ∈ nf_integers(E).carrier ⇒ π(j, f(«lift»(j, c))) = θ(c))",
	},
	Abbrev: Abbrev{
		{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
			"    COND(i = rem(j, N), c * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
	},
	Reading: "The truncation at the degree j reads the digit j of an element of the " +
		"level j and nothing of the levels above: it is the tap of one digit of the output.",
})}

// DigitLayersDef — the layers A₁ through the degree L are the levels of
// the digit quotient Q at the prime P read through the leading coefficients
// π: for j ≤ L the carrier of A₁(j) is the image under f of the digit ideal
// of degree j and its identity is that of Q, and for j < L the leading
// coefficient of the monomial lift of an integer c of E at the degree j is
// the residue ρ(c).
var DigitLayersDef = digitLayersDefThm{family.Define(registry.DefEntry{
	Name:  "DigitLayersDef",
	Key:   "prop_abd785bad648ee7d",
	Const: "digit_layers",
	Type: "num → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"complex → " +
		"((num → complex) → num) → " +
		"group_ops(num) → " +
		"(num → group_ops(num)) → " +
		"(num → num → num) → " +
		"(complex → num) → " +
		"bool",
	Deps: []registry.EntryLike{BatchDigitIdealDef},
	Equations: []string{
		"∀L:num. " +
			"∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num). " +
			"∀Q:group_ops(num). " +
			"∀A₁:(num → group_ops(num)). " +
			"∀π:(num → num → num). " +
			"∀ρ:(complex → num). " +
			"    digit_layers(L, E, P, N, δ, f, Q, A₁, π, ρ) ⇔ " +
			"    (∀j:num. " +
			"        j ≤ L ⇒ A₁(j).carrier = image(f, batch_digit_ideal(E, P, N, j)) ∧ A₁(j).one = Q.one) ∧ " +
			"    (∀j:num. ∀c:complex. j < L ∧ c ∈ nf_integers(E).carrier ⇒ π(j, f(«lift»(j, c))) = ρ(c))",
	},
	Abbrev: Abbrev{
		{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
			"    COND(i = rem(j, N), c * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
	},
	Reading: "It is what the input of a leaf of L digits reads of the grades and the " +
		"truncations at the prime: the carriers of the layers and the residues of the lifts.",
})}

// LetterDigitsDef — the letters of the set B carry batch vectors of length
// N over E with L digits at the prime P: every letter b has the batch vector
// w(b), its digit j < L is the residue v(b, j) with the integral lift
// e(v(b, j)), and w(b) less the sum of the monomial lifts of its L digits
// lies in the digit ideal of degree L.
var LetterDigitsDef = letterDigitsDefThm{family.Define(registry.DefEntry{
	Name:  "LetterDigitsDef",
	Key:   "prop_561accf42854ec78",
	Const: "letter_digits",
	Type: "num → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"complex → " +
		"(complex → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → complex) → " +
		"(num → num → num) → " +
		"bool",
	Deps: []registry.EntryLike{BatchVectorsDef, BatchDigitIdealDef},
	Equations: []string{
		"∀L:num. " +
			"∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀ρ:(complex → num). " +
			"∀B:set(num). " +
			"∀w:(num → num → complex). " +
			"∀e:(num → complex). " +
			"∀v:(num → num → num). " +
			"    letter_digits(L, E, P, N, δ, ρ, B, w, e, v) ⇔ " +
			"    (∀b:num. b ∈ B ⇒ w(b) ∈ batch_vectors(E, N)) ∧ " +
			"    (∀b:num. " +
			"        b ∈ B ⇒ " +
			"        (∀j:num. j < L ⇒ e(v(b, j)) ∈ nf_integers(E).carrier ∧ ρ(e(v(b, j))) = v(b, j)) ∧ " +
			"        «residual»(b) ∈ batch_digit_ideal(E, P, N, L))",
	},
	Abbrev: Abbrev{
		{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
			"    COND(i = rem(j, N), c * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
		{Name: "residual", Text: "λb i:num. " +
			"    w(b, i) - module_sum(complex_add, &0, {j:num | j < L}, λj:num. «lift»(j, e(v(b, j)), i))"},
	},
	Reading: "The digits are the first L digits of the batch vector at the prime, " +
		"each lifted by e from its residue; the remainder is what the leaf does not read.",
})}

// ResidueCodesDef — V, ψ and γ code the vectors over the residue field F
// at every length: for every l, the finite group V(l) with the map ψ(l) is
// a vector coding of the vectors of l coefficients of F, and γ(l) is a
// biadditive gate of two codes of length l into a code of length 2l that
// computes the convolution of the coded vectors.
var ResidueCodesDef = residueCodesDefThm{family.Define(registry.DefEntry{
	Name:  "ResidueCodesDef",
	Key:   "prop_37d332f175f967ee",
	Const: "residue_codes",
	Type: "field_ops(num) → " +
		"(num → group_ops(num)) → " +
		"(num → num → num → num) → " +
		"(num → num → num → num) → " +
		"bool",
	Deps: []registry.EntryLike{VectorCodingDef, FieldConvolutionDef},
	Equations: []string{
		"∀F:field_ops(num). ∀V:(num → group_ops(num)). ∀ψ γ:(num → num → num → num). " +
			"    residue_codes(F, V, ψ, γ) ⇔ " +
			"    (∀l:num. vector_coding(F, l, V(l), ψ(l)) ∧ finite(V(l).carrier)) ∧ " +
			"    (∀l:num. " +
			"        gate_biadditive(V(l), V(l), V(2 * l), γ(l)) ∧ " +
			"        (∀x z:num. " +
			"            x ∈ V(l).carrier ∧ z ∈ V(l).carrier ⇒ " +
			"            γ(l, x, z) ∈ V(2 * l).carrier ∧ " +
			"            ψ(2 * l, γ(l, x, z)) = field_convolution(F, l, ψ(l, x), ψ(l, z))))",
	},
	Reading: "The codes are those the slot data at a prime supplies; slot_codes " +
		"is the same at the lengths a tree with near length l uses, and nowhere else.",
})}

// SlotCodesDef — V, ψ and γ code the vectors over F at the lengths of a
// slot tree with the near length l: for every k ≤ 2l, V(k) with ψ(k) is a
// vector coding of the vectors of k coefficients on a finite group, and for
// every k ≤ l, γ(k) is a biadditive gate of two codes of length k into a
// code of length 2k that computes the convolution of the coded vectors.
var SlotCodesDef = slotCodesDefThm{family.Define(registry.DefEntry{
	Name:  "SlotCodesDef",
	Key:   "prop_a9369b87cd9b256e",
	Const: "slot_codes",
	Type: "num → " +
		"field_ops(num) → " +
		"(num → group_ops(num)) → " +
		"(num → num → num → num) → " +
		"(num → num → num → num) → " +
		"bool",
	Deps: []registry.EntryLike{VectorCodingDef, FieldConvolutionDef},
	Equations: []string{
		"∀l:num. ∀F:field_ops(num). ∀V:(num → group_ops(num)). ∀ψ γ:(num → num → num → num). " +
			"    slot_codes(l, F, V, ψ, γ) ⇔ " +
			"    (∀k:num. k ≤ 2 * l ⇒ vector_coding(F, k, V(k), ψ(k))) ∧ " +
			"    (∀k:num. k ≤ 2 * l ⇒ finite(V(k).carrier)) ∧ " +
			"    (∀k:num. k ≤ l ⇒ gate_biadditive(V(k), V(k), V(2 * k), γ(k))) ∧ " +
			"    (∀k a b:num. " +
			"        k ≤ l ∧ a ∈ V(k).carrier ∧ b ∈ V(k).carrier ⇒ " +
			"        γ(k, a, b) ∈ V(2 * k).carrier ∧ " +
			"        ψ(2 * k, γ(k, a, b)) = field_convolution(F, k, ψ(k, a), ψ(k, b)))",
	},
	Reading: "The far leaves of the tree have lengths dividing l and the root has the " +
		"length 2l, so these are the codes and the gates the tree of convolutions is built from.",
})}

// SlotGradesDef — the levels A₁ grade the product β of the finite abelian
// group Q through the length l, with the leading coefficients π in F: every
// level A₁(m), m ≤ 2l, is a finite abelian subgroup of Q with the operations
// of Q; β takes the levels i, j ≤ l into the level i + j; the leading
// coefficient π(m), m < 2l, is an additive map of A₁(m) to F; and the
// leading coefficient of the product of two elements of the levels i, j < l
// is the product of their leading coefficients.
var SlotGradesDef = slotGradesDefThm{family.Define(registry.DefEntry{
	Name:  "SlotGradesDef",
	Key:   "prop_57320c0ad28bcf77",
	Const: "slot_grades",
	Type: "num → " +
		"group_ops(num) → " +
		"(num → num → num) → " +
		"(num → group_ops(num)) → " +
		"field_ops(num) → " +
		"(num → num → num) → " +
		"bool",
	Equations: []string{
		"∀l:num. " +
			"∀Q:group_ops(num). " +
			"∀β:(num → num → num). " +
			"∀A₁:(num → group_ops(num)). " +
			"∀F:field_ops(num). " +
			"∀π:(num → num → num). " +
			"    slot_grades(l, Q, β, A₁, F, π) ⇔ " +
			"    (∀m:num. " +
			"        m ≤ 2 * l ⇒ " +
			"        abelian_group_on(A₁(m)) ∧ " +
			"        finite(A₁(m).carrier) ∧ " +
			"        group_homomorphism(A₁(m), Q, λz:num. z) ∧ " +
			"        A₁(m).mul = Q.mul ∧ " +
			"        A₁(m).one = Q.one) ∧ " +
			"    (∀i j x y:num. " +
			"        i ≤ l ∧ j ≤ l ∧ x ∈ A₁(i).carrier ∧ y ∈ A₁(j).carrier ⇒ β(x, y) ∈ A₁(i + j).carrier) ∧ " +
			"    (∀m:num. m < 2 * l ⇒ group_homomorphism(A₁(m), additive_group(field_ring(F)), π(m))) ∧ " +
			"    (∀i j x y:num. " +
			"        i < l ∧ j < l ∧ x ∈ A₁(i).carrier ∧ y ∈ A₁(j).carrier ⇒ " +
			"        π(i + j, β(x, y)) = F.mul(π(i, x), π(j, y)))",
	},
	Reading: "The slots of a leaf of length k have the degrees through k and the slots of " +
		"the root the degrees through 2l; the product of two slots lands in the sum of the degrees.",
})}

// SlotPositionsDef — the slot positions of the length n: the lift slots
// (i, 0) of the degrees i < n and the remainder slots (i, 1) of the degrees
// i ≤ n.
var SlotPositionsDef = slotPositionsDefThm{family.Define(registry.DefEntry{
	Name:  "SlotPositionsDef",
	Key:   "prop_69baf992495a7f07",
	Const: "slot_positions",
	Type:  "num → set(prod(num, num))",
	Equations: []string{
		"∀n:num. " +
			"    slot_positions(n) = " +
			"    image(λi:num. (i, 0), {i:num | i < n}) ∪ image(λi:num. (i, 1), {i:num | i ≤ n})",
	},
	Reading: "A slot group of the length n has one projection for each position: the " +
		"lift slot of a degree carries the chosen lift of that digit, the remainder slot what " +
		"is left through that degree. The total of an element is the product of all its slots.",
})}

// SlotGroupDef — X with the slot projections u is a slot group of length L
// over the levels A₁ of Q with the total σ and the vector φ in V: the two
// lists of projections of X code its elements freely in the levels, the
// total of an element is the product in Q of all its slots, X is a finite
// abelian group, φ is an additive map of X to V, and the coordinate j < L
// of the vector of an element is the leading coefficient of its lifted
// slot of degree j.
var SlotGroupDef = slotGroupDefThm{family.Define(registry.DefEntry{
	Name:  "SlotGroupDef",
	Key:   "prop_1412b24a545d38dc",
	Const: "slot_group",
	Type: "num → " +
		"group_ops(num) → " +
		"(num → group_ops(num)) → " +
		"(num → num → num) → " +
		"group_ops(num) → " +
		"(num → num → num) → " +
		"group_ops(num) → " +
		"(prod(num, num) → num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"bool",
	Deps: []registry.EntryLike{RawSlotCodingDef, SlotPositionsDef},
	Equations: []string{
		"∀L:num. " +
			"∀Q:group_ops(num). " +
			"∀A₁:(num → group_ops(num)). " +
			"∀π:(num → num → num). " +
			"∀V:group_ops(num). " +
			"∀ψ:(num → num → num). " +
			"∀X:group_ops(num). " +
			"∀u:(prod(num, num) → num → num). " +
			"∀σ φ:(num → num). " +
			"    slot_group(L, Q, A₁, π, V, ψ, X, u, σ, φ) ⇔ " +
			"    raw_slot_coding(L, A₁, X, λx:num. λi:num. u((i, 0), x), λx:num. λi:num. u((i, 1), x)) ∧ " +
			"    (∀x:num. " +
			"        x ∈ X.carrier ⇒ " +
			"        σ(x) = module_sum(Q.mul, Q.one, slot_positions(L), λs:prod(num, num). u(s, x))) ∧ " +
			"    abelian_group_on(X) ∧ " +
			"    finite(X.carrier) ∧ " +
			"    group_homomorphism(X, V, φ) ∧ " +
			"    (∀b j:num. b ∈ X.carrier ∧ j < L ⇒ ψ(φ(b), j) = π(j, u((j, 0), b)))",
	},
	Reading: "The lift slots hold the chosen lifts of the digits and the remainder slots " +
		"what is left; the group is that of a leaf of the raw slot tree with its two readings.",
})}

// SlotTreeDef — the slot tree of depth n at the pitch η with the lengths L
// and the share tolerance ε: ε is nonnegative; the length halves from each
// depth below n to the next and is positive through the depth n; every
// sector of a leaf of the tree is nondegenerate; the near child of the root
// and the first far sector are ordered, bracket the root sector, and each
// takes a share of it within ε of one half; and at every far gate of depth
// below n the two children of the node do the same for the sector of the
// node.
var SlotTreeDef = slotTreeDefThm{family.Define(registry.DefEntry{
	Name:  "SlotTreeDef",
	Key:   "prop_8d4e0e53a1da83f1",
	Const: "slot_tree",
	Type:  "real → real → num → (num → num) → bool",
	Deps:  []registry.EntryLike{RootSectorDef, GateChildDef, FarSectorDef, LeafSectorDef},
	Equations: []string{
		"∀η ε:real. ∀n:num. ∀L:(num → num). " +
			"    slot_tree(η, ε, n, L) ⇔ " +
			"    &0 ≤ ε ∧ " +
			"    (∀d:num. d < n ⇒ L(d) = 2 * L(suc(d))) ∧ " +
			"    (∀d:num. d ≤ n ⇒ 0 < L(d)) ∧ " +
			"    (∀k:num. k ≤ 2 ^ n ⇒ fst(leaf_sector(η, n, k)) < snd(leaf_sector(η, n, k))) ∧ " +
			"    «shares»(gate_child(η, root_sector(η), 0), far_sector(η, 0, 0), root_sector(η)) ∧ " +
			"    (∀d j:num. " +
			"        d < n ∧ j < 2 ^ d ⇒ " +
			"        «shares»(far_sector(η, suc(d), 2 * j), " +
			"            far_sector(η, suc(d), 2 * j + 1), " +
			"            far_sector(η, d, j)))",
	},
	Abbrev: Abbrev{
		{Name: "shares", Text: "λI J O:prod(real, real). " +
			"    fst(I) ≤ snd(I) ∧ " +
			"    fst(J) ≤ snd(J) ∧ " +
			"    sector_between(I, O, J) ∧ " +
			"    |gate_share(I, J, O) - &1 / &2| ≤ ε ∧ " +
			"    |gate_share(J, I, O) - &1 / &2| ≤ ε"},
	},
	Reading: "The near leaf 0 has the length L(0) and the far leaves the length L(n); " +
		"the share of a child is what a depth signed by the slope loses through its gate.",
})}

// FreshInputsDef — m fresh inputs with the groups R, the sectors I and the
// rates t under the bound M: M is at least one, and every input j < m has
// a finite abelian group R(j) and a nondegenerate sector I(j), and a rate
// between zero and 1 − 1/M.
var FreshInputsDef = freshInputsDefThm{family.Define(registry.DefEntry{
	Name:  "FreshInputsDef",
	Key:   "prop_406abfb1dbc9541e",
	Const: "fresh_inputs",
	Type:  "num → (num → group_ops(num)) → (num → prod(real, real)) → (num → real) → real → bool",
	Equations: []string{
		"∀m:num. ∀R:(num → group_ops(num)). ∀I:(num → prod(real, real)). ∀t:(num → real). ∀M:real. " +
			"    fresh_inputs(m, R, I, t, M) ⇔ " +
			"    &1 ≤ M ∧ " +
			"    (∀j:num. j < m ⇒ abelian_group_on(R(j)) ∧ finite(R(j).carrier) ∧ fst(I(j)) < snd(I(j))) ∧ " +
			"    (∀j:num. j < m ⇒ &0 ≤ t(j) ∧ t(j) ≤ &1 - &1 / M)",
	},
	Reading: "The inputs are the variables of fresh_context(K, m, λj. R(j).carrier, I); the " +
		"rate of an input is the fraction of a slope at which its tap is placed below the origin.",
})}

// LeafLettersDef — a leaf of L digits on the sector J reads its letters in
// B and its labels in V off the words of m fresh inputs with the groups R,
// the sectors I and the rates t: the digit j < L is read at the input ι(j),
// an input on the sector J at the rate j/L; a word x has the letter a(x) in
// B whose digit j is x(ι(j)), and two words with the same inputs on J have
// the same letter; and the label y(i, x) lies in V with the coordinate j
// equal to x(ι(j)).
var LeafLettersDef = leafLettersDefThm{family.Define(registry.DefEntry{
	Name:  "LeafLettersDef",
	Key:   "prop_6e4e94439ef1240b",
	Const: "leaf_letters",
	Type: "num → " +
		"num → " +
		"(num → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → real) → " +
		"prod(real, real) → " +
		"(num → num) → " +
		"set(num) → " +
		"(num → num → num) → " +
		"((num → num) → num) → " +
		"group_ops(num) → " +
		"(num → num → num) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀L m:num. " +
			"∀R:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀t:(num → real). " +
			"∀J:prod(real, real). " +
			"∀ι:(num → num). " +
			"∀B:set(num). " +
			"∀v:(num → num → num). " +
			"∀a:((num → num) → num). " +
			"∀V:group_ops(num). " +
			"∀ψ:(num → num → num). " +
			"∀y:(D → (num → num) → num). " +
			"    leaf_letters(L, m, R, I, t, J, ι, B, v, a, V, ψ, y) ⇔ " +
			"    (∀j:num. j < L ⇒ ι(j) < m ∧ I(ι(j)) = J ∧ t(ι(j)) = &j / &L) ∧ " +
			"    (∀x:(num → num). x ∈ «words» ⇒ a(x) ∈ B ∧ (∀j:num. j < L ⇒ v(a(x), j) = x(ι(j)))) ∧ " +
			"    (∀x x₁:(num → num). " +
			"        x ∈ «words» ∧ x₁ ∈ «words» ∧ (∀j:num. j < m ∧ I(j) = J ⇒ x(j) = x₁(j)) ⇒ " +
			"        a(x) = a(x₁)) ∧ " +
			"    (∀i:D. ∀x:(num → num). " +
			"        x ∈ «words» ⇒ y(i, x) ∈ V.carrier ∧ (∀j:num. j < L ⇒ ψ(y(i, x), j) = x(ι(j))))",
	},
	Abbrev: Abbrev{
		{Name: "words", Text: "indexed_functions({j:num | j < m}, λj:num. 0, λj:num. R(j).carrier)"},
	},
	Reading: "The letter of a word is the letter of the leaf whose digits the word carries; " +
		"the label is its vector of digits in the code of the residue field. Both are the same at " +
		"every index of the limit system, the letter not depending on the index at all.",
})}
