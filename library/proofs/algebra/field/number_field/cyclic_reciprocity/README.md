# cyclic_reciprocity — cyclic reciprocity and Frobenius characters

Compose with cyclic reciprocity. Surjectivity detects triviality and the uniformizer formula gives the values. For a nonfaithful character one may first pass to the fixed field of its kernel.

Follow the [proof route for H17](../../../../../erh_card_graph.md#h17) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `NfCyclotomicDef` | `nf_cyclotomic`: field_ops(complex) → (permutation(complex) → complex) → num → bool |
| `CyclicArtinDef` | `cyclic_artin`: field_ops(complex) → field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → permutation(complex)) → bool |

## Members

| Member | Statement |
|---|---|
| `FreshPrimeInertia` | [H35](../../../../../erh_card_graph.md#h35) There are arbitrarily large unramified primes p ≡ 1 mod n for the chosen field. After adjoining a primitive pth root, inertia realizes every nonzero residue exponent while fixing that field. — card |
| `CyclotomicLaw` | [H21](../../../../../erh_card_graph.md#h21) Over any base field a finite cyclotomic character modulo M has a matching Hecke character unramified with the prescribed arithmetic Frobenius values at all places of characteristic prime to M. — card |
| `SinglePlaceTest` | [H28](../../../../../erh_card_graph.md#h28) For a character of order n and a place v of residue size Q, there is a test extension on which the character is cyclotomic and some w above v has residue degree one. If v is unramified for the character, e is also one. — card |
| `FreshInertiaTwist` | [H29](../../../../../erh_card_graph.md#h29) Given a finite extension B/F, a single matchable test field N permits every g in G_F to be corrected by δ in G_B so that gδ belongs to G_N and χ(gδ) = χ(g). — card |
| `AnnihilatorPowerDescent` | [H23](../../../../../erh_card_graph.md#h23) For ψ in the norm annihilator of χ, one exponent k works over every finite extension L where χ restricted to L is matchable. Its kth power matches ψ pulled back by norm. — card |
| `FrobeniusDescent` | [H36](../../../../../erh_card_graph.md#h36) If one exponent k yields matching over every extension where χ is matchable, then χᵏ matches ψ over the original field. — card |
| `FaithfulMatch` | [H37](../../../../../erh_card_graph.md#h37) A unique finite Hecke character matches χ and generates its norm annihilator. — card |
| `UnramifiedMatch` | [H38](../../../../../erh_card_graph.md#h38) At every finite place where χ is trivial on inertia, its matching ψ is unramified and its value on every uniformizer equals the Frobenius value of χ. — card |
| `CyclicReciprocity` | [H16](../../../../../erh_card_graph.md#h16) Cyclic reciprocity gives a surjection from the idèle class group to Gal(E/F) with class norm kernel. It factors through one ray quotient and sends unramified uniformizers to arithmetic Frobenius. — card |
| `CyclicCharacters` | [H17](../../../../../erh_card_graph.md#h17) Every character of a cyclic Galois group pulls back to a finite Hecke character with matching unramified Euler values and the same triviality status. — card |
