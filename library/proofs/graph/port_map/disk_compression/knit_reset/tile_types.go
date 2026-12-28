package knit_reset

import . "github.com/euc-ai/xugo/library/authoring"

// The Go types of the reset deck. The members of the chapter state a tile over a type C of
// profiles, and these are the reset types; ResetRound reads them at the profiles of a kit, and the
// round types are the reset types at that instance.

// A label of a tile: a profile, a panel label and a separator label.
type resetLabel = TileLabel[C]

// A tile: a radius-one environment over labels, its own label and, at each port, the label and
// the port it reports behind it.
type resetTile = PortEnvironment[resetLabel]

// The socket of a tile at a port: its own label and the port, and the label and the port reported
// there.
type resetSocket = Prod[Prod[resetLabel, Nat], Prod[resetLabel, Nat]]

// A radius-one check: a vertex's input and label, then the ports, inputs and labels behind its
// four ports.
type resetCheck = Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]]

// A full record: a tile and the record of the old kit it carries.
type resetRecord = Prod[resetTile, D]

// The key of a full socket: a tile's label and port, and the code beside it.
type resetKey = Prod[Prod[resetLabel, Nat], Nat]

// The profile of the round, the type ResetRound takes for C: what the structure keeps of a
// record, its terminal, its bit, its heat, its exponent and its charges.
type roundProfile = Prod[Nat, Prod[Nat, Prod[Nat, Prod[Int, Fun[Nat, Int]]]]]

// A label at the profiles of the round.
type roundLabel = TileLabel[roundProfile]

// A tile at the profiles of the round.
type roundTile = PortEnvironment[roundLabel]

// The socket of a tile at the profiles of the round.
type roundSocket = Prod[Prod[roundLabel, Nat], Prod[roundLabel, Nat]]

// A full record at the profiles of the round.
type roundRecord = Prod[roundTile, D]
