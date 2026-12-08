// definitions.go — the chapters whose constants the statements spell. The
// chapter mints no constant of its own: the Tate module is tate_module's,
// the group of classes geometric_curve's, the Kummer classes kummer_pair's,
// the integer numerator numerator_companion's.

package curve_tate_module

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	_ "github.com/euc-ai/xugo/library/proofs/complex/finite_spectrum"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_zeta"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/numerator_companion"
)
