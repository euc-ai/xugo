// Package probability holds probability measures, real processes, stopping times and martingales, the normal distribution, weak convergence, the central limit theorem and the Black–Scholes price of a European call.
package probability

import (
	_ "github.com/euc-ai/xugo/library/proofs/probability/entropy_budget"
	_ "github.com/euc-ai/xugo/library/proofs/probability/finite_probability"

	_ "github.com/euc-ai/xugo/library/proofs/probability/black_scholes"
	_ "github.com/euc-ai/xugo/library/proofs/probability/central_limit"
	_ "github.com/euc-ai/xugo/library/proofs/probability/conditional_distribution"
	_ "github.com/euc-ai/xugo/library/proofs/probability/conditional_independence"
	_ "github.com/euc-ai/xugo/library/proofs/probability/filtration"
	_ "github.com/euc-ai/xugo/library/proofs/probability/independence"
	_ "github.com/euc-ai/xugo/library/proofs/probability/lindeberg_bound"
	_ "github.com/euc-ai/xugo/library/proofs/probability/martingale/l2_martingale"
	_ "github.com/euc-ai/xugo/library/proofs/probability/martingale/martingale"
	_ "github.com/euc-ai/xugo/library/proofs/probability/martingale/optional_stopping"
	_ "github.com/euc-ai/xugo/library/proofs/probability/normal_convolution"
	_ "github.com/euc-ai/xugo/library/proofs/probability/normal_distribution"
	_ "github.com/euc-ai/xugo/library/proofs/probability/normal_moments"
	_ "github.com/euc-ai/xugo/library/proofs/probability/probability_kernel"
	_ "github.com/euc-ai/xugo/library/proofs/probability/probability_space"
	_ "github.com/euc-ai/xugo/library/proofs/probability/random_variable"
	_ "github.com/euc-ai/xugo/library/proofs/probability/stopping_time"
	_ "github.com/euc-ai/xugo/library/proofs/probability/variance_stopping"
	_ "github.com/euc-ai/xugo/library/proofs/probability/weak_convergence"
)
