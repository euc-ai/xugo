# holomorphic_integral — holomorphic dependence under an integral

One theorem, `HolomorphicIntegral`: an integral over a measure space of a family holomorphic in a complex parameter is holomorphic in the parameter, and its derivative is the integral of the pointwise derivative. The family is asked to be measurable, holomorphic off one null set, and dominated together with its derivative by an integrable function on a closed disk around each point. The lemmas the proof rests on (integrability from an almost-everywhere bound, the segment bound on a difference quotient, the integral of a difference quotient, differentiation under the integral at one point) are sections of the member, in `differentiation.go`.

## Members

| Member | Statement |
|---|---|
| `HolomorphicIntegral` | A measurable family holomorphic off a common null set integrates to a holomorphic function if both integrand and derivative have a common integrable bound on each small closed disk. Differentiation passes through the integral. |
