# k_pushforward — compact-support pushforward through a specified complex tubular neighborhood

A complex tubular presentation consists of a projection bundle (`projection_bundle_ops`) over the source and a homeomorphism from its total space onto an open neighborhood in the target, carrying the zero section to the specified embedding. The presentation includes the complex orientation; an arbitrary real tubular chart does not supply one.

Pushforward acts on compactly supported classes (`set(relative_triple(...))`) as the compact-support Thom map, followed by transport through the tubular homeomorphism and open extension. Independence of a geometric tubular choice is proved by its consumer from compatible germs and homotopies.

## Members

| Member | Statement or role |
|---|---|
| `TubularDef` | Definition of `k_tubular_presentation` |
| `PushforwardDef` | Definition of `kc_tubular_pushforward` |
| `PushforwardHomomorphism` | Tubular Thom pushforward is a group homomorphism — card |
| `TubeRestrictionIndependent` | Tubular maps agreeing near the zero section give the same pushforward — card |
