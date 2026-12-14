# spin_geometry — Spin lifts, spinor bundles and the lifted metric connection

A Spin structure record `spin_structure_ops(A)` (`mk_spin_structure`) packs the half dimension, ambient Euclidean embedding, finite open cover, oriented real orthonormal tangent frames, Spin transition lifts, spinor projection bundle, local unitary spinor frames and lifted metric connection on a manifold `M: manifold_ops(A)`. A Spin atlas requires the oriented embedding, smooth tangent frames and smooth Clifford-valued lifts satisfying the cocycle identity. A spinor realization adds a finite smooth projection bundle with unitary local frames transforming by the explicit Spin representation.

Its connection is fixed by the local matrix one-form $-\frac14\sum_{a,b}\omega_{ab}c(e_a)c(e_b)$, where $\omega_{ab}=\langle F_a,dF_b\rangle$. This is the lift of the Levi–Civita connection, not an arbitrary Clifford-compatible connection. Exterior parity supplies the two graded `projection_bundle_ops(A)` bundles. All existence and descent assertions remain cards.

## Members

| Member | Statement or role |
|---|---|
| `SpinStructureOpsData` | Record `spin_structure_ops(A)` (`mk_spin_structure`) and field projections (`half_dim`, `ambient_dim`, `embedding`, `count`, `cover`, `frame`, `transition`, `bundle`, `spinor_frame`, `connection`) |
| `SpinAtlasDef` | Definition of `spin_atlas` |
| `spinorRealizationDef` | Definition of `spinor_realization` |
| `ParityDef` | Definition of `spinor_parity` |
| `localSpinConnectionDef` | Definition of `spin_local_connection` |
| `SpinConnectionDef` | Definition of `spinor_connection` |
| `FrameVectorDef` | Definition of `spin_frame_vector` |
| `SpinorBundleExists` | A compact Spin atlas admits a finite projection spinor realization — card |
| `GradedSpinorBundles` | The parity projections form smooth spinor bundles and split the total spinor bundle — card |
| `SpinConnectionExists` | The lifted metric connection exists in the projection realization — card |
| `FrameVector` | The selected tangent frame vectors invert the embedded orthonormal frame — card |
