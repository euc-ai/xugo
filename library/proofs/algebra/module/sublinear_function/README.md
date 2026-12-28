# sublinear_function — sublinear functions on a real vector space and the inequality that pays one budget over finitely many places

A real vector space is a module M over the real ring, `module_on(real_ring, M)`, and its vectors are the elements of `M.carrier`. A real function C on it is sublinear when it is subadditive, C(y + z) ≤ C(y) + C(z), and positively homogeneous, C(t • y) = t · C(y) for t > 0. The chapter states both properties as hypotheses on the carrier and mints no constant; nothing is asked of a function off the carrier.

Its two statements are about a sublinear C and functions V whose increments C bounds: V(y + z) ≤ V(y) + C(z). `MoveBoundSubadditive` obtains subadditivity: a positively homogeneous C that bounds the increments of some V lying within a fixed distance of it is subadditive, by dilating the two vectors and dividing the bounded error out. `SublinearPlaceInequality` is the inequality of the title. Finitely many places v carry weights ω(v) ≥ 0 and functions V(v) of this kind, and a budget F bounds the weighted sum of C − V(v) whenever all the places are read at one vector. Then each place may be read at a vector a(v) of its own: C at the weighted sum of the a(v), less the weighted sum of the V(v, a(v)), is still at most F, and so is the increment of C from any vector b to b plus that weighted sum. No estimate made place by place gives this: the argument averages the common budget over a cube of translates, along which the backward differences of C telescope.

## Members

| Member | Statement |
|---|---|
| `MoveBoundSubadditive` | On a real vector space a positively homogeneous function C is subadditive as soon as some function V stays within a fixed distance L of it and has its increments bounded by C: V at y + z is at most V at y plus C at z. — card |
| `SublinearPlaceInequality` | For a subadditive, positively homogeneous C on a real vector space, places v of a finite set with weights ω(v) ≥ 0 and functions V(v) whose increments C bounds, a budget F for the weighted sum of C − V(v) at every common vector bounds C at the weighted sum of vectors a(v), one for each place, less the weighted sum of the V(v, a(v)): the budget is paid once. — card |
