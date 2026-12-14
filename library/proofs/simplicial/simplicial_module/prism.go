package simplicial_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_homotopy"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/registry"
)

// SimplicialModuleHomotopyChainHomotopy takes the alternating sum of the
// components of a linear simplicial homotopy to obtain a chain homotopy.
var SimplicialModuleHomotopyChainHomotopy = simplicialModuleHomotopyChainHomotopyThm{family.Add(registry.ProofEntry{
	Name:    "SimplicialModuleHomotopyChainHomotopy",
	Reading: "The prism identity reads the face identities of the simplicial homotopy.",
	Key:     "prop_cce2ec8a135858de",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀V:module_ops(A, B). " +
			"∀M:simplicial_ops(B). " +
			"∀W:module_ops(A, C). " +
			"∀N:simplicial_ops(C). " +
			"∀F G:(num → B → C). " +
			"∀H:(num → num → B → C).",
		Hypotheses: []string{
			"simplicial_module_homotopy(R, V, M, W, N, F, G, H)",
		},
		Conclusion: "chain_homotopy(R, face_complex(R, V, M), face_complex(R, W, N), F, G, «P»)",
		Abbrev: Abbrev{
			{Name: "P", Text: "λn:num. λx:B. " +
				"    module_sum(W.add, " +
				"        W.zero, " +
				"        0 .. n, " +
				"        λj:num. W.smul(alternating_sign(R.one, R.neg, j), H(n, j, x)))"},
			{Name: "prism sign", Text: "λi:num. alternating_sign(R.one, R.neg, i)"},
			{Name: "signed input", Text: "λj:num. X.smul(«prism sign»(j), u(j))"},
			{Name: "signed input sum", Text: "module_sum(X.add, X.zero, 0 .. b, «signed input»)"},
			{Name: "composite term", Text: "λi j:num. alternating_sign(f(i, u(j)), Y.neg, i + j)"},
			{Name: "prism grid", Text: "λa b:num. {p:prod(num, num) | fst(p) ≤ a ∧ snd(p) ≤ b}"},
			{Name: "prism off", Text: "λn:num. " +
				"    {p:prod(num, num) | " +
				"        p ∈ «prism grid»(n + 2, n + 1) ∧ (fst(p) < snd(p) ∨ snd(p) + 1 < fst(p))}"},
			{Name: "prism shift", Text: "λp:prod(num, num). " +
				"    COND(fst(p) ≤ snd(p), (fst(p), snd(p) + 1), (fst(p) + 1, snd(p)))"},
			{Name: "prism unshift", Text: "λp:prod(num, num). " +
				"    COND(fst(p) < snd(p), (fst(p), snd(p) - 1), (fst(p) - 1, snd(p)))"},
			{Name: "main diagonal index", Text: "λj:num. (j, j)"},
			{Name: "adjacent diagonal index", Text: "λj:num. (j + 1, j)"},
			{Name: "main diagonal", Text: "λn:num. image(«main diagonal index», 0 .. n + 1)"},
			{Name: "adjacent diagonal", Text: "λn:num. image(«adjacent diagonal index», 0 .. n + 1)"},
			{Name: "main diagonal terms", Text: "λj:num. L(«main diagonal index»(j))"},
			{Name: "adjacent diagonal terms", Text: "λj:num. L(«adjacent diagonal index»(j))"},
			{Name: "prism face", Text: "λi j:num. N.d(n + 2, i, H(n + 1, j, x))"},
			{Name: "face prism", Text: "λi j:num. H(n, j, M.d(n + 1, i, x))"},
			{Name: "signed prism face", Text: "λi j:num. alternating_sign(«prism face»(i, j), W.neg, i + j)"},
			{Name: "signed face prism", Text: "λi j:num. alternating_sign(«face prism»(i, j), W.neg, j + i)"},
			{Name: "left prism grid", Text: "λp:prod(num,num). «signed prism face»(fst(p), snd(p))"},
			{Name: "right prism grid", Text: "λp:prod(num,num). «signed face prism»(fst(p), snd(p))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			prismLinear := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀V:module_ops(A, B). " +
					"∀M:simplicial_ops(B). " +
					"∀W:module_ops(A, C). " +
					"∀N:simplicial_ops(C). " +
					"∀F G:(num → B → C). " +
					"∀H:(num → num → B → C). " +
					"∀n:num.",
				Hypotheses: []string{
					"simplicial_module_homotopy(R, V, M, W, N, F, G, H)",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «degree module»(n), " +
					"    restrict_module(W, N.simplices(n + 1)), " +
					"    λx:B. «P»(n, x))",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				V *Expr[ModuleOps[A, B]],
				M *Expr[SimplicialOps[B]],
				W *Expr[ModuleOps[A, C]],
				N *Expr[SimplicialOps[C]],
				F, G *Arrow2[Nat, B, C],
				H *Expr[Fun3[Nat, Nat, B, C]],
				n *Expr[Nat],
				h2 Fact,
			) {
				homotopyLaws := a.Unfolded(h2, SimplicialModuleHomotopy)
				components := a.Conjuncts(
					homotopyLaws,
					"the first endpoint is a linear simplicial map",
					"the last endpoint is a linear simplicial map",
					"the components form a simplicial homotopy",
					"each prism component is linear in its degree")
				zerothMap := a.Have(
					"the zeroth component is linear",
					"module_homomorphism(R, «degree module»(n), restrict_module(W, N.simplices(n + 1)), H(n, 0))",
					ByArith(At(components[3], n, a.TermAs[Nat]("0"))))
				sourceModule := a.Have(
					"the zeroth component has the degree n module as source",
					"module_on(R, «degree module»(n))",
					By(
						zerothMap,
						At(
							module_homomorphism.HomSource.Inst(
								TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
							R,
							a.TermAs[ModuleOps[A, B]]("«degree module»(n)"),
							a.TermAs[ModuleOps[A, C]]("restrict_module(W, N.simplices(n + 1))"),
							a.TermAs[Fun[B, C]]("H(n, 0)"))))
				targetModule := a.Have(
					"the zeroth component has the degree n plus one module as target",
					"module_on(R, restrict_module(W, N.simplices(n + 1)))",
					By(
						zerothMap,
						At(
							module_homomorphism.HomTarget.Inst(
								TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
							R,
							a.TermAs[ModuleOps[A, B]]("«degree module»(n)"),
							a.TermAs[ModuleOps[A, C]]("restrict_module(W, N.simplices(n + 1))"),
							a.TermAs[Fun[B, C]]("H(n, 0)"))))
				ring := a.Have(
					"the scalars form a commutative ring",
					"comm_ring_on(R)",
					By(
						targetModule,
						At(
							module.RingOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							a.TermAs[ModuleOps[A, C]]("restrict_module(W, N.simplices(n + 1))"))))
				signedMaps := a.Have(
					"each prism component is a linear map with a scalar sign",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ∈ 0 .. n",
						},
						Conclusion: "«prism sign»(j) ∈ R.carrier ∧ " +
							"module_homomorphism(R, «degree module»(n), restrict_module(W, N.simplices(n + 1)), H(n, j))",
					},
					Derive(func(step *Argument) {
						j := step.FixAs[Nat]("j")
						prismInRange := step.Assume()
						step.Show(
							"each prism component is a linear map with a scalar sign",
							By(
								prismInRange,
								At(components[3], n, j),
								At(num_segment.MembershipFromZero, j, n),
								At(comm_ring.AlternatingSignIn.Read(ring), j)))
					}))
				combination := a.Have(
					"the finite linear combination is linear",
					"module_homomorphism(R, "+
						"    «degree module»(n), "+
						"    restrict_module(W, N.simplices(n + 1)), "+
						"    λx:B. "+
						"        module_sum(restrict_module(W, N.simplices(n + 1)).add, "+
						"            restrict_module(W, N.simplices(n + 1)).zero, "+
						"            0 .. n, "+
						"            λj:num. restrict_module(W, N.simplices(n + 1)).smul(«prism sign»(j), H(n, j, x))))",
					By(
						sourceModule,
						targetModule,
						signedMaps,
						At(num_segment.Finite, a.TermAs[Nat]("0"), n),
						At(
							module_homomorphism.HomFiniteCombination.Inst(
								TypeBinder.BindB[A](), TypeBinder.BindD[B](), TypeBinder.BindE[C](), TypeBinder.BindI[Nat]()),
							R,
							a.TermAs[ModuleOps[A, B]]("«degree module»(n)"),
							a.TermAs[ModuleOps[A, C]]("restrict_module(W, N.simplices(n + 1))"),
							a.TermAs[Set[Nat]]("0 .. n"),
							a.TermAs[Fun[Nat, A]]("«prism sign»"),
							a.TermAs[Fun2[Nat, B, C]]("H(n)"))))
				a.Show(
					"the target term and its ambient module have the same operations",
					combination.Simp(Fwd(module_record.RestrictModuleFields)),
					By(combination))
			})

			onVertices := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀V:module_ops(A, B). " +
					"∀M:simplicial_ops(B). " +
					"∀W:module_ops(A, C). " +
					"∀N:simplicial_ops(C). " +
					"∀F G:(num → B → C). " +
					"∀H:(num → num → B → C). " +
					"∀x:B.",
				Hypotheses: []string{
					"simplicial_module_homotopy(R, V, M, W, N, F, G, H)",
					"x ∈ M.simplices(0)",
				},
				Conclusion: "F(0, x) + -G(0, x) = face_boundary(R, W, N.d, 1, «P»(0, x))",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				V *Expr[ModuleOps[A, B]],
				M *Expr[SimplicialOps[B]],
				W *Expr[ModuleOps[A, C]],
				N *Expr[SimplicialOps[C]],
				F, G *Arrow2[Nat, B, C],
				H *Expr[Fun3[Nat, Nat, B, C]],
				x *Expr[B],
				h2 Fact,
			) {
				given := a.Conjuncts(
					h2,
					"the homotopy between the endpoint maps",
					"the source vertex")
				linearLaws := a.Unfolded(given[0], SimplicialModuleHomotopy)
				components := a.Conjuncts(
					linearLaws,
					"the first endpoint is a linear simplicial map",
					"the last endpoint is a linear simplicial map",
					"the components form a simplicial homotopy",
					"each prism component is linear in its degree")
				targetSimplicialModule := a.Have(
					"the target is a simplicial module",
					"simplicial_module(R, W, N)",
					By(
						components[0],
						At(
							SimplicialModuleMap.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
							R,
							V,
							M,
							W,
							N,
							F)))
				targetModule := a.Have(
					"the target ambient module carries the two signed faces",
					"module_on(R, W)",
					By(
						targetSimplicialModule,
						At(AmbientModule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, W, N)))
				targetSimplicialSet := a.Have(
					"the target faces act on the simplices",
					"simplicial_set(N)",
					By(
						targetSimplicialModule,
						At(ModuleSimplicialSet.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, W, N)))
				faceIdentities := a.Unfolded(components[2], simplicial_homotopy.SimplicialHomotopy)
				homotopyFaces := a.Conjuncts(
					faceIdentities,
					"the first endpoint is simplicial",
					"the last endpoint is simplicial",
					"the prism components land one degree up",
					"the zeroth face gives the first endpoint",
					"the last face gives the last endpoint",
					"faces before a prism index decrease that index",
					"consecutive prism components share a face",
					"faces past the adjacent diagonal decrease the face index",
					"degeneracies at or before the prism index",
					"degeneracies past the prism index")
				prismComponentIn := homotopyFaces[2]
				firstEndpointFace := homotopyFaces[3]
				lastEndpointFace := homotopyFaces[4]
				edge := a.Have(
					"the zeroth prism component is an edge",
					"H(0, 0, x) ∈ N.simplices(1)",
					ByArith(given[1], At(prismComponentIn, a.TermAs[Nat]("0"), a.TermAs[Nat]("0"), x)))
				vertices := a.Have(
					"the vertices form a submodule",
					"submodule(R, W, N.simplices(0))",
					By(
						targetSimplicialModule,
						At(
							SimplicesSubmodule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							N,
							a.TermAs[Nat]("0"))))
				edges := a.Have(
					"the edges form a submodule",
					"submodule(R, W, N.simplices(1))",
					By(
						targetSimplicialModule,
						At(
							SimplicesSubmodule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							N,
							a.TermAs[Nat]("1"))))
				edgeIn := a.Have(
					"the edge lies in the ambient module",
					"H(0, 0, x) ∈ W.carrier",
					BySets(
						edge,
						edges,
						At(
							submodule.SubmoduleSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							a.TermAs[Set[C]]("N.simplices(1)"))))
				firstVertex := a.Have(
					"the zeroth face of the edge is a vertex",
					"N.d(1, 0, H(0, 0, x)) ∈ N.simplices(0)",
					ByArith(
						targetSimplicialSet,
						edge,
						At(
							simplicial_set.FaceIn.Inst[C](),
							N,
							a.TermAs[Nat]("0"),
							a.TermAs[Nat]("0"),
							a.TermAs[C]("H(0, 0, x)"))))
				firstFaceIn := a.Have(
					"the zeroth face is in the ambient module",
					"N.d(1, 0, H(0, 0, x)) ∈ W.carrier",
					BySets(
						firstVertex,
						vertices,
						At(
							submodule.SubmoduleSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							a.TermAs[Set[C]]("N.simplices(0)"))))
				lastVertex := a.Have(
					"the first face of the edge is a vertex",
					"N.d(1, 1, H(0, 0, x)) ∈ N.simplices(0)",
					ByArith(
						targetSimplicialSet,
						edge,
						At(
							simplicial_set.FaceIn.Inst[C](),
							N,
							a.TermAs[Nat]("0"),
							a.TermAs[Nat]("1"),
							a.TermAs[C]("H(0, 0, x)"))))
				lastFaceIn := a.Have(
					"the first face is in the ambient module",
					"N.d(1, 1, H(0, 0, x)) ∈ W.carrier",
					BySets(
						lastVertex,
						vertices,
						At(
							submodule.SubmoduleSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							a.TermAs[Set[C]]("N.simplices(0)"))))
				firstEndpoint := a.Have(
					"the zeroth face is the first endpoint",
					"N.d(1, 0, H(0, 0, x)) = F(0, x)",
					ByArith(given[1], At(firstEndpointFace, a.TermAs[Nat]("0"), x)))
				lastEndpoint := a.Have(
					"the first face is the last endpoint",
					"N.d(1, 1, H(0, 0, x)) = G(0, x)",
					ByArith(given[1], At(lastEndpointFace, a.TermAs[Nat]("0"), x)))
				edgeSign := a.Have(
					"the sign at zero fixes the prism edge",
					"«prism sign»(0) • H(0, 0, x) = H(0, 0, x)",
					Simp(Fwd(group.AlternatingSignDef)),
					By(edgeIn, At(module.SmulOne.Read(targetModule), a.TermAs[C]("H(0, 0, x)"))))
				firstFaceSign := a.Have(
					"the sign at zero fixes the zeroth face",
					"«prism sign»(0) • N.d(1, 0, H(0, 0, x)) = N.d(1, 0, H(0, 0, x))",
					Simp(Fwd(group.AlternatingSignDef)),
					By(firstFaceIn, At(module.SmulOne.Read(targetModule), a.TermAs[C]("N.d(1, 0, H(0, 0, x))"))))
				lastFaceSign := a.Have(
					"the sign at one negates the first face",
					"«prism sign»(1) • N.d(1, 1, H(0, 0, x)) = -N.d(1, 1, H(0, 0, x))",
					Simp(Fwd(nat_arith.OneIsSucZero), Fwd(group.AlternatingSignDef)),
					Simp(Rev(nat_arith.OneIsSucZero)),
					By(lastFaceIn, At(module.NegOneSmul.Read(targetModule), a.TermAs[C]("N.d(1, 1, H(0, 0, x))"))))
				vertexPrism := a.Have(
					"the prism on a vertex is its one edge",
					"«P»(0, x) = H(0, 0, x)",
					By(
						edgeIn,
						edgeSign,
						At(
							finite_sum.ModuleSumSegmentClauses.Read(module.AddMonoidOn.Read(targetModule)),
							a.TermAs[Fun[Nat, C]]("λj:num. «prism sign»(j) • H(0, j, x)"))))
				firstFaceSum := a.Have(
					"the initial boundary term is the zeroth face",
					"module_sum(W.add, W.zero, 0 .. 0, λi:num. «prism sign»(i) • N.d(1, i, H(0, 0, x))) = "+
						"N.d(1, 0, H(0, 0, x))",
					By(
						firstFaceIn,
						firstFaceSign,
						At(
							finite_sum.ModuleSumSegmentClauses.Read(module.AddMonoidOn.Read(targetModule)),
							a.TermAs[Fun[Nat, C]]("λi:num. «prism sign»(i) • N.d(1, i, H(0, 0, x))"))))
				negativeFaceIn := a.Have(
					"the negative of the first face lies in the ambient module",
					"-N.d(1, 1, H(0, 0, x)) ∈ W.carrier",
					By(
						lastFaceIn,
						At(group.InvIn.Read(module.AddGroupOn.Read(targetModule)), a.TermAs[C]("N.d(1, 1, H(0, 0, x))"))))
				onBoundary := a.Have(
					"both boundary terms lie in the ambient module",
					"∀i:num. i ≤ 1 ⇒ «prism sign»(i) • N.d(1, i, H(0, 0, x)) ∈ W.carrier",
					Derive(func(step *Argument) {
						step.FixAs[Nat]("i")
						faceInRange := step.Assume()
						boundaryIndices := step.Have(
							"the boundary has only the two vertex indices",
							"i = 0 ∨ i = 1",
							ByArith(faceInRange))
						step.Show(
							"both boundary terms lie in the ambient module",
							By(boundaryIndices, firstFaceIn, negativeFaceIn, firstFaceSign, lastFaceSign))
					}))
				edgeBoundary := a.Have(
					"the boundary of the edge is the difference of its two faces",
					"module_sum(W.add, W.zero, 0 .. 1, λi:num. «prism sign»(i) • N.d(1, i, H(0, 0, x))) = "+
						"N.d(1, 0, H(0, 0, x)) + -N.d(1, 1, H(0, 0, x))",
					Derive(func(step *Argument) {
						zeroSuccessor := step.Have(
							"the successor of zero is one",
							"0 + 1 = 1",
							ByArith())
						step.Show(
							"the boundary of the edge is the difference of its two faces",
							By(
								zeroSuccessor,
								onBoundary,
								firstFaceSum,
								lastFaceSign,
								At(
									finite_sum.ModuleSumSegmentClauses.Read(module.AddMonoidOn.Read(targetModule)),
									step.TermAs[Fun[Nat, C]]("λi:num. «prism sign»(i) • N.d(1, i, H(0, 0, x))"))))
					}))
				a.Show(
					"the two faces have the endpoint values",
					Simp(
						Fwd(FaceBoundaryDef),
						Fwd(vertexPrism),
						Fwd(edgeBoundary),
						Fwd(firstEndpoint),
						Fwd(lastEndpoint)),
					Basic())
			})

			signedComposition := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀X:module_ops(A, B). " +
					"∀Y:module_ops(A, C). " +
					"∀a b:num. " +
					"∀f:(num → B → C). " +
					"∀u:(num → B).",
				Hypotheses: []string{
					"module_on(R, Y)",
					"∀i:num. i ∈ 0 .. a ⇒ module_homomorphism(R, X, Y, f(i))",
					"∀j:num. j ∈ 0 .. b ⇒ u(j) ∈ X.carrier",
				},
				Conclusion: "module_sum(Y.add, " +
					"    Y.zero, " +
					"    0 .. a, " +
					"    λi:num. «prism sign»(i) • f(i, «signed input sum»)) = " +
					"module_sum(Y.add, " +
					"    Y.zero, " +
					"    0 .. a, " +
					"    λi:num. module_sum(Y.add, Y.zero, 0 .. b, λj:num. «composite term»(i, j)))",
			}, func(
				arg *Argument,
				R *Expr[RingOps[A]],
				X *Expr[ModuleOps[A, B]],
				Y *Expr[ModuleOps[A, C]],
				a, b *Expr[Nat],
				f *Arrow2[Nat, B, C],
				u *Arrow[Nat, B],
				h2 Fact,
			) {
				given := arg.Conjuncts(
					h2,
					"the target is a module",
					"each outer map is linear",
					"the inner values lie in the source module")
				ring := arg.Have(
					"the target module is over a commutative ring",
					"comm_ring_on(R)",
					By(given[0], At(module.RingOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, Y)))
				signsIn := arg.Have(
					"every sign belongs to the ring",
					"∀k:num. «prism sign»(k) ∈ R.carrier",
					By(comm_ring.AlternatingSignIn.Read(ring)))
				expandedRow := arg.Have(
					"moving the inner sum through one map expands its row",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k ∈ 0 .. a",
						},
						Conclusion: "«prism sign»(k) • f(k, «signed input sum») = " +
							"module_sum(Y.add, Y.zero, 0 .. b, λj:num. «composite term»(k, j))",
					},
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						rowMap := step.Have(
							"the outer map at the row index is linear",
							"module_homomorphism(R, X, Y, f(k))",
							By(indexInRange, At(given[1], k)))
						imageTerms := step.Have(
							"the images and their signed multiples lie in the target",
							"∀l:num. l ∈ 0 .. b ⇒ f(k, u(l)) ∈ Y.carrier ∧ «prism sign»(l) • f(k, u(l)) ∈ Y.carrier",
							Derive(func(step *Argument) {
								l := step.FixAs[Nat]("l")
								innerInRange := step.Assume()
								innerImage := step.Have(
									"the image of the inner vector lies in the target",
									"f(k, u(l)) ∈ Y.carrier",
									By(
										innerInRange,
										At(given[2], l),
										At(module_homomorphism.HomIn.Read(rowMap), step.TermAs[B]("u(l)"))))
								step.Show(
									"the images and their signed multiples lie in the target",
									By(
										innerImage,
										At(signsIn, l),
										At(module.SmulIn.Read(given[0]), step.TermAs[A]("«prism sign»(l)"), step.TermAs[C]("f(k, u(l))"))))
							}))
						innerSigns := step.Have(
							"the inner signs lie in the scalar ring",
							"∀l:num. l ∈ 0 .. b ⇒ «prism sign»(l) ∈ R.carrier",
							By(signsIn))
						imageSum := step.Have(
							"linearity carries the inner sum to the sum of its signed images",
							"f(k, «signed input sum») = "+
								"module_sum(Y.add, Y.zero, 0 .. b, λj:num. «prism sign»(j) • f(k, u(j)))",
							By(
								given[2],
								innerSigns,
								At(num_segment.Finite, step.TermAs[Nat]("0"), b),
								At(
									module_homomorphism.HomCombination.Read(rowMap),
									step.TermAs[Set[Nat]]("0 .. b"),
									step.TermAs[Fun[Nat, A]]("«prism sign»"),
									u)))
						signedImages := step.Have(
							"the signed images lie in the target",
							"∀l:num. l ∈ 0 .. b ⇒ «prism sign»(l) • f(k, u(l)) ∈ Y.carrier",
							By(imageTerms))
						scaledSum := step.Have(
							"the outer sign distributes across the row sum",
							"«prism sign»(k) • module_sum(Y.add, Y.zero, 0 .. b, λj:num. «prism sign»(j) • f(k, u(j))) = "+
								"module_sum(Y.add, Y.zero, 0 .. b, λl:num. «prism sign»(k) • «prism sign»(l) • f(k, u(l)))",
							By(
								At(signsIn, k),
								signedImages,
								At(num_segment.Finite, step.TermAs[Nat]("0"), b),
								At(
									module.ModuleSumSmul.Read(given[0]),
									step.TermAs[Set[Nat]]("0 .. b"),
									step.TermAs[A]("«prism sign»(k)"),
									step.TermAs[Fun[Nat, C]]("λj:num. «prism sign»(j) • f(k, u(j))"))))
						combinedSigns := step.Have(
							"the two signs combine into the sign at the sum of the indices",
							"∀l:num. l ∈ 0 .. b ⇒ «prism sign»(k) • «prism sign»(l) • f(k, u(l)) = «composite term»(k, l)",
							Derive(func(step *Argument) {
								l := step.FixAs[Nat]("l")
								innerInRange := step.Assume()
								imageIn := step.Have(
									"the image belongs to the target module",
									"f(k, u(l)) ∈ Y.carrier",
									By(innerInRange, At(imageTerms, l)))
								productSign := step.Have(
									"two scalings give one scaling by the product",
									"«prism sign»(k) * «prism sign»(l) • f(k, u(l)) = «prism sign»(k) • «prism sign»(l) • f(k, u(l))",
									By(
										imageIn,
										At(signsIn, k),
										At(signsIn, l),
										At(
											module.SmulMul.Read(given[0]),
											step.TermAs[A]("«prism sign»(k)"),
											step.TermAs[A]("«prism sign»(l)"),
											step.TermAs[C]("f(k, u(l))"))))
								step.Show(
									"the product sign negates at the combined exponent",
									By(
										imageIn,
										productSign,
										At(module.AlternatingSignSmul.Read(given[0]), k, l, step.TermAs[C]("f(k, u(l))"))))
							}))
						step.Show(
							"the row is the sum with combined signs",
							By(
								imageSum,
								scaledSum,
								combinedSigns,
								At(
									finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[C](), TypeBinder.BindD[Nat]()),
									step.TermAs[Op[C]]("Y.add"),
									step.TermAs[C]("Y.zero"),
									step.TermAs[Set[Nat]]("0 .. b"),
									step.TermAs[Fun[Nat, C]]("λl:num. «prism sign»(k) • «prism sign»(l) • f(k, u(l))"),
									step.TermAs[Fun[Nat, C]]("λj:num. «composite term»(k, j)"))))
					}))
				arg.Show(
					"the signed sums agree row by row",
					By(
						expandedRow,
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[C](), TypeBinder.BindD[Nat]()),
							arg.TermAs[Op[C]]("Y.add"),
							arg.TermAs[C]("Y.zero"),
							arg.TermAs[Set[Nat]]("0 .. a"),
							arg.TermAs[Fun[Nat, C]]("λk:num. «prism sign»(k) • f(k, «signed input sum»)"),
							arg.TermAs[Fun[Nat, C]](
								"λk:num. module_sum(Y.add, Y.zero, 0 .. b, λj:num. «composite term»(k, j))"))))
			})

			offDiagonalReindex := ctx.Lemma("∀n:num. "+
				"    image(«prism shift», «prism grid»(n + 1, n)) = «prism off»(n) ∧ "+
				"    injective_on(«prism grid»(n + 1, n), «prism shift»)", func(a *Argument, n *Expr[Nat]) {
				sourceBounds := a.Have(
					"the smaller rectangle bounds each coordinate",
					"∀p:prod(num, num). p ∈ «prism grid»(n + 1, n) ⇒ fst(p) ≤ n + 1 ∧ snd(p) ≤ n",
					BySets())
				offDiagonalBounds := a.Have(
					"the image region lies in the larger rectangle away from the diagonals",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"p ∈ «prism off»(n)",
						},
						Conclusion: "fst(p) ≤ n + 2 ∧ snd(p) ≤ n + 1 ∧ (fst(p) < snd(p) ∨ snd(p) + 1 < fst(p))",
					},
					BySets())
				shiftInto := a.Have(
					"shifting an index enters the off-diagonal region and the reverse shift recovers it",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"p ∈ «prism grid»(n + 1, n)",
						},
						Conclusion: "«prism shift»(p) ∈ «prism off»(n) ∧ «prism unshift»(«prism shift»(p)) = p",
					},
					Derive(func(step *Argument) {
						p := step.FixAs[Prod[Nat, Nat]]("p")
						indexInRectangle := step.Assume()
						step.Cases(step.TermAs[Bool]("fst(p) ≤ snd(p)"))
						step.When(
							"increase the homotopy index when the face index is at most it",
							func(branch *Argument, relativeOrder Fact) {
								shifted := branch.Have(
									"the shift increases the homotopy index",
									"«prism shift»(p) = (fst(p), snd(p) + 1)",
									Simp(Fwd(relativeOrder)),
									Basic())
								bounds := branch.Have(
									"the starting index lies in the smaller rectangle",
									"fst(p) ≤ n + 1 ∧ snd(p) ≤ n",
									By(indexInRectangle, At(sourceBounds, p)))
								shiftedBounds := branch.Have(
									"the shifted index is above the diagonal and within the larger rectangle",
									"fst(p) ≤ n + 2 ∧ snd(p) + 1 ≤ n + 1 ∧ (fst(p) < snd(p) + 1 ∨ snd(p) + 1 + 1 < fst(p))",
									ByArith(relativeOrder, bounds))
								aboveDiagonal := branch.Have(
									"the shifted homotopy index strictly exceeds the face index",
									"fst(p) < snd(p) + 1",
									ByArith(relativeOrder, bounds))
								shiftedIn := branch.Have(
									"the shifted pair is in the off-diagonal region",
									"(fst(p), snd(p) + 1) ∈ «prism off»(n)",
									BySets(
										shiftedBounds,
										At(
											pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p)"),
											branch.TermAs[Nat]("snd(p) + 1")),
										At(
											pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p)"),
											branch.TermAs[Nat]("snd(p) + 1"))))
								undoIncrement := branch.Have(
									"subtracting one recovers the old homotopy index",
									"snd(p) + 1 - 1 = snd(p)",
									ByArith())
								original := branch.Have(
									"the reverse shift recovers the original pair",
									"«prism unshift»((fst(p), snd(p) + 1)) = p",
									Simp(Fwd(aboveDiagonal), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(undoIncrement, At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), p)))
								branch.Show(
									"the shifted index lies in range and the two shifts undo one another",
									By(shifted, shiftedIn, original))
							})
						step.Otherwise(
							"increase the face index when it exceeds the homotopy index",
							func(branch *Argument, relativeOrder Fact) {
								shifted := branch.Have(
									"the shift increases the face index",
									"«prism shift»(p) = (fst(p) + 1, snd(p))",
									Simp(Fwd(relativeOrder)),
									Basic())
								bounds := branch.Have(
									"the starting index lies in the smaller rectangle",
									"fst(p) ≤ n + 1 ∧ snd(p) ≤ n",
									By(indexInRectangle, At(sourceBounds, p)))
								shiftedBounds := branch.Have(
									"the shifted index is beyond the adjacent diagonal in the larger rectangle",
									"fst(p) + 1 ≤ n + 2 ∧ snd(p) ≤ n + 1 ∧ (fst(p) + 1 < snd(p) ∨ snd(p) + 1 < fst(p) + 1)",
									ByArith(relativeOrder, bounds))
								belowDiagonal := branch.Have(
									"the face index is past the homotopy index",
									"¬(fst(p) + 1 < snd(p))",
									ByArith(relativeOrder, bounds))
								shiftedIn := branch.Have(
									"the shifted pair is in the off-diagonal region",
									"(fst(p) + 1, snd(p)) ∈ «prism off»(n)",
									BySets(
										shiftedBounds,
										At(
											pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p) + 1"),
											branch.TermAs[Nat]("snd(p)")),
										At(
											pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p) + 1"),
											branch.TermAs[Nat]("snd(p)"))))
								undoIncrement := branch.Have(
									"subtracting one recovers the old face index",
									"fst(p) + 1 - 1 = fst(p)",
									ByArith())
								original := branch.Have(
									"the reverse shift recovers the original pair",
									"«prism unshift»((fst(p) + 1, snd(p))) = p",
									Simp(Fwd(belowDiagonal), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(undoIncrement, At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), p)))
								branch.Show(
									"the shifted index lies in range and the two shifts undo one another",
									By(shifted, shiftedIn, original))
							})
					}))
				shiftBack := a.Have(
					"each off-diagonal index shifts back to its source",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"p ∈ «prism off»(n)",
						},
						Conclusion: "«prism unshift»(p) ∈ «prism grid»(n + 1, n) ∧ «prism shift»(«prism unshift»(p)) = p",
					},
					Derive(func(step *Argument) {
						p := step.FixAs[Prod[Nat, Nat]]("p")
						indexInRectangle := step.Assume()
						step.Cases(step.TermAs[Bool]("fst(p) < snd(p)"))
						step.When(
							"move the homotopy index down above the diagonal",
							func(branch *Argument, relativeOrder Fact) {
								shifted := branch.Have(
									"the reverse shift decreases the homotopy index",
									"«prism unshift»(p) = (fst(p), snd(p) - 1)",
									Simp(Fwd(relativeOrder)),
									Basic())
								bounds := branch.Have(
									"the original pair lies in the off-diagonal region",
									"fst(p) ≤ n + 2 ∧ snd(p) ≤ n + 1 ∧ (fst(p) < snd(p) ∨ snd(p) + 1 < fst(p))",
									By(indexInRectangle, At(offDiagonalBounds, p)))
								shiftedBounds := branch.Have(
									"the decreased homotopy index satisfies the smaller bounds",
									"fst(p) ≤ n + 1 ∧ snd(p) - 1 ≤ n",
									ByArith(relativeOrder, bounds))
								order := branch.Have(
									"the face index is at most the decreased homotopy index",
									"fst(p) ≤ snd(p) - 1",
									ByArith(relativeOrder, bounds))
								shiftedIn := branch.Have(
									"the new pair lies in the smaller rectangle",
									"(fst(p), snd(p) - 1) ∈ «prism grid»(n + 1, n)",
									BySets(
										shiftedBounds,
										At(
											pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p)"),
											branch.TermAs[Nat]("snd(p) - 1")),
										At(
											pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p)"),
											branch.TermAs[Nat]("snd(p) - 1"))))
								undoDecrement := branch.Have(
									"increasing the homotopy index recovers its old value",
									"snd(p) - 1 + 1 = snd(p)",
									ByArith(relativeOrder, bounds))
								original := branch.Have(
									"the forward shift recovers the original pair",
									"«prism shift»((fst(p), snd(p) - 1)) = p",
									Simp(Fwd(order), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(undoDecrement, At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), p)))
								branch.Show(
									"the shifted index lies in range and the two shifts undo one another",
									By(shifted, shiftedIn, original))
							})
						step.Otherwise(
							"move the face index down below the diagonal",
							func(branch *Argument, relativeOrder Fact) {
								shifted := branch.Have(
									"the reverse shift decreases the face index",
									"«prism unshift»(p) = (fst(p) - 1, snd(p))",
									Simp(Fwd(relativeOrder)),
									Basic())
								bounds := branch.Have(
									"the original pair lies in the off-diagonal region",
									"fst(p) ≤ n + 2 ∧ snd(p) ≤ n + 1 ∧ (fst(p) < snd(p) ∨ snd(p) + 1 < fst(p))",
									By(indexInRectangle, At(offDiagonalBounds, p)))
								shiftedBounds := branch.Have(
									"the decreased face index satisfies the smaller bounds",
									"fst(p) - 1 ≤ n + 1 ∧ snd(p) ≤ n",
									ByArith(relativeOrder, bounds))
								order := branch.Have(
									"the decreased face index still exceeds the homotopy index",
									"¬(fst(p) - 1 ≤ snd(p))",
									ByArith(relativeOrder, bounds))
								shiftedIn := branch.Have(
									"the new pair lies in the smaller rectangle",
									"(fst(p) - 1, snd(p)) ∈ «prism grid»(n + 1, n)",
									BySets(
										shiftedBounds,
										At(
											pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p) - 1"),
											branch.TermAs[Nat]("snd(p)")),
										At(
											pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											branch.TermAs[Nat]("fst(p) - 1"),
											branch.TermAs[Nat]("snd(p)"))))
								undoDecrement := branch.Have(
									"increasing the face index recovers its old value",
									"fst(p) - 1 + 1 = fst(p)",
									ByArith(relativeOrder, bounds))
								original := branch.Have(
									"the forward shift recovers the original pair",
									"«prism shift»((fst(p) - 1, snd(p))) = p",
									Simp(Fwd(order), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(undoDecrement, At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), p)))
								branch.Show(
									"the shifted index lies in range and the two shifts undo one another",
									By(shifted, shiftedIn, original))
							})
					}))
				imageContained := a.Have(
					"the image is contained in the off-diagonal region",
					"image(«prism shift», «prism grid»(n + 1, n)) ⊆ «prism off»(n)",
					BySets(shiftInto))
				imageSurjects := a.Have(
					"every off-diagonal point lies in the image",
					"«prism off»(n) ⊆ image(«prism shift», «prism grid»(n + 1, n))",
					BySets(shiftBack))
				shiftInjective := a.Have(
					"the reverse shift distinguishes the source indices",
					"injective_on(«prism grid»(n + 1, n), «prism shift»)",
					By(shiftInto, functions.InjectiveOnDef))
				a.Show(
					"the index shift is a bijection onto the off-diagonal region",
					By(imageContained, imageSurjects, shiftInjective, set_order.SubsetAntisym))
			})

			rectangle := ctx.Lemma("∀a b:num. "+
				"    «prism grid»(a, b) = set_cross(0 .. a, 0 .. b) ∧ finite(«prism grid»(a, b))", func(
				arg *Argument,
				a, b *Expr[Nat],
			) {
				asProduct := arg.Have(
					"the rectangle is the product of the index segments",
					"«prism grid»(a, b) = set_cross(0 .. a, 0 .. b)",
					BySets(set_product.InCrossProjections, num_segment.MembershipFromZero))
				productFinite := arg.Have(
					"the product of the two finite segments is finite",
					"finite(set_cross(0 .. a, 0 .. b))",
					By(
						At(num_segment.Finite, arg.TermAs[Nat]("0"), a),
						At(num_segment.Finite, arg.TermAs[Nat]("0"), b),
						At(
							finite_set.FiniteProduct.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
							arg.TermAs[Set[Nat]]("0 .. a"),
							arg.TermAs[Set[Nat]]("0 .. b"))))
				arg.Show(
					"the index rectangle is a finite product",
					By(asProduct, productFinite))
			})

			diagonalPartition := ctx.Lemma("∀n:num. "+
				"    «prism grid»(n + 2, n + 1) = "+
				"    «prism off»(n) ∪ («main diagonal»(n) ∪ «adjacent diagonal»(n)) ∧ "+
				"    disjoint(«prism off»(n), «main diagonal»(n) ∪ «adjacent diagonal»(n)) ∧ "+
				"    disjoint(«main diagonal»(n), «adjacent diagonal»(n)) ∧ "+
				"    injective_on(0 .. n + 1, «main diagonal index») ∧ "+
				"    injective_on(0 .. n + 1, «adjacent diagonal index»)", func(a *Argument, n *Expr[Nat]) {
				mainInto := a.Have(
					"the main-diagonal parametrization lands on the main diagonal",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k ∈ 0 .. n + 1",
						},
						Conclusion: "fst(«main diagonal index»(k)) ≤ n + 2 ∧ " +
							"snd(«main diagonal index»(k)) ≤ n + 1 ∧ " +
							"fst(«main diagonal index»(k)) = snd(«main diagonal index»(k))",
					},
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"the main-diagonal parametrization lands on the main diagonal",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							ByArith(indexInRange, At(num_segment.MembershipFromZero, k, step.TermAs[Nat]("n + 1"))))
					}))
				mainPreimage := a.Have(
					"the second coordinate parametrizes each main-diagonal point",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"fst(p) ≤ n + 2",
							"snd(p) ≤ n + 1",
							"fst(p) = snd(p)",
						},
						Conclusion: "snd(p) ∈ 0 .. n + 1 ∧ «main diagonal index»(snd(p)) = p",
					},
					Derive(func(step *Argument) {
						p := step.FixAs[Prod[Nat, Nat]]("p")
						diagonalBounds := step.Assume()
						step.Show(
							"the second coordinate parametrizes each main-diagonal point",
							By(
								Normalized,
								diagonalBounds,
								At(num_segment.MembershipFromZero, step.TermAs[Nat]("snd(p)"), step.TermAs[Nat]("n + 1")),
								At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), p)))
					}))
				mainDiagonal := a.Have(
					"the main diagonal has equal coordinates",
					"∀p:prod(num, num). p ∈ «main diagonal»(n) ⇔ fst(p) ≤ n + 2 ∧ snd(p) ≤ n + 1 ∧ fst(p) = snd(p)",
					BySets(mainInto, mainPreimage))
				mainInjective := a.Have(
					"the second coordinate determines the main-diagonal parameter",
					"injective_on(0 .. n + 1, «main diagonal index»)",
					By(functions.InjectiveOnDef, pairs.PairEq))
				adjacentInto := a.Have(
					"the adjacent-diagonal parametrization lands one step past the main diagonal",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k ∈ 0 .. n + 1",
						},
						Conclusion: "fst(«adjacent diagonal index»(k)) ≤ n + 2 ∧ " +
							"snd(«adjacent diagonal index»(k)) ≤ n + 1 ∧ " +
							"fst(«adjacent diagonal index»(k)) = snd(«adjacent diagonal index»(k)) + 1",
					},
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"the adjacent-diagonal parametrization lands one step past the main diagonal",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							ByArith(indexInRange, At(num_segment.MembershipFromZero, k, step.TermAs[Nat]("n + 1"))))
					}))
				adjacentPreimage := a.Have(
					"the second coordinate parametrizes each adjacent-diagonal point",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"fst(p) ≤ n + 2",
							"snd(p) ≤ n + 1",
							"fst(p) = snd(p) + 1",
						},
						Conclusion: "snd(p) ∈ 0 .. n + 1 ∧ «adjacent diagonal index»(snd(p)) = p",
					},
					Derive(func(step *Argument) {
						p := step.FixAs[Prod[Nat, Nat]]("p")
						diagonalBounds := step.Assume()
						step.Show(
							"the second coordinate parametrizes each adjacent-diagonal point",
							By(
								Normalized,
								diagonalBounds,
								At(num_segment.MembershipFromZero, step.TermAs[Nat]("snd(p)"), step.TermAs[Nat]("n + 1")),
								At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), p)))
					}))
				adjacentDiagonal := a.Have(
					"on the adjacent diagonal the face index is one greater",
					"∀p:prod(num, num). "+
						"    p ∈ «adjacent diagonal»(n) ⇔ fst(p) ≤ n + 2 ∧ snd(p) ≤ n + 1 ∧ fst(p) = snd(p) + 1",
					BySets(adjacentInto, adjacentPreimage))
				adjacentInjective := a.Have(
					"the second coordinate determines the adjacent-diagonal parameter",
					"injective_on(0 .. n + 1, «adjacent diagonal index»)",
					By(functions.InjectiveOnDef, pairs.PairEq))
				indexTrichotomy := a.Have(
					"the coordinates either lie off the diagonals or differ by zero or one",
					"∀p:prod(num, num). fst(p) < snd(p) ∨ snd(p) + 1 < fst(p) ∨ fst(p) = snd(p) ∨ fst(p) = snd(p) + 1",
					ByArith())
				partition := a.Have(
					"the two diagonals and the off-diagonal region cover the rectangle",
					"«prism grid»(n + 2, n + 1) = «prism off»(n) ∪ («main diagonal»(n) ∪ «adjacent diagonal»(n))",
					BySets(mainDiagonal, adjacentDiagonal, indexTrichotomy))
				outsideDiagonals := a.Have(
					"an off-diagonal point satisfies neither diagonal equation",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"fst(p) < snd(p) ∨ snd(p) + 1 < fst(p)",
						},
						Conclusion: "¬(fst(p) = snd(p) ∨ fst(p) = snd(p) + 1)",
					},
					ByArith())
				offDisjoint := a.Have(
					"the off-diagonal region is disjoint from the two diagonals",
					"disjoint(«prism off»(n), «main diagonal»(n) ∪ «adjacent diagonal»(n))",
					BySets(mainDiagonal, adjacentDiagonal, outsideDiagonals))
				differentDiagonals := a.Have(
					"the diagonal equations are incompatible",
					"∀p:prod(num, num). fst(p) = snd(p) ⇒ fst(p) ≠ snd(p) + 1",
					ByArith())
				diagonalsDisjoint := a.Have(
					"the two diagonals are disjoint",
					"disjoint(«main diagonal»(n), «adjacent diagonal»(n))",
					BySets(mainDiagonal, adjacentDiagonal, differentDiagonals))
				a.Show(
					"each index lies off the diagonals or on exactly one of them",
					By(partition, offDisjoint, diagonalsDisjoint, mainInjective, adjacentInjective))
			})

			cancelInversePairs := ctx.Lemma(Statement{
				Binders: "∀G:abelian_group_on(C). ∀a b u v:C.",
				Hypotheses: []string{
					"a ∈ G.carrier",
					"b ∈ G.carrier",
					"u ∈ G.carrier",
					"v ∈ G.carrier",
				},
				Conclusion: "G.inv(u) * (a * G.inv(v) * (v * b)) * u = a * b",
			}, func(arg *Argument, G abelian_group.AbelianGroupFact[on.G], a, b, u, v *Expr[C], h2 Fact) {
				inGroup := arg.Conjuncts(
					h2,
					"the first endpoint",
					"the last endpoint",
					"the sum off the diagonals",
					"the sum along the interior diagonal")
				inverseIn := arg.Have(
					"the inverse of the diagonal sum belongs to the group",
					"G.inv(v) ∈ G.carrier",
					By(inGroup[3], At(group.InvIn.Read(abelian_group.GroupOn.Read(G)), v)))
				prefixIn := arg.Have(
					"the first endpoint times that inverse is in the group",
					"a * G.inv(v) ∈ G.carrier",
					By(
						inGroup[0],
						inverseIn,
						At(group.MulIn.Read(abelian_group.GroupOn.Read(G)), a, arg.TermAs[C]("G.inv(v)"))))
				endpointsIn := arg.Have(
					"the product of the endpoints belongs to the group",
					"a * b ∈ G.carrier",
					By(inGroup[0], inGroup[1], At(group.MulIn.Read(abelian_group.GroupOn.Read(G)), a, b)))
				otherInverseIn := arg.Have(
					"the inverse of the other sum belongs to the group",
					"G.inv(u) ∈ G.carrier",
					By(inGroup[2], At(group.InvIn.Read(abelian_group.GroupOn.Read(G)), u)))
				diagonalCancellation := arg.Have(
					"regroup to cancel the opposite diagonal sums",
					"a * G.inv(v) * (v * b) = a * b",
					By(
						inGroup[0],
						inGroup[1],
						inGroup[3],
						prefixIn,
						At(group.AssocOn.Read(abelian_group.GroupOn.Read(G)), arg.TermAs[C]("a * G.inv(v)"), v, b),
						At(group.InvMulCancelRightOn.Read(abelian_group.GroupOn.Read(G)), v, a)))
				arg.Show(
					"commute the other inverse past the endpoint product and cancel it",
					By(
						endpointsIn,
						inGroup[2],
						otherInverseIn,
						diagonalCancellation,
						At(abelian_group.CommOn.Read(G), arg.TermAs[C]("G.inv(u)"), arg.TermAs[C]("a * b")),
						At(group.InvMulCancelRightOn.Read(abelian_group.GroupOn.Read(G)), u, arg.TermAs[C]("a * b"))))
			})

			cancelPrismTerms := ctx.Lemma(Statement{
				Binders: "∀G:abelian_group_on(C). ∀n:num. ∀L T:(prod(num, num) → C).",
				Hypotheses: []string{
					"∀p:prod(num, num). p ∈ «prism grid»(n + 2, n + 1) ⇒ L(p) ∈ G.carrier",
					"∀p:prod(num, num). p ∈ «prism grid»(n + 1, n) ⇒ T(p) ∈ G.carrier",
					"∀p:prod(num, num). p ∈ «prism grid»(n + 1, n) ⇒ L(«prism shift»(p)) = G.inv(T(p))",
					"∀j:num. j ∈ 0 .. n ⇒ L(«main diagonal index»(j + 1)) = G.inv(L(«adjacent diagonal index»(j)))",
				},
				Conclusion: "module_sum(G.mul, G.one, «prism grid»(n + 2, n + 1), L) * " +
					"module_sum(G.mul, G.one, «prism grid»(n + 1, n), T) = " +
					"L(«main diagonal index»(0)) * L(«adjacent diagonal index»(n + 1))",
			}, func(
				a *Argument,
				G abelian_group.AbelianGroupFact[on.G],
				n *Expr[Nat],
				L, T *Arrow[Prod[Nat, Nat], C],
				h2 Fact,
			) {
				given := a.Conjuncts(
					h2,
					"the large rectangle lies in the group",
					"the small rectangle lies in the group",
					"matched off-diagonal terms are inverses",
					"consecutive diagonal terms are inverses")
				largeFinite := a.Have(
					"the larger index rectangle is finite",
					"finite(«prism grid»(n + 2, n + 1))",
					By(At(rectangle, a.TermAs[Nat]("n + 2"), a.TermAs[Nat]("n + 1"))))
				smallFinite := a.Have(
					"the smaller index rectangle is finite",
					"finite(«prism grid»(n + 1, n))",
					By(At(rectangle, a.TermAs[Nat]("n + 1"), n)))
				partition := a.Have(
					"the larger rectangle splits into the off-diagonal region and the adjacent diagonals",
					"«prism grid»(n + 2, n + 1) = «prism off»(n) ∪ («main diagonal»(n) ∪ «adjacent diagonal»(n))",
					By(At(diagonalPartition, n)))
				disjointPieces := a.Have(
					"the three index regions are disjoint",
					"disjoint(«prism off»(n), «main diagonal»(n) ∪ «adjacent diagonal»(n)) ∧ "+
						"disjoint(«main diagonal»(n), «adjacent diagonal»(n))",
					By(At(diagonalPartition, n)))
				diagonalInjections := a.Have(
					"each diagonal parametrization is injective",
					"injective_on(0 .. n + 1, «main diagonal index») ∧ "+
						"injective_on(0 .. n + 1, «adjacent diagonal index»)",
					By(At(diagonalPartition, n)))
				shiftBijection := a.Have(
					"the shift identifies the smaller rectangle with the off-diagonal region",
					"image(«prism shift», «prism grid»(n + 1, n)) = «prism off»(n) ∧ "+
						"injective_on(«prism grid»(n + 1, n), «prism shift»)",
					By(At(offDiagonalReindex, n)))
				offSubset := a.Have(
					"the off-diagonal region lies in the larger rectangle",
					"«prism off»(n) ⊆ «prism grid»(n + 2, n + 1)",
					BySets())
				offFinite := a.Have(
					"the off-diagonal region is finite",
					"finite(«prism off»(n))",
					By(
						largeFinite,
						offSubset,
						At(
							finite_set.FiniteSubset.Inst[Prod[Nat, Nat]](),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism off»(n)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 2, n + 1)"))))
				bandSubset := a.Have(
					"the two diagonals lie in the larger rectangle",
					"«main diagonal»(n) ∪ «adjacent diagonal»(n) ⊆ «prism grid»(n + 2, n + 1)",
					BySets(partition))
				bandFinite := a.Have(
					"the union of the diagonals is finite",
					"finite(«main diagonal»(n) ∪ «adjacent diagonal»(n))",
					By(
						largeFinite,
						bandSubset,
						At(
							finite_set.FiniteSubset.Inst[Prod[Nat, Nat]](),
							a.TermAs[Set[Prod[Nat, Nat]]]("«main diagonal»(n) ∪ «adjacent diagonal»(n)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 2, n + 1)"))))
				mainSubset := a.Have(
					"the main diagonal lies in the larger rectangle",
					"«main diagonal»(n) ⊆ «prism grid»(n + 2, n + 1)",
					BySets(partition))
				mainFinite := a.Have(
					"the main diagonal is finite",
					"finite(«main diagonal»(n))",
					By(
						largeFinite,
						mainSubset,
						At(
							finite_set.FiniteSubset.Inst[Prod[Nat, Nat]](),
							a.TermAs[Set[Prod[Nat, Nat]]]("«main diagonal»(n)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 2, n + 1)"))))
				adjacentSubset := a.Have(
					"the adjacent diagonal lies in the larger rectangle",
					"«adjacent diagonal»(n) ⊆ «prism grid»(n + 2, n + 1)",
					BySets(partition))
				adjacentFinite := a.Have(
					"the adjacent diagonal is finite",
					"finite(«adjacent diagonal»(n))",
					By(
						largeFinite,
						adjacentSubset,
						At(
							finite_set.FiniteSubset.Inst[Prod[Nat, Nat]](),
							a.TermAs[Set[Prod[Nat, Nat]]]("«adjacent diagonal»(n)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 2, n + 1)"))))
				partitionTerms := a.Have(
					"every term in the partition belongs to the group",
					Statement{
						Binders:    "∀q:prod(num, num).",
						Hypotheses: []string{"q ∈ «prism off»(n) ∨ q ∈ «main diagonal»(n) ∪ «adjacent diagonal»(n)"},
						Conclusion: "L(q) ∈ G.carrier",
					},
					BySets(partition, given[0]))
				diagonalTerms := a.Have(
					"the terms on both diagonals belong to the group",
					"∀q:prod(num, num). q ∈ «main diagonal»(n) ∨ q ∈ «adjacent diagonal»(n) ⇒ L(q) ∈ G.carrier",
					BySets(partition, given[0]))
				shiftedTerms := a.Have(
					"each shifted term is the inverse of a group element",
					"∀q:prod(num, num). q ∈ «prism grid»(n + 1, n) ⇒ L(«prism shift»(q)) ∈ G.carrier",
					Derive(func(step *Argument) {
						q := step.FixAs[Prod[Nat, Nat]]("q")
						pairInRectangle := step.Assume()
						step.Show(
							"each shifted term is the inverse of a group element",
							By(
								pairInRectangle,
								At(given[2], q),
								At(given[1], q),
								At(group.InvIn.Read(abelian_group.GroupOn.Read(G)), step.TermAs[C]("T(q)"))))
					}))
				mainTerms := a.Have(
					"the main-diagonal terms lie in the group",
					"∀k:num. k ∈ 0 .. n + 1 ⇒ «main diagonal terms»(k) ∈ G.carrier",
					BySets(mainSubset, given[0]))
				mainRange := a.Have(
					"the main-diagonal terms lie in the group up to the last index",
					"∀k:num. k ≤ n + 1 ⇒ «main diagonal terms»(k) ∈ G.carrier",
					By(mainTerms, num_segment.MembershipFromZero))
				adjacentTerms := a.Have(
					"the adjacent-diagonal terms lie in the group",
					"∀k:num. k ∈ 0 .. n + 1 ⇒ «adjacent diagonal terms»(k) ∈ G.carrier",
					BySets(adjacentSubset, given[0]))
				adjacentRange := a.Have(
					"the adjacent-diagonal terms lie in the group up to the last index",
					"∀k:num. k ≤ n + 1 ⇒ «adjacent diagonal terms»(k) ∈ G.carrier",
					By(adjacentTerms, num_segment.MembershipFromZero))
				splitRectangle := a.Have(
					"split the large sum at the two diagonals",
					"module_sum(G.mul, G.one, «prism grid»(n + 2, n + 1), L) = "+
						"module_sum(G.mul, G.one, «prism off»(n), L) * "+
						"module_sum(G.mul, G.one, «main diagonal»(n) ∪ «adjacent diagonal»(n), L)",
					By(
						offFinite,
						bandFinite,
						disjointPieces,
						partition,
						partitionTerms,
						At(
							finite_sum.ModuleSumDisjointUnion.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism off»(n)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«main diagonal»(n) ∪ «adjacent diagonal»(n)"),
							L)))
				splitDiagonals := a.Have(
					"split the diagonal sum into its two diagonals",
					"module_sum(G.mul, G.one, «main diagonal»(n) ∪ «adjacent diagonal»(n), L) = "+
						"module_sum(G.mul, G.one, «main diagonal»(n), L) * "+
						"module_sum(G.mul, G.one, «adjacent diagonal»(n), L)",
					By(
						mainFinite,
						adjacentFinite,
						disjointPieces,
						diagonalTerms,
						At(
							finite_sum.ModuleSumDisjointUnion.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Set[Prod[Nat, Nat]]]("«main diagonal»(n)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«adjacent diagonal»(n)"),
							L)))
				shiftedSum := a.Have(
					"reindex the off-diagonal sum by the shift",
					"module_sum(G.mul, G.one, «prism off»(n), L) = "+
						"module_sum(G.mul, G.one, «prism grid»(n + 1, n), λq:prod(num, num). L(«prism shift»(q)))",
					By(
						smallFinite,
						shiftBijection,
						shiftedTerms,
						At(
							finite_sum.ModuleSumImage.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 1, n)"),
							a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«prism shift»"),
							L)))
				oppositeTerms := a.Have(
					"each shifted term is the inverse of the matching small-rectangle term",
					"module_sum(G.mul, G.one, «prism grid»(n + 1, n), λq:prod(num, num). L(«prism shift»(q))) = "+
						"module_sum(G.mul, G.one, «prism grid»(n + 1, n), λq:prod(num, num). G.inv(T(q)))",
					By(
						given[2],
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[C](), TypeBinder.BindD[Prod[Nat, Nat]]()),
							a.TermAs[Op[C]]("G.mul"),
							a.TermAs[C]("G.one"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 1, n)"),
							a.TermAs[Fun[Prod[Nat, Nat], C]]("λq:prod(num, num). L(«prism shift»(q))"),
							a.TermAs[Fun[Prod[Nat, Nat], C]]("λq:prod(num, num). G.inv(T(q))"))))
				oppositeSum := a.Have(
					"the sum of inverses is the inverse of the sum",
					"module_sum(G.mul, G.one, «prism grid»(n + 1, n), λq:prod(num, num). G.inv(T(q))) = "+
						"G.inv(module_sum(G.mul, G.one, «prism grid»(n + 1, n), T))",
					By(
						smallFinite,
						given[1],
						At(finite_sum.ModuleSumNeg.Read(G), a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 1, n)"), T)))
				mainSum := a.Have(
					"read the main diagonal in the order of its second coordinate",
					"module_sum(G.mul, G.one, «main diagonal»(n), L) = "+
						"module_sum(G.mul, G.one, 0 .. n + 1, «main diagonal terms»)",
					By(
						diagonalInjections,
						mainTerms,
						At(num_segment.Finite, a.TermAs[Nat]("0"), a.TermAs[Nat]("n + 1")),
						At(
							finite_sum.ModuleSumImage.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Set[Nat]]("0 .. n + 1"),
							a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«main diagonal index»"),
							L)))
				adjacentSum := a.Have(
					"read the adjacent diagonal in the order of its second coordinate",
					"module_sum(G.mul, G.one, «adjacent diagonal»(n), L) = "+
						"module_sum(G.mul, G.one, 0 .. n + 1, «adjacent diagonal terms»)",
					By(
						diagonalInjections,
						adjacentTerms,
						At(num_segment.Finite, a.TermAs[Nat]("0"), a.TermAs[Nat]("n + 1")),
						At(
							finite_sum.ModuleSumImage.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Set[Nat]]("0 .. n + 1"),
							a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«adjacent diagonal index»"),
							L)))
				mainFirst := a.Have(
					"separate the first term of the main diagonal",
					"module_sum(G.mul, G.one, 0 .. n + 1, «main diagonal terms») = "+
						"«main diagonal terms»(0) * module_sum(G.mul, G.one, 0 .. n, λj:num. «main diagonal terms»(j + 1))",
					By(
						mainRange,
						At(
							finite_sum.ModuleSumSegmentFirst.Read(abelian_group.MonoidOn.Read(G)),
							n,
							a.TermAs[Fun[Nat, C]]("«main diagonal terms»"))))
				adjacentLast := a.Have(
					"separate the last term of the adjacent diagonal",
					"module_sum(G.mul, G.one, 0 .. n + 1, «adjacent diagonal terms») = "+
						"module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms») * «adjacent diagonal terms»(n + 1)",
					By(
						adjacentRange,
						At(
							finite_sum.ModuleSumSegmentClauses.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Fun[Nat, C]]("«adjacent diagonal terms»"))))
				adjacentPrefixTerms := a.Have(
					"the prefix of the adjacent diagonal takes values in the group",
					"∀j:num. j ∈ 0 .. n ⇒ «adjacent diagonal terms»(j) ∈ G.carrier",
					ByArith(adjacentTerms, num_segment.MembershipFromZero))
				pairedDiagonals := a.Have(
					"the main-diagonal tail is the sum of the negatives of the adjacent-diagonal prefix",
					"module_sum(G.mul, G.one, 0 .. n, λj:num. «main diagonal terms»(j + 1)) = "+
						"module_sum(G.mul, G.one, 0 .. n, λj:num. G.inv(«adjacent diagonal terms»(j)))",
					By(
						given[3],
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[C](), TypeBinder.BindD[Nat]()),
							a.TermAs[Op[C]]("G.mul"),
							a.TermAs[C]("G.one"),
							a.TermAs[Set[Nat]]("0 .. n"),
							a.TermAs[Fun[Nat, C]]("λj:num. «main diagonal terms»(j + 1)"),
							a.TermAs[Fun[Nat, C]]("λj:num. G.inv(«adjacent diagonal terms»(j))"))))
				inverseFarPrefix := a.Have(
					"the main-diagonal tail is opposite the adjacent-diagonal prefix",
					"module_sum(G.mul, G.one, 0 .. n, λj:num. G.inv(«adjacent diagonal terms»(j))) = "+
						"G.inv(module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms»))",
					By(
						adjacentPrefixTerms,
						At(num_segment.Finite, a.TermAs[Nat]("0"), n),
						At(
							finite_sum.ModuleSumNeg.Read(G),
							a.TermAs[Set[Nat]]("0 .. n"),
							a.TermAs[Fun[Nat, C]]("«adjacent diagonal terms»"))))
				firstIn := a.Have(
					"the first endpoint is a group element",
					"«main diagonal terms»(0) ∈ G.carrier",
					ByArith(At(mainRange, a.TermAs[Nat]("0"))))
				lastIn := a.Have(
					"the last endpoint is a group element",
					"«adjacent diagonal terms»(n + 1) ∈ G.carrier",
					ByArith(At(adjacentRange, a.TermAs[Nat]("n + 1"))))
				diagonalSumIn := a.Have(
					"the sum of the adjacent-diagonal prefix belongs to the group",
					"module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms») ∈ G.carrier",
					By(
						adjacentPrefixTerms,
						At(num_segment.Finite, a.TermAs[Nat]("0"), n),
						At(
							finite_sum.ModuleSumIn.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Set[Nat]]("0 .. n"),
							a.TermAs[Fun[Nat, C]]("«adjacent diagonal terms»"))))
				smallSumIn := a.Have(
					"the small-rectangle sum belongs to the group",
					"module_sum(G.mul, G.one, «prism grid»(n + 1, n), T) ∈ G.carrier",
					By(
						given[1],
						smallFinite,
						At(
							finite_sum.ModuleSumIn.Read(abelian_group.MonoidOn.Read(G)),
							a.TermAs[Set[Prod[Nat, Nat]]]("«prism grid»(n + 1, n)"),
							T)))
				offCancels := a.Have(
					"the off-diagonal sum is the inverse of the small-rectangle sum",
					"module_sum(G.mul, G.one, «prism off»(n), L) = "+
						"G.inv(module_sum(G.mul, G.one, «prism grid»(n + 1, n), T))",
					Simp(Fwd(shiftedSum), Fwd(oppositeTerms), Fwd(oppositeSum)),
					Basic())
				diagonalsTelescope := a.Have(
					"the diagonal sums consist of the endpoints and the opposing interior sums",
					"module_sum(G.mul, G.one, «main diagonal»(n) ∪ «adjacent diagonal»(n), L) = "+
						"«main diagonal terms»(0) * "+
						"G.inv(module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms»)) * "+
						"(module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms») * «adjacent diagonal terms»(n + 1))",
					Simp(
						Fwd(splitDiagonals),
						Fwd(mainSum),
						Fwd(adjacentSum),
						Fwd(mainFirst),
						Fwd(adjacentLast),
						Fwd(pairedDiagonals),
						Fwd(inverseFarPrefix)),
					Basic())
				endpointProduct := a.Have(
					"the interior diagonal and off-diagonal sums cancel with their inverse sums",
					"G.inv(module_sum(G.mul, G.one, «prism grid»(n + 1, n), T)) * "+
						"(«main diagonal terms»(0) * "+
						"    G.inv(module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms»)) * "+
						"    (module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms») * "+
						"        «adjacent diagonal terms»(n + 1))) * "+
						"module_sum(G.mul, G.one, «prism grid»(n + 1, n), T) = "+
						"«main diagonal terms»(0) * «adjacent diagonal terms»(n + 1)",
					By(
						G,
						firstIn,
						lastIn,
						smallSumIn,
						diagonalSumIn,
						At(
							ctx.AtTypeVars(cancelInversePairs, TypeBinder.BindC[C]()),
							a.Term("G"),
							a.TermAs[C]("«main diagonal terms»(0)"),
							a.TermAs[C]("«adjacent diagonal terms»(n + 1)"),
							a.TermAs[C]("module_sum(G.mul, G.one, «prism grid»(n + 1, n), T)"),
							a.TermAs[C]("module_sum(G.mul, G.one, 0 .. n, «adjacent diagonal terms»)"))))
				a.Show(
					"only the first and last diagonal terms survive",
					Simp(Fwd(splitRectangle), Fwd(offCancels), Fwd(diagonalsTelescope), Fwd(endpointProduct)),
					Basic())
			})

			nextSign := ctx.Lemma("∀z:C. ∀neg:(C → C). ∀k:num. "+
				"    alternating_sign(z, neg, k + 1) = neg(alternating_sign(z, neg, k))", func(a *Argument) {
				a.Show(
					"one more index negates the signed term",
					Simp(Rev(nat_arith.Add1), Fwd(group.AlternatingSignDef)),
					Basic())
			})

			inPositiveDegree := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀V:module_ops(A, B). " +
					"∀M:simplicial_ops(B). " +
					"∀W:module_ops(A, C). " +
					"∀N:simplicial_ops(C). " +
					"∀F G:(num → B → C). " +
					"∀H:(num → num → B → C). " +
					"∀n:num. " +
					"∀x:B.",
				Hypotheses: []string{
					"simplicial_module_homotopy(R, V, M, W, N, F, G, H)",
					"x ∈ M.simplices(n + 1)",
				},
				Conclusion: "F(n + 1, x) + -G(n + 1, x) = " +
					"face_boundary(R, W, N.d, n + 2, «P»(n + 1, x)) + «P»(n, face_boundary(R, V, M.d, n + 1, x))",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				V *Expr[ModuleOps[A, B]],
				M *Expr[SimplicialOps[B]],
				W *Expr[ModuleOps[A, C]],
				N *Expr[SimplicialOps[C]],
				F, G *Arrow2[Nat, B, C],
				H *Expr[Fun3[Nat, Nat, B, C]],
				n *Expr[Nat],
				x *Expr[B],
				h2 Fact,
			) {
				given := a.Conjuncts(
					h2,
					"the homotopy between the endpoint maps",
					"the source simplex in positive degree")
				linearLaws := a.Unfolded(given[0], SimplicialModuleHomotopy)
				components := a.Conjuncts(
					linearLaws,
					"the first endpoint is a linear simplicial map",
					"the last endpoint is a linear simplicial map",
					"the components form a simplicial homotopy",
					"each prism component is linear in its degree")
				faceIdentities := a.Unfolded(components[2], simplicial_homotopy.SimplicialHomotopy)
				homotopyFaces := a.Conjuncts(
					faceIdentities,
					"the first endpoint is simplicial",
					"the last endpoint is simplicial",
					"the prism components land one degree up",
					"the zeroth face gives the first endpoint",
					"the last face gives the last endpoint",
					"faces before a prism index decrease that index",
					"consecutive prism components share a face",
					"faces past the adjacent diagonal decrease the face index",
					"degeneracies at or before the prism index",
					"degeneracies past the prism index")
				prismComponentIn := homotopyFaces[2]
				firstEndpointFace := homotopyFaces[3]
				lastEndpointFace := homotopyFaces[4]
				faceBeforePrism := homotopyFaces[5]
				commonPrismFace := homotopyFaces[6]
				faceAfterPrism := homotopyFaces[7]
				sourceSimplicialModule := a.Have(
					"the source is a simplicial module",
					"simplicial_module(R, V, M)",
					By(
						components[0],
						At(
							SimplicialModuleMap.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
							R,
							V,
							M,
							W,
							N,
							F)))
				sourceSimplicialSet := a.Have(
					"the source faces act on its simplices",
					"simplicial_set(M)",
					By(
						sourceSimplicialModule,
						At(ModuleSimplicialSet.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, V, M)))
				targetSimplicialModule := a.Have(
					"the target is a simplicial module",
					"simplicial_module(R, W, N)",
					By(
						components[0],
						At(
							SimplicialModuleMap.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
							R,
							V,
							M,
							W,
							N,
							F)))
				targetSimplicialSet := a.Have(
					"the target faces act on its simplices",
					"simplicial_set(N)",
					By(
						targetSimplicialModule,
						At(ModuleSimplicialSet.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, W, N)))
				targetModule := a.Have(
					"the target ambient module supplies the common addition and signs",
					"module_on(R, W)",
					By(
						targetSimplicialModule,
						At(AmbientModule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, W, N)))
				targetSubset := a.Have(
					"the target simplices are vectors in the ambient module",
					"N.simplices(n + 1) ⊆ W.carrier",
					By(
						targetSimplicialModule,
						At(
							SimplicesSubmodule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							N,
							a.TermAs[Nat]("n + 1")),
						At(
							submodule.SubmoduleSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							a.TermAs[Set[C]]("N.simplices(n + 1)"))))
				nextDegree := a.Have(
					"two steps up from n is the degree after n plus one",
					"n + 1 + 1 = n + 2",
					ByArith())
				prismImages := a.Have(
					"each prism component lands one degree up",
					"∀k:num. k ≤ n + 1 ⇒ H(n + 1, k, x) ∈ N.simplices(n + 2)",
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"each prism component lands one degree up",
							By(given[1], indexInRange, nextDegree, At(prismComponentIn, step.TermAs[Nat]("n + 1"), k, x)))
					}))
				sourceFaces := a.Have(
					"each source face lands one degree down",
					"∀k:num. k ≤ n + 1 ⇒ M.d(n + 1, k, x) ∈ M.simplices(n)",
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"each source face lands one degree down",
							By(given[1], indexInRange, At(simplicial_set.FaceIn.Read(sourceSimplicialSet), n, k, x)))
					}))
				targetFacesLinear := a.Have(
					"each target face is linear between the two restricted modules",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k ∈ 0 .. n + 2",
						},
						Conclusion: "module_homomorphism(R, " +
							"    restrict_module(W, N.simplices(n + 2)), " +
							"    restrict_module(W, N.simplices(n + 1)), " +
							"    N.d(n + 2, k))",
					},
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"each target face is linear between the two restricted modules",
							By(
								indexInRange,
								nextDegree,
								At(num_segment.MembershipFromZero, k, step.TermAs[Nat]("n + 2")),
								At(FaceHom.Read(targetSimplicialModule), step.TermAs[Nat]("n + 1"), k)))
					}))
				prismMapsLinear := a.Have(
					"the prism components on the source faces are linear",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k ∈ 0 .. n",
						},
						Conclusion: "module_homomorphism(R, " +
							"    «degree module»(n), " +
							"    restrict_module(W, N.simplices(n + 1)), " +
							"    H(n, k))",
					},
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"the prism components on the source faces are linear",
							By(indexInRange, At(components[3], n, k), At(num_segment.MembershipFromZero, k, n)))
					}))
				prismInDegree := a.Have(
					"the prism images belong to the source module of a target face",
					"∀k:num. k ∈ 0 .. n + 1 ⇒ H(n + 1, k, x) ∈ restrict_module(W, N.simplices(n + 2)).carrier",
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"the prism images belong to the source module of a target face",
							By(
								indexInRange,
								At(prismImages, k),
								At(num_segment.MembershipFromZero, k, step.TermAs[Nat]("n + 1")),
								At(
									module_record.RestrictModuleFields.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
									W,
									step.TermAs[Set[C]]("N.simplices(n + 2)"))))
					}))
				facesInDegree := a.Have(
					"the source faces belong to the source module of a prism component",
					"∀k:num. k ∈ 0 .. n + 1 ⇒ M.d(n + 1, k, x) ∈ «degree module»(n).carrier",
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						step.Show(
							"the source faces belong to the source module of a prism component",
							By(
								indexInRange,
								At(sourceFaces, k),
								At(num_segment.MembershipFromZero, k, step.TermAs[Nat]("n + 1")),
								At(
									module_record.RestrictModuleFields.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									V,
									step.TermAs[Set[B]]("M.simplices(n)"))))
					}))
				prismThenFaceIn := a.Have(
					"taking a face of a prism component lands in the target module",
					"∀i j:num. i ∈ 0 .. n + 2 ∧ j ∈ 0 .. n + 1 ⇒ «prism face»(i, j) ∈ W.carrier",
					Derive(func(step *Argument) {
						i := step.FixAs[Nat]("i")
						j := step.FixAs[Nat]("j")
						indicesInRange := step.Assume()
						prismIn := step.Have(
							"the prism component belongs to the next target degree",
							"H(n + 1, j, x) ∈ N.simplices(n + 2)",
							By(
								indicesInRange,
								At(prismImages, j),
								At(num_segment.MembershipFromZero, j, step.TermAs[Nat]("n + 1"))))
						faceIn := step.Have(
							"its face belongs to the desired target degree",
							"«prism face»(i, j) ∈ N.simplices(n + 1)",
							By(
								Normalized,
								indicesInRange,
								prismIn,
								nextDegree,
								At(num_segment.MembershipFromZero, i, step.TermAs[Nat]("n + 2")),
								At(
									simplicial_set.FaceIn.Read(targetSimplicialSet),
									step.TermAs[Nat]("n + 1"),
									i,
									step.TermAs[C]("H(n + 1, j, x)"))))
						step.Show(
							"the signed term lies in the target",
							BySets(targetSubset, faceIn))
					}))
				faceThenPrismIn := a.Have(
					"applying the prism to a source face lands in the target module",
					"∀i j:num. i ∈ 0 .. n + 1 ∧ j ∈ 0 .. n ⇒ «face prism»(i, j) ∈ W.carrier",
					Derive(func(step *Argument) {
						i := step.FixAs[Nat]("i")
						j := step.FixAs[Nat]("j")
						indicesInRange := step.Assume()
						faceIn := step.Have(
							"the source face belongs to the previous source degree",
							"M.d(n + 1, i, x) ∈ M.simplices(n)",
							By(
								indicesInRange,
								At(sourceFaces, i),
								At(num_segment.MembershipFromZero, i, step.TermAs[Nat]("n + 1"))))
						prismIn := step.Have(
							"its prism component belongs to the desired target degree",
							"«face prism»(i, j) ∈ N.simplices(n + 1)",
							By(
								indicesInRange,
								faceIn,
								At(prismComponentIn, n, j, step.TermAs[B]("M.d(n + 1, i, x)")),
								At(num_segment.MembershipFromZero, j, n)))
						step.Show(
							"the signed term lies in the target",
							BySets(targetSubset, prismIn))
					}))
				negatesIn := a.Have(
					"repeated negation stays in the target module",
					"∀y:C. ∀k:num. y ∈ W.carrier ⇒ alternating_sign(y, W.neg, k) ∈ W.carrier",
					Derive(func(step *Argument) {
						y := step.FixAs[C]("y")
						k := step.FixAs[Nat]("k")
						vectorInTarget := step.Assume()
						step.Show(
							"repeated negation stays in the target module",
							By(
								vectorInTarget,
								At(group.AlternatingSignIn.Read(module.AddGroupOn.Read(targetModule)), y, k),
								module_record.ModuleAdditiveGroupDef))
					}))
				signedPrismThenFaceIn := a.Have(
					"the signed terms for boundary after prism lie in the target module",
					"∀i j:num. i ∈ 0 .. n + 2 ∧ j ∈ 0 .. n + 1 ⇒ «signed prism face»(i, j) ∈ W.carrier",
					Derive(func(step *Argument) {
						i := step.FixAs[Nat]("i")
						j := step.FixAs[Nat]("j")
						indicesInRange := step.Assume()
						step.Show(
							"the signed terms for boundary after prism lie in the target module",
							By(
								indicesInRange,
								At(prismThenFaceIn, i, j),
								At(negatesIn, step.TermAs[C]("«prism face»(i, j)"), step.TermAs[Nat]("i + j"))))
					}))
				boundaryPrismGridIn := a.Have(
					"the first rectangle takes values in the target module",
					"∀q:prod(num, num). q ∈ «prism grid»(n + 2, n + 1) ⇒ «left prism grid»(q) ∈ W.carrier",
					Derive(func(step *Argument) {
						step.FixAs[Prod[Nat, Nat]]("q")
						pairInRectangle := step.Assume()
						step.Show(
							"the first rectangle takes values in the target module",
							BySets(
								pairInRectangle,
								At(signedPrismThenFaceIn, step.TermAs[Nat]("fst(q)"), step.TermAs[Nat]("snd(q)")),
								num_segment.MembershipFromZero))
					}))
				signedFaceThenPrismIn := a.Have(
					"the signed terms for prism after boundary lie in the target module",
					"∀i j:num. i ∈ 0 .. n + 1 ∧ j ∈ 0 .. n ⇒ «signed face prism»(i, j) ∈ W.carrier",
					Derive(func(step *Argument) {
						i := step.FixAs[Nat]("i")
						j := step.FixAs[Nat]("j")
						indicesInRange := step.Assume()
						step.Show(
							"the signed terms for prism after boundary lie in the target module",
							By(
								indicesInRange,
								At(faceThenPrismIn, i, j),
								At(negatesIn, step.TermAs[C]("«face prism»(i, j)"), step.TermAs[Nat]("j + i"))))
					}))
				prismBoundaryGridIn := a.Have(
					"the second rectangle takes values in the target module",
					"∀q:prod(num, num). q ∈ «prism grid»(n + 1, n) ⇒ «right prism grid»(q) ∈ W.carrier",
					Derive(func(step *Argument) {
						step.FixAs[Prod[Nat, Nat]]("q")
						pairInRectangle := step.Assume()
						step.Show(
							"the second rectangle takes values in the target module",
							BySets(
								pairInRectangle,
								At(signedFaceThenPrismIn, step.TermAs[Nat]("fst(q)"), step.TermAs[Nat]("snd(q)")),
								num_segment.MembershipFromZero))
					}))
				targetDegreeModule := a.Have(
					"the target degree has the induced module structure",
					"module_on(R, restrict_module(W, N.simplices(n + 1)))",
					By(
						targetSimplicialModule,
						targetModule,
						At(
							SimplicesSubmodule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							N,
							a.TermAs[Nat]("n + 1")),
						At(
							submodule.SubmoduleModuleOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
							R,
							W,
							a.TermAs[Set[C]]("N.simplices(n + 1)"))))
				boundaryPrismRestricted := a.Have(
					"expand the boundary after the prism using the restricted module operations",
					"module_sum(restrict_module(W, N.simplices(n + 1)).add, "+
						"    restrict_module(W, N.simplices(n + 1)).zero, "+
						"    0 .. n + 2, "+
						"    λi:num. "+
						"        restrict_module(W, N.simplices(n + 1)).smul(«prism sign»(i), "+
						"            N.d(n + 2, "+
						"                i, "+
						"                module_sum(restrict_module(W, N.simplices(n + 2)).add, "+
						"                    restrict_module(W, N.simplices(n + 2)).zero, "+
						"                    0 .. n + 1, "+
						"                    λj:num. "+
						"                        restrict_module(W, N.simplices(n + 2)).smul(«prism sign»(j), "+
						"                            (λj:num. H(n + 1, j, x))(j)))))) = "+
						"module_sum(restrict_module(W, N.simplices(n + 1)).add, "+
						"    restrict_module(W, N.simplices(n + 1)).zero, "+
						"    0 .. n + 2, "+
						"    λi:num. "+
						"        module_sum(restrict_module(W, N.simplices(n + 1)).add, "+
						"            restrict_module(W, N.simplices(n + 1)).zero, "+
						"            0 .. n + 1, "+
						"            λj:num. "+
						"                alternating_sign(N.d(n + 2, i, (λj:num. H(n + 1, j, x))(j)), "+
						"                    restrict_module(W, N.simplices(n + 1)).neg, "+
						"                    i + j)))",
					By(
						targetDegreeModule,
						targetFacesLinear,
						prismInDegree,
						At(
							ctx.AtTypeVars(
								signedComposition, TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindC[C]()),
							R,
							a.TermAs[ModuleOps[A, C]]("restrict_module(W, N.simplices(n + 2))"),
							a.TermAs[ModuleOps[A, C]]("restrict_module(W, N.simplices(n + 1))"),
							a.TermAs[Nat]("n + 2"),
							a.TermAs[Nat]("n + 1"),
							a.TermAs[Fun2[Nat, C, C]]("N.d(n + 2)"),
							a.TermAs[Fun[Nat, C]]("λj:num. H(n + 1, j, x)"))))
				boundaryPrism := a.Have(
					"the boundary after the prism is the iterated sum of its signed faces",
					"face_boundary(R, W, N.d, n + 2, «P»(n + 1, x)) = "+
						"module_sum(W.add, "+
						"    W.zero, "+
						"    0 .. n + 2, "+
						"    λi:num. module_sum(W.add, W.zero, 0 .. n + 1, λj:num. «signed prism face»(i, j)))",
					Simp(Fwd(FaceBoundaryDef)),
					boundaryPrismRestricted.Simp(Fwd(module_record.RestrictModuleFields)),
					By(boundaryPrismRestricted))
				prismBoundaryRestricted := a.Have(
					"expand the prism after the boundary using the restricted module operations",
					"module_sum(restrict_module(W, N.simplices(n + 1)).add, "+
						"    restrict_module(W, N.simplices(n + 1)).zero, "+
						"    0 .. n, "+
						"    λi:num. "+
						"        restrict_module(W, N.simplices(n + 1)).smul(«prism sign»(i), "+
						"            H(n, "+
						"                i, "+
						"                module_sum(«degree module»(n).add, "+
						"                    «degree module»(n).zero, "+
						"                    0 .. n + 1, "+
						"                    λj:num. "+
						"                        «degree module»(n).smul(«prism sign»(j), "+
						"                            (λj:num. M.d(n + 1, j, x))(j)))))) = "+
						"module_sum(restrict_module(W, N.simplices(n + 1)).add, "+
						"    restrict_module(W, N.simplices(n + 1)).zero, "+
						"    0 .. n, "+
						"    λi:num. "+
						"        module_sum(restrict_module(W, N.simplices(n + 1)).add, "+
						"            restrict_module(W, N.simplices(n + 1)).zero, "+
						"            0 .. n + 1, "+
						"            λj:num. "+
						"                alternating_sign(H(n, i, (λj:num. M.d(n + 1, j, x))(j)), "+
						"                    restrict_module(W, N.simplices(n + 1)).neg, "+
						"                    i + j)))",
					By(
						targetDegreeModule,
						prismMapsLinear,
						facesInDegree,
						At(
							ctx.AtTypeVars(
								signedComposition, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
							R,
							a.TermAs[ModuleOps[A, B]]("«degree module»(n)"),
							a.TermAs[ModuleOps[A, C]]("restrict_module(W, N.simplices(n + 1))"),
							n,
							a.TermAs[Nat]("n + 1"),
							a.TermAs[Fun2[Nat, B, C]]("H(n)"),
							a.TermAs[Fun[Nat, B]]("λj:num. M.d(n + 1, j, x)"))))
				prismBoundary := a.Have(
					"the prism after the boundary is the iterated sum over the source faces",
					"«P»(n, face_boundary(R, V, M.d, n + 1, x)) = "+
						"module_sum(W.add, "+
						"    W.zero, "+
						"    0 .. n, "+
						"    λi:num. module_sum(W.add, W.zero, 0 .. n + 1, λj:num. «signed face prism»(j, i)))",
					Simp(Fwd(FaceBoundaryDef)),
					prismBoundaryRestricted.Simp(Fwd(module_record.RestrictModuleFields)),
					By(prismBoundaryRestricted))
				swappedTermsIn := a.Have(
					"the reversed order uses the same terms in the target module",
					"∀j i:num. j ∈ 0 .. n ∧ i ∈ 0 .. n + 1 ⇒ «signed face prism»(i, j) ∈ W.carrier",
					By(signedFaceThenPrismIn))
				swappedSum := a.Have(
					"interchange the two index sums in prism after boundary",
					"module_sum(W.add, "+
						"    W.zero, "+
						"    0 .. n, "+
						"    λi:num. module_sum(W.add, W.zero, 0 .. n + 1, λj:num. «signed face prism»(j, i))) = "+
						"module_sum(W.add, "+
						"    W.zero, "+
						"    0 .. n + 1, "+
						"    λi:num. module_sum(W.add, W.zero, 0 .. n, λj:num. «signed face prism»(i, j)))",
					By(
						swappedTermsIn,
						At(num_segment.Finite, a.TermAs[Nat]("0"), n),
						At(num_segment.Finite, a.TermAs[Nat]("0"), a.TermAs[Nat]("n + 1")),
						At(
							finite_sum.ModuleSumSwap.Read(module.AddMonoidOn.Read(targetModule)),
							a.TermAs[Set[Nat]]("0 .. n"),
							a.TermAs[Set[Nat]]("0 .. n + 1"),
							a.TermAs[Fun2[Nat, Nat, C]]("λj:num. λi:num. «signed face prism»(i, j)"))))
				boundaryPrismGrid := a.Have(
					"combine the first pair of index sums into the larger rectangle",
					"module_sum(W.add, "+
						"    W.zero, "+
						"    0 .. n + 2, "+
						"    λi:num. module_sum(W.add, W.zero, 0 .. n + 1, λj:num. «signed prism face»(i, j))) = "+
						"module_sum(W.add, W.zero, «prism grid»(n + 2, n + 1), «left prism grid»)",
					By(
						signedPrismThenFaceIn,
						At(num_segment.Finite, a.TermAs[Nat]("0"), a.TermAs[Nat]("n + 2")),
						At(num_segment.Finite, a.TermAs[Nat]("0"), a.TermAs[Nat]("n + 1")),
						At(
							finite_sum.ModuleSumCross.Read(module.AddMonoidOn.Read(targetModule)),
							a.TermAs[Set[Nat]]("0 .. n + 2"),
							a.TermAs[Set[Nat]]("0 .. n + 1"),
							a.TermAs[Fun2[Nat, Nat, C]]("«signed prism face»")),
						At(rectangle, a.TermAs[Nat]("n + 2"), a.TermAs[Nat]("n + 1"))))
				prismBoundaryGrid := a.Have(
					"combine the second pair of index sums into the smaller rectangle",
					"module_sum(W.add, "+
						"    W.zero, "+
						"    0 .. n + 1, "+
						"    λi:num. module_sum(W.add, W.zero, 0 .. n, λj:num. «signed face prism»(i, j))) = "+
						"module_sum(W.add, W.zero, «prism grid»(n + 1, n), «right prism grid»)",
					By(
						signedFaceThenPrismIn,
						At(num_segment.Finite, a.TermAs[Nat]("0"), a.TermAs[Nat]("n + 1")),
						At(num_segment.Finite, a.TermAs[Nat]("0"), n),
						At(
							finite_sum.ModuleSumCross.Read(module.AddMonoidOn.Read(targetModule)),
							a.TermAs[Set[Nat]]("0 .. n + 1"),
							a.TermAs[Set[Nat]]("0 .. n"),
							a.TermAs[Fun2[Nat, Nat, C]]("«signed face prism»")),
						At(rectangle, a.TermAs[Nat]("n + 1"), n)))
				offDiagonalPairs := a.Have(
					"off the diagonals the paired terms have opposite signs",
					Statement{
						Binders: "∀q:prod(num, num).",
						Hypotheses: []string{
							"q ∈ «prism grid»(n + 1, n)",
						},
						Conclusion: "«left prism grid»(«prism shift»(q)) = -«right prism grid»(q)",
					},
					Derive(func(step *Argument) {
						step.FixAs[Prod[Nat, Nat]]("q")
						pairInRectangle := step.Assume()
						step.Cases(step.TermAs[Bool]("fst(q) ≤ snd(q)"))
						step.When(
							"increase the homotopy index when the face index is at most it",
							func(branch *Argument, relativeOrder Fact) {
								shifted := branch.Have(
									"increase the homotopy index",
									"«prism shift»(q) = (fst(q), snd(q) + 1)",
									Simp(Fwd(relativeOrder)),
									Basic())
								bounds := branch.Have(
									"the original pair lies in the smaller rectangle",
									"fst(q) ≤ n + 1 ∧ snd(q) ≤ n",
									BySets(pairInRectangle))
								shiftedBounds := branch.Have(
									"the higher homotopy index lies above the face index",
									"fst(q) < snd(q) + 1 ∧ snd(q) + 1 ≤ n + 1 ∧ snd(q) + 1 - 1 = snd(q)",
									ByArith(relativeOrder, bounds))
								matchingFaces := branch.Have(
									"the face identity gives the same underlying vector",
									"«prism face»(fst(q), snd(q) + 1) = «face prism»(fst(q), snd(q))",
									By(
										given[1],
										shiftedBounds,
										At(faceBeforePrism, n, branch.TermAs[Nat]("fst(q)"), branch.TermAs[Nat]("snd(q) + 1"), x)))
								oppositeSigns := branch.Have(
									"the index shift negates the matching term",
									"«signed prism face»(fst(q), snd(q) + 1) = -«right prism grid»(q)",
									Derive(func(step *Argument) {
										exponentStep := step.Have(
											"the shifted term adds one to the sign exponent",
											"fst(q) + (snd(q) + 1) = snd(q) + fst(q) + 1",
											ByArith())
										step.Show(
											"the index shift negates the matching term",
											By(
												matchingFaces,
												exponentStep,
												At(
													ctx.AtTypeVars(nextSign, TypeBinder.BindC[C]()),
													step.TermAs[C]("«face prism»(fst(q), snd(q))"),
													step.TermAs[Fun[C, C]]("W.neg"),
													step.TermAs[Nat]("snd(q) + fst(q)"))))
									}))
								branch.Show(
									"the shifted index contributes the opposite term",
									Simp(Fwd(shifted), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(oppositeSigns))
							})
						step.Otherwise(
							"increase the face index when it exceeds the homotopy index",
							func(branch *Argument, relativeOrder Fact) {
								shifted := branch.Have(
									"increase the face index",
									"«prism shift»(q) = (fst(q) + 1, snd(q))",
									Simp(Fwd(relativeOrder)),
									Basic())
								bounds := branch.Have(
									"the original pair lies in the smaller rectangle",
									"fst(q) ≤ n + 1 ∧ snd(q) ≤ n",
									BySets(pairInRectangle))
								shiftedBounds := branch.Have(
									"the higher face index lies past the adjacent diagonal",
									"snd(q) + 1 < fst(q) + 1 ∧ fst(q) + 1 ≤ n + 2 ∧ fst(q) + 1 - 1 = fst(q)",
									ByArith(relativeOrder, bounds))
								matchingFaces := branch.Have(
									"the face identity gives the same underlying vector",
									"«prism face»(fst(q) + 1, snd(q)) = «face prism»(fst(q), snd(q))",
									By(
										given[1],
										shiftedBounds,
										At(faceAfterPrism, n, branch.TermAs[Nat]("fst(q) + 1"), branch.TermAs[Nat]("snd(q)"), x)))
								exponents := branch.Have(
									"the index shift adds one to the exponent",
									"fst(q) + 1 + snd(q) = snd(q) + fst(q) + 1",
									ByArith())
								oppositeSigns := branch.Have(
									"the index shift negates the matching term",
									"«signed prism face»(fst(q) + 1, snd(q)) = -«right prism grid»(q)",
									By(
										matchingFaces,
										exponents,
										At(
											ctx.AtTypeVars(nextSign, TypeBinder.BindC[C]()),
											branch.TermAs[C]("«face prism»(fst(q), snd(q))"),
											branch.TermAs[Fun[C, C]]("W.neg"),
											branch.TermAs[Nat]("snd(q) + fst(q)"))))
								branch.Show(
									"the shifted index contributes the opposite term",
									Simp(Fwd(shifted), Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(oppositeSigns))
							})
					}))
				adjacentPairs := a.Have(
					"consecutive prism components give opposite terms on the two diagonals",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k ∈ 0 .. n",
						},
						Conclusion: "«left prism grid»(«main diagonal index»(k + 1)) = " +
							"-«left prism grid»(«adjacent diagonal index»(k))",
					},
					Derive(func(step *Argument) {
						k := step.FixAs[Nat]("k")
						indexInRange := step.Assume()
						interior := step.Have(
							"this prism component has a successor",
							"k < n + 1",
							ByArith(indexInRange, At(num_segment.MembershipFromZero, k, n)))
						commonFace := step.Have(
							"consecutive components share the intermediate face",
							"«prism face»(k + 1, k + 1) = «prism face»(k + 1, k)",
							By(given[1], interior, nextDegree, At(commonPrismFace, step.TermAs[Nat]("n + 1"), k, x)))
						exponents := step.Have(
							"the next diagonal term adds one to the exponent",
							"k + 1 + (k + 1) = k + 1 + k + 1",
							ByArith())
						oppositeSigns := step.Have(
							"the shared face occurs with opposite signs",
							"«signed prism face»(k + 1, k + 1) = -«signed prism face»(k + 1, k)",
							By(
								commonFace,
								exponents,
								At(
									ctx.AtTypeVars(nextSign, TypeBinder.BindC[C]()),
									step.TermAs[C]("«prism face»(k + 1, k)"),
									step.TermAs[Fun[C, C]]("W.neg"),
									step.TermAs[Nat]("k + 1 + k"))))
						step.Show(
							"the two diagonal terms share a face with opposite signs",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(oppositeSigns))
					}))
				firstFace := a.Have(
					"the first prism face gives the first endpoint map",
					"«prism face»(0, 0) = F(n + 1, x)",
					By(given[1], nextDegree, At(firstEndpointFace, a.TermAs[Nat]("n + 1"), x)))
				firstEndpoint := a.Have(
					"the first corner has positive sign",
					"«left prism grid»(«main diagonal index»(0)) = F(n + 1, x)",
					Simp(Fwd(nat_arith.AddZero), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(group.AlternatingSignDef)),
					By(firstFace))
				lastFace := a.Have(
					"the last prism face gives the last endpoint map",
					"«prism face»(n + 2, n + 1) = G(n + 1, x)",
					By(given[1], nextDegree, At(lastEndpointFace, a.TermAs[Nat]("n + 1"), x)))
				lastFaceIn := a.Have(
					"the last face belongs to the ambient module",
					"«prism face»(n + 2, n + 1) ∈ W.carrier",
					ByArith(
						At(prismThenFaceIn, a.TermAs[Nat]("n + 2"), a.TermAs[Nat]("n + 1")),
						num_segment.MembershipFromZero))
				ring := a.Have(
					"the target module is over a commutative ring",
					"comm_ring_on(R)",
					By(targetModule, At(module.RingOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, W)))
				squareSign := a.Have(
					"twice the same sign multiplies to one",
					"«prism sign»(n + 1) * «prism sign»(n + 1) = R.one",
					By(At(comm_ring.AlternatingSignSquare.Read(ring), a.TermAs[Nat]("n + 1"))))
				evenSign := a.Have(
					"the sign at twice the last prism index fixes the last face",
					"alternating_sign(«prism face»(n + 2, n + 1), W.neg, n + 1 + (n + 1)) = «prism face»(n + 2, n + 1)",
					By(
						lastFaceIn,
						squareSign,
						At(
							module.AlternatingSignSmul.Read(targetModule),
							a.TermAs[Nat]("n + 1"),
							a.TermAs[Nat]("n + 1"),
							a.TermAs[C]("«prism face»(n + 2, n + 1)")),
						At(module.SmulOne.Read(targetModule), a.TermAs[C]("«prism face»(n + 2, n + 1)"))))
				lastExponent := a.Have(
					"the final corner has one more sign change",
					"n + 2 + (n + 1) = n + 1 + (n + 1) + 1",
					ByArith())
				negativeLastFace := a.Have(
					"the final corner contributes the negative last face",
					"«signed prism face»(n + 2, n + 1) = -G(n + 1, x)",
					By(
						lastFace,
						lastFaceIn,
						evenSign,
						lastExponent,
						At(
							ctx.AtTypeVars(nextSign, TypeBinder.BindC[C]()),
							a.TermAs[C]("«prism face»(n + 2, n + 1)"),
							a.TermAs[Fun[C, C]]("W.neg"),
							a.TermAs[Nat]("n + 1 + (n + 1)"))))
				lastEndpoint := a.Have(
					"the last corner is the negative endpoint map",
					"«left prism grid»(«adjacent diagonal index»(n + 1)) = -G(n + 1, x)",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(nextDegree, negativeLastFace))
				targetAdditiveGroup := a.Have(
					"the target module has an abelian additive group",
					"abelian_group_on(module_additive_group(W))",
					By(
						targetModule,
						At(module.AddAbelianGroupOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), R, W)))
				gridCancellation := a.Have(
					"the two finite sums cancel to the difference of the endpoint terms",
					"module_sum(W.add, W.zero, «prism grid»(n + 2, n + 1), «left prism grid») + "+
						"module_sum(W.add, W.zero, «prism grid»(n + 1, n), «right prism grid») = "+
						"«left prism grid»(«main diagonal index»(0)) + «left prism grid»(«adjacent diagonal index»(n + 1))",
					By(
						targetAdditiveGroup,
						boundaryPrismGridIn,
						prismBoundaryGridIn,
						offDiagonalPairs,
						adjacentPairs,
						module_record.ModuleAdditiveGroupDef,
						At(
							ctx.AtTypeVars(cancelPrismTerms, TypeBinder.BindC[C]()),
							a.Term("module_additive_group(W)"),
							n,
							a.TermAs[Fun[Prod[Nat, Nat], C]]("«left prism grid»"),
							a.TermAs[Fun[Prod[Nat, Nat], C]]("«right prism grid»"))))
				a.Show(
					"the signed sums cancel to the two endpoints",
					Simp(
						Fwd(boundaryPrism),
						Fwd(prismBoundary),
						Fwd(swappedSum),
						Fwd(boundaryPrismGrid),
						Fwd(prismBoundaryGrid),
						Fwd(gridCancellation),
						Fwd(firstEndpoint),
						Fwd(lastEndpoint)),
					Basic())
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				V *Expr[ModuleOps[A, B]],
				M *Expr[SimplicialOps[B]],
				W *Expr[ModuleOps[A, C]],
				N *Expr[SimplicialOps[C]],
				F, G *Arrow2[Nat, B, C],
				H *Expr[Fun3[Nat, Nat, B, C]],
				h2 Fact,
			) {
				a.Show(
					"the prism maps are linear and give the homotopy identity in every degree",
					Simp(
						Fwd(chain_complex.ChainHomotopyDef),
						Fwd(FaceComplexModule),
						Fwd(FaceComplexDef),
						Fwd(chain_complex.ComplexTermsDef),
						Fwd(chain_complex.ComplexDifferentialDef),
						Fwd(FaceComplexModule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()))),
					By(
						h2,
						At(prismLinear, R, V, M, W, N, F, G, H),
						At(onVertices, R, V, M, W, N, F, G, H),
						At(inPositiveDegree, R, V, M, W, N, F, G, H)))
			})
		}),
})}
