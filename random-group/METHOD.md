# Method and proof of uniformity

F is the field with two elements. For a 2-group G let P_0 = G and P_{i+1} = P_i² [P_i, G]
(the lower exponent-2 central series). If P_c = 1 and P_{c-1} ≠ 1, then G has c **layers**. Its **profile**
is the list of the dimensions of P_0/P_1, P_1/P_2, …, P_{c-1}/P_c. Isomorphic groups have the same profile,
and the sum of the profile of a group of order 2^n is n.

**Choice of the profile.** Let N(p) be the number of isomorphism types with profile p, and g the sum of all N(p).
A profile is chosen with probability N(p)/g, then a class of this profile with probability 1/N(p). Every
isomorphism type has probability 1/g. It remains to choose uniformly within a profile. All choices below use
exact integer weights and `randrange` or `getrandbits`. There is no floating point arithmetic in a choice.

## 1. Choosing an orbit with Burnside's lemma

**Lemma 1.** Let a finite group A act on a finite set X with k orbits. Choose a conjugacy class C of A with
probability proportional to |C|·|Fix(g)|, g in C, then a point of Fix(g) uniformly for one fixed g in C.
The orbit of this point is uniformly distributed.

*Proof.* Conjugate elements have the same number of fixed points in every orbit O. So the probability of O is
Σ_{g∈A} |Fix(g) ∩ O| / Σ_{g∈A} |Fix(g)|. Counting pairs (g,x) with gx = x, the numerator is
Σ_{x∈O} |Stab(x)| = |A|, and the denominator is k|A|. ∎

A class may be split into several weighted representatives, as long as each stands for conjugate elements.
If X is a disjoint union of invariant families, one may first choose a family with probability proportional
to its number of orbits and then apply the lemma inside this family.

One layer: the only group is the elementary abelian one.

## 2. Two layers, profile [d,e]

Let V = G/P_1 and W = P_1. Squaring gives a quadratic map q: V → W, its polar form is the commutator. The
coefficients of q span W. So the composites of q with the functionals of W form an e-dimensional space E of quadratic
forms in Q = Sym²(V*). Conversely every e-dimensional E gives a group on V × W by a bilinear 2-cocycle whose
entries are the coefficients of q. A change of basis of W does not change E, and a change of basis of V acts on Q.
Hence the isomorphism types are exactly the orbits of GL(V) on the e-dimensional subspaces E of Q.

Apply Lemma 1. The classes of GL(d,2) are given by rational normal forms. A fixed point of g is a g-invariant
e-space. Its type as an F[x]-module M is chosen first. For an irreducible f let q_f = 2^deg(f), and let s_i be the
number of f-blocks of g on Q of length at least i. If the f-blocks of M are processed from long to short and j of them
have been placed, the generator of the next block, of length m, has

    q_f^(s_1+…+s_{m-1}) · (q_f^{s_m} − q_f^j)

images for which the map stays injective, because a module map is injective as soon as it is injective on the socle.
The product of these numbers, divided by |Aut(M)|, is the number of invariant subspaces of type M, since Aut(M)
acts freely and transitively on the embeddings with a given image. The program compares the sums with
Birkhoff's formula. After the type is chosen, the images of the generators are drawn uniformly from the kernels of the right
powers and drawn again until the map is injective. That is a uniform embedding, so its image is a uniform subspace of type M.

## 3. Three layers, profile [d,e,h]

Let Z = P_2, W = P_1/P_2, and let q and E be as above. Squares of elements of P_1 give a linear map S: W → Z, commutators with
V give a bilinear map B: V × W → Z. Write B_i = B(x_i, ·).

**Lemma 2.** Given q, S, B such that the values of S and B span Z, a group with these data and profile [d,e,h]
exists if and only if

    β(Sq) + Σ_i X_i·B_i(q) = 0   in Z ⊗ Sym³(V*),

where β is the derivation with β(X_i) = X_i². The Z-parts of the relations for x_i² and [x_j,x_i] can then be
chosen freely.

*Proof.* Let M = W × Z with the abelian addition in which 2m = S(m mod Z), and let α_x(m) = m + B(x,m). Consider the rules
m·x_i = x_i·α_i(m), x_i² = t_ii, x_j x_i = x_i x_j t_ji for j > i, with t_ji in M above q_ji. Rewriting ends, because
the number of letters x, then their inversions, then the number of pairs (element of M before an x) decreases.
Overlaps with elements of M agree since the α_x are commuting involutions, additive on M. The overlaps of three letters x
give these differences in Z:

| word | difference |
|---|---|
| x_i³ | B_i q_ii |
| x_j x_i² (j>i) | B_j q_ii + B_i q_ji + S q_ji |
| x_j² x_i (j>i) | B_i q_jj + B_j q_ji + S q_ji |
| x_k x_j x_i (k>j>i) | B_i q_kj + B_j q_ki + B_k q_ji |

These are exactly the coefficients of the equation. By Newman's lemma the normal form is unique if and only if they vanish.
Then the rules define a group of order 2^(d+e+h). M is abelian and normal and Z is central. As the q_ji span W
and the values of S and B span Z, the layers are V, W and Z. Every group with these data satisfies the rules for suitable t_ji. The
conditions do not involve the Z-parts of t_ji. ∎

So a functional of Z gives a row (s,b_1,…,b_d) of forms in E with β(s) + Σ X_i b_i = 0. The rows form a space T(E), and
the possible pairs (S,B), up to the basis of Z, are the h-dimensional subspaces U of T(E).

**Lemma 3.** Fix q, S, B. The isomorphism types with identified layers form an affine space over
F_U = Q^h/(E^h + J), where J is the image of J(s)(x) = S(s(x)) + B(x,s(x)), s in Hom(V,W), with the same s in all h rows.

*Proof.* Changing the lifts of a basis of W by central elements changes the Z-parts of the relations by an arbitrary element of E^h.
Replacing x_i by x_i m_i with m_i above s(x_i) changes the square by S(s(x_i)) + B_i(s(x_i)) and the commutators by
B_i(s(x_j)) + B_j(s(x_i)). These are the coefficients of J(s). Every isomorphism that is the identity on the layers
has this form. ∎

GL(V) × GL(W) × GL(Z) acts on all these data, and the orbits are the isomorphism types of profile [d,e,h].

**h ≥ 2.** First the class of the parent G/Z is chosen, that is an orbit of spaces E, with weight equal to its number of
children. Let A_E be the stabilizer of E in GL(V). It acts on the pairs (U, point of the fibre), with the points up to a
basis of Z. The orbits are the children. Lemma 1 is applied to A_E, with the sizes of its conjugacy classes. For g in A_E and a g-invariant
U with basis u_1,…,u_h and g u_i = Σ_j m_ji u_j, a fixed point of the fibre is a solution L = (L_1,…,L_h) in
(Q/E)^h, for some s, of

    A L_i + Σ_j m_ji L_j + J_{g u_i}(s) = C(u_i),     i = 1,…,h.

Here A is the action of g on Q/E, and C is the error obtained by collecting the transformed relations
for the representative with Z-parts zero. With f = dim Q/E the system has hf + de unknowns. If it is solvable and has
rank r, it has 2^(hf+de−r) solutions. For every fixed class the pairs (L,s) number exactly 2^de: the classes
are cosets of J = {J(s)}, the s belonging to a given L form a coset of the kernel of s → J(s) up to the
bijection induced by g, and |J| times the order of this kernel is 2^de. So there are 2^(hf−r) fixed classes, and a uniform solution
gives a uniform fixed class. The space U itself is chosen in one of three ways with the same result:
all invariant U are listed with their weights (at most 4096 candidates), or an invariant U is drawn uniformly and accepted
with probability weight/2^(hf), or, if this would take more than 1024 attempts on average, an interval of the weights is
chosen by a uniform integer while running through all U. The sums are compared with the stored weight.

**h = 1.** Now (S,B) is one row. Its columns span a space K in V* ⊕ F, the **support**, of dimension r.
GL(V) has three types of orbits on the K that occur:
K = ⟨(X_i,0): i ≤ r⟩ (type B), the same with (X_1,1) in place of (X_1,0) (type G), and
⟨(X_i,0): i < r⟩ + ⟨(0,1)⟩ (type P). Inside a type, Lemma 1 is applied to the stabilizer of K. Let I be the span of the r forms in E
that occur in the row. The row in reduced form is an injective linear map t with values in Q, and I is its image. The forms in J
depend on K only, and I ≤ J.

The stabilizer of (q,S,B) has a common fixed point in the fibre. To see this, let Σ be the set of x with S = B(x,·) and
K° the set of x with B(x,·) = 0. For x in Σ all lifts of x have the same square σ(x), for x,y in K° all lifts have the same
commutator κ(x,y), these values m satisfy 2m = 0, and σ(s)+σ(s+x)+σ(s+y)+σ(s+x+y) = κ(x,y). So the Z-parts of the relations can be normalized
such that σ and κ have Z-part 0 (for a linear retraction onto Z). A form vanishes on Σ with polar form vanishing on
K° × K° if and only if it lies in J. Hence the normalized class is unique modulo J + E, also
for another retraction, and every automorphism of the data keeps it. With this origin the action on the fibre is linear.
For types B and P the representative with Z-parts zero is normalized. For type G, Σ = x_1 + ⟨x_j : j > r⟩,
and the square of x_1 x_j gets the Z-part u_j, the coefficient of X_j² in the first form of t. Adding u_j to the Z-part of x_j² corrects this.

So for g in the stabilizer of K the fixed points are triples: an equivariant solution t, a g-invariant E ≥ I of dimension e,
and a fixed vector of Q/(J+E). The program `three_line` computes, for any linear conditions on t, the sum over t of the
number of pairs (E, fixed vector). It sums over dual functionals y that vanish on J + E, uses Birkhoff's formula for the invariant
subspaces of ker y/I, and Möbius inversion for the injectivity of t. All these identities hold for each single t, so they hold for
every restricted sum. Therefore the bits of t can be fixed one after another. A uniform integer below the total weight is compared with
the weight of the branch "bit = 0". The condition "bit = 1" is the difference of two sums with homogeneous conditions.
This gives t with probability proportional to its weight.

Given t, an invariant (e−r)-space in Q/I is drawn uniformly as in section 2, and E is its preimage. Let H = J + im(g−1).
The number of fixed vectors of Q/(J+E) is 2^(dim Q − dim(H+E)). E is accepted with probability 2^(−(dim(H+E) − dim H)), which is
proportional to this number. Finally a uniform vector of the kernel of (g−1 | J | E) is projected to Q. All fibres of this projection onto the
fixed vectors of Q/(J+E) have the same size. So the fixed point is uniform, and Lemma 1 applies. ∎

## 4. Four or more layers

**Theorem 4 (descendants).** Let H have d generators and c layers, H = F/R with F free of rank d, H* = F/[R,F]R²,
M = R/[R,F]R², and let N ≤ M be the term P_c(H*) of H*. The isomorphism types of groups G with c+1 layers, G/P_c(G) ≅ H and
last layer of dimension k correspond to the orbits of Aut(H) on the subgroups U ≤ M with |M:U| = 2^k and UN = M.

*Proof.* Lifts of generators of H generate G, and the kernel of G → H is central and elementary abelian. So G = H*/U
with |M:U| = 2^k. The last layer of G is NU/U, which is the whole kernel if and only if NU = M. Every automorphism of H
lifts to H*. Two lifts differ by multiplying generators by elements of M. This is the identity on M, because M is central of
exponent 2 and R ≤ Φ(F). So Aut(H) acts on M. An isomorphism H*/U → H*/U' maps the last layer to the last layer, induces an
automorphism of H, and a lift of this automorphism maps U to U'. The converse is clear. ∎

In the dual space M* the subgroups U are the k-dimensional subspaces that restrict injectively to N. The program works there.

**Theorem 5 (automorphisms of a child).** For G = H*/U the map Aut(G) → Stab_{Aut(H)}(U) is surjective. Its kernel consists of
the 2^(dk) maps x_i → x_i z_i with z_i in M/U.

*Proof.* Surjectivity was shown above. The kernel changes generators by elements of the last layer only. Each choice of z_i
gives an endomorphism, because the relators of G lie in Φ(F) and the last layer is central of exponent 2. It is the identity on
G/Φ(G), so it is bijective. ∎

**Theorem 6 (numbering).** Start with exactly one representative for each class of profile [d,e], with generators of its full
automorphism group. Choose one representative of each orbit in Theorem 4 and continue with the group from Theorem 5. Then every isomorphism
type of a profile (d,e,h,…) is exactly one leaf of the resulting tree.

*Proof.* Induction on the number of layers. The quotient of G by its last layer is isomorphic to exactly one node H, and G belongs to
exactly one orbit at H. Different leaves have non-isomorphic quotients or lie in different orbits. ∎

The leaves of a profile are numbered 0,…,N−1 in a fixed order. `randrange(N)` chooses a number, and the program rebuilds
this leaf. So each class has probability 1/N. A parent is never chosen with equal weights, its weight is its number of leaves.
The files `tables/index` store sums over pieces of the tree, so that only one piece has to be rebuilt.

### Why the program finds the right orbits and stabilizers

- *Full stabilizers.* For an orbit of length ℓ the order of the stabilizer is |group|/ℓ. Elements of the stabilizer are collected in a
  stabilizer chain (images of a basis of V, then maps from V to the layers in echelon form). The order of the chain never exceeds
  the order of the generated group, and the loop ends only when it reaches the known order. Random elements used here affect
  the running time only. For the parents [d,e], e ≥ 2, the order found here agrees in every case with the order used when the list of parents was made.
- *Central automorphisms.* The maps x_i → x_i z with z in the last layer act as translations on the subspaces with a fixed
  restriction to N. They are divided out first. An element that fixes a point only up to a translation is corrected by the
  corresponding central automorphism, and the kernel of the translation map is added.
- *Orbits in stages.* For an equivariant surjection X → Y the orbits on X correspond to an orbit on Y with representative y, and
  an orbit of Stab(y) on the fibre above y. This is used for the restriction to N and for a chain of invariant subspaces.
- *Consistency.* Tails are added to the relations between P_i and P_j only if i+j+1 ≤ c, as [P_i,P_j] ≤ P_{i+j+1}. The other overlaps
  up to this weight give the linear conditions on the tails.

**Lemma 7 (a shortcut for [d,e,1]).** Let H have profile [d,e,1] with last layer ⟨z⟩ and [w,x] = z^{u_w(x)} for w in W = P_1/P_2, x in V.
If H is the quotient G/P_3(G) of a group G with four layers, then u = 0, or there are c ≠ 0 in V* and an alternating form ω on W with
u_w(x)c(y) + u_w(y)c(x) = ω(w,[x,y]) for all w, x, y.

*Proof.* Pass to a quotient of G with last layer of order 2. Let c(x) = [z,x] and ω(w,w') = [w,w'] with values in this layer. ω is well defined,
because [P_1,P_2] lies in the trivial P_4. The Hall–Witt identity for w, x, y gives the equation. If c = 0, then P_2 is central and
z² ≠ 1. As w² lies in P_2, 1 = [w²,x] = [w,x]² = z^{2u_w(x)}, so u = 0. ∎

Groups that fail this condition have no child. They are counted as three-layer classes and then skipped.

## 5. Checks

- All tables are computed without known numbers of classes. `build_tables.py` reads the shipped tables only at the end.
- The numbers of classes of all 303 profiles of the orders 2 to 2048 agree with a separate count with Burnside's lemma. The totals for the
  orders 2 to 1024 are the known numbers of groups.
- The 48 three-layer profiles of order at most 1024 are counted twice, by the weights of section 3 and by the tree of section 4.
- For 28 profiles [d,e,h,k] with h ≥ 2 the number of classes above every single parent was compared with Burnside's lemma
  (3,973 pairs of profile and parent, 299,053,260 classes, no difference).
- For four or more layers and the orders 16, 32, 64, 128, 256 every class number was evaluated: 1, 6, 39, 297 and 3,535 numbers meet
  exactly the same number of IDs of the SmallGroups library, each once.
- Pearson tests with 24 draws for each group and seeds fixed in advance gave p = 0.946, 0.200, 0.609, 0.524 for all groups of order 16, 32,
  64, 128, and p = 0.605 for the groups of order 256 with at least four layers. Among 14 tests inside single profiles of order 256 the
  smallest value was p = 0.0082 for [2,3,2,1]. The limit fixed in advance for 14 tests was 0.0007.
- For order 2048, several groups of every profile were checked in GAP for confluence, order and layers.

## 6. What is not checked independently

- Above order 256 single groups were not compared with IDs of a library. There the result rests on the proof, the internal checks and the
  agreement of the numbers.
- The list of parents [d,e] with e ≥ 2 comes from the same program (`src/parents`) as in the separate count. An error there
  would affect both. Against this stand its mass check (the orbit lengths add up to the number of subspaces) and the
  separately computed stabilizer orders.
- For three layers the weights use the same C++ routines as the separate count. Up to order 1024 the tree of section 4 confirms the numbers, for
  order 2048 it does not. Beyond that the sampler for one to three layers was tested statistically only, up to order 128.
- The proofs in this file are not formally verified, and the programs are not either.

Background: Burnside's lemma for choosing orbits goes back to Dixon and Wilf, the descendant method to Newman and O'Brien (p-group generation),
and the formula for invariant subspaces to Birkhoff.
