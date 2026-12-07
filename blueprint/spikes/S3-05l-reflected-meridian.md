# The reflected meridian in the flag comparison

## Which band is closed

At X 4471–4481 the input is a single product-framed radial strand. In Figure 6
the other component is a parallel longitude. At X 4685–4692 one routes the
two feet of the straight strand to one face and composes with the **reflection
of this same arrow**. Use the meridional plane through the two feet. Bend the
ends in disjoint rectangles in that plane, leaving the angular pushoff constant.
The routed strand is the bottom and two ends of a rectangle with rounded
corners. Reflection supplies its other half. Their union bounds the doubled
meridional disk. The disk is disjoint from the input longitude because both
halves of the bend are placed on the side opposite that input. Interchanging
top and bottom reverses the depth order everywhere.

This chooses the routing allowed in X before taking the adjoint. It gives a
boundary-parallel cap **relative to the feet**: the half disk between the cap
and its face chord is an explicit bigon with interior disjoint from the tangle.
Product rounding, or straightening that bigon to the reference cap, uses the
same foot collars in both diagrams. In particular the first normal is the
constant angular direction on both halves. For a displaced angular chart
write its meridional disk as the graph of a smooth function $a(x,z)$ which
is zero on the foot collars and outside the interior chart. The isotopy
$s\mapsto s-t a(x,z)$ (angular addition modulo one) straightens the disk.
It fixes the foot collars pointwise and takes ribbon offset $u$ to precisely
the same offset $u$ at every time. Its inverse adds $t a(x,z)$.
The reference rectangle has $a=0$. These assertions use the displayed disk.
An arbitrary sector arc need not carry such a disk.
[Lean chart calculation](../../ExoticS4/Lib/Annular/ReflectedMeridian.lean)

## Both smoothings, including the grading

In rescaled angular, radial and height coordinates $(s,x,z)$, draw the oval
as $s=0, x^2+z^2=1$, with the parallel wire $(s,0,c)$, $|c|>1$.
The oval can retain short vertical intervals at its two radial extremes for
strictly product collars. Rounding there changes neither crossing. Use the
view $(s+\epsilon z,x)$ with small positive $\epsilon$. The meridional
disk projects injectively. The only intersections with the wire have $x=0$,
$z=\pm1$, and wire coordinate $s=\epsilon(\pm1-c)$. The radial
tangent of the oval has opposite signs there. The wire passes over both
sites or under both sites. Thus the local diagram is the split-hoop
Reidemeister-II pair with the **original placement crossing** on the
unreflected half. This argument changes the view of the physical feet.
Their spatial positions and framings stay fixed.

The angular pushoff frames the boundary of the meridional disk with zero
twist. In this view it is homotopic as a normal field to the viewing direction:
the latter has a nonzero angular component, and one can choose its sign and
interpolate while keeping that component nonzero. Along the straight wire
the frame change is constant. Equivalently one may draw the entire pair
with its blackboard framing and restore the product frames at the two ends
of the crossing box by inverse constant rotations. The exterior strand has
zero framing change. Both original crossings involve different components
and have opposite signs, hence their weighted writhe contributions cancel.

Now use the **mixed disk** at the chosen crossing. Both smoothings attach
the strand to the hoop. The two possible pairings run round the hoop in
opposite directions, so the remaining crossing is a curl. The small lobe
on either side bounds the corresponding half of the projected oval, with
empty interior in the diagram. The curl reduction is relative to the
exterior of the box after sewing the feet. The sign bookkeeping is exactly
F 3757–3769: using braid directions at the chosen site, the earlier term
has a positive curl and the later term a negative curl, on either side.
The centered smoothing and curl shifts in $(h,q)$ are

| term | resolution | remaining curl | sum | with closing shift |
| --- | --- | --- | --- | --- |
| earlier, quotient $L$ | $(-1/2,1/2)$ | $(1/2,-3/2)$ | $(0,-1)$ | $(0,0)$ |
| later, subobject $H$ | $(1/2,-1/2)$ | $(-1/2,3/2)$ | $(0,1)$ | $(0,2)$ |

F 2237–2244 permits **relative** writhe differences with the same exterior.
No self-linking of an absolute degree-one cycle is required. The whole
calculation is in a ball containing the doubled bend and a short segment
of longitude. The signed boundary of this ball has the two blue ends of
the original oriented wire. The non-Seifert resolution has its two vertices
and red edge in the crossing disk. Use the one-strand mixed matching move
there and along the lobe (F 2245–2259, 2377–2382), leaving the blue exterior
untouched. Alternatively, orient the bare radial arc outwards first, as in
X 4512–4516. Its blue class is $n$. The red class is uniquely
$(1-n)/2$. On the inverse traversal this is one positive red longitude.
The compensating parallel on reversing the blue wire absorbs that longitude.
In a subdivision into disk intervals the paired trivalent adapters cancel at
each common end; the surviving correction is the local writhe already in
the table. The global null-mod-two hypothesis of F 2371–2375 would fail
on the degree-one wire. It is the **local** mixed moves that apply here.

Consequently the paper's specified product routing gives $jL=V$ and
$jH=V\langle2,2\rangle$ at the object level, with $(\delta,q)=(h+q,q)$.
Inserting a trefoil in a ball on the cap would preserve the sector and the
outside angular test. One exact example replaces a short trivial arc by the
long knot obtained by cutting the closure of the two-braid $\sigma_1^3$.
Close with the same trivial exterior. The resulting trefoil has determinant
three, whereas the unmodified unknot has determinant one. This modification
is impossible for the reflected product cap relative to its feet. It tests
the sentence at X 4696–4698, and supplies no obstruction to either actual
smoothing. An isomorphism of objects does not specify the scalar of a movie
or its naturality in a parallel input.

## The remaining comparisons

**Common placement and flag square (X 4650–4676, 4703–4708).**
Reflection identifies the two objects of the crossing triangle after
closure. For the arrow on the twisted pushforward one still needs the
left realization square on finite tests, with its value on the *chosen
universal quotient*. A scalar change of the identification of the quotient
line preserves both object calculations and changes this arrow. On the
projective atlas, a quotient $l:V_A\to Q$ evaluates the section of $v$ as
$l(v)$. For $g\in GL_2(A)$ the transported quotient is $l g^{-1}$, which
evaluates $gv$ as $l(v)$. This proves pointwise equivariance of the quotient
evaluation over each test algebra, also when the target line changes frame.
The atlas identification on global sections is independent of the wire basis.
[Quotient section and its evaluation](../../ExoticS4/Lib/Annular/FlagQuotientAtlas.lean)
The identification with the crossing quotient movie is still required.
The signed disk hypothesis in C9 supplies one marked gluing theory. Its
restriction supplies neither an annular reconstruction functor nor this
comparison of natural transformations.

**Rational cycles (X 4345–4353, 4923–4926).** Write $G=N\rtimes T$, with
$N$ the arc group and $T$ rotation. In right-translation coordinates use
$(t,n)\mapsto tn$, with inverse $g\mapsto(p(g),p(g)^{-1}g)$ using the
torus section. This is an isomorphism of affine schemes over the field.
Right multiplication by $a\in N$ takes $(t,n)$ to $(t,na)$. Consequently
the cofree $G$-comodule on $U$, after restriction to $N$, is cofree on
$U\otimes k[T]$. This argument compares the right coactions, with no
claim that the product is a direct product of groups. Injectives split off
their own cofree comodules. Also the $N$-fixed vectors in any rational
$G$-comodule $V$ form an inflated rational $T$-subcomodule. Indeed the fixed
space is the kernel of the difference between the restricted coaction and
$v\mapsto v\otimes1$, so its formation commutes with flat scalar extension.
Over each test algebra, conjugation by $t$ preserves $N$ and hence this
kernel. Apply this also to the universal torus point to obtain the rational
torus coaction. The factorization $g=tn$ shows that the inclusion of the
inflation in $V$ is $G$-equivariant.

The Lean reduction uses precisely the two ordinary assertions at this
presentation: injectivity on cofree coefficients and factorization of an
ordinary fixed vector through inflation. It constructs a bounded-below
graded injective resolution of the given defect. Its restriction is
K-injective. A restricted derived section is represented by a chain
map from the scalar in degree $n$. Its sole component factors through the
restriction of the **graded** differential kernel. Factoring that vector
and passing to the derived category yields the actual representative required
by #1092. This works in particular at $n=2$. The two semidirect product
identifications above are arguments on paper. They remain premises in Lean.
[Resolution and cycle comparison](../../ExoticS4/Lib/Annular/RotationResolution.lean)

**Character charts (X 4342–4353, 4685–4695, 4923–4926).** A shorter
sufficient input is a homogeneous arrow from the empty core to the realized
character representer in bidegree $(2-2q,2q)$ and a right inverse in total
cohomology. Precomposition places a class in the required bidegree.
Precomposition with the right inverse recovers it. Derived Yoneda gives
the faithful reading on the actual compact test. Constructing these arrows
requires compatibility of realization with the grading and translation.
The alternative using the disk mate still needs both outer annular chart
identifications from the same placement. One tempting choice fails already at
$q=1$. On the full one-arc endomorphism bank the dot spans bidegree
$(h,q)=(0,2)$ by the signed disk rank formula, while this bidegree has
zero target in the marked empty annular core by the zero-foot comparison.
There is no embedding of the former into the latter. A projected summand
or a direct comparison on the realized character avoids this obstruction.
[One-arc chart obstruction](../../ExoticS4/Paper/AnnularComparisonAssembly.lean)
[Faithful reading](../../ExoticS4/Lib/Annular/RadialVacuumCharts.lean)

**Signed saddles (X 4454–4464).** A dg matching functor into the signed disk
which lands on its specified webs sends the two restorative saddles to closed
degree-one disk arrows. Its composition law gives the two products in their
actual orders. A quasi-isomorphism on each diagonal Hom covers the degree-two
classes. This proves the all-arity bound without requiring off-diagonal
quasi-isomorphisms or an identification of cyclic bar complexes. To use
the physical signed marking, its rounded saddle movies still have to realize
that functor on these generators.
[Placed saddle bound](../../ExoticS4/Paper/SignedCocenterSaddles.lean)

**The marked coefficient (X 4454–4464, 4721–4745).** On a finite test in
degree two, take the adjoint of the specific annular arrow, project to
the specified unit cofiber, and take its bottom cohomology. Exactness
identifies the kernel of this operation with the image of maps to the
classical unit. The resulting rational arrow restricts to the actual
rotation-weight-one kernels. For a split two-strand test with simple adjoint,
a class outside that image and the empty-summand vanishing produce a monic
adjoint component recovering the given coefficient. The absence of a
geometric dot-to-test comparison prevents evaluating this criterion on the
actual rounded dot. For a marked horizontal disk cut, the signed cylinder
computes its ordinary labelled value by the disk theorem of #1094. A reading
of that ordinary value which kills the classical unit and is nonzero on the
dot therefore constructs the inclusion for the signed movie on the very same
test. The outstanding identification concerns this exterior placement and
its reading. Arc-rationality of the inclusion alone also gives no
exhaustion of the weight-one coefficient.
[Marked edge map](../../ExoticS4/Paper/MarkedDotCoefficient.lean)
