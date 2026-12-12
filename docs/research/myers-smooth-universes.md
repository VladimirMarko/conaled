# Small families on smooth and cubical stages

[The model contract](myers-flat-contexts.md) asks for small displayed
families and a local universe. The first step is to represent the data
of a family with its chosen operations. Giving operations to the
generic decoding map, and then to the space of codes itself, requires
further constructions.

## Coding a display at a common level

A mixed stage consists of an object of SmoothOpenSite and a De Morgan
cube. [Mixed.presentation](../../SquareKit/Internal/Cubical/SmoothMixedCodes.lean)
identifies presheaves on the product with smooth diagrams of cubical
sets. A split family on a presheaf Γ is a functor on its category of
elements. Substitution acts by precomposition. Its total space uses
the actual dependent pairs of the split presheaf model.

A filled code at a stage is a split family over the representable
there with lawful composition on its display. A local code also
remembers the chosen patch and inverse. Restrict the family by
precomposition and pull its operations back on the resulting
cartesian square. The identity and composition laws for
[patching](../../SquareKit/Internal/Cubical/SmoothPullbackPatch.lean)
and composition give equalities of the entire restricted codes.

| Semantic operation | Checked construction |
|---|---|
| Code and substitute | `filledSystem` and `localSystem` use the shared representable classification system at level u. `System.code_reindex` and `System.code_reindex_comp` include both operations when present. |
| Decode the underlying family | `filledDecode` and `localDecode` use the same [projection decoder](../../SquareKit/Internal/PresheafFamilyClassification.lean). The code object is at u+1. `filledRecovery` and `localRecovery` are isomorphisms of the recovered level-u families with the originals. |
| Decode a display | [`universal_small`](../../SquareKit/Internal/Cubical/SmoothMixedDecoding.lean) bounds the generic decoding fibers by u. For any display between objects at u with the indicated structures, `filled_pullback` and `local_pullback` give actual pullbacks along its code after explicitly raising the display to u+1. |
| Compare supplied operations | `ofComposition` and `ofLocal` move the operations to the split presentation of the actual fibers. `recover_comp` and `recover_patch` move them back across the inverse comparison and recover the supplied choices. |

[The tree example](../../Examples/SmoothMixedCodes.lean) checks
the decoding square, its base at both empty patches, both recovered
operations and successive substitutions. Recovery of operations
here is across the split presentation. A decoding square for the
underlying map alone cannot identify independently chosen filling
or patch operations. Small families over larger bases also need a
comparison using just the fiber bound.

## Changing the level of the operations

Let π be a display at u. Raising π to max(u,v) permits parameters at
the larger level. Such a parameter need not itself be small. For any
of its elements use the mixed representable at that smooth stage and
cube, formed at level u. Its raise maps to the large parameter.
Restrict the box along this map, lower it, compose at u and evaluate
at the identity. Uniformity under mixed substitutions gives the
required natural map.

| Semantic operation | Checked construction |
|---|---|
| Composition on the raised display | [`Composition.up_lawful`](../../SquareKit/Internal/Cubical/SmoothRaiseComposition.lean) works for all larger parameters. `up_lower` recovers the small operation. `lower_up` recovers any lawful operation on the raised map, by its own uniformity. |
| Patching on the raised display | [`Patching.up` and `Patching.lower`](../../SquareKit/Internal/Cubical/SmoothRaisePatch.lean) act entrywise on descent data and keep the entire inverse path. Both composites compute by reflexivity. |
| Reindexing | For each operation [`lower_pull` and `up_pull`](../../SquareKit/Internal/Cubical/SmoothRaiseChange.lean) compare pullback along a small square with pullback along its raise. |

[One level higher](../../Examples/SmoothRaiseOperations.lean)
the tree projection recovers its chosen composition and the
empty-cover inverse at each interval argument. Distinct operations
remain distinct. Lowering here requires a raised **display**. It
does not by itself shrink an arbitrary family with small fibers.

## Small fibers over a larger context

For a base in `Type (u+1)`, an element determines a chart from a
raised representable. Restriction of a chart along a mixed arrow gives
the chart of the restricted element. `Charts.name_pre` extends this
calculation to every substitution from a raised small context.
`Charts.chartRecovery` identifies the decoded family by evaluating at
generic elements, including its action on arrows.

| Judgment | Admitted inputs | Construction | Checked comparison |
| --- | --- | --- | --- |
| Code formation in a larger context | A split family valued in `Type u` with chosen operations on its lifted display | Pull back along the chart, then lower the operations | `FilledOn.code_pre` and `LocalOn.code_pre` give equality of codes, including choices. Their `recovery` maps are family isomorphisms. |
| Classify a display | A map in `Ordinary.{u+1}` with `SmallFibers` at u and lawful composition, plus patching for local codes | Shrink its fiber functor once, then transfer operations along `shrink_square` | `filled_large` and `local_large` exhibit the given display as a pullback of the respective generic decoder. |

The example classifies the tree display of the identity on the local
code context at u = 0. Its fibers are small by tree closure. No
smallness assumption on the whole code context is needed. The choice
of representatives uses classical shrinking. The strict substitution
equations apply after that choice. Independently shrinking a pullback
may choose different representatives. The next section constructs
operations on the generic decoders.

## Operations on the generic decoders

The families over both code contexts now carry the advertised operations.
`Mixed.Decoding.allFilled` and `allLocal` have fibers in `Type u` over
contexts in `Type (u+1)`. The operations act on the lifted displays.

A line of codes need not be constant. At each parameter, `body` reads
the line at a fresh cube coordinate. `read_body` factors the original
line on a raised representable through this observation. Lift the cap
and walls to the corresponding display, use the composition stored in
the code and project the answer back. The projection agrees with pasting
pullbacks, including when a face becomes full. The local decoder pulls
composition back along the map forgetting patching.

For a local code, lift the whole descent datum to its chart. The base
is specified separately, so this also works on an empty cover.
`patch_read` and `inverse_read` compare with evaluation in any chart,
which gives naturality and both endpoint laws.

| Judgment | Input | Construction | Checked comparison |
| --- | --- | --- | --- |
| Filled decoding | Small split family with lawful composition | `composition_lawful` | `recover` returns the raised choice. `filledEquiv` gives both strict round trips. |
| Local decoding | Also a patch and inverse | `local_lawful`, `localPatch` | `local_recover`, `local_patch_recover` return the raised choices. `localEquiv` gives both strict round trips. |
| Recovery over a base at u | Arbitrary display with these operations at u | Raise the display and use the classification square | `recover_small`, `recover_local_small`, `recover_patch_small` return the raised operations. |
| Recovery over a base at u+1 | Arbitrary display with u-small fibers and these operations | Use the classification square through chosen small representatives | `recover_large`, `recover_local_large`, `recover_patch_large` return the original operations. |

`Examples.SmoothDecoder` checks both operations on the tree display
over the local code context, the entire inverse at the empty stage for
each Boolean parameter, and strict round trips. These results concern
the decoding maps. The [filled code](#composition-on-filled-codes) and
[local code](#composition-on-local-codes) constructions below treat
the code contexts themselves.

## Relative classification of filled displays

A universe box supplies codes on its walls. Classifying the output
display from scratch could change those codes, even if its fibers were
isomorphic to the required ones. There is also a specified map on the
total space. A symmetry of the fiber can change that map without
changing the base code.

| Judgment | Input | Construction | Checked comparison |
| --- | --- | --- | --- |
| Realign a family | Functor injective on objects and a specified natural isomorphism on its domain | `Realignment.realign` copies objects, transporting arrows | Equality on restriction and recovery of the given isomorphism |
| Extend a classification | Mono into a context at u+1, display with u-small fibers, lawful composition and two boundary pullbacks with equal induced compositions | `Mixed.Realign.classify` | The code and the total map restrict by equality to the given maps. Pullback of the generic composition gives the chosen operation. |

`Examples.SmoothRealign` exchanges two Boolean labels over the identity.
It proves that the total map differs from the original classifier,
even though the code agrees. The result supplies an extension for
each problem. Uniform use will require applying it to a generic
problem and then restricting that choice. The result concerns filled
displays. Local codes carry additional patch and inverse data.

## Extending a fiber of backward transport

Fix a line L in the base of a display with lawful composition F,
a point a above its start, and a face of the parameter object.
On that face suppose given a point t over the end and a vertical
path p from the backward transport of t to a. No normalization
of transport along constant lines is assumed.

1. Take the backward lift of t. Fill a square moving its start
   along p and keeping t fixed.
2. Fill forward from a, prescribing the opposite edge of the square
   on the face. The endpoint gives the total lift.
3. Fill backwards again. Use the backward lift of the new endpoint
   and the forward filler as the two walls. Keep the entire square
   on the original face. Reading the result at the start gives the
   required path.

| Judgment | Input | Construction | Checked comparison |
| --- | --- | --- | --- |
| Relative extension | `Transport.Problem` at any common level u | `lift`, `path` | `lift_over`, `path_over`, `path_start`, `path_finish` specify the fiber. `lift_face` and `path_face` recover both inputs. `lift_pre` and `path_pre` commute with parameter changes. |

`Examples.SmoothTransportFiberExample` takes the tree display over
the interval. On the zero face the prescribed path has distinct
endpoints, a composition node and a leaf. Substitution making the
face full recovers that path at every coordinate.

## Composition on filled codes

A box of filled codes consists of a cap and a compatible partial
line starting at its restriction. We need a code extending the far
end of the line. The construction uses the original compositions
of the cap and the line, including on nonconstant lines.

### The glued display

Let a be the ambient display over W and t the prescribed display
over the full part of an extent θ on W. Let e map t into a over
the face inclusion. A section of the glued family is an ambient
section b and a section of t wherever θ holds, mapped by e to the
restriction of b. Use the dependent product along the inclusion
of this part of the ambient total space. The assumed smallness
of the two displays bounds every fiber by the product and sum
bounds. There is no bound at that level on W itself.

`Glue.square` is the actual pullback along the face inclusion.
The projection `Glue.unglue` forgets the partial section. We
construct composition separately because the face inclusion can
fail to lift even a line starting on the face.

### Composition and boundary computation

Assume e admits extension of partial points in its homotopy fibers.
For the map from backward transport, `EndpointData.lawful`
supplies this operation through the endpoint pullbacks.

* Extend a partial point in a fiber of unglue by first extending
  the corresponding point of the fiber of e over θ. Fill backwards
  in a, prescribing both the given path and this new path. They
  agree on their overlap by the full path recovery law. The start
  of the resulting path pairs with the new partial section.
* To compose a box in Glue, find the face on which the base line
  stays inside θ throughout. Read the line at a fresh coordinate
  and use `Face.allFresh`. Fill t there using the original box
  face. Add this filler as another wall and compose in a.
* Apply the extension for unglue to the resulting ambient point,
  using the enlarged far wall with the reflexivity path. This
  recovers the old wall and the chosen t endpoint exactly. On
  a line inside θ the latter is the original t composition by
  `Composition.fill_finish`.

### A single generic choice

`OpenBox.all` records caps, faces and compatible tubes at each
mixed stage. A solution on this parameter object gives a lawful
composition by restriction. Use the cap decoder as a and the far
decoder as t. Transport backwards in the generic decoder, form
Glue, and apply relative classification. The given far map of
codes is recovered by equality. This application happens once
at each level, before any substitution.

| Judgment | Input | Construction | Checked comparison |
| --- | --- | --- | --- |
| Composite display | Two small maps or two filled maps | `SmallFibers.comp`, `Composition.total` | Fiber bound and lawful composition, with `total_fst` |
| Partial line | Two endpoint pullbacks of a filled family | `EndpointData.map`, `extension` | `lawful` preserves the entire path under substitution |
| Glue | Small a and t, map e over θ | `Glue.glued`, `unglue`, `embed` | `small`, `square`, `intro_unglue`, `intro_face`, `ext_over` |
| Filled Glue | Compositions on a and t and lawful fiber extension for e | `unglueExtension`, `compose` | `unglueExtension_lawful`, `compose_lawful`, `recover` |
| Filled universe at u+1 | Codes for u-small filled displays | `Mixed.Decoding.complete_box`, `universeComposition` | `universeComposition_lawful` for all mixed parameters at u+1 |

`Examples.SmoothFilledUniverse` separates the two endpoint tests
from the throughout face, checks a mixed restriction making a proper
face full, and recovers the operation on the actual far decoder.
The construction uses external choice. The next sections construct
[local code composition](#composition-on-local-codes) and patching of
the local universe before [deriving Flat exchange](#flat-on-a-crisp-base).

## Composition on local codes

Fix a filled display p over W. A patch takes coherent descent data
over a covered base value to a point of p. On the data induced by a
covered point, a chosen path returns from the patch to that point.
The path itself is part of the choice.

* `PatchSpace.maps p` is the dependent product of possible outputs
  over `PatchInput.projection p`. Over a map and a covered point,
  `PatchSpace.ends` gives the two values to be connected.
* `PatchSpace.witnesses p` is a second dependent product, this time
  of vertical paths. For composition in both products we need
  composition in their domains. A line of covered points keeps its
  sieve. For coherent data we also use the composition on induced
  patch inputs, with the identity display as target.
* Given any pullback of p, `readPatch` evaluates both products
  using that square. Injectivity compares the output maps first,
  then compares the paths at every weight. Surjectivity transposes
  each operation in the reverse order of evaluation. Neither
  argument identifies arbitrary paths with common endpoints.

Apply this construction to the filled decoder. For a map to filled
codes, a lift to local codes also specifies exactly a patch on the
chosen pullback. Here the inverse adds a patch to the decoded
family and uses the strict classifier equations. The correspondence
uses the total map of the pullback, so it tracks changes of fiber
coordinates. Comparing the two representations over every parameter
gives an isomorphism over filled codes.

| Judgment | Input | Construction | Checked comparison |
| --- | --- | --- | --- |
| Patch on a family | Any pullback of p in level v | `PatchSpace.readPatch` | `readPatch_injective`, `readPatch_surjective`, `readPatch_pre` |
| Add patch to code | Pullback of the level-u decoder at u+1 | `Mixed.PatchCode.equiv` | `decode_pre` for arbitrary changes of parameters |
| Forget patch | Local codes at u+1 | `represent`, `composition` | `represent_read`, `represent_square`, `lawful` |
| Local universe composition | Codes for u-small local displays | `localComposition` | `localComposition_lawful` |

`Examples.SmoothLocalComposition` recovers the inverse over the
empty cover on raised trees. It also checks that distinct lifts
above one filled code give distinct patch data. No existence of
distinct lifts is assumed by the construction. Composition on
local codes leaves a separate obligation to patch the code space
itself.

### Comparing patch choices

Let R and S be patches, u the unit, r the output of R retaining
the sieve, f the output of S, h the inverse of R retaining the
sieve and J the inverse of S. A `PatchLine` has an operation
varying with t and an inverse varying with t and j. Its value at
j = 0 must be the varying operation on the unit. At j = 1 it
must return the covered value. The construction uses four lines.

| Line | Operation on d | Inverse on a at j |
| --- | --- | --- |
| Entry | f(mapInverse R d t) | J(h(a, j ∨ t), j) |
| First splice | f(segment R false d t) | J(h(a, j), j) |
| Second splice | f(segment R true d t) | J(h(a, j), j) |
| Exit | J(r d, t) | J(h(a, j), j ∨ t) |

Entry runs backwards from S. Both splices have the same inverse
because their operations are stationary on units. The second
splice ends at f(u(r d)), the start of exit. Exit ends at R.
`entry_splice`, `splice_middle` and `splice_exit` identify the
entire patch choices at the joins. `entry_end` and `exit_end`
recover the given choices.

`PatchCode.line_end` computes the two local codes for a line
of patches over the cylinder of the original display. Composition
on the forgetful projection joins the four lines. Applying
`connect` to the generic pair yields `vertical` with both
endpoints and `vertical_pre` under substitution. For moving
filled codes, `lift_line` follows the line from one end and
corrects the other endpoint over the unchanged base line. This
last theorem gives existence for any parameter, with no claim
that independent choices of lifts commute with substitution.

## Paths of filled codes

Suppose two codes classify displays T and A over W. Let e go
from T to A and g go back, both over W. Assume vertical homotopies
H from g(e y) to y and K from e(g b) to b. We need a path from the
first code to the second with these given endpoints. We can derive
the relative extension needed by Glue without adjusting H or K
to satisfy a triangle law.

### Extending the whole fiber

Fix b in A and, on a face, y in T and a path p from e y to b.
All objects can vary over a mixed parameter. Fill a square S(i,j)
on this face, from the bottom edge in direction j.

| Edge | Value |
| --- | --- |
| j = 0 | e(H(y,i)) |
| i = 0 | K(e y,j) |
| i = 1 | p(j) |
| j = 1 | The resulting path q(i) from e y to b |

On the whole parameter, fill backwards from b with tube q. Call
this line V and its start c. It restricts to e y at the start on
the face. Fill forwards in T from g c with tube H(y,i), giving
a line U whose endpoint extends y. Finally compose in direction
i with starting path K(c,j), walls e(U(i)) and V(i), and the
entire square S on the face. The result extends p, including
its interior. The construction leaves the start c free to vary
with the backward filling.

`SquareTube` collects the two walls and the square on their
common face. Its substitution law also handles a wall becoming
part of the full face. Both the earlier transport proof and the
final composition above use this construction.

### Applying Glue

A point on the boundary of the cylinder has a unique endpoint
tag. `Ends.boundary` identifies this boundary with the two tagged
copies of W. On the first end use e and on the second use the
identity of A. Pull the ambient family back to this boundary
before applying the extension theorem. Projecting its solution
back to the ambient family needs no composition on the inclusion.

The tagged displays form one pullback of the filled decoder.
Gluing them to the cylinder on A recovers that pullback's chosen
composition, so relative classification prescribes both codes
at once. `Line.fromTrace` reads the resulting code on the cylinder.

| Judgment | Input | Construction | Checked comparison |
| --- | --- | --- | --- |
| Relative fiber extension | Filled displays and `VerticalInverse` at level v | `extension`, `FiberExtension.ambient` | `lawful`, `ambient_lawful` recover point and path, commute with substitution |
| Boundary family | Two given pullbacks | `Ends.square`, `Ends.side_square` | Both cartesian, with `insert_atEnds` computing restrictions |
| Path between codes | Level-u families over a parameter at u+1, vertical quasi-inverse | `Mixed.Decoding.code_path` | Both specified codes recovered |

`Examples.SmoothCodePath` checks the construction on two independent
composition choices and on a nonconstant prescribed path when a
proper face becomes full. Existence of a line for each parameter
does not assert that independent choices commute with substitution.
This argument establishes neither a transport computation on the
line nor full univalence.

### Patching the local universe

Let V be local codes and q the local decoder. For each coherent
datum of codes on a covering sieve, consider the family B of lifts
of that entire datum through q. Its fibers are small because, after
fixing the datum, a lift is determined by one element of a small
fiber per weighted observation. The sieve and base are already
fixed. No arrow of the cover has to be selected.

Return the code of the indexed trees on B. The trees have
composition and a patch on every cover. We still need an inverse
path on canonical data. On those inputs, `PatchInput.unit_square`
identifies B with patch inputs for q. Patching gives a map to the
given family, and the unit gives a map back. The two homotopies
are the supplied inverse and the splice adjustment followed by the
entrywise inverse. They retain the sieve and the base value.

Fold the first map over the trees. The inverse in the other direction
now ends with a leaf. Extend the homotopy on leaves using vertical
paths, retaining its restriction. The tree pullback law and
`code_path` give a path between the two filled codes. Finally
`PatchCode.lift_line` recovers the prescribed local endpoints.

| Judgment | Input | Construction | Checked comparison |
| --- | --- | --- | --- |
| Reflect source of equivalence | Filled source and local target at v | `VerticalInverse.reflect` | `fold_leaf`, `fold_left` retain map and homotopy |
| Coherent lifts | Small decoder at u+1 | `PatchInput.induced` | `SmallFibers.induced`, `unit_square`, `unitInverse` |
| Patch local codes | All covering sieves at u+1 | `Mixed.PatchCode.patching` | `patch_square`, `patch_line`, both tree operations recovered in `Examples.SmoothLocalPatch` |

The choice of family code and line is made once on the whole
parameter presheaf. Its restrictions supply the actual patch and
inverse operations. The example evaluates both ends of the latter
at the empty and joint covers.

## Extensions and based paths

For a display `p : X ⟶ W`, write `i` for the leaf into its trees.
`LocalLifting` asks for sections extending prescribed inputs against
patched, lawfully filled motives at the same level. It holds for leaves
and composites. Pulling back along a filled display preserves it by the
section space construction. Patches on successive displays combine by
`Patching.total` when the inner display has lawful composition.

At level u+1, `Mixed.extend_display` extends a local u-small display
along such a map. It extends its classifying code into the patched local
universe. The unit square recovers both chosen operations. Apply this to
the trees of a u-small filled `q : Y ⟶ X` along `i`. The composite of
the inner leaf and the unit of the extension again has local lifting.
For filled p, `Mixed.Extension.comparison` compares the resulting total
with the trees of `q ≫ p` over W. Its forward map projects to relabeling.
Both inverse homotopies are constant on original inputs. This gives no
lifting operation for relabeling itself.

For a section y of p, take q to project a path ending at y to its
initial point. The total contracts by deleting prefixes. Extend this
contraction into the local total and project to the trees of p.
`Based.comparison` gives a vertical equivalence over those trees with
paths ending at the leaf of y. Its forward map sends original paths to
their images under the leaf, including the constant path. For the
inverse, lift backwards from the center. Two lifts ending together
have vertically connected starts by transport in the family of paths
between the lifts. This gives both laws without a regularity assumption
on composition. `Examples.SmoothReflectedPath` checks the forward action
with a varying parameter. The next sections restrict to both endpoints,
compare successive changes of base and derive the crisp rule.

## Two endpoints

For two sections of a filled display p, the trees of paths between
the sections are equivalent over the base to paths between their leaves
in the trees of p. At level u+1 with u-small fibers,
`Vertical.Along.compare_sections` restricts the based comparison first
along the leaf and then at the other endpoint, using the composite
pullback square. It retains the entire path on original inputs.

`Vertical.Along.Comparison.restrict_exists` carries one such choice
through cartesian change of p and both endpoints. `VerticalInverse.Restricts`
records the equations on both maps and both homotopies. They hold for
identity and paste, and determine the restricted data by the two
projections. No equality between independent classifications is used.

At level u itself, `Vertical.reflected_exists` uses the original
`Vertical.proj` displays. Remove the pullback along identity by the
path abstraction and evaluation laws. Raise p one level, then restrict
to the raised source and target via the tree and path isomorphisms.
Only then lower the maps and recovery lines. `Examples.SmoothPathPair`
checks two successive substitutions at u+1 and the constant path at u.
The next step applies the point adjunction and its counit.

## Flat on a crisp base

For p over δK use the trees of δΓp. Box is the leaf. A section over
δK gives a crisp input by the raw adjunction. For local p, extend the
raw counit by the fold. Its computation holds for maps from any δB.

| Judgment over δK | Semantic operation | Checked computation |
| --- | --- | --- |
| Flat A, box x | `Flat.display`, `Flat.introMap` | `intro_over`, `beta` |
| Flat of paths to paths of boxes | `Flat.exchange`, `exchange_small` | `Exchange.intro` on every interval value, `reflexivity` |
| Inverse and both recoveries | `Exchange.inverse` from restriction of the reflected comparison | Vertical lines on both entire displays, `recover_input` on boxed paths |
| Apply the counit | `Flat.ap` on target paths, `pathsCounit` on source | `on_box` strictly, `compatible` relative to boxes, `inverse_compatible` by the right recovery |

Exchange needs lawful composition. The counits additionally use patching.
At level u recover the original presentations after raising. For u-small
fibers over a level u+1 context, `exchange_small` stays at u+1. In both
cases `Flat.pathIso` uses the actual fresh cube body at the point.
This constructs the maps over each K. A uniform rule requires restricting
one choice over generic parameters when K changes.

`Examples.SmoothFlatNerve` uses the codiscrete group nerve of order two
over δ1, with either filling choice. The result on its generator agrees at
the point, for every cube and interval value, with the native image under
the leaf. The counit followed by reading the identity point retracts this
map. A native two-path from reflexivity would therefore contradict
`SmoothTreeSeparation.source_separated`. Both exchange recoveries are
evaluated on this generator. The source adapter remains in #803.

## Uniform crisp exchange

Take the local decoder of level u at level u+1. At the smooth point
form the pair of elements with common code by pullback. Extend this
crisp context by δ, evaluate its common code by the raw counit, and
pull the decoder back. Both projections give sections. Choose
`Flat.Pair.localRule` by `exchange_small` on this one family.

A classifying square over δK and two sections give a map from K to the
pair at the point. The induced display square is cartesian and carries
both sections. `Flat.Pair.local_instance` applies this to the actual
classification of any u-small local filled display over δK at u+1.
The comparison maps and both inverse lines restrict along the squares
on Flat of paths and on paths of boxes. The prescribed action on leaves
is retained. `Flat.Pair.substitute` proves that restricting this rule
along a further change agrees with using the composite classifying
square. The proof uses composition of both path maps, relabeling of
trees and uniqueness against the pullback projections.
`Examples.SmoothCrispExchange` checks all three restrictions together.

This is a rule over a crisp parameter context. Its substitution theorem
uses reindexed codes. The counit laws above apply to the resulting
exchange for the chosen operations. There is no strict comparison of
independent classifiers or of independently chosen homotopies.

## Ordinary scalar recovery

`ConstantCube.embed` makes a smooth presheaf constant in the cube
dimension. Every resulting closed display admits lawful composition.
On a full face the tube cannot vary in its interval argument, since
each value is a specialization of the fresh coordinate. For a sheaf,
read the last unit-weight entry of a coherent datum at each covering
arrow. For a further restriction, vary the weights of the two-vertex
chain through (0,1), (1,1) and (1,0). The same constancy argument
and deletion of zero weights prove ordinary matching. Sheaf gluing
then gives the patch, with constant inverse path on canonical data.

For Type 0 sheaves on the open site, `ConstantCube.product_square`
compares their underlying pair object with the product over the terminal
context. `ConstantCube.comparison` identifies the actual mixed section
space with the embedded sheaf exponential. At each mixed parameter
evaluate at every further smooth arrow and curry against the sheaf
represented by the smooth stage. The inverse uses sheaf evaluation
and the section-space adjunction. Generalized arguments separate
sections, including after cube substitution. `apply_curry` computes
the embedded transpose on each argument.

Consequently `ConstantCube.affineIso` transports both directions of
[the open-site KL isomorphism](../../SquareKit/SmoothOpenKL.lean).
`affine_action` computes its forward map. `derivative` recovers the
original derivative of every sheaf scalar endomorphism by extraction
from the mixed transpose of its increment.
`Examples.SmoothConstantKL` checks both operations on the function
display, reconstruction at arbitrary stages, and scalar patching at
the empty and proper two-member covers. This comparison retains the
original hypotheses and is confined to the first-order disk.

## Internal evidence at a fixed function

For a map `e` over `W` between displays `t` and `a` in the same
ambient level u, `DisplayedFiber.target h` presents the homotopy fiber
over the codomain. A point consists of an input and a vertical path
from its image to the specified output. The path uses the same
`Vertical.Along` as the decoder constructions. This presentation makes
the closure operations available directly. The earlier
`SectionSpace.fiber` presents the analogous mapping problem by traces
in a slice.

`DisplayedFiber.extend` turns a lawful full fiber extension into an
extension of whole pairs. On the cylinder of the fiber, prescribe the
chosen center at one end and the variable pair at the other.
`DisplayedFiber.contract` extends that boundary, so its endpoint
equations include the path coordinate. `ContractionSpace.relative`
curries the result into the dependent sum of a center and paths to
every element. Taking the product over the output gives
`DisplayedFiber.isEquiv a (DisplayedFiber.target h)`.

| Input | Checked result | Hypotheses |
|---|---|---|
| Filled displays and vertical inverse | `VerticalInverse.internal` gives a section of this product | Both compositions lawful, no patch needed |
| Local displays | `DisplayedFiber.localOps`, `ContractionSpace.localOps`, `DisplayedFiber.proofOps` | Chosen compositions and patches, via `LocalOperations` |
| Fiber bounds in v | `DisplayedFiber.small`, `ContractionSpace.small`, `DisplayedFiber.proof_small` | Both inputs v-small, independently of u |
| Flat exchange at crisp endpoints | `Examples.SmoothInternalEquivalence.recovery` | Lawful original composition and both section equations |

Evaluation at the center recovers the given inverse and its right
homotopy exactly. This step fixes the forward map. The sum over all
forward maps and the stability of the chosen evidence under parameter
changes require additional comparisons.

## Equivalences over the function object

`FunctionGraph.universal` evaluates a variable function over the
function object. `EquivalenceSpace.display` sums the preceding
internal evidence for that evaluation over all functions. The
result stays local with chosen operations and v-small at ambient u
when both inputs do (`localOps`, `small`).

| Input | Semantic operation | Checked comparison |
|---|---|---|
| Reindexed map between two displays | `DisplayedFiber.change` | Cartesian change with the path carried along the codomain map |
| Vertical inverse over this parameter | `VerticalInverse.relative` | Internal term over the parameter, with inverse and right homotopy read through the given maps |
| Vertical inverse between filled displays | `EquivalenceSpace.introduce` | Section of the sum, recovering the function and both center coordinates |
| Further cartesian change | `EquivalenceSpace.Represents.pre` | Precompose the section, evaluating to the new function over the changed parameter and through both specified projections |
| Two crisp endpoints | `Flat.Exchange.term`, `Examples.SmoothExchangeTerm.uniform` | One term at the generic pair and its restrictions at all classified pairs |

The last example specializes to `localRule` at u+1 for the u-small
decoder. `Flat.exchange_bound` and `exchangeOps` give the bound and
local operations for the equivalence type. Its elements contain the
whole contraction. Substitution carries one section by precomposition.
It does not compare contractions independently generated after each
change. The external inverse laws continue to substitute by
`VerticalInverse.Restricts`.

## Codes for dependent constructors

At level u in ambient u+1, `DisplayCode` records both maps of
the classifying square and recovery of the given composition.
`LocalCode` adds recovery of the whole patch, including its inverse
homotopy. Each `pre` operation pastes an actual cartesian square.
The two recovery laws follow from the corresponding pasting laws.
`classifyFilled` and `classifyLocal` start these presentations on
arbitrary u-small displays.

`ConstructorSpace.context` is the dependent product of a constant
code object along the first decoder. The first family is pulled back
from that decoder. Evaluating the variable dependent code and pulling
back the second decoder supplies the second family. The theorem
`ConstructorSpace.classify` gives the classifying map, the two
cartesian comparisons and both code equations for any presented pair.

| Constructor | Generic codes | Comparison on reindexing |
|---|---|---|
| Sum | `sigmaFilled`, `sigmaLocal` | Vertical pasting of the family squares |
| Product | `piFilled`, `piLocal`, `piMixed` | `SectionSpace.product_square` by the slice Beck–Chevalley isomorphism |
| Path | `filledPath`, `localPath` | `Vertical.Along.classify` on both endpoints, preserving the entire line |

For `piMixed`, the input display requires lawful composition only.
Patching the result uses the second display. The example
`Examples.SmoothConstructorCode` checks specialization and recovery
for this product and the local sum, including both input codes, their
total maps and the resulting comparison map. `ConstructorSpace.specialize`
gives the path code on the original display of paths between sections
and identifies its total map on the entire line.
The operations carried to these presentations are the restrictions of
the generic choices. There is no equality claim for operations built
independently in the new context.

## Level changes

`SmallFibers.up` preserves a bound v when the ambient universe grows.
`SmallFibers.enlarge` explicitly weakens that bound. Raising a
`DisplayCode` or `LocalCode` preserves the square and recovery by
commutation of raising with pullback. Their `trans` operations compose
the presentations.

At levels u and max(u,v), `filledLift` and `localLift` classify the
entire raised u-decoder by the larger one. The presentations
`filledSuccessor` and `localSuccessor` classify the corresponding
objects of codes themselves at level u+1, over the raised unit.
`flatten` compares iterated lifting with a single lift to the common
level. `Composition.up_twice` uses uniformity at the flattening map
of the parameter. `Patching.up_twice` retains both the patched point
and the inverse path.

`Examples.SmoothLiftTower` compares the decoded choices obtained
by two successive inclusions and by first flattening and then using
the direct inclusion. Both are actual presentations of the same
twice-raised display. The example includes a 0-small decoder over
a level-2 context and the level 0 to 1 to 2 comparison. It makes
no claim that the two code maps coincide.

## Arbitrarily large parameters

`Mixed.Wide.filled` and `Mixed.Wide.localFamily` classify displays
with u-small fibers over any parameter in ambient max(u+1,v).
The target is the **raised level-u decoder**. The two maps and
recovery laws in the resulting `DisplayCode` or `LocalCode` are
available for further substitution.

1. `OnProbes.assemble` evaluates compatible maps on raised small
   probes at their origins. `read` checks the resulting map against
   every probe. `ProbeSquares.square` constructs the cartesian square
   by comparing points through both given pullbacks.
2. To detect agreement of composition, restrict a box to an observation
   of its parameter. The resulting line factors through the raised
   cylinder of that small probe. For patching it suffices to meet every
   generalized base point. `Patching.ext_of_pulls` checks the operation
   and its inverse using such a collection of pullbacks.
3. Choose representatives once for all fibers. `Wide.family` restricts
   this choice to a small probe. Lower the operations there and use the
   original small classifier. The maps commute with further restriction
   by the split family equations.
4. `Wide.aligned` flattens the successive lifts. The two recoveries
   follow from agreement on the small probes and the level-change laws.

`Examples.SmoothWideClassification` checks u=0 in ambient 2, including
the raised decoder and substitution on both maps of the classification
square with the recovered operations. The construction uses external
classical choice of representatives.

## Localization of homotopy pullbacks

Fix a raw parameter `W` in ambient level `u`. All three displays in
`X → A ← Y` over `W` carry lawful composition. Neither leg needs lifting.
`Span.total` is the family of pairs with a vertical path in `A` between
their images. `Span.equivalence` compares its localization to the same
construction on the three localized displays. The forward map covers
the two relabeled projections. On leaves it sends every connecting
line through the unit of `A`. Both inverse homotopies live over `W`.

The proof uses `ProductReflection.pair_lifting` to change the two factors
in succession. Over the original pairs, `Vertical.Along.reflected_square`
identifies the localized path family with the restriction of the target,
up to vertical equivalence. `LocalLifting.bridge` extends the inverse and
both homotopies across the two units. This allows
`Vertical.Along.reflect_total` to prescribe the base map without requiring
it to lift paths. The same argument works for varying endpoints over
any parameter change with local lifting and the stated composition
and patch data.

`LocalOperations.unit_inverse` fixes every local family, in particular
the identity display. `ProductReflection.equivalence` gives the binary
product comparison with homotopies constant on original pairs.
`Examples.SmoothReflectSpans.recover_loop` recovers the entire input line
for the based loop span of the point nerve, including the generator
tested by `SmoothFlatNerve.nontrivial_image`. These are homotopy limit
comparisons. Strict stability of trees under parameter pullback is
the separate theorem `mapTrees_pullback`.

## Classification across modes

At ambient level v, `PointBound` uses the same level u for fibers as
`SmallFibers`. Evaluation at the smooth point and the constant image
preserve this bound directly. The codiscrete fiber embeds into a product
of u-small fibers indexed by real points of the test stage. The index
lies at level zero. This includes stages without points.

| Input at ambient u+1 | Operation | Recovery |
|---|---|---|
| u-small mixed display with composition | `Points.code`, specialized to `fromLocal` and `fromFilled` | `Points.code_recovery` transports native decoding to the full filling selected by stage evaluation |
| Native u-code | `Points.constantCode`, `codiscreteCode` | Mixed composition via the fiber isomorphism and far endpoints, with a patch for the codiscrete image |
| u-small crisp display with composition | `Flat.rawCode`, `Flat.localCode` | Composition on the raw image, both operations after localization |
| Local u-decoder and two variable points | `Flat.ruleCode` | Local u-code for the exchange equivalence family |
| Quantification over the whole crisp triple | `Flat.Pair.ruleOps`, `Flat.Pair.successor` | Local product at u+1, classified after raising to u+2 |

The domain of the last product is the raw constant image of a pair
over the point of the decoder. Its composition comes from the two
pullback projections and the code universe. The domain needs no patch.
`Examples.SmoothModeCode.exchangeRule` abstracts the generic exchange
term. Applying it to an arbitrary tuple returns its precomposition
with the tuple map by `SectionSpace.abstract_apply`. Thus a further
classification uses the same witness as `SmoothExchangeTerm.uniform`.
This concerns the semantic rule. Source checking belongs to #803.

## Localized mapping types

Let `p : B ⟶ K` be a native display and `q : C ⟶ δ K` a local
display with its chosen operations, all at ambient level u.
Write `D = L(δp)` for the tree display over δK. Pull q back to D.
For each `S ⟶ K` the following identifications go in both directions.

| Native object over K | Maps from S correspond to | Comparison |
|---|---|---|
| `Mapping.sections p q` | Maps from δS ×[δK] D to C over δK | `sectionRead`, `read_pre_map` |
| `Mapping.branches p q` | Maps from S ×[K] B to ΓC over K | `branch`, `branch_pre` |

The proof transposes at the point, applies the dependent product
adjunction, then removes the target pullback. On branches, δ preserves
the parameter pullback and we transpose back. In particular Γ need
not preserve arbitrary function spaces. Lawful composition on δp
gives `sourceStages` and `targetStages`, hence native fillings at the point.

`forward_apply` identifies the forward map with precomposition by
the leaf followed by the raw correspondence. `Mapping.comparison`
exhibits the inverse. Restricting an extension computes exactly.
Extending a restriction returns the original section up to a native
interval homotopy over K, constant after restriction. In
`Examples.SmoothMappingTypes`, `twice` tests two parameter changes
and `loop_recovery` checks the entire interval of the nerve generator.

`Points.action` acts on squares, preserving identity, composition and
cartesian squares. The unit is `Points.j`. Its naturality is strict.
`Flat.exit` is the counit into a local family. `exit_natural` compares
the two composites over a change of crisp context by a line fixed
on all leaves. `Flat.right_triangle` holds by equality and
`Points.left_triangle` by a homotopy relative to the unit inputs.

## Substitution of displayed extensions

`PatchInput.locality` compares existence of a patch on a lawfully
composed display with existence of a vertical inverse for descent.
The inverse data live over the family of covering sieves, with the
unit fixed. `fromInverse_unitInverse` recovers the original patch,
including its inverse line. This does not identify arbitrary choices
of the other inverse homotopy.

At u+1 take u-small q over X and a display p from X to W.
Choose the extension d of Lq across the unit of p as above.
For cartesian squares on p and q, `Mixed.Extension.pre` reindexes
d's code by the induced map of trees. `change_square` gives the
pullback on decoded displays. `change_comp` and `change_patch`
recover both selected operations. `unit_comp` and `unit_patch`
compare them after restriction to the original parameters.

Given a comparison of the reflected total with the extended total,
`comparison_pre` restricts both directions and both homotopies over
the parameter change. It preserves the equations on leaves and over
relabeling. `Examples.SmoothExtensionChange.twice` starts with the
comparison for lawful p and q and exhibits both restrictions and
their paste. All four components are determined on fixed cartesian
squares by `VerticalInverse.Restricts.unique`. No choice of a new
extension at the changed parameter enters this comparison.

## Interval adjunctions and quantification

For raw cubical sets at level u, `Presheaf.Tiny.exponential` makes
precomposition by fresh-coordinate extension right adjoint to forming
the interval cylinder. Currying evaluates at the fresh coordinate.
Its inverse restricts along the graph of a variable interval argument.
`Tiny.tiny` then gives the right adjoint to this exponential by right
Kan extension. In the mixed mode, `SmoothModes.Interval.comparison`
identifies the pointwise cylinder with the actual cylinder used for
filling. Whiskering gives `Interval.exponential` and `Interval.tiny`.

Both right adjoints preserve v-small fibers independently of ambient u.
For the second, `RepresentableClassification.right_small` tests maps
out of a representable by adjunction. The shifted representable is
pointwise small. The lifts therefore inject into a small product of
fibers. This tininess result concerns the raw cubical interval only.

`Interval.quantify_full` requires truth after every further smooth
and cube restriction and every interval argument. `quantify_pre`
commutes with arbitrary substitution. `constant` and `point` recover
the two generating changes of mode. `Examples.SmoothTinyInterval`
checks both endpoints of the boundary face and the failure of the
quantified face at the zero cube.

## The free mode category

Orient each generator by direct image. A path from mixed to native
followed by the return arrow acts by δΓ on contexts in the inverse
direction. We retain the path even when the functor simplifies.
`Mode.action_append` compares the geometric morphisms, including the
adjunction data. `fixed_action` covers every cubical object and map
embedded constantly in the smooth direction.

For a display over the inverse image of a context, `direct` pulls its
direct image back along the unit. Projection to the direct image
determines maps over the chosen base. This gives `directMap` on squares,
the comparison with slice substitution and `directComp` by pasting.
`Mode.rightOps` iterates the generator operations through these
comparisons. In the native mode admission asks for lawful composition
after constant extension. In the mixed mode it also asks for patching.
`right_bound` preserves a specified relative fiber bound and
`right_paste` compares the transported choices on the same display.
[The round trip](../../Examples/SmoothModeWords.lean) tests this with
two noncommuting substitutions on flags. Collapsing to false then
negating yields true. Reversing the order yields false. These are raw context functors
with dependent right operations. Localizing the left action still
requires the mapping type comparison above.

## Faces along mode paths

`Mode.change` uses the comparison on fixed cubical objects.
`change_map` treats arbitrary cubical maps, including the operations
on the interval and the face lattice with their product domains.
`change_square` takes pullbacks of such maps to pullbacks. In
particular it applies to truth, so restriction carries a full
subcontext to the subcontext of the exchanged face. This argument
does not identify the subobject classifiers of the two modes.

`timed` compares a fresh coordinate on the two sides.
`change_pre` and `timed_pre` handle substitution of parameters,
`change_endpoint` restricts the result to either endpoint and
`quantify_change` compares the universal faces by path induction.
[The boundary test](../../Examples/SmoothModeFaces.lean) checks
that both endpoints still pass after the round trip through points
while quantification still fails.

## Crisp induction and its computation

For a native display p over K, put V = ΓLδp and let j include the
leaves at points. A motive over δV can vary in the smooth direction.
There is a shorter proof than the transport argument proposed in
[the contract](myers-flat-contexts.md#source-to-model-obligations).
For a filled display q and a square from δj to q, evaluate the square
at the point. Point evaluation supplies lawful composition on δΓq.
Apply `Points.lift` to get a diagonal at points and transpose the
diagonal by δ ⊣ Γ. Both triangles of the resulting square commute
by equality. `Points.mixed_lift` works for any indexed tree. In
particular the varying motive needs no regularity law for transport.

Choose once over generic arguments. For p take the point of the
local decoder. Each subsequent crisp function parameter is the
point of a dependent function object with raw constant domain.
`Crisp.applyAt_exists` represents every such section on a cartesian
presentation. First take motives into the local code object.
Pull p to that parameter and evaluate the motive on the changed V
using `point_square`. Next take branches into its decoding at j.
Pull p again. Unit naturality identifies the branch's type at the
new j. Now `induce` extends this generic datum and `on_box` recovers it.

`computation` forms the vertical path family for a specified
candidate section. For the chosen inducer, `witness` gives the constant
line at the branch with both required ends. The two products close
over the argument tuples ending respectively in a Flat point and an
original point. `Crisp.both` retains the two terms, projections and
local operations. `ruleCode` and `computationCode` classify them at
the successor. The construction before this specialization accepts
separate type and motive displays in a common ambient universe.
[Specialization](../../Examples/SmoothCrispGeneric.lean) checks the
result and the computation line on every changed tuple. Typing
crisp substitutions in source syntax remains with #803.

## Truth and the domain of filling

`Presheaf.restrict_truth` identifies the native restricted context
as a pullback of the top face. In the mixed mode `Extent.classifier`
identifies the predicates used in filling with maps to the constant
face object. The inverse uses naturality first in the smooth arrow
and then in the cube substitution. `Extent.classify_pre` respects
substitution. `Extent.truth` uses the native square at each stage
and cube, so the part on which a tube prescribes its answer is the
truth pullback. [The boundary example](../../Examples/SmoothFaceTruth.lean)
takes this square through arbitrary words and tests both endpoint
restrictions.

## Smallness through localization over large parameters

`SmallFibers.induced` bounds the lifts of a fixed coherent datum.
Pull back along the unit for the identity to obtain
`SmallFibers.retain`, with the base and sieve still specified.
Forgetting the sieve keeps the bound by injection into the sieves
on that stage. Thus `SmallFibers.projection` includes varying covers
and retains the base even when the cover is empty.

For u-small fibers over parameters at max (u+1) v, use the raised
level-u decoder. `LocalCode.extend` extends its name into the local
universe along a map with local lifting. Decoding recovers the
specified operations over the original context. `Wide.extend`
also recovers the fiber bound. `Wide.reflect` applies this to
the trees of q along the leaf of p. Its total comparison over W
covers relabeling in the forward direction. Both homotopies fix the
original inputs. `VerticalInverse.restrict_exists` transports the
chosen comparison along cartesian squares.

`Flat.Pair.wideRule` chooses one exchange on the raised decoder in
each common ambient. `wide_instance` restricts both directions and
both homotopies to a classified display with arbitrary endpoints.
Further changes use `Pair.substitute` on that same presentation.
No equality of independent choices across ambient levels is needed.
[Level-zero fibers over a level-two parameter](../../Examples/SmoothWideTotal.lean)
test these bounds and apply the internal equivalence construction
to that raised rule.
