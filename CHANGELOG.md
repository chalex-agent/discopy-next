# Changelog

All notable changes to DisCoPy are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

Changes since [`1.2.2`](https://github.com/discopy/discopy/releases/tag/1.2.2).

### Added

- `abc.Rig` and `abc.Ring`: the laws of a sum and a product of elements, distributing, and of
  negatives, stated once and checked on every rig the matrix enrols.
- `discopy.species`: polynomial species, `Atom`, `Ref`, `Sum` and `Product` in a `System`, a
  `Rig` up to their `polynomial`, read in any rig by `Species.fold`: in `Polynomial`, the free
  commutative rig, their normal form; in `Real`, `System.value`, the generating function; and
  `System.sample`, the Boltzmann sampler, with Hypothesis' fair bits as its coins in
  `System.strategy`. `trees` tunes simply generated trees to a mean number of leaves and nodes
  in closed form.

- `discopy.inet`: interaction nets on flat port lists (`Symbol`, `Signature`,
  `Net`, `Rewriter`) and the symmetric interaction combinators `combinators`
  with optional labels on duplicators `δ`, checked against double-pushout
  rewriting in `discopy.hypergraph`, together with their Geometry of
  Interaction token machine `Net.path` checked against `Net.to_int` in
  `Int(python.additive.Function)` ([next#542]).

- `cat.Ob.alphabet()` is the objects named after `testable.GENERATORS`, and
  `interaction.Ty.alphabet()` the integer types of one atom of its natural types, positive or
  negative, so that the objects of `cat.Arrow`, `op.Category`, `interaction.Diagram` and every
  `lens` category state an alphabet, as those of the monoidal categories do.

- `generator_strategy(dom=..., cod=..., name=...)` draws the generator of a given name between
  given objects wherever terms are derived from generators: a box of a free category
  (`Box.strategy` takes `name`), its image in `Hypergraph[C]` and `CMap[C]`, and any matrix of
  `Matrix`, which has no name, so that a sampler outside discopy can make the leaves of the
  terms it derives with one call per class.

- A category draws left to right when its `Diagram` class sets
  `draw_left_to_right = True`, and a box whose args are drawn in
  another direction than its own category is drawn as one box with its args
  across it, e.g. the "Very big car" figure of higher-order DisCoCat: the
  terms top to bottom, their bodies left to right.
  `drawing.backend.Transposed` draws through the reflection along the
  anti-diagonal, keeping the layout as it is ([next#728]).

- `feedback.Feedforward` is the dual of `feedback.Feedback`, a bubble whose
  memory goes from `mem` to `mem.delay()`: the dagger of a feedback is the
  feedforward of the dagger of its argument and back, and `Trace` subclasses
  both. `Trace.rotate` is the trace of the rotated argument on the other
  side; a feedback or a feedforward that is not a trace still has no
  rotation. The dagger involution and contravariance of `feedback` and
  `pivotal` diagrams hold, and so does the dagger monoidality of
  `symmetric`, `frobenius` and `interaction` ones; the dagger laws of
  `markov` and `comarkov` fail on their copies, discards, merges and noises
  ([next#730]).

- `abc.ColouredMonoid.alphabet` gives the atoms the formation rules start from, in a canonical
  order: a tuple when finitely many, e.g. the uncoloured wires named after
  `testable.GENERATORS` of a free `Ty`, `Nat(1)` or the Python types of `List[type]`, an
  unbounded iterator otherwise, e.g. `Dim(n)` from two or the digits and qudits of a circuit, and
  `None` when a class does not say.

- The equations of the objects are axioms of their classes: `abc.Pregroup` states
  `adjoint_involution`, `adjoint_contravariance_left` and `_right`, `residuation_over` and
  `residuation_under`, and `abc.DelayMonoid` `delay_monoidality` and `delay_unit`, so that the
  property matrix checks them on every class of types.

- `testable.PROVIDERS` holds `Provider`s, partial maps from a declaration to a strategy of its
  sequents, which `Declaration.sequents` tries in order before drawing them itself, so that a
  plugin, e.g. a Boltzmann sampler, supplies the arguments of the laws it covers without patching
  `Axiom.sequents`. `Declaration.provider` names the one that draws, and each cell of the
  property matrix notes it.

- The constructors of object expressions in `discopy.testable` are rules: `Constructor`
  subclasses `Rule`, and each constructor is the formation rule of the class of objects whose
  structure it is. The objects of a category are the morphisms of a coloured monoid, whose `cut`
  is the `Tensor` and whose `ax` the `Unit`; `abc.ColouredMonoid` adds `form_repeat`,
  `ResiduatedMonoid` `form_over` and `form_under`, `Pregroup` `form_l` and `form_r`, and the new
  `abc.DelayMonoid` and `abc.BangMonoid`, the objects of feedback and linear categories,
  `form_delay` and `form_bang`. `Testable.constructors` lists them, so that objects are derived
  from rules as morphisms are. `feedback.Ty` is a `DelayMonoid`, `bang.Ty` a `BangMonoid` and
  `biclosed.Ty` a `ResiduatedMonoid`.

- `discopy.lean` compiles the categories of `discopy.abc` and their axioms to
  Lean structures, read off the declarations by introspection, into
  `discolean/DisCoLean/ABC.lean`; `discolean/` proves a compiled category is a
  category of Mathlib and that strict premonoidal categories, Diagram(S)
  included, satisfy the laws of `monoidal.Diagram` ([next#668]).

- `discopy.lean` compiles `abc.FeedbackCategory`: a call with keywords is an
  operation of its own, named after the method and its keywords, e.g.
  `feedbackDomCodMem`, and a call leaving a numeric default out passes it,
  so that `f.delay()` is `delay f 1` ([next#723]).

- `discolean/` models the terms of `cat` and `monoidal`: the five laws of
  `cat.TermBase` are proved on nameless terms, and a planar linear term of
  `monoidal` evaluates to a diagram of its context, which a diagram with one
  output reads back from, box for box ([next#705]).
- `quantum.zx.Hypergraph.strategy` draws Hadamard boxes, rational phases
  and Clifford or zero `Number` scalars ([next#43]).

- `abc.MonoidalCategory` states the laws of whiskering, `tensor_associativity`,
  `tensor_unit`, `left_whiskering`, `right_whiskering` and `tensor_whiskering`,
  those of a strict premonoidal category, `tensor_whiskering` broken on Markov
  and Comarkov lenses and prisms, as is their unitality; `discopy.lean`
  compiles a `Functor` of each class it compiles, its abstract methods and the objects it specialises its bases
  to, e.g. `Nat` for `abc.PRO`, and `discolean/` proves the coherence of
  `discopy.monoidal`:
  Diagram(S) is the free model of the laws of `monoidal.Diagram` ([next#671]).
- `discopy.lambek.modality`, the Lambek calculus with a relevant modality
  `!L*` of arXiv:2110.10641: the categorial types and diagrams of
  `discopy.lambek.categorial` with the bang and the structural boxes of
  `discopy.bang`, and the kappa terms of `discopy.bang` whose functions are
  applied by `Eval`. Its `Functor` sends the exponentials through the closed
  structure of its codomain only when that is a closed category, and through
  `ob_map` and `ar_map` otherwise ([next#691]).
- The notebook `docs/notebooks/strict_sloppy.md` reproduces §5 of
  arXiv:2110.10641, the strict and sloppy readings of *John likes his code.
  Bill does too.*, with photons: each reading is a term of
  `discopy.lambek.modality` whose words have the paper's types, sent by a
  functor to a diagram of `discopy.optyx.core.zw` where a word vector is one
  photon over modes, `!` the bosonic Fock space of those modes, the paper's
  k-extension the W node and its basis copy the Z spider. Anaphora, ellipsis
  and both readings are checked against the paper's formulas, and the two
  readings are shown to be two maps ([next#674], [next#691]).
- The kappa calculus, the first-order half of the lambda calculus: each
  module below the closed categories has terms of its own, `Variable`,
  `Constant`, `Application` and `Kappa`, with `let` for the redex. In `cat`
  a term has one variable and is a sequence of boxes: `Arrow.to_term` reads
  an arrow, `eval` gives it back and terms are equal up to alpha, beta and
  eta exactly when their arrows are. In `monoidal` a term is planar and
  linear, with a context of variables, a stack of inputs and one output:
  `Diagram.to_term` reads a diagram with exactly one output as a term with a
  `let` for each box but the last, which gives the output, and refuses any
  other, and `normal_form` inlines the boxes with one output, up to
  interchange, which `monoidal.InterchangeEquation` decides for small
  diagrams by a search of the orbit under interchangers. In `symmetric` a
  `Kappa` binds its variables in any order: `Diagram.to_term` reads a swap
  as the order of the variables and `eval` gives the diagram back up to the
  axioms of symmetric categories. In `markov` a variable occurs any number
  of times: an `Application` copies the variables its function and its
  argument share and a `Kappa` discards the ones its body does not use. No
  discard is assumed natural, so `normal_form` only inlines a variable used
  exactly once and keeps the statement of one copied or discarded. The
  modules that add no way to bind a variable, `spacial`, `braided`,
  `feedback`, `balanced` and `comarkov`, get terms of their own from
  `cat.kappa_calculus`, with their structural boxes as constants. A type
  applied to a Python function is its kappa abstraction, and the laws are
  cells of the property matrix ([next#658]).
- `discopy.peirce.alpha` and `discopy.peirce.beta`: Peirce's existential
  graphs as diagrams with white and black regions, a cut where the colour
  changes. `~d`, `d & e`, `d | e`, `d.relative_sum(e)` and `d.par(e)` are
  complement, intersection, union and the black composition and tensor.
  A `Model` sends a diagram to `Tensor[bool]`, and the 64 axioms of the
  neo-Peircean relations of Bonchi et al. (2024) are cells of the property
  matrix ([next#637]).
- `abc.BraidedCategory.braid_inverse`, the inverse of the braid, by default
  its dagger and in a `abc.SymmetricCategory` the swap the other way round,
  and `abc.DaggerMonoidalCategory`, the first class with both a dagger and a
  tensor ([next#485]).
- `discopy.enriched`, the change of base of a category `C` along a monad `M`:
  an `enriched.Arrow[C, M]` from `A` to `B` is an element of `M(C(A, B))`,
  composed by pairing then composing, with `tensor`, a monoidal product only
  when `M` is commutative (not for `List`, where interchange fails), and, for
  `C` the Python functions, `to_channel`. An `enriched.Functor` extends a functor `C -> D`
  along the classmethod `D.algebra(M, dom, cod)`, given for the new list monad
  `kleisli.monad.List` by `cat.Arrow`, which sends a list of arrows to their
  `cat.Sum`, and by `Matrix`, which adds the matrices ([next#134]).
- `monad.algebra.Algebra.product` and `Algebra.power`, the products of the
  Eilenberg-Moore category, `monad.algebra.Operation`, a value of `M(n)` acting
  on every algebra as a function `Aⁿ → A` that every homomorphism commutes
  with, and `monad.algebra.Writer`, the writer monad `G × -` of a group, whose
  algebras on `range(n)` are its `group.Action`s ([next#134]).
- `lambek.abstract`'s docs build an abstract categorial grammar from English to
  Lean: "DisCoPy diagrams are the arrows of the free premonoidal category"
  prints the statement `discolean/DisCoLean/Statements/English.lean` proves ([next#622]).
- `lambek.abstract.Lexicon.parse` inverts a lexicon, so the grammar reads that
  Lean statement back to English, and `Lexicon.likelihood` scores a reading
  under a probabilistic grammar counted in a treebank, the best of them
  being one explanation; in the Lean lexicon *the* is now an equation and a uniqueness, a bare object an
  embedding ([next#713]).
- Opt-in Triton forward and backward kernels for signed block peer
  reductions in `neural.geometric`, with PyTorch fallbacks for unsupported
  devices, dtypes and large blocks, and support for `torch.compile`
  ([next#377]).
- `drawing.from_picture(jpeg, config)`: the diagram a picture shows, read
  by `drawing.vision`, a pixel net (`PixelNet`) that classes each pixel and
  a small OCR model (`OCR`) that reads box names and wire types, then decoded
  in the least module it decodes in (`picture.decode_least`); with `train`,
  `train_ocr` and `evaluate`, and `picture.crop` ([next#602]).
- The notebook `docs/notebooks/constraint-satisfaction.md` presents *Tiny
  Recursive Message Passing* (arXiv:2610.18649) on `discopy.csp` and
  `discopy.neural`: `csp.sudoku`, `csp.queens`, `csp.cnf` and `csp.maze` as
  hypergraph diagrams with the maze drawn in the plane, solution counting by
  `Language.functor(int)`, arc consistency by `Language.propagate` and solution
  checking by `Language.holds`, and the 9x9 Sudoku `PeerNet` (16,485
  parameters) and `FactorNet` (16,543 parameters) wired from `csp.scopes` with
  one untrained lattice step ([next#600]).
- `lambek.categorial.Parser`, the chart parser of the reproduction of Bobcat
  (Clark, 2021) on CCGrebank: a CKY chart over the binary and unary rules
  seen in the treebank and the schemata of `schemata` at a penalty, scored by
  the log-probabilities of a supertagger and a span classifier, each cell the
  best `Derivation` of each category in a beam. A derivation is a categorial
  diagram by `tree2diagram`. `structure`, `render` and `normalise` read the
  categories of the treebank with their features ([next#603]).
- `lambek.categorial.Parser.from_pretrained` loads the model of the Bobcat
  reproduction, `rel-int/bobcat-rebank-deberta-v3-large` on Hugging Face, and
  a parser called on a sentence gives its categorial diagram, with a label for
  every span if it can. `lambek.neural.Encoder` gives each word the state of
  its first subword, and `lambek.neural.ChartClassifier` gives a supertag for
  each word and a label for each span. `transformers` joins the `lambek` extra
  ([next#604]).
- `lambek.tokenise.tokenise` splits raw English text into sentences of words
  as the Penn Treebank and CCGrebank write them, for the Bobcat parser: the
  rule-based tokenizer and sentencizer of spaCy, with no model, keeping
  hyphenated words whole and writing quotes and brackets as the treebank does.
  `spacy` joins the `lambek` extra ([next#699]).
- `drawing.picture.decode` and `read`: a picture's pixel classes back to
  its diagram. `regions` splits them into boxes, wires and labels, `attach`
  hangs each label on its wire, `refine` writes the names and types read
  back, and `scan` picks the smallest module whose primitives appear, at
  least compact when a type is an adjoint ([next#601]).
- `drawing.picture`, pictures of diagrams as training data for reading them
  back: `samples` draws random diagrams of `monoidal`, `symmetric`,
  `compact` or `frobenius` one generator at a time, renders each with a mask
  labelling every pixel by its wire type, box name or structural primitive,
  by hand with `xkcd`; `augment` warps, rotates and changes the perspective
  of the image and its mask together, then restyles the image alone (chalk,
  whiteboard, blur, JPEG); `draw(backend=...)` takes the backend to draw with
  ([next#573]).
- `abc.LinearCategory`, a linear category (Bierman, TLCA 1995) with neither
  symmetry nor closure: a monoidal comonad `bang` with `dereliction` and
  `digging`, lax monoidal with a `laxator`, each `!x` a comonoid by
  `contraction` and `weakening`, and an invertible `exchange` of `!x` with
  any object, its 28 laws as axioms.
  `discopy.bang` is the free one, its own module above `monoidal`: `BangOb`,
  the wire holding a type inside `x.bang()`, `Bang`, the bubble `f.bang()`,
  and the boxes `Dereliction`, `Digging`, `Contraction`, `Weakening`,
  `Exchange` and `Laxator`. A `Functor` sends them through the `bang` and the
  structure of its codomain when it is a linear category, and through its
  `ob_map` and `ar_map` otherwise, `f.bang()` as a box of its own.
  `Diagram.copy` and `Diagram.discard` copy a banged wire by contraction
  and discard it by weakening, and raise on any other type, and
  `Diagram.wiring` copies and exchanges banged wires. `bang.TermBase`,
  `Variable`, `Constant`, `Application` and `Kappa` are the kappa terms of
  `monoidal` where a banged variable is shared by contraction and, unused,
  discarded by weakening, a `bang.Ty` applied to a function is a
  `bang.Kappa` through its `term_factory`, with a box or without, and a box
  called on terms is its constant applied to them, e.g. `f.bang()(x)`. The laws are declared failing on the free category. `optyx.Term`, in
  `optyx.term`, is a diagram of it on the dual-rail `qubit`, written with
  `f.bang()` in the function syntax or as a kappa term of `bang`, and
  `Term.to_channel` compiles it to an optical protocol, `!` as Fock space,
  but for `Digging`, `Laxator` and boxes on more than one qubit:
  a bang to the second quantisation of its unitary, the conjugate transpose
  for a dagger, `Contraction` to the W node on each mode, `Weakening` to the
  vacuum and `Dereliction` to heralding one photon. `optyx.term` has kappa
  terms of its own, so a term with no box is an `optyx.Term` too. The notebook
  `optyx/linear_logic` compiles `copy(!H(x))` with it to a Bell state
  ([next#571], [next#686]).
- `discopy.drawing.nicer`: nine hand features of a drawing, each a cost
  (wire length, bends, slope, aspect, asymmetry, whitespace, misalignment,
  label overlap, area), `hand_score` minus their weighted sum, with equal weights
  until fitted on votes, and `make_nicer`, the foliation of a diagram whose
  drawing scores best, or the diagram itself on a tie ([next#582]).
- `discopy.drawing.nicer.nicer_layout` searches the geometry of a drawing:
  `stretch` scales its column and row gaps and its box sizes through
  `Drawing.relayout`, and a step is kept when it scores better and keeps the
  `clearance` between boxes and from the inputs' and outputs' rows
  ([next#598]).
- `Drawing.layout`, the geometry of a drawing as a vector: the coordinates
  of its nodes, box corners included. `Drawing.relayout` takes a vector back
  to a drawing and refuses one that `Drawing.is_feasible` says draws another
  diagram (an edge turned, other wires crossing, boxes overlapping, a port
  outside its box) ([next#578]).
- `monoidal.Diagram.foliations(limit)` lists the foliations of a diagram:
  diagrams equal to it up to interchange whose adjacent layers cannot merge,
  the largest layers first. The steps are public too: `dependencies`,
  `layerings` and `foliate` ([next#567]).
- A Typst drawing backend, `drawing.backend.Typst`: `Diagram.to_typst` and
  `Drawing.to_typst` return a `drawing.typst_ast.Document`, whose `render`
  is the Typst source of a CeTZ canvas, and `draw(format="typst")` compiles
  it to SVG with the optional `typst` extra, or writes the source to a path
  ending in `.typ` ([#467], [next#565]).
- `shape="triangle"` on any box draws it as a triangle, matplotlib and TikZ
  alike: its base the width of the side with more wires, its apex on the
  other, at its wire when there is one, and its dagger upside down
  (`Backend.triangle_corners`). A box's dagger, and any box `rebuild` makes,
  keeps the drawing attributes it was given, its `color` and `shape`
  ([next#568]).
- `Matrix.__le__`, the pointwise order on parallel matrices, which a
  `Tensor` inherits: over `bool` it is the inclusion of relations, over the
  complex numbers it raises `TypeError`. `testable.Inequation`, an `Equation`
  whose terms are compared with `<=`, so that an axiom states an inclusion
  and the property matrix checks it as it does an equation ([next#566]).
- `csp.Language.propagate`, arc consistency: a set of candidates per
  variable, kept to the values each constraint supports, until no set
  shrinks or for a number of rounds. It removes no value a solution takes,
  and when the incidence graph is a tree its fixed point is the projection
  of the solutions (Freuder, JACM 1982) ([next#558]).
- `csp.sudoku`, `csp.queens`, `csp.cnf` and `csp.maze`, four families of
  constraint satisfaction problems as instances with their languages, and
  the predicates they use. `csp.maze_diagram` draws a maze as its grid: a row
  is a layer, a vertical edge a wire, a horizontal edge a cup. `csp.maze`
  makes each edge a bit saying whether the path takes it ([next#557]).
- `discopy.csp`, a constraint satisfaction problem as a diagram and its
  language as a functor: `instance` builds a `frobenius.Hypergraph` with a
  spider per variable and a box with no input per constraint, plugged on its
  scope, and `scopes` reads the constraints back, a box's inputs then its
  outputs, so that one drawn in the plane is the same; a `Language` gives a
  size to each sort and a predicate to each symbol, with `holds`, `solutions`
  by backtracking, and `functor`, the `tensor.Functor` that sends an instance
  to the number of its solutions over `int` and to their projection on its
  outputs over `bool` (Chandra and Merlin, STOC 1977; Bonchi, Seeber and
  Sobociński, CSL 2018) ([next#556]).
- `tensor.Functor` contracts a `frobenius.Hypergraph` as it stands,
  `Functor.spider_operands` writing its Einstein notation: one index per
  spider however many ports it has, one array per box, the boundary as free
  indices and a spider on no port summed alone, so that it counts its type.
  With NumPy, the greedy path bounds intermediates by the largest operand,
  which forbids every pairwise step when an index is on many arrays. A
  hypergraph is contracted without that bound: the 4×4 sudoku, as 16 spiders
  and 12 boxes, counts its 288 grids in milliseconds, where its diagram raises
  `iterator is too large` ([next#554]).
- `Matrix.resolvent`, the inverse of `id - D` over a field, which a
  `Tensor` inherits, and with it
  `Matrix.trace` over `float` and `complex`: the trace of Haghverdi and
  Scott, `A + B (id - D)^-1 C`, a partial trace raising `ValueError` when
  `id - D` is singular (Malherbe, Scott and Selinger, arXiv:1107.3608,
  Definition 3.11). `bool` keeps the Kleene star, any other dtype raises
  `TypeError`; `matrix.is_field` says which dtypes are a field, in any
  backend ([next#550]).
- `egraph.Builder.matches`, e-matching on the builder as a join over its
  tables, one relation per head indexed as a match asks so that `add` pays
  nothing, a match being a row of the join of the atoms of the pattern, as in
  relational e-matching, and the law `EGraph.matching_agreement` that it
  matches what the e-graph of the same operations does ([next#549]).
- `egraph.Builder.rewrite` and `egraph.Builder.step`, a match rewritten by
  `add` and `union` and a round of rules on the builder, `EGraph.reduced`,
  the e-graph as a spider per class and a box per e-node, and the law
  `EGraph.stepping` that a round on the builder and a pure `step` reduce to
  the same hypergraph ([next#586]).
- `stream.up_to_steps`, the relation a law of streams is read with: a term
  unrolled for `stream.STEPS` steps, its arrow `now` taken and quotiented by
  the equation of the underlying category, which `Stream.equation_factory`
  compares. Equality on a stream is intensional — `==` compares the thunk
  `_later` by identity, so it is identity on any non-constant stream, which
  `stream.Ty` now documents — so a law stated with `==` says nothing about
  the law. `Ty.strategy`, `Ty.generator_strategy` and `Stream.strategy`
  generate the terms those laws quantify over; the property matrix does not
  check streams yet, see [next#533] ([next#535]).
- `abc.Category.ob_equation`, how a category compares its objects, `==` by
  default, as `equation_factory` says how it compares its arrows:
  `testable.inhabits` checks the boundary of a term with it. `stream.Stream`
  compares types over their first `stream.STEPS` steps (`stream.steps`), and
  reads `bifunctoriality`, `strength` and `tightening` up to a permutation of
  the memory wires: `stream.up_to_memory` closes each one with a box of its
  own class, `stream.Memory[B]` over boxes `B`, whose order the isomorphism of
  hypergraphs forgets, and over a category with no boxes, e.g.
  `python.Function`, is `stream.up_to_steps`. The property matrix checks
  streams ([next#627], ruling on [next#533]).
- `neural.propagation`, belief propagation: `sum_product` is the
  sum-product algorithm on a factor table as a network with a trace, from
  the tensor of each factor to the belief of each node, its traced legs the
  messages and a round its `exclusive`, `reply` and `belief` boxes;
  `marginals` contracts the same tensors, and on a factor table whose
  incidence graph is a tree the two agree after `radius` rounds
  ([next#520]).
- `Network.unroll`, the feedforward network running every trace for a
  number of rounds from a state of `zeros`, which `Network.to_function` and
  `Network.to_lens` take as `rounds`, so that a network with a trace
  compiles and its reverse derivative is backpropagation through time: the
  reverse derivative preserves the rounds of a trace ([next#518]).
- `neural.network.Learner`, the parametric lenses of functions on tensors,
  i.e. a learnable network with its weights and their gradients as a pair
  of parameters: `Learner.reverse` is the reverse derivative of a parametric
  network, `Lens.descent` gradient descent as a lens and `Learner.descent`
  the reparametrisation by it, one step of an optimiser, while a
  reparametrisation by `Lens.copy` ties weights and sums their gradients.
  `neural.torch.Module` takes a parametric network with its initial weights
  and holds them as its parameters, one per leg of the parameter space
  ([next#517]).
- `Network.to_lens`, the reverse derivative of a feedforward network as a
  `neural.network.Lens`, i.e. a lens of functions on tensors whose `get` is
  `to_function` and whose `put` is backpropagation: every box gives its
  `Box.tape`, composition is the chain rule of `lens.Symmetric` with the
  tapes as residual, a copy sums the gradients of its branches and a
  discard gives zero ([next#515]).
- `neural.network.tape` and `Box.tape`, the outputs of a layer and its
  pullback, as `jax.vjp` returns them: the `vjp` of the box at its inputs
  or the reverse mode of PyTorch or JAX. A `Lens` keeps the pullbacks as
  its residual, so that its `put` runs each layer forward once rather than
  once per layer after it, `n` forward calls for a chain of `n` layers
  where they were `n(n-1)/2` ([next#519], fixes [next#516]).
- `lens.Comarkov`, the lenses `(get, put)` over a category that is both
  Markov and comarkov, which form a Markov category: the `copy` of a pair
  copies its positive half and merges the copies of its negative half, as
  the reverse derivative of a fan-out sums the gradients, and `discard`
  puts the noise ([next#511]).
- `lens.Prism`, the prisms `(match, build)` over a comarkov category, the
  dual of `lens.Markov`: a symmetric lens whose residual is what `match`
  fails on, merged with what `build` builds, defined as a Markov lens over
  the opposite category `op.Markov`, e.g. the constructors of a sum type
  over `python.additive.Function` ([next#42]).
- The rig laws of `neural.network.Dims` as axioms, checked by the property
  matrix: `product_unitality`, `product_associativity`, `absorption` and
  `distributivity_right` on the nose, `distributivity_left` up to a
  permutation of the legs, which `Dims.legs` forgets ([next#510]).
- `EGraph.dag_cost`, the cost of a section as a diagram with sharing, i.e.
  each box and each input it reads counted once however often it is read,
  `EGraph.dag_bound`, that of the section of least tree cost of each class,
  and the law `EGraph.sharing` that it is at most the tree cost
  ([next#503]).
- `egraph.Builder`, a mutable e-graph built as egg does, with a union-find, a
  hash-cons and a worklist: `add` in amortised constant time, `rebuild`
  repairing only what changed, started with `EGraph.builder` and frozen back
  into an `EGraph` with `freeze`, where the law `EGraph.building` says it is
  what the same operations give on the pure one, over `egraph.History`
  ([next#502]).
- `matrix.Contractor`, a backend whose `einsum` contracts the arrays of
  another backend, with `OptEinsum` and `Quimb`, which takes `cotengra`
  path optimizers as `optimize` and contracts approximately past a
  `max_bond`, chosen by the `contractor` parameter of `tensor.Functor`,
  `tensor.Diagram.eval` and `quantum.Circuit.eval`; the Einstein notation is
  `tensor.Functor.operands`, and the contraction dependencies are the new
  `tensor` extra ([#533], [next#495]).
- `testable.Rule` and `@rule`, inference rules stated like laws on each
  structure of `abc`, and `FreeCategory.search`, the terms of a free
  category derived from its rules, which the property matrix draws:
  `Testable.enrolled` and `Testable.matrix` say what it checks,
  `proptest/test_rules.py` types every rule and the `fast` profile checks
  each law once ([next#1]).
- `testable.Serialisable`, the roundtrips of a term as laws, and the sorts
  `Atom`, `Perm` and `Objs` ([next#1]).
- `Diagram.structural_boxes`, the box classes among the factories of a free
  category that draw themselves, a `strategy` for each one (braids,
  twists, feedback and traces, swaps and permutations, copies, discards,
  merges, noise, spiders, cups, caps, evaluations and coevaluations) on
  atoms drawn by `Box.atomic_strategy`, and
  `testable.assert_structural_boxes`, which checks each one by the laws of
  `Serialisable`; it found that the string of a closed `Eval` or `Coeval`
  on the right read back on the left, now fixed ([next#1]).
- The laws of traced and feedback categories: the vanishing, iteration,
  superposing, naturality and dinaturality of the trace, `delay_unit`,
  `delay_composition`, and `sliding` with a memory that changes type
  ([next#1]).
- The laws of monoidal, braided, symmetric, balanced, Markov and hypergraph
  categories: bifunctoriality, the hexagons, the braid, twist and yanking,
  `permutation_*`, copying and the spiders, compared up to hypergraph from
  symmetric categories on ([next#1]).
- The laws of rigid, pivotal, compact and closed categories: the snakes,
  cups and caps, transposes, adjunction, pivotality, the Reidemeister moves
  and currying, a planar level comparing them on the nose; `Axiom.canonical`
  and `Axiom.draw` state a law as a schema ([next#1]).
- `Hypergraph.strategy` and `CMap.strategy`, which sample the symmetric
  levels and above, and the laws of the conversions they rely on:
  `to_hypergraph` is a strict monoidal functor, decoding is its section,
  maps agree with hypergraphs, foliation is idempotent, and maps and
  hypergraphs read back from their diagrams and their strings; a sampled
  Markov diagram reads back from its string only up to interchange
  ([next#1]).
- Lenses, parametric maps and integer diagrams in the property matrix,
  compared up to the equation of their category by `testable.quotient`
  ([next#1]).
- Kleisli channels, monad homomorphisms and `python.Function` in the
  property matrix, compared extensionally by `testable.Extensional` on
  `testable.values` ([next#1]).
- Lambda terms in the property matrix with the laws of beta reduction,
  `biclosed.Normalising`, and proof nets with `sequentialisation`
  ([next#1]).
- `discopy.abc`, the abstract base classes of the hierarchy, from `Category`
  to `PROP`, `Monoid` and `Pregroup` ([#326], [#331], [#727]).
- `discopy.testable`, laws stated once on `abc` and checked by the Hypothesis
  matrix in `proptest/` ([#658], [#829]).
- `discopy.cmap`, combinatorial maps for diagrams in compact categories, with
  `genus`, `is_planar` and `to_compact` ([#338], [#532], [#690]).
- `discopy.para`, parametric and coparametric maps over any symmetric
  category ([#559], [#575]).
- `discopy.hopf`, ribbon semantics in the representations of a
  finite-dimensional Hopf algebra and its Drinfeld double ([#405], [#484]).
- `lambek.abstract`, abstract categorial grammars ([#400]), and
  `categorial.Ty` with type raising and crossed composition ([#332], [#341]).
- Lambda terms in `biclosed` and `closed`, with products, `Let` and
  capture-avoiding substitution, to and from diagrams ([#322], [#332], [#400],
  [#489]).
- 2-categories, i.e. coloured regions, `None` where there is no colour, drawn
  with an opt-in legend ([#354], [#355], [#357], [#754], [#830]).
- `symmetric.Permutation` and `symmetric.Layer`, with `Swap` the two-wire
  permutation ([#362], [#594]).
- `monoidal.List`, the free monoid on a type ([#747]).
- `cat.Transformation`, natural transformations between functors ([#351]).
- `Equation` at every level, true when its terms are equal up to that level's
  axioms, e.g. `symmetric.Equation` up to hypergraph isomorphism ([#415]).
- `Sum` in `traced`, `pivotal`, `compact` and `frobenius` ([#812]).
- Ribbon diagrams drawn as dual rails ([#358], [#360]).
- Rich display of diagrams and drawings in Jupyter ([#445]).
- The constructor arguments the optyx boxes were not keeping, as public
  attributes, so that they can print themselves: `qubits.Ket.value`,
  `qubits.Bra.value`, `qubits.BitFlipError.prob`, `qubits.DephasingError.prob`,
  `photonic.Create.internal_states`, `photonic.DualRail.internal_states`,
  `photonic.PhaseShiftDR.phase`, `classical.Scalar.value`,
  `classical.PostselectBit.bits`, `classical.PostselectDigit.digits`,
  `classical.And.n`, `classical.Z.phase`, `classical.X.phase`,
  `classical.ClassicalFunction.function` and
  `classical.BitControlledPhaseShift.function` ([next#351]).
- `discopy.op`, the opposite of a category ([#646]), and `discopy.comarkov`,
  the free comarkov category, the dual of `markov` ([next#94]).
- `discopy.spacial` and `abc.SpacialCategory`, whose scalars slide,
  `s @ f == f @ s`.
- `abc.DaggerCategory`, where the dagger laws are stated ([#731]), and
  `abc.Groupoid` and `abc.Group` with `discopy.group`, finite groups and
  their actions ([next#121]).
- `hopf.GroupAlgebra` of a `discopy.group`, for the tables of
  `hopf.Algebra.group_algebra`, and `hopf.Representation.permutation` of its
  actions ([next#414]).
- Plumbing: `finset.Cospan` and `frobenius.Cospan`, `markov.Function` and
  `comarkov.Cofunction` ([#472]).
- `markov.Box(is_deterministic=, is_affine=)`, flags of each box rather than
  of its class.
- `discopy.kleisli`, the Kleisli category of a monad, traced when the monad
  is Elgot ([#443]), `kleisli.token`, probabilistic token passing on lambda
  terms ([#618], [#639]), and `discopy.monad`, the algebras of a monad
  ([next#134]).
- `discopy.lens`, monoidal lenses, one class per doctrine as in `para`
  ([#701]).
- Double-pushout rewriting of hypergraphs, `Hypergraph.match`, `rewrite` and
  `normal_form`, after Bonchi et al., and of planar diagrams on `CMap`, with
  `CMap.sweep` and `CMap.match`.
- `hypergraph.Rewriter`, double-pushout rewriting in place with left-linear
  rules, each step in the size of the rule rather than of the host.
- `Hypergraph.phases`, a phase on each spider of a hypergraph category, added
  by the fusion of spiders and negated by the dagger ([next#375]).
- `quantum.zx.Hypergraph`, ZX diagrams as graph-like hypergraphs: green
  spiders with their phase, Hadamard boxes and an exact scalar, a
  `quantum.zx.Number`, a red spider being green behind Hadamards, simplified
  on the nose by the rules of PyZX's `full_reduce` on a `quantum.zx.Rewriter`,
  raced against PyZX in `benchmark/test_zx.py` ([next#302], [next#375]).
- `discopy.egraph`, e-graphs of diagrams with sharing, with congruence
  closure, rewriting and e-matching: an `EGraph` is a monoidal e-graph, also
  called an e-hypergraph, egg's e-graphs being those over cartesian diagrams
  ([next#501]).
- `Hypergraph.pass_token`, evaluation over a disjoint-union tensor ([#363],
  [#366], [#639]), and `Hypergraph[python.Function]` with
  `hypergraph.Functor` ([#363]).
- `CMap.permutation`, a permutation as boundary wiring ([#735]), and
  `CMap.to_tree`, `Hypergraph.to_tree` and `utils.resolve_factory`.
- `biclosed.TermBase.alpha_eq` ([#692], [#767]), and beta reduction on
  `closed.Term` to a `closed.BohmTree` ([#442]).
- `discopy.neural`, neural networks as diagrams ([#702], [#736], [#743]),
  `neural.signature` ([#739]), and `neural.wiring`, `cell`, `recursion`,
  `lattice`, `act` and `train`, the networks and trainers of Tiny Recursive
  Message Passing ([Recursive_GNNs#1]).
- `neural.geometric`, the same networks run along the blocks of their
  symmetry group, reductions in place of gathers ([Recursive_GNNs#1]).
- `lambek.proofnet`, parses as proof nets read back to normal terms, and
  `lambek.neural`, a PyTorch parser into them ([lambek#8]).
- `categorial.parse`, the `k` best terms of a sentence by CKY ([lambek#2]).
- `lambek.neural.Parser.search`, parsing as search over the correct proof
  nets of the `k` best types of each word ([lambek#12]).
- `lambek.proofnet.Sequent.linkings`, the `m` best linkings by Murty's
  ranking of the `assignments` of each block, and `lambek.neural.Parser.search`'s
  `depth` and `links`, its `width` counting only the sequents with a goal, so
  that it searches past those with none and the linkings with no term
  ([lambek#12]).
- `quantum.reservoir`, quantum reservoir computing ([#519]), the `Rydberg`
  ansatz ([#586]), and `quantum.contextuality`, the contextual fraction
  ([next#283]).
- `Reservoir.fit(..., washout=k)` leaves the first `k` time steps, the
  transient of the initial state, out of the regression ([next#216]).
- `discopy.optyx`, moved in from rel-int/optyx with its 358 commits and
  their authors: ZX, ZW and linear-optical diagrams, channels, feedback and
  a compiler to photonic hardware, under the Apache License 2.0 in its own
  `LICENSE` and `NOTICE`, behind the new `optyx` extra ([next#225],
  [next#276]).
- `discopy.optyx.sampling`: `channel.Diagram.sample` runs a diagram with
  feedback loops tick by tick, closed or fed by a `source`, its burn-in
  certified when it is passive, and `channel.Observable` is the effect of a
  normal operator or of a function of the outcomes ([optyx#76]).
- `discopy.optyx.sampling.Kernel`, one tick of an `Interferometer` in JAX
  that compiles, maps over trajectories and differentiates in its
  parameters, with `log_prob` and an exact `distribution` ([optyx#82]).
- `optyx.interaction`, combinatorial maps of recurrent channels, each box
  with a private memory and a prediction, unrolled or run to an approximate
  fixed point ([optyx#16]).
- `quantum.contextuality.Model.from_diagram`, the empirical model of an
  optyx diagram with a classical setting and outcome for each party, read
  off `optyx.contextuality.distributions` (Apache-2.0) with
  `EvalResult.prob_dist(normalise=False)`, with `Model.deterministic`,
  `Scenario.bell` taking settings for each party and `Inequality.violation`
  zero when the inequality holds, rather than raising on the trivial one
  ([optyx#87]).
- The contextual fraction is piecewise linear in the table and
  `quantum.contextuality.Model.gradient` is its gradient, a subgradient at
  its kinks: the solution of the dual program, the shadow prices of the
  constraints that the solver returns with the value. `ascend` is
  gradient ascent on the fraction of any parametrised model, with a step
  that doubles after an improvement and halves otherwise since the fraction
  is piecewise linear in the table. `Model.normalise` conditions a
  postselected model on its success, when that has the same probability in
  every context, and `Model.from_diagram` groups several output wires into
  one party's outcome. `optyx.contextuality.distributions` contracts the
  diagram once with its bit inputs open rather than once per setting, and
  `optyx.contextuality.MessagePassingScenario` is the measurement scenario
  of a `CMap` for any physical system on its wires: the nodes are the
  parties, each with a family of local measurements of its prediction
  chosen by a classical wire, `local_measurement` for a qubit and
  `dual_rail_measurement` for a pair of modes by default, and `learn` finds
  the angles maximising the contextual fraction from the most contextual of
  a few random starts. A source node sending half of a fresh Bell pair down
  its edge at every tick reaches the Tsirelson bound on qubits and on
  dual-rail photons alike ([optyx#87]). The notebook
  `docs/notebooks/optyx/contextuality.md` shows the calls on a diagram, on
  a network and on two photons meeting at a beam splitter, where counting
  every event halves the fraction conditioned on a coincidence: the bunched
  events are non-contextual and the fraction of the mixture is the
  probability of a coincidence times the conditioned fraction, at every
  bias of the source.
- `hopf.Intertwiner.chart` ([#408]).
- `copying`, a law of `Testable` beside `pickling` ([next#1]), and the
  generators of each level as typed class variables ([next#1]).
- `str_transparency`, a law of `Testable` beside `transparency`: `str(x)`
  evaluates back to `x`, each generator bound by its name ([next#163]).
- The property matrix reports the cells that cannot fail and those a
  baseline checked and this run did not ([#773], [#775]).
- `drawing.widget.DiagramWidget`, an opt-in anywidget ([#466]).
- Notebooks: *Minimality of the pure qubit ZX calculus* ([#626], [#688]),
  *Categorical deep learning* ([next#124], [next#125]), *Neural Church
  arithmetic* ([#677]), *Parsing arithmetic* and *Boolean circuits*,
  Lafont's maps, linear maps, Boolean functions and reversible circuits as
  double-pushout rewriting ([next#310], [next#316], [next#320]).
- `SymmetricCategory.left_trace`, the left trace of the python functions,
  the additive channels and the traced lenses, which `yanking` checks on
  either side: Reidemeister move 1 for both traces on a compact category
  ([next#458], [next#1]).

### Changed

- `cat.Arrow.search` draws the shape of a derivation from the Boltzmann law of the trees of the
  rules, `cat.derivations`, then types it from the boundary with `Arrow.derive`: every rule
  is drawn at the same rate in every term and at every boundary, and a term has
  `testable.SIZE`, 1.5 leaves and 4 rules, on average. A category with a combinatorial
  representation draws half its leaves from its `quotient_strategy`, at any depth, in place of
  `symmetric.Diagram.strategy`'s choice between a derivation and a quotient at the root. `search(size=...)` replaces
  `search(fuel=...)` and `testable.FUEL` is gone; types draw at `monoidal.TYPE_SIZE`, and
  `quotient_strategy` takes `max_leaves`. `Declaration.sample` draws the arguments of a
  declaration with a given `draw`, its morphism premises by `hom` when given, and
  `Rule.arity` counts them, replacing `Rule.is_recursive`.

- `discopy.drawing.drawing` is renamed `discopy.drawing.planegraph`, with no
  alias, see `docs/adr/0001-renames-take-no-alias.md` ([next#746]).

- A box drawn as a rectangle tells its dagger, transpose and conjugate apart
  by a corner cut off rather than one shifted, short of its wires, and so does
  a frame drawn around its args, wide enough for its label in the corner
  opposite. The drawings nested in a box
  lie on slots with a margin between them rather than a line, centred in the
  box, which has its label in the corner opposite its cut, and the wire labels
  of a drawing turned half way round hang along their wire. The args of a
  box's dagger, transpose and conjugate are drawn as the reflection, the half
  turn and the reflection of those of the box, in reverse order when the box
  is turned or flipped across them, while the args it holds stay as they were
  ([next#764]).

- A box is an operation symbol of arity n: `cat.Box` takes `args`, the arrows
  inside it, and the `method` a functor calls on their images, a generator
  being a box with no args. The `Bubble` class of every module fuses into its
  `Box` and `bubble_factory` goes: `f.bubble(...)` is `Box.from_args(f, ...)` (an
  `Elementwise` in `tensor` and `quantum`),
  a box with `args=(f, )`, `isinstance(f, Bubble)` becomes `f.args`, and
  `Bubble` stays an alias of `Box.from_args`, or of `Elementwise.from_args` in
  `tensor`, `quantum.circuit` and `quantum.zx`, and a tree dumped with a
  `Bubble` factory still loads. The function a tensor bubble applies
  elementwise moves to `tensor.Elementwise`, the box `tensor.Diagram.bubble`
  builds, and a plain tensor box carries none;
  `biclosed.Application.func` and `args` are spelled out as `function` and
  `argument`, in its trees too, and a tree with the old keys still loads
  ([next#729]).

- In a left-to-right drawing, wire labels sit above their wires
  ([next#733]).

- The architecture diagram of the syntax moves from the docstring of
  `discopy.abc` to the syntax page of the docs, with the sentence that
  describes it ([next#732]).

- `split_memory` and `memory_size` move from `abc.MonoidalCategory` to
  `abc.FeedbackCategory`, so a monoidal category that is not a feedback
  category, e.g. `Matrix`, no longer has them, and the function
  `abc.keyword_form` is removed for the static method
  `abc.FeedbackCategory.keyword_form`; a class that traces without being a
  feedback category, e.g. `Matrix`, still takes the keyword form of `trace`. The architecture diagram of
  `discopy.abc` shows the syntax alone, and the docs list `discopy.egraph`
  under semantics ([next#726]).

- `closed.Hypergraph` and `lambek.abstract.Hypergraph` declare
  `dagger_involution`, `dagger_contravariance` and `dagger_monoidality`
  failing, as their categories do: a curry has no dagger. The strategy draws
  no curry, so `proptest/corpus/hypergraph.py` gives one to each
  ([next#722]).

- The README has a How section: DisCoPy began as an implementation of
  DisCoCat and QNLP models, and it links that application to
  `discopy.lambek`, where discopy.org links it to lambeq ([next#714]).

- `interaction.Diagram` declares `dagger_involution` and
  `dagger_monoidality` broken with "Feedback has no dagger", as it does
  `dagger_contravariance`: over `symmetric.Diagram` a feedback inside an
  integer diagram has no dagger, so the property matrix found a
  counterexample to each under `explore` ([next#701]).

- `interaction.Ty.strategy` draws each side of an integer type with at most
  two generators, enough to tell the conventions of cups and caps apart: the
  terms of the laws on integer diagrams grow with the square of the width of
  their types, and the four slowest cells of the property matrix,
  `interaction.Diagram[compact.Diagram]`'s `adjunction`,
  `transpose_contravariance`, `rotate_contravariance` and `pivotality`, go
  from about 123 to 36–54 seconds ([next#709]).
- `lean/` is now `discolean/`, a Lake package built on Mathlib with one
  library, `DisCoLean` ([next#668]).
- The alpha-equivalence of terms is stated once, in `cat.AlphaEquivalence`,
  for the kappa and the lambda calculus: `alpha_eq` and its laws move there
  from `biclosed.TermBase`, which inherits them, with `Renamed` and
  `Canonical`, still importable from `biclosed` ([next#658]).
- `feedback.subclass` is `utils.subclass` ([next#658]).
- `lambek.abstract` and `lambek.categorial` are packages: `lambek.proofnet`
  and `lambek.neural` are `lambek.abstract.proofnet` and
  `lambek.abstract.neural`, and `lambek.categorial.bobcat`, which needs
  PyTorch, is the Bobcat reproduction: `Parser`, `Derivation`, `schemata`,
  `structure`, `render` and `normalise`, formerly in `categorial`, and
  `Encoder` and `ChartClassifier`, formerly in `neural` ([next#672]).
- `drawing.Drawing`, `python.finset.Cospan` and `interaction.Diagram`
  declare `abc.DaggerCategory`, the reflection of a drawing being
  involutive, with its contravariance and monoidality declared failing on
  the nose, and the dagger laws of `Int(compact.Diagram)` declared failing,
  feedback having no dagger; `python.additive.Function.dagger`, defined on
  swaps alone, is `inverse`; and a functor maps a daggered box as the dagger of its image
  when its codomain is a `DaggerCategory` that `has_dagger`, which integer
  diagrams over a category with no dagger do not, not whenever it has a
  `dagger` ([next#631]).
- `abc.BraidedCategory`'s `braid_then_inverse`, `inverse_then_braid` and
  `inverse_braiding` read the inverse braid from `braid_inverse`, not from
  the dagger of the braid, and `dagger_monoidality` is stated by
  `abc.DaggerMonoidalCategory`, no longer by `abc.DaggerCategory` ([next#485]).
- `Matrix.__init__` no longer copies an array that already has its dtype:
  on numpy the matrix keeps a read-only view of it, so writing into
  `m.array` raises and the caller's array stays writeable, and a torch
  tensor stays shared with the caller ([next#616]).
- The dagger of an `optyx.core` box defined by its array keeps its name and
  flips `is_dagger`, as `cat.Box.dagger` does, so `f[::-1][::-1] == f`; a
  box with `is_dagger=None` is self-adjoint and is its own dagger. A dagger
  prints `f[::-1]`, not `f.dagger()`. Truncating a dagger gives the dagger
  of the truncated box, and its repr prints the array, so it reads back. An
  array with an axis per wire is daggered wire by wire, where it used to be
  transposed as a matrix, which reversed the order of its wires
  ([next#630]).
- `monoidal.Diagram.encode` gives its domain and one list of `(box, offset)`
  per layer, so that `decode(*d.encode()) == d` on a foliated diagram too;
  `decode` reads that or a flat list, one box per layer, and
  `to_staircases` flattens the layers itself. This breaks a caller that
  reads the second element of `encode` as flat `(box, offset)` pairs: the
  old list is `list(zip(d.boxes, d.offsets))`, which `decode` still reads,
  one box per layer ([next#629]).
- The TikZ backend sets a box label at 8 points and a wire label at 7, below
  and to the right of its port as in Matplotlib, in the colour the backend
  picks for it, and a unit of its picture is 8/12 inch, which fits the width
  the layout measures for a label: every box fits its label, and pictures are
  1.7 times larger. A wire of a drawing is named by its object's
  `drawing_name` when it has one, and a `monoidal.Dim` is drawn as its
  numbers, `4` for `Dim(4)` ([next#605]).
- `egraph.EGraph.saturate` runs its rounds on one `Builder`, freezing it
  after each round that changes something: associativity and commutativity
  of `+` on five leaves saturate 55 times faster, and on six in under a
  second ([next#586]).
- `discopy.grammar` is `discopy.lambek`, with its tests in `test/lambek`,
  its pictures in `docs/_static/lambek` and its extra `discopy[lambek]`,
  with no alias for the old name ([next#569], [next#675]).
- `Hypergraph.explicit_trace` takes the number of wires to trace and takes
  them in one pass, so `make_causal` and `make_cocausal` convert the graph
  once rather than once per cut: 7.5x faster on the traces of a graph with
  128 of them over a category whose trace is a box, and the same term, the
  `n`-wire trace being the `n` nested one-wire ones on either kind of
  `trace_factory`. Its signature is now `explicit_trace(n=1, left=False)`,
  `Hypergraph.trace`'s own, so a call passing `left` positionally — which
  used to read `explicit_trace(True)` — passes it as `n` and must be spelled
  `explicit_trace(left=True)` ([next#534]).
- The `inside` of a composition of `python.Function` is a
  `python.function.Composition` of its `factors`, extended when composed
  again, so that a long composition built one function at a time is called
  by a loop rather than by as many nested calls ([next#518]).
- A bubble does not commute with dagger: `cat.Bubble.setoid` counts
  `is_dagger`, as `tensor.Bubble`'s has and as `cat.Bubble.__str__` prints,
  so that a functor cannot separate equal bubbles. Upstream states the
  commuting law, which next `main` now diverges from ([next#507]).
- `optyx.classical.Digit`, `PostselectDigit`, `PostselectBit` and the `Bit`
  built on the last reject the empty case with a `ValueError` instead of
  reading it as one mode or as the scalar one: a digit of no digits is
  `Id()` already ([next#498]).

- `tensor.Diagram.to_quimb` is built on the combinatorial map, through
  `tensor.Functor.to_quimb`: swaps, cups and caps are wiring instead of
  dense tensors, the network is deterministic and `dtype` takes effect
  ([#533], [next#495]).
- `NamedGeneric` takes the parameters of PEP 695, `class Matrix[dtype](...,
  NamedGeneric)`, and the abstract base classes bound theirs; `ty` errors on
  all but the six rules main still breaks, which stay `"warn"` ([next#1]).
- `Category.parameters` is renamed `Category.typeparams` ([next#214]).
- DisCoPy requires Python 3.12 and is packaged with uv ([#311]).
- `closed` is the closed *symmetric* monoidal category; the planar one, with
  `Over` and `Under`, is `biclosed` ([#322]).
- An arrow class is its own category, so a functor takes `cod=Tensor` where
  it took `cod=Category(Dim, Tensor)` ([#326]).
- `Functor(ob=, ar=)` is `Functor(ob_map=, ar_map=)`, and `Arrow.ty_factory`
  and `Arrow.factory` are `Arrow.ob` and `Arrow.ar` ([#329], [#330], [#369]).
- `drawing.Equation` is `monoidal.Equation` ([#415]).
- Symmetric categories build their swaps with `swap_factory` ([#440]), and
  `Hypergraph[C]` replaces `hypergraph_factory` ([#379], [#532]).
- A `monoidal.Layer` is a list of boxes and types with at least one box,
  rather than an odd-length list alternating them ([#438], [#590], [#603]).
- `+` is no longer the tensor of types, use `@` ([#747]).
- `python.Function` types its wires with `List[type]` rather than tuples,
  `python.finset` and `Matrix` with `Nat` rather than `int` ([#727], [#747]).
- The quantum `SWAP` is a gate, kept by `to_tk`; the symmetry is still
  `Circuit.swap` ([#594]).
- Tensor networks are contracted in one `einsum` through `CMap`, with
  `opt_einsum` past 52 indices ([#402], [#448], [#812]).
- Drawings fit their labels ([#364], [#365]), are reproducible ([#457],
  [#469]), and as SVG adapt to dark mode ([#725]).
- Faster `Ty` construction ([#420]), `Hypergraph` equality ([#353]),
  `Hypergraph.from_diagram` ([#644]) and `quantum.Channel` ([#812]).
- `discopy.feedback` absorbs `discopy.traced`: a traced category is a
  feedback category whose delay is the identity, every `trace` also takes
  `trace(dom=, cod=, mem=)`, and yanking is a law ([next#95]).
- `markov` is Markov only, its merges are in `comarkov` ([next#94]).
- `Matrix` is a `MarkovCategory` ([#535]).
- Every level has a `Bubble`, which says its Markov flags and winds as a box
  does, and the dagger of a phased `frobenius.Spider` is marked, not negated,
  while the dagger of a ZX spider still negates its phase ([next#31]).
- `dtype` is `int` where it was `numpy.int64`, as for `float`, `complex` and
  `bool`, and `map` and `eval` infer it ([next#31], [next#88], [next#162]).
- `hopf.Intertwiner[H]` holds a tensor network `inside` between
  `Representation` ends, rather than being one, and modules have trees
  ([next#145]).
- A law is a sequent ([next#1]), and `Equation` has one symbol between each
  pair of terms ([next#1]).
- `abc.Nat` hashes and is the sort of a law's number variable `N: Nat`, and
  powers, spiders and copies take any `__index__` ([next#164]).
- Properties are read with `isinstance` rather than `hasattr`, and a
  subscripted class is named by `factory_name` ([next#1]).
- A box is plumbing by what it holds, `Layer.is_plumbing_component`, and
  `Layer.merge` fuses any plumbing.
- `to_diagram` routes the wires of each box with one permutation,
  `finset.Permutation.gather` ([#539], [#546]).
- `Hypergraph.to_diagram` and `CMap.to_diagram` share `hypergraph.Decoder`,
  output unchanged except that a box may now be a diagram ([next#56]).
- Every `then` and `tensor` takes `(self, *others)` ([#760], [#761], [#763],
  [next#60]).
- The `quantum` extra pins pyzx 0.10.7 ([next#225]).
- Faster tensor of `n` morphisms ([#623]), of Python functions, and
  `finset.Permutation.then` ([#763]).
- Faster `to_map` and `to_hypergraph` of permutations, read from their `perm`;
  `CMap.permutation` and so `to_map` take `Nat` ([next#31]).
- A functor maps a layer with one `n`-ary `tensor` rather than a fold of
  `@`, with one `tensor` call per layer ([next#161]).
- `discopy.optyx`: `QuimbBackend` contracts through discopy's
  `eval(contractor=Quimb())`, and `DiscopyBackend` passes its parameters on to
  `eval` ([optyx#44]).
- Biclosed types hold `biclosed.Wire` ([next#16]), their `**` is `<<`, and a
  term inside a diagram is drawn as one box ([next#31]).
- `Functor.id` is built from `utils.identity`, and `then` drops an identity
  on either side, so that composing functors is unital ([next#142]).
- `Box.rebuild` keeps the fields `==` compares, e.g. `tensor.Bubble.func`, a
  `tensor.Diff` in `grad`, through `dagger`, `subs` and functors ([next#118],
  [next#169]).
- `discopy.optyx` keeps no private members in `channel` and `core.diagram`:
  `decomp`, `dual_rail`, `Ob.classical`, `Ob.quantum` and `Box.array` are
  public, and the imports that make no cycle are at the top ([optyx#29]).
- The notebooks of `discopy.optyx` are marimo, rendered and checked by
  `docs/export_notebooks.py` along with DisCoPy's notebooks, four at a time
  on CI with `--jobs 4`, and the `notebooks` extra takes the pandas, seaborn
  and tqdm they import ([optyx#67]).
- `Layer >> Layer` raises, plumbing has `time_step` `None`, a permutation
  reprs with its class, nan data equals itself ([next#31], [next#168]).
- `dumps` writes tuples, numpy, sympy, `interaction`, `para`, `CQ`, `Equation`
  and dict functors ([next#168]); `para` and `interaction` hash ([next#31]).
- A `Matrix` with no dtype reads it off its array without copying it, so it
  copies once, as a `Matrix[dtype]` does ([next#8]).
- `feedback.generators` is `feedback.structural_boxes`, and
  `feedback.wire_generators` `feedback.structural_wires`: a feedback, trace,
  head or tail is a structural box, not a generator ([next#459]).
- `feedback.Head` and `Tail`, at every level of the hierarchy, now have a
  dagger: `Head(f).dagger() == Head(f.dagger())`, and the same for `Tail`,
  where they used to raise `TypeError` ([next#445]).
- `kleisli.monad.sample` orders outcomes by the new `kleisli.monad.canonical`,
  which sorts the elements of sets and the items of mappings first, so the same
  seed draws the same outcome whatever `PYTHONHASHSEED` is, for outcomes built
  from tuples, sets and mappings of values whose repr does not depend on
  hashing and tells unequal values apart ([next#445]).
- `draw`'s docstring and `config.DRAWING_DEFAULT["fontsize"]` say 10, the
  size Matplotlib draws box, braket and wire labels at, and that value now
  sets it; spider labels and the symbols of an `Equation` keep 12, under
  `DRAWING_DEFAULT["fontsize_spiders"]`, so no drawing changes ([next#445]).
- With `use_tikzstyles=True`, a spider's TikZ style is named after its
  `tikzstyle_name`, fill and shape, e.g. `Z_green_circle`, and writes both:
  spiders that differ in fill no longer share one style and its last colour
  ([next#445]).
- Rotation and controlled-rotation gates compare and hash their phase exactly,
  and the repr of every parametrized gate prints its phase exactly, a complex,
  a fraction or a large integer included, so `eval(repr(g)) == g`, while `str`
  and drawings keep 3 significant digits: a dictionary or functor keyed on
  `Rz(0.1231)` no longer maps `Rz(0.1234)` ([next#445]).
- `classical.BitControlledGate` prints the call to its own constructor,
  `BitControlledGate(gate, default)` with `is_dagger` and `classical` when
  set, so `eval(repr(x)) == x` holds for it and its dagger. It keeps its
  gates as `data`, with the identity standing for a default not given, so
  two boxes with different gates differ. Before, it printed the private
  `_BitControlledSingleBox` with `Channel`'s arguments and compared equal for
  any gates of the same type ([next#445]).
- Composing a `DualRail` with any functor but the identity, on either side and
  at every level (balanced, symmetric, ribbon, compact), raises `AxiomError`
  saying to apply them in turn, `E(D(f))`, set by a new `Functor.composes`
  that is false on `DualRail`: `D >> F` used to raise an unrelated `TypeError`,
  and `F >> D` returned a functor that disagreed with `D(F(-))` on cups and
  raised on twists, braids and swaps ([next#445]).
- `monoidal.Wire` equality and hash count `is_dagger`, and a daggered wire
  prints with `[::-1]` as a daggered box does: `Ty('x')[::-1] != Ty('x')`,
  a reversed coloured wire no longer equals a fresh one with its colours
  swapped, and a wire and its dagger, which a functor may send to different
  images, have different heads and tails. Wires and types break ties in
  their order by `repr`, so of two unequal types exactly one is less than
  the other ([next#445]).
- A bubble's `data` is part of its identity, as a box's is: bubbles that
  differ only in `data` are unequal, and `str` prints the `data` so that
  `eval(str(b)) == b` still holds. As for a box, a bubble holding unhashable
  `data` is unhashable, and comparing bubbles whose `data` are arrays of more
  than one entry raises `ValueError`, except at the tensor level, where a
  bubble compares array and list `data` by their entries ([next#445]).
- `cat.Transformation.id` has the shared `utils.identity` as its components,
  and `then` drops it on either side and composes components given by a
  dictionary into a dictionary, so that the identity is a unit and composition
  is associative up to `==`, as for `cat.Functor` ([next#445]).
- `Equation` compares by value: `==` compares type, terms, symbols, space and
  `up_to`, a callable `up_to` by identity, and its hash agrees, so an equation
  is hashable when its terms are; its repr prints the symbols unless they are
  all `=`, and a `monoidal.Equation`'s space unless it is 1, so that
  `eval(repr(e)) == e` unless `e` has an `up_to` of its own ([next#445]).
- A law declared `failing` raises `AxiomFailure` only when its equation is
  false or its terms refuse to build, and returns the equation otherwise: a
  law fixed under its declaration XPASSes in the property matrix, and
  `falsify()` returns a real counterexample ([next#445]).
- A non-element on the left of a monoid's `@` raises `TypeError`, as one on
  the right does: `Monoid.whisker` takes elements only, so `'x' @ Nat(2)` and
  `None @ List[int](2)` no longer give back the element ([next#445]).
- `abc.Nat` prints as `Nat(2)` rather than `2`, as `monoidal.Nat` does, so
  `eval(str(n)) == n` holds on the nose; a `Matrix` prints its boundaries as
  `dom=Nat(2), cod=Nat(2)`, so reading its repr back needs `Nat` in scope, as
  `Matrix.environment()` gives ([next#445]).
- Delaying a `Sum` or a `Bubble` works wherever delaying a box does: delay
  distributes over a sum, so `(f + g).delay() == f.delay() + g.delay()`,
  while a delayed bubble, circuit bubble or `egraph.Join` keeps its args
  and carries a `time_step` of its own on a delayed boundary, so
  `f.bubble().delay() != f.delay().bubble()` ([next#445]).
- A tensor or circuit box, and so a tensor bubble, counts its `time_step` in
  `==` and `hash`, as a feedback box does: for circuit types,
  `Box('f', x, y).delay() != Box('f', x.d, y.d)`, where they used to compare
  equal though their resets differ ([next#445]).
- `CMap.loops` are stored sorted by `repr`, so maps compare their loops as a
  multiset: `Diagram.to_map()` is the fold of `then` and `CMap.dagger` is
  contravariant on maps with loops ([next#445]).

### Deprecated

- Every `Ob` but `cat.Ob` is `Wire` ([#566]), and `PRO` is `Nat` ([#727]):
  the old names still work, with a `DeprecationWarning`.

### Removed

- `discopy.sum` goes, and `Sum` lives in each module again: `cat.Sum` is a box
  of formal sums with their composition, `monoidal.Sum` adds the tensor and
  each level's `Sum` subclasses its parent's: import `Sum` from the module of
  its category, e.g. `monoidal.Sum` for `sum.Sum[monoidal.Diagram]`.
  `Sum[C]` and the `subscript_bases` hook of `NamedGeneric` go with it
  ([next#736]).
- The declarations of `cat.Arrow` and `abc.Group` that `dagger_monoidality`
  does not apply, now that a class with no tensor does not state it
  ([next#485]).
- Parameters nothing read: `Tree.to_diagram(contravariant)`,
  `Tree.from_nltk(lexicalised, word_types)`, `Drawing.id(length)`,
  `markov.Diagram.discard(n)` and `Backend(linewidth)` ([#768]).
- The notebook `docs/notebooks/optyx/test_light_cones.md`, which imported
  modules removed from optyx: it was the prototype of the light-cone bound
  that `optyx.utils.misc.get_max_dim_for_box` computes for
  `Diagram.to_tensor`, now unit-tested ([next#249]).
- Four optyx notebooks: `compile_to_semm` and `Compiler`, which repeated each
  other and the doctest of `optyx.compiler.semm.compile_to_semm`, and
  `optyx-vqe-experiment` and `bosonic-vqe-2`, whose gradient descent
  `bose_hubbard` keeps. `pandas`, which only `optyx-vqe-experiment` imported,
  leaves the `notebooks` extra ([next#715]).

### Fixed

- `cmap.CMap.from_box` sends a box with a winding, e.g. `f.r`, to the map of its box with
  none turned as many times, as a functor does, so that `cmap_roundtrip` holds on it.
- `matrix.Matrix.str_transparency` is weakened to `config.NUMPY_THRESHOLD` entries, as
  `repr_transparency` is: past it, numpy elides the array its string is written with.

- `hash` of a `tensor.Elementwise`, a `tensor.Diff` and a
  `testable.Declaration` depends on no address, so it is the same in every
  interpreter with `PYTHONHASHSEED` fixed: the function each holds is compared
  by `==` but left out of the hash, and a declaration's category is hashed by
  its `factory_key` ([next#506]).
- `quantum.tk.to_tk` drops destructively measured qubits when
  `Measure(override_bits=True)` overrides existing bits, so gates and
  measurements after it act on the remaining qubits; `QuantumGate` keeps 0-d
  phases and backend tensor entries without calling `numpy.ravel`,
  `circuit.Box.array` stacks backend scalars with `matrix.asarray`,
  `QuantumGate.is_deterministic` detaches tensors before converting to NumPy
  and `U1.array` converts its constants in the active backend, so `CRz`,
  `CRx`, `CU1` and `QuantumGate` keep gradients under PyTorch and JAX
  ([next#445]).
- The API docs show short names: a page is titled with the last part of its
  name, which it lost when its package did not import it, e.g.
  `neural.cell`, module tables and references to modules and objects drop
  the `discopy.` prefix, and the bases of a class name only as much of their
  path as tells two of them apart, e.g. `pivotal.Diagram, balanced.Diagram`
  for `ribbon.Diagram`, as references in one paragraph do; `test/api_names.py`
  checks both. `discopy.drawing` has
  its own page instead of appearing twice under semantics, and the subpackages
  follow it in the order lambek, neural, optyx, quantum ([next#746]).
- `tensor.Functor.contract` lifts NumPy's default bound on intermediates, the
  size of the largest operand, for combinatorial maps as well as hypergraphs on
  the `"greedy"` path: when every pairwise step exceeds the largest operand,
  e.g. `hopf.Double(hopf.GroupAlgebra(Symmetric[3])).is_valid()`, NumPy no
  longer falls back to one naive sum over all indices ([next#579], [#595]).
- The label of an exponential wire is made of the labels of its base and
  exponent, so a bang under `<<` or `>>` is drawn `!x` as at the top, e.g.
  `(!N >> S)` rather than `(N.bang() >> S)` ([next#762]).

- A box with as many outputs as inputs, e.g. a swap drawn as a box, draws
  each output straight down from the input above it, rather than bending the
  wire below into the next box when the labels of its inputs and outputs have
  different widths ([next#748]).

- The dagger, transpose and conjugate of a box with args keep its
  `drawing_name`, and when its args are drawn in another direction its box has
  a corner cut off, as a box has one slanted, e.g. its top right for a dagger,
  and a transpose or a conjugate turns its args half way round with it
  ([next#745]).
- `quantum.zx.Hypergraph` keeps spider phases as exact `Fraction`s modulo a
  turn (decimal floats included, so `dagger` is an involution on
  `Z(1, 1, 0.1)`), `turn` is exact on the quarter-turns so Clifford scalars
  round-trip through `to_diagram`, `zx.Spider` writes non-dyadic `Fraction`
  phases as `Fraction(p, q)` in `__str__` (keeping `p/q` for dyadic ones) and
  exact phases in `__repr__`, and `zx.Scalar.__str__` formats its number
  without rounding, with regression cases in `proptest/corpus/zx.py`
  ([next#718]).

- A kappa term of `discopy.bang` copies, exchanges and discards its banged
  variables with the boxes of the domain of the functor that evaluates it,
  so that a subclass, e.g. `discopy.lambek.modality`, sends its own
  structural boxes through `ar_map` ([next#691]).
- `ZBox.truncation` of `discopy.optyx.core.zw` accepts a dimension given as
  a NumPy integer, e.g. the output of a W dagger, so a Z spider with two
  inputs or more no longer fails to truncate after one ([next#691]).
- The sides of a frame and of its slots are drawn with a black edge, as
  those of boxes and bubbles are, wherever the regions on either side have
  different colours, rather than with zero width, e.g. around each term of
  an equation between coloured diagrams ([next#742]).
- `optyx.channel.Diagram.fix` and `power_fix` raise `ValueError` naming
  `max_chi >= 2` when compressed contraction is asked for `max_chi=1` on a
  network whose bond dimension exceeds one, rather than failing with
  `LinAlgError` inside Quimb's stabilized QR, and `test_fix.py` checks
  `max_chi=1` against the real `QuimbBackend` ([next#442]).

- `optyx.channel.Diagram.from_tket` and `optyx.qubits.Circuit` convert a
  `pytket.Circuit` to an open diagram on `qubit ** n @ bit ** m`, keeping its
  unitary (global phase included) and routing non-adjacent gates and
  measurements; `QubitChannel.from_discopy` gains `U1`, `Ry`, `CRy`, `CY`,
  daggered gates, `Discard` and `Measure` ([next#296]).

- Every remaining box of `optyx.qubits` loads its own tree: `Z` and `X` from
  their boundary and `data`, `H` with no argument, `Scalar` from `data`,
  `BitFlipError` and `DephasingError` from `prob`, `Ket` and `Bra` from
  `value` and their boundary, and `QubitChannel` from `kraus` and `env`
  ([next#731]).

- A functor reads a type of the level of its domain or above as that type,
  so the identity functor is the identity on types, e.g.
  `monoidal.Functor.id(monoidal.Diagram)` on a box over `rigid.Ty('x')`, its
  images compose and a dict `ob_map` keyed on the type finds it
  ([next#703]).
- Every remaining box of `optyx.photonic` writes and reads its own tree:
  `Swap` from `left` and `right`, `Create` and `Select` from `photons`,
  `Create` and `DualRail` with their `internal_states`, `Gate` from its
  `array`, `Scalar`, `PhaseShiftDR` and `PhotonLoss` from their `data`,
  `PhotonThresholdMeasurement` from its domain, and `NumOp` and `HadamardBS`
  with no argument, so `loads(dumps(...))` round-trips across `optyx.photonic`
  ([next#731]).

- `optyx` channels and gates load their own tree: `channel.Measure`,
  `Encode` and `Discard` and their `photonic` and `qubits` subclasses from
  their domain, and `photonic.Phase`, `BBS`, `TBS` and `MZI` from their data
  and flags, so `loads(dumps(...))` no longer raises on them ([next#739]).

- A frame drawn left to right keeps its name inside it, in its top left
  corner, rather than lifted above its top side like a wire label, and a
  bubble keeps its name under `wire_labels=False`, e.g. the `d$x$` of the
  gradients in `tensor`'s product and chain rules; `Box`'s docstring draws
  "concepts with attitude" from higher-order DisCoCat ([next#735]).

- The architecture diagram of `discopy.abc` draws `discopy.bang` branching
  off `discopy.monoidal`, inside the syntax, and the docstring of
  `discopy.bang` no longer compares it to `discopy.para` and `discopy.monad`
  ([next#732]).
- `optyx.core.diagram`, `optyx.core.zx` and `optyx.classical` types and boxes
  load their own tree (`Mode`, `Bit`, `Box` with `array` or `is_dagger=None`,
  `Scalar`, `DualRail`, `PhotonThresholdDetector`, `EmbeddingTensor`, `zx.H`,
  `Spider`, `And`, `Or` and the value-initialised `classical` boxes), while
  `ClassicalFunction` and `BitControlledPhaseShift` raise `TypeError` on
  `to_tree` since JSON cannot hold a Python callable ([next#731]).

- `feedback.Ty.delay` keeps the colour of a unit: a type with no wire is its own delay, as
  `abc.DelayMonoid.delay_unit` states.

- `comarkov.Diagram.Spider` builds a spider with no leg out as the trace of a merge,
  the mirror of `markov`'s traced copy, so that a traced merge reads back from its hypergraph
  and `hypergraph_section` holds on it.

- `quantum.zx.H` is self-adjoint by `is_dagger=None`, the flag a self-adjoint
  box of `quantum.circuit` and of optyx already carries, rather than by a
  `dagger` lambda set on the instance, so it pickles and so does every
  hypergraph of a red spider; `zx.Box` reads the flag in `dagger`, `__repr__`
  and `to_tree`, and `proptest/corpus/zx.py` replays both `pickling` cells
  ([next#725]).

- `bang.Diagram` declares `dagger_involution` and `dagger_contravariance`
  failing, since every structural box but the exchange has no dagger, and
  `proptest/corpus/bang.py` replays them on the structural boxes its strategy
  does not draw ([next#721]).

- `docs/notebooks/optyx/readme_example.md`, the old optyx README, executes
  and is listed under "Optyx notebooks": its sweep of the contraction's `chi`
  starts at 2, since at `chi=1` quimb's QR divides by zero ([next#442]), and
  takes the median of three contractions per `chi` instead of ten. It leaves
  `KNOWN_BROKEN`, which is now empty ([next#715]).
- `cat.TermBase.normal_form` contracts a `let` whose variable has the name of
  a variable its expression uses, e.g. `let(f(a), lambda a: g(a))`, and the
  property matrix draws such terms: a naming of the kappa terms may reuse a
  name its expression uses up ([next#708]).

- `optyx.core.path.Matrix` survives `dumps` and `loads`: its tree names
  `creations`, `selections`, `normalisation` and `scalar` beside the array,
  and `from_tree` reads `dom` and `cod` as the mode counts they are. It
  inherited `matrix.Matrix.to_tree`, which writes the array, `dom` and `cod`
  alone, so a matrix with a creation or a selection raised on the array's
  shape, the array being the underlying one, and a matrix without came back
  as a different map with its normalisation and its scalar lost. A
  `path.Sum` of such terms is fixed with them ([next#698]).
- `optyx.core.path.Matrix` adds formally: `Matrix.sum_factory` is the new
  `path.Sum`, `Matrix.zero` is the empty sum and `Sum.eval(n_photons)` adds
  the terms' `Amplitudes` on one photon sector, where they add however the
  terms create and select photons. It inherited `matrix.Matrix.__add__`,
  which added the arrays and dropped `creations`, `selections`,
  `normalisation` and `scalar`, so `to_path` of a sum of diagrams raised on
  the array shapes — which is how `grad` of a `photonic.Phase` composed with
  anything failed — and two matrices of the same shape summed to the wrong
  map, their scalars lost. The path matrix of a sum no longer collapses to
  one matrix, which only agrees with the sum of the maps on the one-photon
  sector, and `optyx.core.diagram.Sum.eval` is that of its path sum rather
  than a sum over its terms ([next#693]).
- `frobenius.Wire` reads its winding number modulo its one winding, i.e. as
  zero, since a self-dual object has nothing to wind around: `Wire('x', 1)` is
  `Wire('x')`, whether it is built or unpickled, `Wire('x', 1).l.l` is
  `Wire('x')` and a functor applied to a hand-built wire with a nonzero `z`
  returns instead of recursing until the stack runs out ([next#694]).
- `closed.Abstraction.eval` curries its variable on the side that
  `Application.eval` evaluates, so a β-redex and its reduct are sent to the
  same morphism by a functor into a rigid category, e.g. tensors, where they
  failed to compose or gave transposed results ([next#674], [next#676]).
- The cup of an optyx type is its own spider with two legs in, and the cap
  its dagger: `optyx.core.diagram.Diagram.cup_factory` and
  `optyx.channel.Diagram.cup_factory` build them where both inherited
  `frobenius.Cup`, which is not an optyx box, so `trace()` and every other
  way of bending a wire raised `TypeError` ([next#681]).
- `optyx.core.diagram.Feedback` no longer says its delay endofunctor is the
  identity: it is a delay line, so feedback is not a trace and yanking fails
  — the delay is real, it is only left unwritten on the memory type
  ([next#681]).
- `optyx.channel` types keep their delay through `single()` and `double()`:
  `qubit.delay().double()` is `(bit @ bit).delay()`, no longer `bit @ bit`
  at time step zero ([next#667]).
- `qubit.head`, `qmode.head` and `mode.head` raised, and so did `mode.delay()`:
  the wires of `quantum.circuit`, `optyx.channel` and `optyx.core.diagram` now
  have heads and tails of their own, and the head of a qubit is a quantum wire of its
  dimension (`quantum.circuit.Wire.is_quantum`), so that the initial state of
  a loop can be written `s.head @ m.d >> FollowedBy(m)` on circuits and
  channels ([next#665]).
- `matrix.asarray` builds an array from nested entries by stacking the ones
  the active backend already owns, so `Matrix([t], 1, 1)` keeps the gradient
  of a PyTorch tensor `t` where converting it entry by entry read it as a
  scalar and detached it; `optyx.core.zw.Endo` keeps a scalar its backend
  owns rather than calling `complex` on it, and conjugates it in that
  backend, so a photonic gate's `to_path()` is differentiable like its
  `array` — under the `matrix.backend` its parameters belong to, outside
  which it now raises where it used to return a detached array
  ([next#654]).
- A label between dollars is LaTeX in the Typst backend too, as in
  matplotlib and TikZ: `drawing.typst_ast.latex_math` writes it in Typst
  mathematics from a table of the commands it knows and raises on any other,
  so `$\mapsto$` draws in Typst, where it stopped on `unknown variable`, and
  `$<=$` is two symbols rather than `≤` ([next#642]).
- The Typst backend draws its labels after every box and wire, as TikZ puts
  them on a layer of their own, so that a box drawn after a wire label no
  longer hides it ([next#648]).
- The Typst backend fills the coloured regions of a drawing and the shapes of
  a ribbon, as TikZ does: `Typst.draw_filled_shape` is a CeTZ `merge-path`
  and `Typst.draw_region_cell` fills a cell through it, so the frame of an
  e-graph's `Join` and the band of a ribbon show ([next#645]).
- `optyx.photonic`'s gates `MZI`, `TBS`, `BBS` and `Phase` compute their
  array in the backend of their parameters, so a diagram lambdified with
  `modules="jax"` evaluates on a JAX tracer and `jax.grad` reaches its
  parameters through `to_path().array` under `matrix.backend("jax")`;
  a PyTorch parameter keeps its gradient in the gate's array, and a float
  beside it in an `MZI` is cast to its dtype ([next#257]).
- The Typst backend draws a spider of shape `triangle_up`, `triangle_down`
  or `plus` as matplotlib does, where it drew a disc ([next#646]).
- `draw(format="typst", doctest=path)` checks the drawing against a
  baseline, written when missing, as `draw(doctest=...)` does for the other
  backends: the Typst source for a path ending in `.typ`, compared byte for
  byte, its SVG otherwise. It ignored `doctest` ([next#644]).
- An array holding `nan` or `inf` reads back from its `repr`: `Matrix`,
  `Tensor`, `tensor.Box`, `optyx.core.diagram.Box` and `photonic.Gate`
  print them as `float('nan')`, `float('-inf')` or `complex('(1+nanj)')`,
  spelled by `matrix.repr_nonfinite`, rather than the bare tokens `eval`
  cannot name, and a `tensor.Box` prints its data as a list, not an
  `array(...)` ([next#632]).
- `biclosed.Constant` takes the empty type of the colour of its type as
  domain, not the one with no colour, so a constant of a type of coloured
  wires is a globular box ([next#643]).
- Seventeen laws declared broken hold when searched under the `explore` profile,
  and are no longer declared so: `hypergraph_section` in `rigid`, `pivotal`,
  `ribbon`, `braided`, `balanced` and `feedback`, `map_agreement` in
  `biclosed` and `lambek.categorial`, `TermBase.serialisation` in `biclosed`,
  `closed` and `lambek.abstract`, and the dagger laws, `sliding`, `strength`
  and `tightening` of `neural.Network`, whose feedback is a trace. The dagger
  laws of `interaction.Diagram[compact.Diagram]` fail on a feedback inside,
  and hold on the rigid and symmetric diagrams their new `_rigid` and
  `_symmetric` cells draw ([next#485]).
- `frobenius.Diagram.unfuse` keeps the category of the diagram, e.g. the
  cuts of a `peirce.beta.Diagram` ([next#637]).
- `symmetric.Diagram.permutation` starts from the empty type of the colour
  of its types, so `permute` and `frobenius.Diagram.from_cospan` take
  coloured wires ([next#637]).
- `frobenius.Diagram.spiders` on a type of more than one wire starts from
  the empty type of that type, so spiders on coloured wires keep their colour
  ([next#637]).
- The empty type of a colour is its own adjoint and reads back from its
  `repr` below `monoidal`: `rigid.Ty.l` and `.r` kept the colour of a type
  with no object to read it off, and `biclosed.Ty.__repr__` was
  `monoidal.Ty.__repr__` without the branch that prints `Ty.id(colour)`, so
  `Ty.id(Colour('black'))` printed as `rigid.Ty()` from `biclosed` down to
  `frobenius` ([next#640]).
- `utils.get_origin` of a union is the union of the origins, so that a
  `python.Function` type-checks a value of `frozenset[int] | None`, e.g. a
  channel of `Maybe` on a generic type ([next#134]).
- A `Permutation` given an iterable that is not a sequence, e.g. an
  iterator, a generator or a dict's keys, reads it once into a list, so
  `Permutation(x @ y, iter([1, 0]))` is the `Swap` the list form gives
  ([next#31]).
- `optyx.channel.Sum.double` doubles a sum coherently, cross terms included,
  as the doubling of the channel whose Kraus map is `get_kraus()`: the doubled
  Bell sum is the Bell state and no longer the mixture, `(BS + BS).double()` is
  four times `BS.double()`, and a sum with an impure term refuses; the
  conjugate of an empty `optyx.core.diagram.Sum` keeps its types ([next#252]).

- `Matrix.lambdify(*symbols, modules=...)` no longer raises `TypeError`:
  the `modules` given replace the backend's ([next#619]).
- `optyx.channel.Channel.lambdify` and `subs` substitute in its Kraus map,
  so `subs` on e.g. `Phase(x).inflate(2)` no longer keeps `x`; the
  channel keeps its name ([next#619]).
- The hand features of `drawing.nicer` count the rails of a dual rail
  braid, twist, cup and cap, each read as the chord between its ends by
  `Backend.dual_rail_wires`, as `Backend.crossing_wires` reads the strands of
  a crossing ([next#609]).
- `drawing.PlaneGraph` prints the adjacency of its graph rather than the
  graph's address, so a `Drawing` reads back from its representation and
  prints the same one for equal drawings: its nodes and their successors
  are sorted by `Node.index`, and an adjacency, unlike a list of edges,
  keeps a node that has none ([next#623]).
- The TikZ backend fills the coloured regions of a diagram, so a ribbon is
  filled along its straight rails and not only at its folds and braids; the
  loop over `region_cells` moves from `Matplotlib` to `Backend` ([next#605]).
- The TikZ backend escapes in a label what LaTeX reads as markup outside
  the mathematics between dollars, an underscore, an ampersand, a percent
  and a hash, and keeps `<<` and `>>` from joining into guillemets
  (`TikZ.escape`): a box named `feed_forward` or an evaluated lambda term,
  drawn as `__call__`, stopped LaTeX ([next#580]).
- `Matrix.id` builds its array over `int` and casts it with the active
  backend, so a matrix inferred under `backend("pytorch")` traces, and
  `Matrix.then` casts both factors to the dtype they promote to, so it
  composes with the integer structural matrices on a backend whose product
  does not promote ([next#583]).
- `Tensor.then` and `Tensor.tensor` cast each factor to the dtype they
  promote to, as `Matrix.then` does, so a float tensor composes and tensors
  with the integer identity on the pytorch backend; `Matrix.cast` returns
  the matrix itself when it already has the dtype ([next#587]).
- `discopy.optyx`: the dagger of a channel with an environment, e.g.
  `PhotonLoss(.1).dagger()`, is the adjoint CP map, whose Kraus map bends the
  environment back by a cap, where it failed an assertion; `power_fix` raises
  when `n_steps` exceeds `max_steps`, and `fn_to_semm` emits each fusion's own
  type rather than X for all ([next#585]).
- The TikZ backend draws no black frame around a drawing: `TikZ.draw_polygon`
  writes the `edgecolor` it is given, e.g. the white edge of the background.
  A spider is an empty node padded by `nodesize` with its label over its
  center, so that the label keeps the size of the text: the symbol of an
  equation was scaled down with its node ([next#575]).
- A box is drawn as high as its `height`, its outline meeting its wires: the
  layout already stacked layers by it, but the outline was always half a
  wire high ([next#570]).
- `CMap.explicit_trace` takes the number of wires to trace as its **first**
  argument, like `Hypergraph.explicit_trace`, so `CMap.trace` and
  `CMap.make_causal` hand it their count instead of looping: over a traced
  category that is not symmetric the map is converted once rather than once
  per wire, 4.9× at *n*=128. A positional `explicit_trace(True)` therefore
  now means one trace on the right rather than one on the left, and a count
  that is not a number of wires the map has raises where it used to return
  the map untraced. The pivotal branch, where a cut becomes cups and caps,
  composed one pair at a time until [next#545], see [next#541] ([next#540]).
- `CMap.explicit_trace` over a pivotal category builds its onion of cups and
  caps in one constructor call instead of composing one pair at a time, so
  tracing *n* wires rebuilds the permutation on its ports once rather than
  2*n* times: it is linear in the wires traced where it was quadratic, and
  `make_causal` is 95× at *n*=128, 1.808 s to 0.019 ([next#545]).
- `Hypergraph.explicit_trace` over a pivotal category builds its onion of
  cups and caps in one constructor call instead of composing one pair at a
  time, so tracing *n* wires scans the boundary once rather than 2*n* times:
  it is linear in the wires traced where it was quadratic, 260× at *n*=128,
  and `make_causal` is 2.3× there ([next#539]).
- The law `EGraph.building` compares the outputs each `add` gives on the
  builder and on the pure e-graph, not only the e-graphs they end on:
  `egraph.History.run` gives both, so a hash-cons keeping the wrong node of a
  key fails it ([next#531]).
- An optyx box is what it computes: `channel.Channel.semantic_attrs` names
  the attributes besides `name`, `dom`, `cod` and `data` that decide it, and
  `setoid` compares them — a gate its `array`, which is what `is_conj` and
  `is_gate_dagger` decide, a creation the internal states of its photons, a
  `CQMap` its density matrix and a `BinaryMatrixBox` its matrix. Two boxes
  computing different arrays were equal, every `classical.BinaryMatrix`
  among them ([next#508]).
- Every hash in the library is the same in every interpreter:
  `utils.factory_key`, a class's module and qualified name, leads a `setoid`
  or a `__hash__` where `type(self)` did, the hash of a class object being
  its address. No equality changes, a subscript being part of a qualified
  name; `tensor.Bubble` is left, holding the function it maps with
  ([next#506], [next#507]).
- `frobenius.Diagram.str_transparency` holds up to `Diagram.to_hypergraph`:
  a layer packing a cospan beside a box prints as a tensor that reads back as
  two layers, the same hypergraph but not the same diagram, which `explore`
  found ([next#505]).
- `optyx.core.zx.H` is its own dagger: a box declares itself self-adjoint
  with `is_dagger=None`, as `quantum.gates.SWAP` does, so `H[::-1] == H`
  and `to_pyzx` translates a daggered Hadamard, which `from_pyzx` reads
  back as `H` ([next#498]).
- Every dual rail diagram serialises: `balanced.DualRailBraid`,
  `balanced.DualRailTwist`, `ribbon.DualRailCup`, `ribbon.DualRailCap` and
  `quantum.zx.Scalar` read back the arguments their own constructors take,
  where the inherited `from_tree` passed them a `name` they refuse, so
  `loads(dumps(x))` raised a `TypeError` on the image of either `DualRail`
  functor and on any diagram holding a ZX scalar ([next#496]).
- `interaction.Diagram`'s docstring states the codomain of the diagram
  inside as `y.positive @ x.negative`, which is what its constructor, its
  `strategy` and its `to_tree` doctest all read, and an example asserts
  both boundaries ([next#494]).
- A rotated rigid box, e.g. `f.r`, reads back from its string: its atom is
  the box its string rotates, so the law `str_transparency` binds `f` rather
  than failing on a `NameError` for compact, pivotal, ribbon, rigid and
  frobenius diagrams ([next#489]).
- `python.multiplicative.Function` and `python.additive.Function` build their
  structural morphisms with `cls` and `type(self)` rather than with the base
  class, the way `permutation` already did, so a subclass can be a functor's
  codomain: `swap`, `copy`, `discard`, `ev`, `merge` and `twist` are the
  classmethods `discopy.abc` declares them to be, and `tensor`, `curry`,
  `fix`, `trace` and `dagger` return the class of their argument. A
  `markov.Functor` into a subclass of `python.Function` used to send `Copy` to
  a plain `Function` and then raise `TypeError: Expected F, got
  python.multiplicative.Function instead` on composing it with the `Id` the
  subclass did give. A subclass that is also a symmetric functor's codomain
  wants `@factory` so that its `ar` is itself rather than its base, see the
  second gotcha of the README. `python.finset.Function` keeps its base class
  on purpose: `finset.Permutation` subclasses it narrowing `__init__`
  ([next#463]).
- `eval(repr(x)) == x`, `STYLE.md`'s transparency law, holds for the fifteen box
  classes that broke it in the two copies of `zx` and in `optyx.core`. Each
  printed the generic box call — name, dom, cod and a `data=` keyword — which
  their own narrowed constructors reject: `zw.Endo`, `zw.Add`, `zw.Multiply`,
  `zw.Divide`, `zw.Mod2`, `zx.And`, `zx.Or`, `diagram.Scalar`,
  `diagram.DualRail`, `diagram.PhotonThresholdDetector` and
  `quantum.zx.Scalar` raised `TypeError`, `zw.W` and
  `diagram.EmbeddingTensor` raised `NameError` on an unqualified name, and
  `zw.Create` and `zw.Select` read back silently unequal, their photons being
  their own name, dom and cod. Each now prints the call to its public
  constructor and keeps its data where `==` reads it — `zw.W(2,
  is_dagger=True)`, `diagram.EmbeddingTensor(1, 2)`, `quantum.zx.Scalar(2)` —
  the shape [next#445] ruled for `quantum.gates.Parametrized` and
  `optyx.qubits.BitControlledGate`. `diagram.EmbeddingTensor` keeps its
  `input_dim` and `output_dim` as public attributes to print them, and the
  `listed` helper for internal states moves from `optyx.photonic` to
  `optyx.utils.misc`, where the core can reach it. `test/optyx/test_repr.py`
  now quantifies the law over the core as well as the tower, and
  `test/quantum/zx.py` over the ZX boxes, `Swap` included. `zw.Endo` also
  reads its scalar rather than the name derived from it in `setoid`, so that two
  endomorphisms with equal scalars are equal: `Endo(0.5).conjugate() ==
  Endo(0.5)` was false, the conjugate's name printing the negative zero
  `(0.5-0j)` that the scalar does not have, and no representation of it could
  have read back ([next#472], [next#468], [next#168]).
- The documentation says what the code does: the README, CONTRIBUTING.md,
  AGENTS.md and the module summaries no longer name modules, classes or
  notebooks that are gone, list the public ones they missed, and state each
  fact in one place; the API reference gains `discopy.utils` and
  `discopy.config`, the toctree five optyx notebooks it left out.
- `docs/notebooks/optyx/photon_distinguishability.md` composes its photonic
  circuits from `optyx.photonic`, where it used to take `Create` from
  `optyx.core.zw` and `DualRail` from `optyx.core.diagram` and compose those
  core boxes with channel-level gates: `Create(1, 1, internal_states=...) >>
  BS` raised `TypeError: Expected optyx.core.diagram.Diagram, got
  optyx.photonic.BBS`, so the notebook never reached the Hong-Ou-Mandel effect
  its prose describes. `photonic`'s own module docstring states the
  composition, and `photonic.DualRail(n, internal_states=...)` is the class
  whose signature the notebook was already calling. The two cells that do
  demonstrate the core boxes keep them, module-qualified ([next#435]).
- `docs/export_notebooks.py` exempts from `--check` only the notebooks an
  **open** issue tracks. Three of its four entries named [next#247], closed as
  completed on 2026-10-26: `optyx/feed_forward_example` executes clean and is
  dropped, `optyx/photon_distinguishability` is fixed above, and
  `optyx/readme_example` fails on [next#251]'s cotengra process pool, which it
  now names. `--check` prints nothing for an exemption that has stopped being
  needed, so the list could only grow ([next#435]).
- `optyx.core.path.Matrix.prob_with_perceval` computes the Born rule of the
  amplitudes, as its docstring and `prob`'s other branch say, where it used to
  answer a probability conditional on the selections: two photons bunching
  into one arm of a balanced beam splitter read `1` instead of `0.5`.
  Perceval's own post-selection renormalises over the outcomes that survive
  it, so the selections now pick out those outcomes instead, and the
  `normalisation` that `dilate` leaves outside the unitary is put back on the
  probabilities. It read right exactly where the selections carry all of the
  mass or none of it, which both of its doctests did. As a tensor it also
  raised `IndexError` for every diagram with a selection, giving
  `amplitudes_2_tensor` one basis state per mode of the circuit where the
  matrix has one column per *selected* outcome; the codomain is now the
  occupations of the modes the selections leave open, as `eval` builds it, and
  a selection of more photons than there are raises the same
  `ValueError` as `eval` where it used to enumerate a negative photon count
  ([next#229]).
- `optyx.core.backends.PercevalBackend` evaluates a term as amplitudes and
  applies the Born rule once, to their sum, so a sum of diagrams interferes:
  `Create(1) + Create(1) @ Scalar(-1)` is zero where the probabilities of the
  two terms added to two. It also carries the two factors that a `path.Matrix`
  keeps outside its array and the simulator's circuit therefore cannot: the
  global `scalar`, so that the amplitude of `Create(1) @ Scalar(1j)` is `1j`
  and not `1`, and the `normalisation` that `dilate` raises to the number of
  photons, so that the number operator on two photons is `2` and not the unit
  a renormalised state vector reports ([next#314]).
- A selection that no photon number can satisfy is an amplitude of zero, where
  `PercevalBackend` used to raise `TypeError` from the SLOS backend for an
  effect outside the Fock space it enumerates: `Create(1) >> Select(2)` and
  `Create(1, 0) >> BS >> Select(2, 0)` are zero, as every other backend says,
  rather than a crash on `amps` and `1.0` and `0.5` on `probs` ([next#314]).
- A feed-forward component converted from perceval applies its default
  circuit **once**, when the measured state is in none of its configurations,
  where each configuration that did not match used to apply it: with a
  `PERM([1, 0])` default and two configurations, one of which matched, the
  swap was applied anyway. An even number of non-matching entries composes a
  swap default into the identity, which is why a single configuration and
  three of them — none and two non-matching entries — both read right
  ([next#314]).
- `optyx.utils.perceval_conversion.ff_configurator` gives each symbol of a
  configurator's controlled circuit the value its own name is given in the
  configuration: it used to zip `U.free_symbols`, a set, with the values of
  the configuration dict, so which symbol got which value depended on
  `PYTHONHASHSEED` and the circuit a feed-forward configuration converted to
  was silently another configuration's. A configuration that gives no value
  for a symbol now raises `ValueError` rather than pairing that symbol with
  whatever came next. The dead `use_provider_dom` flag goes with it: a
  parameter threaded through `_feedforward_common` that nothing read, its
  branch commented out, so the signature promised a provider domain the code
  never computed ([next#314]).
- `optyx`: `d ** n` is the tensor power the hierarchy already states in
  `monoidal.Ty.__pow__`, i.e. the identity for `n <= 0` on an endomorphism and
  an assertion on anything else, where three copies of the same `__pow__` —
  on `optyx.core.diagram.Box`, on `channel.Diagram` and a verbatim duplicate
  of the latter on `channel.CQMap` — recursed without a floor for every
  `n <= 0`, e.g. `zw.W(2) ** 0` and `photonic.BS ** 0`. A composite
  `optyx.core.diagram.Diagram` has a power too, where only its boxes had one
- `optyx.photonic.Select()` and `Create()` default to one photon on one mode,
  as the `zw` boxes they wrap do, so that their `photons` and the path matrix
  they build agree with the `qmode` they are typed on ([next#314]).
- `optyx.classical.PostselectDigit()` and `Digit()` declare the one mode
  their `zw` kraus defaults to rather than none, where they used to fail an
  assertion ([next#314]).
- `optyx.classical.PostselectBit()` on no bit is the empty product, the
  scalar one on `bit ** 0`, where reading the first bit raised an
  `IndexError` ([next#314]).
- `optyx.qubits.Z(0, 0).decomp()` is a scalar, where it dropped the empty
  codomain and gave a state on one qubit, the legs in and the legs out now
  read independently; so is `qubits.X(0, 0).decomp()`, which goes through it
  ([next#314]).
- `optyx.core.control.ControlledPhaseShift` applies the phase its function
  reads off two or more control modes: it indexed its array along the first
  axis only, with `array[i, :]` for a whole control configuration `i`, so the
  per-configuration cell had the wrong shape and the reshape raised
  ([next#314]).
- `optyx.core.control.ControlledPhaseShift.conjugate` negates its phases: it
  returned a box built from the arguments of `self`, so the conjugate *was*
  `self` and its truncation equalled the original's. Complex conjugation sends
  `exp(2*pi*1j*y)` to `exp(-2*pi*1j*y)`, so the conjugate is the same box with
  every value of its function negated, and `conjugate` now commutes with
  `dagger` and is an involution. The negation is `partial(negate_phases,
  function)`, a function of the module rather than a closure, so a conjugated
  box pickles whenever the box it is the conjugate of does ([next#314]).
- `optyx.core.zw.ZBox` compares two amplitude lists of different lengths
  instead of raising on the broadcast, with
  `misc.compare_arrays_of_different_sizes`, which is what equality of two
  truncations of the same infinite list is in this module ([next#314]).
- `optyx.utils.misc.compare_arrays_of_different_sizes` counts a NaN as a
  difference, as `np.allclose` does with its default `equal_nan=False`: it
  read `abs(x - y) > tol`, False whenever the difference is a NaN, so a NaN
  amplitude compared equal to anything with a matching prefix and an
  `optyx.core.zw` axiom stated with the helper could not fail on one. It is
  `np.allclose` with an absolute tolerance only instead, so two matching
  infinities stay equal, which makes the `zw.has_nan` guard on `ZBox.__eq__`
  redundant and both go ([next#422]).
- `optyx.core.zw.W` has a `__hash__` of its own: Python used to set it to
  `None`, as it does on any class overriding `__eq__`, so `hash(W(2))` raised
  and a `Functor` could not look the box up in a dict `ar_map`. `ZBox` stays
  unhashable: comparing amplitudes by prefix is not transitive, so no hash
  keeps equal boxes hashing equal ([next#314]).
- Docs: the architecture diagram shows the new syntax modules, the menu names
  `spacial`, `kleisli` and `monad` without their prefix, `feedback` states each
  law once with its trace under it, and the notebooks link the API docs
  relatively ([next#411]).
- `optyx.compiler`: a `Fusion` compared to anything but a fusion is unequal
  rather than an `AttributeError`; `path_cover.find_min_path_cover` covers a
  graph with one node, an edgeless graph and the empty graph, searching up to
  as many paths as the graph has nodes rather than one fewer; and the SEMM
  decompiler refuses three invalid instruction streams it used to accept — an
  instruction before the first `next_node`, a node measured twice when a delay
  records one of the two in the future, and a delayed fusion no photon comes
  back for ([next#314]).
- `optyx.compiler`'s summary renders `compile_to_semm`, `decompile_from_semm`
  and `pattern_satisfies_order` as the functions they are, with their own
  autosummary block, where `class.rst` used to document all three as classes;
  so do the summaries of `compiler.semm`, which listed `compile_to_semm` and
  `decompile_from_semm` the same way, and `compiler.semm_decompiler`, which
  listed `decompile_to_fusion_network` ([next#314]).
- Every code block of `discopy/optyx/README.md` runs, and `test/optyx/readme.py`
  checks that it does, the way `test/readme.py` checks the root README: the
  snippets import `Channel`, `qubits.H` and `photonic.FusionTypeII`, call
  `classical.Add` where `AddN` does not exist, call `Ket` as they import it,
  define the `state_array` they send through the perceval processor, read
  graphix's statevector off the backend as graphix 0.4 leaves it, and give
  `np.isclose` and `np.allclose` no third positional argument, so that the
  teleportation and distinguishability assertions check what the prose around
  them claims: `np.isclose` was reading a `3` as a 300% relative tolerance, and
  `np.allclose` a doubled identity channel as one ([next#314]).
- Preserve block free axes under dynamic `torch.compile` in
  `neural.wiring` ([next#377]).
- What the property matrix of [next#1] found, each with its test:
  `Feedback.dagger` and `rotate` raise `AxiomError`, as either would feed
  the memory back in time; `para.Compact.curry` keeps the coparameters and
  `para.Closed.curry` raises `ValueError` on them; a layer drops a spider
  with one leg on each side, e.g. `Spider(1, 1, x)`, for its type; abstract
  diagrams copy and discard with a `Function` of their own; the hypergraph of
  a traced copy of a wire whose dagger is not itself, e.g. a
  `Dims(Dim(2, 3))`, is built; and the strings of delayed boxes, structural
  boxes and adjoint wires read back, their `atoms` being the generators they
  name, as do those of a hypergraph; a Markov hypergraph whose spider has no
  input, i.e. a copy traced back into itself, decodes to that trace.
- `optyx.photonic.TBS` and `MZI` are the matrix they say they are once
  conjugated: the global phase **XORs** `is_gate_dagger` and `is_conj` where it
  ORed them, so a conjugated gate carried the daggered gate's phase and
  `g >> g.dagger()` was not the identity; and `decomp` conjugates the beam
  splitters and phase shifters it decomposes into, where it dropped `is_conj`
  altogether, so the gradient of a conjugate — which is the gradient of the
  decomposition — was the gradient ([next#314]).
- `Category.typeparams` reads `ob` with no fallback: a monoid's objects are
  `NoneType`, so `Nat.typeparams()` no longer gives `(Nat, Nat)` ([next#214]).
- `quantum.zx.Diagram.from_pyzx`, and its copy in `optyx.core.zx`, wires a
  spider with several outputs to the outputs it is joined to: it used to move
  the leg already placed at an earlier output, so the tensor differed from
  PyZX's ([next#313]).
- `quantum.zx.Hypergraph.size` counts two spiders as joined when an odd number of
  Hadamards lie between them, as `to_pyzx` does: a Hadamard self-loop is a
  phase and two parallel Hadamards cancel ([next#349]).
- `optyx.core.zx.And` and `Or`: the dagger keeps the number of bits instead of
  passing the flag as it, and a daggered gate has the types it is evaluated
  with, `bit -> bit ** n` ([next#292]); `optyx.core.zx.SWAP` evaluates, its
  `truncation` no longer an unbound function set on the instance
  ([next#293]).
- `docs/notebooks/optyx/channel_error.ipynb`, a 0-byte file that is not valid
  JSON and so not a notebook, is removed: it was added empty by `0e6c24bd`
  ([optyx#136]) and never had content to restore ([next#250]).
- `docs/notebooks/optyx/zw_examples.md` runs on the current `photonic` API
  instead of the removed `qpath` and `circuit` modules (part of [next#249]).
- Every box of `discopy.optyx` prints the call that built it, so that
  `eval(repr(x)) == x` holds for it as STYLE.md asks and `testable.transparency`
  states: the boxes of `channel`, `qubits`, `photonic` and `classical` narrow
  `__init__` and used to print `cat.Box`'s `(name, dom, cod, data=...)`, which
  their own constructor cannot take. `core.diagram.Mode` and `Bit` print their
  count. A box holding a Python function — `channel.Observable` of a
  `function`, `classical.ClassicalFunction`, `classical.BitControlledPhaseShift`
  — prints that function as Python does, so it reads back only if the
  function's representation does, as for `python.Function` ([next#351]).
- `cat.Functor` reads the image of a daggered box off `ar_map` when the
  codomain has no dagger to take, instead of daggering the image: a functor
  into `stream.Stream` or `python.Function` used to raise an `AttributeError`,
  so `double` and `unroll` stopped commuting on a loop whose doubling makes a
  daggered box ([next#236]).
- `symmetric.Functor` sends a `Swap` to a native permutation like any other
  permutation, so that it commutes with whiskering on the nose when it widens
  an atomic type ([next#301]).
- `optyx.core.zx.ZXBox` reads its equality and its hash off `cat.Box` like
  every other box, so a spider equals the one-layer diagram holding it and
  can go in a set ([next#359]).
- `closed.TermBase.normal_form` and `reduce` take a constant as the head of a
  spine, e.g. on the terms of `lambek.abstract` ([next#278]).
- `optyx.channel.Swap.dagger` is the swap the other way round ([next#290]).
- `optyx.channel.Diagram.eval` evaluates a diagram of classical boxes, which
  `is_pure` called pure though a `CQMap` has no Kraus map ([next#260]).
- `optyx.core.zw.ZBox.conjugate` takes amplitudes given as a list, as
  `dagger` does ([next#254]).
- `optyx.classical.BitControlledPhaseShift` leaves its modes quantum, its
  codomain `qmode ** n_modes` ([next#258]).
- `optyx.core.diagram.Scalar` and `optyx.photonic.Scalar` keep any expression
  with free symbols symbolic, e.g. `x ** 2` or `x + 1` ([next#297]).
- `optyx.channel.Diagram.power_fix` contracts each depth with a fresh
  optimiser and warns at the first depth `max_chi` truncates ([next#289]).
- `python.finset.Function.then` raises `AxiomError` on functions that do not
  compose, instead of an `IndexError` or a wrong function ([next#167]).
- `optyx.channel.Sum` without terms keeps its types in `get_kraus` and
  `double`, and evaluates to the zero tensor, so the gradient by an absent
  variable doubles and evaluates ([next#291]).
- `optyx` and perceval: `PercevalBackend` evaluates a closed diagram to the
  amplitude or probability of its selections ([next#294]);
  `Diagram.from_perceval` reads a negative feed-forward offset `k` as `-k - 1`
  modes in between ([next#295]) and keeps a detector with nothing after it
  ([next#299]).
- `optyx.core.path.Matrix`: `dagger` conjugates `scalar`, `dilate` keeps
  `scalar` and multiplies `normalisation` in, and `eval` with no photons to
  route reads the empty permanent, 1, as `npperm` now does;
  `optyx.utils.misc.matrix_to_zw` takes a rectangular matrix, a symbolic one
  with zeros and one with a zero row or column, and
  `basis_vector_from_kets` rejects a negative index (part of [next#314]).
- `optyx.classical.Xor(n)` is a parity for every `n`, its scalar
  `sqrt(2 ** (n - 1))`, and `BitControlledGate` of a diagram with no boxes
  discards its bit (part of [next#314]).
- `Hypergraph`: its hash, `simplify`, `rotate`, and `to_diagram` on
  non-self-dual, `Nat` and `Dim` types ([#324], [#387], [#393], [#622],
  [#719]).
- A box and the diagram equal to it have the same hash ([#306]).
- `frobenius.Functor` keeps the phase of a spider, e.g. ZX ([#622]).
- `trace(0)` is the identity ([#588]).
- `Bubble.dagger` ([#629]) and the drawing of bubbles ([#431], [#564]).
- `str(Ty(""))` ([#312]), and `Eval` and `Curry` read back from their `repr`
  ([#400]).
- `discopy.quantum`: `CQ.__str__`, `Measure(override_bits=True)`, `Encode`
  types, `CRz`/`CRx`/`CU1` at any distance, `Sqrt.dagger` and
  `Channel[float]` ([#812]).
- `Matrix.trace(left=True)`, `Tensor.to_quimb(dtype)` and `jacobian(params)`
  ([#768]), and spiders on PyTorch ([#584]).
- `python.additive.Function.trace` on wires of different lengths ([#561]),
  and `python.Function.tensor` is variadic ([#489]).
- `lambek.categorial.cat2ty` on brackets, features and associativity
  ([#529]).
- Drawing controlled gates ([#439]) and discards ([#514]).
- `Hypergraph`: equality on spiders with no legs, `depth`, `make_monogamous`,
  `make_bijective`, `make_causal` and the offsets of states ([next#31],
  [next#101], [next#106], [next#108], [next#187]), and its cups, caps and
  traces read its host category.
- `CMap`: `trace` checks its types, `to_diagram` places states and caps, a
  subclass reprs as itself, and maps and hypergraphs refuse sums ([next#31],
  [next#168]); `EHypergraph.rewrite` refuses what it does not have
  ([next#114]).
- The hypergraph of a rotated box is its transpose, as its map is, and both
  put the legs of a cup or cap in scan order ([next#56], [next#139]).
- `Diagram.foliation` is idempotent and an equality up to interchangers
  ([#699], [next#1]) and drops plumbing that composes to the identity;
  `braided.simplify` and `pregroup.normal_form` take foliated diagrams
  ([next#31]).
- `monoidal.normalize` and `rigid.snake_removal` say they are planar
  ([next#56] 8a) and take foliated diagrams, as do `monoidal.substitute`,
  `braided.naturality` and `Circuit.to_tn` ([next#9]).
- Boxes read back from their tree: quantum gates ([#664], [#780]), lambda
  terms ([#692]), `Trace`, `Copy`, `Merge` and `tensor.Dim` ([#736]), heads,
  tails and `FollowedBy` ([next#96]), `Twist`, `Spider` and inverse `Braid`
  ([next#1]), rotated rigid boxes ([next#113]) and `"is_dagger": false`
  ([#744]).
- `utils.dumps` writes complex data ([#775]), lists ([next#168]) and
  fractions ([next#376]), and
  `tensor` and `matrix` round-trip through JSON ([#794], [next#175]).
- `eval(repr(x)) == x` for `monoidal.List` ([#773]), phased spiders
  ([next#97]), delayed qudits ([next#130]), `Measure`, `Encode`, `CQ` and the
  rest ([next#168]), and `cfg` and `pregroup` terms ([next#31]).
- A `Wire` reads back from its `repr`, uncoloured or daggered ([next#140]),
  and a `Matrix` or a `Tensor` does up to NumPy's elision ([next#156]).
- Subscripted classes pickle with their parameter ([#749], [next#121]), and
  an unpickled `Layer` recomputes its name ([next#168]).
- Bubbles keep their `data` and `is_dagger` ([#637]), substitute in their
  args ([next#31]) and say when their args share no boundary ([next#133]).
- `subs` accepts pairs, lists and dicts like `sympy.subs`; `lambdify` keeps a
  box's winding and delay, and functors keep bubbles ([next#31], [next#118]).
- Delays: every gate ([next#130], [next#176]), closed types ([next#129]),
  `Nat` and `Dim` ([next#112]) and `FollowedBy` ([next#105]).
- Traces and feedback of compact, Frobenius, tensor, ZX and circuit diagrams
  ([next#128]), of integer diagrams and lenses ([#732], [next#95]), of
  `feedback.Diagram` ([next#1]), past the boundary ([next#31]), and
  `kleisli.additive.Channel.trace(0)` ([#578]); `interaction.Diagram.caps`
  and `interaction.Ty.unit` ([#701]).
- Functors: the identity on a `Permutation`, whiskered swaps, `ob_map` on
  `Dim` ([next#31]) and to tuples ([next#83]), braided and ribbon functors
  ([next#1]), `Tensor[complex].ar` ([next#77]) and closed constants
  ([next#177]).
- `Tensor`: the spider with no legs is the circle ([next#116]), a box is not
  its dagger ([next#119]), `trace` and `repeat` ([next#89]), n-ary `then`
  ([next#60]), `to_tn` and `cups` ([next#31]).
- Tensor functors bend a compound wire the same alone and in a diagram, and a
  cup on a self-dual object is the spider with two legs ([next#31]).
- `Matrix`: `copy` is the diagonal of the direct sum ([#652], [#795],
  [next#80]), composites keep their dtype ([#538], [#733]), `swap` on JAX
  ([next#49]), `basis` and `repr` ([next#88]).
- `python.Function` is hashable ([#743]), composes without recursion ([#760],
  [#763]), carries tuples ([next#86]) and traces ([next#73]); `copy(x, 1)`,
  and `finset.Function.swap` and `permutation` ([next#147], [next#31]).
- `discopy.quantum`: controlled gates under dagger and rotation, `to_tk`,
  `to_tn`, PennyLane adjoints and `Channel.then` types ([next#31]).
- `quantum.tk`: `to_tk` keeps bits on their wire and post-selections on their
  bit, `from_tk` reads gates on qubits and bits in any order ([next#31]).
- `zx`: `eval` is the standard interpretation ([#587], [#625]),
  `spider_factory` ([next#149]), `grad` ([next#75]), and the pyzx round trip
  keeps scalars and parallel wires ([next#74], [next#82]).
- `optyx.sampling.twomode` is unitary at any number of photons, as the
  exponential of the lift of `sampling.generator`, a logarithm of the
  two-mode unitary, where expanding the products cancelled ([optyx#84]).
- An array-backed `discopy.optyx` box reads its size off the array's shape,
  so the array can be a PyTorch tensor that requires grad ([optyx#56]).
- `hopf.Intertwiner`: `cups`, `caps` and `twist` ([next#31]).
- `hopf.Functor` sends the dagger of a twist to its inverse, `to_braided`
  takes traces and generators, and commutes with `delay` ([next#31]).
- The dagger of a rigid box keeps its winding, `Id(x).width` and five
  one-liners ([next#31]), the rotation of a daggered braid ([#606]), and the
  adjoints of a `frobenius.Wire` ([next#1]).
- `closed` and `biclosed`: exponentials of the unit, `Eval` and `Coeval`
  sides, error messages, `from_callable` ([next#1], [next#31]), equality of
  terms by their parts ([#767]) and `Copy.dagger` ([next#94]).
- `Stream.sequence`, `para.Closed.curry` and the evaluation of categorial
  terms ([next#1]); daggers of grammar rules and words, and `cfg` compares
  and hashes ([next#31]).
- Categorial `FC`, `BC`, `FX` and `BX` are boxes, so they compose and draw,
  and a nested `cfg.Tree` has a `dom`, so it applies ([next#31]).
- A `cfg.Tree` reads back from its tree ([next#168]), and an ill-typed one
  says which types do not compose ([next#31]).
- Drawing: `Drawing.dagger` ([next#1]), regions through crossings ([#614]),
  `draw` leaves a drawing as it was ([#606]), TikZ colours ([next#31]) and a
  test restyling `H` ([next#99]).
- `Drawing.permutation` permutes blocks, step-by-step `then` is a list past an
  identity, TikZ twists take xcolor names, hexcode styles drop `#` ([next#31]).
- A law reads its type parameters when another class shares its name.
- `discopy.lambek.neural` installs with the `lambek` extra ([next#52]).
- `zx.H`, quantum gates that do not send basis states to basis states,
  `gates.Bra`, `gates.Match` and `tensor.Sum` no longer claim to be cartesian
  ([next#115]).
- `markov.Box` and boxes inheriting its constructor show `name`, `dom`, `cod`
  and their keywords in their signature, not `*args` ([next#114]).
- optyx: `photonic.Swap(left, right)` swaps any numbers of modes
  ([next#300]), `prob_dist` of a closed diagram is the probability of the
  empty outcome ([next#382]), `classical.And(n)` takes `n` bits
  ([next#387]), and `BBS.dagger` and `BBS.lambdify` keep `is_conj`
  ([next#386]).
- `Hypergraph.is_convex` stops at the last box that writes into the image
  instead of walking every box downstream of the match, wherever the boxes of
  the host are topologically ordered, which `is_topologically_ordered` now
  caches and a `Rewriter` declares false: matching a pattern over a host used
  to cost the size of the host on every homomorphism ([next#286]).
- The SEMM compiler of `discopy.optyx` on a path cover of more than one path,
  which used to recurse forever: `compiler.mbqc.add_fusion_order` closes the
  past of a node without recursion, so a node fused to something in its own
  past comes back; `GFlow.partial_order` leaves two nodes of one layer
  incomparable, as a foliation does, rather than each in the other's past;
  `compile_to_semm` extends the order to the breaks that join the paths,
  which are nodes of the resource state and not of the graph; and
  `get_creation_times` and `get_measurement_times` are keyed by node ID
  rather than by position in the path, counting no measurement photon for an
  output, so that the fusion photons pair up. What the instructions should
  say about a break, so that a decompile reads the graph back, is open
  ([next#298]).
- A doctest image of another size than its baseline raises "Drawing differs"
  like any other mismatch ([next#399]).
- Docstrings of `para` and two others ([#494], [#683], [#693]), a citation
  in `kleisli.additive` ([#639]), and notebook titles in the docs ([#526]).
- optyx's docstrings draw with `doctest=`, so their images are checked against
  the committed ones ([next#388]).
- `optyx.core.zx.Z(0, 0, phase)` is the scalar `1 + exp(2i pi phase)`, the sum
  of its amplitudes, which is what a spider with no index left to carry them
  is and what pyzx gives: it used to be a legless `zw.ZBox` carrying both
  amplitudes, so `qubits.Z(0, 0)`, `qubits.X(0, 0)` and `Z(0, 0, .25)` raised
  `cannot reshape array of size 2 into shape ()` rather than evaluating
  ([next#421]).
- `optyx.core.zx.Spider.grad` is `1j * pi * phase'` times the difference
  between the spider and the spider shifted by half a turn, which is the
  formula `quantum.zx.Spider.grad` next door already had. The optyx copy
  returned the shifted spider alone, so a spider with legs had a spurious
  value on the all-zero entry of its gradient, where the derivative has none,
  and a legless one had the wrong value outright. `optyx.core.zx.ZBox`
  overrides it: its parameter is an amplitude rather than an angle, its array
  is linear in it, and its gradient is the difference between the box at one
  and the box at zero ([next#426]).
- `optyx.core.zw.ZBox(0, 0, amplitudes)` reads the first of its amplitudes,
  as its truncation already did for an infinite amplitude list and as `zw`'s
  own axioms write a scalar: the list branch was missing that index, and a
  legless box carrying more than one amplitude raised on the reshape
  ([next#421]).
- `neural.torch.Module` now survives `copy.deepcopy` and `torch.save`: a copy
  computes with and backpropagates into its own parameters, so `AveragedModel`
  (SWA/EMA) and `best = copy.deepcopy(model)` work ([next#445]).
- `neural.train.per_board_backward` drops a board whose gradient ratio is not
  finite from the excluded (`halt.`) parameters too, so one NaN board no longer
  turns every parameter NaN through `ActPool`'s global clip ([next#445]).
- `neural.act` keeps a float64 network's losses and halt logits in float64;
  low-precision readouts are still lifted to float32 ([next#445]).
- `neural.geometric.Geometric.cycle` with `rounds=0` now matches the reference
  cycle: it keeps the carried units and cells and only refreshes the answer.
  Before, the peer net's result differed and the factor net raised
  `StopIteration` ([next#445]).
- `neural.geometric.Shift` with a step longer than the grid's side reads zeros,
  the translation its docstring defines, instead of raising in `narrow()`
  ([next#445]).
- `neural.from_incidence`, `neural.from_relation` and `CMap.from_wiring` accept
  numpy integer indices (an integer array, or tuples of `np.int64`), where they
  used to say that an existing box, factor or node does not exist ([next#445]).
- `foliation` and `depth` work again on coloured monoidal and braided diagrams,
  and on non-symmetric diagrams that hold a `Sum`: the hypergraph is now built
  only for symmetric diagrams ([next#445]).
- Composing a zero (an empty `Sum`) with an arrow it does not compose with now
  raises `AxiomError`, on either side, rather than returning an ill-typed zero
  ([next#445]).
- `dumps` refuses box data holding a dict whose keys are not strings, with its
  usual 'not JSON serialisable' `TypeError`, instead of silently writing int,
  float, bool and None keys as strings that `loads` cannot read back
  ([next#445]).
- `F >> G` now agrees with `G(F(t))` when `F`'s maps use the sugar its call
  accepts (a name for an object, a tuple for an arrow), rather than crashing
  when composed or applied, and two `quantum.circuit.Functor`s compose
  ([next#445]).
- `subs` on a box, a bubble or a diagram substitutes a key that is not a
  symbol, e.g. `sin(phi)` or `phi + psi`, as `sympy.subs` does, instead of
  leaving the box unchanged ([next#445]).
- An arrow, a diagram, a type or a `Dim` built from an iterator is checked and
  stored as if built from its tuple, instead of skipping the composability
  checks or coming out empty ([next#445]).
- `Sum` keeps its terms as a tuple, so `Sum([f, g]) == Sum((f, g)) == f + g`
  and is hashable, and a zero gradient `Sum([], dom, cod)` equals
  `Sum((), dom, cod)` ([next#445]).
- `Box.free_symbols` follows an in-place change to the box's data, so `subs`
  and `lambdify` no longer return the box unchanged after a symbol is added to
  mutable data ([next#445]).
- `Box.free_symbols` reads a numeric array's dtype instead of visiting every
  entry, so a no-op `subs` on large tensor boxes takes milliseconds instead of
  seconds ([next#445]).
- `Diagram.normal_form` and `normalize` read the diagram's boxes and offsets
  once per sweep, and `Diagram.boxes` is linear, so normalising an
  already-normal 800-box diagram takes about 1ms instead of 1.4s ([next#445]).
- `Diagram.merge_layers`, and so `foliation`, resumes at the pair above each
  merge instead of starting again from the first pair, with the same result
  ([next#445]).
- `Sum.generator` is a property, as on every other arrow: a singleton sum's
  generator is its only term, and any other sum's is `None` ([next#445]).
- `str` of a bubble prints a non-default `name` and `method`, as its `repr`
  does, so `eval(str(b)) == b` holds for a named bubble ([next#445]).
- `Nat(-1)` raises a `ValueError` instead of building a natural number that
  cancels `Nat(1)`, and `Dim(0)`'s `ValueError` names the dimension
  ([next#445]).
- `monoidal.Ty(Colour('red'))` raises a `TypeError` that names both classes, as
  every other level does, instead of an `AxiomError` printing raw class reprs
  ([next#445]).
- The default `op.Comarkov` and `op.Markov`, over `python.finset.Function`,
  read back from their repr in their own `environment()` ([next#445]).
- `Axiom.falsify` returns the shrunk arguments a law refuses to build its terms
  on, instead of raising the law's error ([next#445]).
- `Equation.modulo` keeps every attribute of the equation but `up_to`, e.g. the
  `space` of a `monoidal.Equation` ([next#445]).
- `str` of an `AxiomFailure` is the reason the broken law declares, no longer
  the repr of the reason and the whole equation together ([next#445]).
- `Hypergraph.make_bijective`, and so `to_diagram` over `compact`, raise
  `AxiomError` (`NOT_FROBENIUS`) on a spider of three or more legs over a
  category with no spiders, where they raised `AttributeError`; the unused
  messages `MATRIX_TWO_DTYPES`, `HAS_NO_ATTRIBUTE` and
  `COMPLEX_TYPE_HAS_NO_ATTR` are gone ([next#445]).
- A delayed box keeps every attribute it was built with: a markov sample stays
  a sample, and so evaluates under a stream functor, and in frobenius
  `f.r.delay() == f.delay().r` ([next#445]).
- Rotating a ribbon twist, or a dual rail braid, twist, cup or cap, gives a box
  on the adjoints, so `.r`, `.l` and `to_ribbons().r` of a ribbon diagram are
  well-typed ([next#445]).
- `Diagram.naturality` raises `AxiomError` unless the layers next to the box
  are the braid it slides through, instead of silently deleting whatever box
  was there ([next#445]).
- A Markov (comarkov) functor into a category with native functions sends a
  `Function` (`Cofunction`) to one, so `Functor.id` is the identity on it
  ([next#445]).
- `to_ribbons` maps a hand-built `Trace`, `Head` or `Tail` to the trace, head
  or tail of its argument's dual rail, and a delayed box to the delay of its
  dual rail, instead of one opaque box ([next#445]).
- `Permutation`, `Function` and `Cofunction` take numpy integer entries, the
  identity included, like copies and merges do ([next#445]).
- `eval(repr(x)) == x` for `ribbon.DualRailCup` and `DualRailCap`, daggered or
  delayed ([next#445]).
- `Diagram.cup(i, i)` in ribbon and compact diagrams raises a `ValueError`
  instead of cupping the wrong wires ([next#445]).
- Docstrings in `symmetric`, `balanced` and `ribbon` match the code: the trace
  axioms of symmetric diagrams hold up to hypergraph, not on the nose, `Twist`
  documents `dom` and `is_dagger`, and `ribbon.Diagram.cup`, `trace` and
  `symmetric.Diagram.permutation` name their real parameters ([next#445]).
- `Swap(x @ y, z)` says a swap takes atomic types instead of reporting a
  permutation of length 2, and `Swap` with a non-swap permutation and
  `finset.Function` (so `markov.Function`) with an out-of-range or wrong-length
  list raise a `ValueError` that says what is wrong ([next#445]).
- A `biclosed` or `closed` functor into rigid, pivotal, pregroup or tensor
  diagrams evaluates the terms it meets instead of raising 'Expected a term',
  so `to_rigid` and categorial `to_pregroup` of a diagram with a term work
  again ([next#445]).
- A closed functor maps the unitype `U` as a generator, so untyped terms can be
  evaluated, drawn and turned into maps instead of recursing forever
  ([next#445]).
- `to_rigid` is the identity on rigid diagrams: it keeps winding numbers, cups
  and caps instead of dropping them ([next#445]).
- `to_closed` and `closed.TermBase.from_biclosed` keep the data of each
  constant ([next#445]).
- `eval(repr(c)) == c` for a biclosed or closed `Constant` with data, and for
  the terms built on one ([next#445]).
- An explicit `Curry(f, 0)` goes through biclosed and closed functors,
  `to_map`, closed `to_compact` and delayed `to_drawing` as its argument `f`,
  where it raised a bare `AssertionError` ([next#445]).
- Products and exponentials print their name only when it is first read, so
  nested `Tuple`s and exponentials build in linear time, and a thousand nested
  `Tuple`s no longer hit the recursion limit ([next#445]).
- `Hypergraph.to_graph` attaches each input and output to the spider it is
  wired to, so `==` sees where an adjoint boundary attaches
  (`f @ g @ Cap(x, x.r)` no longer equals `g @ f @ Cap(x, x.r)` as compact
  hypergraphs), `hash` no longer raises `KeyError` and
  `from_graph(to_graph(h))` gains no spider ([next#445]).
- Equal hypergraphs hash equal when their boxes are equal but print
  differently (`data=1` and `data=1.0`): the fast path of
  `Hypergraph.__hash__` hashes the boxes, not their `repr`, so a box with
  unhashable data makes its hypergraph unhashable, as it does its diagram
  ([next#445]).
- `frobenius.Diagram.unfuse` unfuses the spiders a `Cospan` holds, so
  `(Spider(1, 4, x) @ y).unfuse()` and `Diagram.spiders(1, 4, x @ y).unfuse()`
  have no point with more than three legs, as upstream ([next#445]).
- `Hypergraph.from_callable` restores its category's own `__call__` and no
  longer deletes it, so `Hypergraph[python.Function].from_callable` leaves
  `Function` callable and a `from_callable` nested in another works
  ([next#445]).
- `Hypergraph.__repr__` writes `offsets` when any is set, as `to_tree` does,
  so a planar hypergraph read back from its repr decodes without swaps
  ([next#445]).
- `Hypergraph.tensor` shifts each factor's offsets past the codomains of the
  factors before it, so `x @ s.to_hypergraph()` decodes in a category without
  swaps, like `(x @ s).to_hypergraph()` ([next#445]).
- `Hypergraph.permutation` moves each type of a list of compound types as a
  block, as `symmetric.Diagram.permutation` does, instead of raising or
  wiring it as if each type were one wire ([next#445]).
- `Hypergraph.simplify` tries each pair of boxes once, not every ordered
  pair, and its docstring gives its real cost, cubic per pass, instead of
  quadratic ([next#445]).
- A legacy pickled `frobenius.Spider` loads with its legs in the right order
  in its name and with its `typ` set, so its `repr` no longer raises
  ([next#445]).
- The docstring of `Hypergraph.is_monogamous` counts the wires correctly and
  says what each spider must satisfy ([next#445]).
- `Hypergraph` spiders with no port can take labels of any type: two of them
  with incomparable labels, e.g. `'a'` and `0`, no longer raise `TypeError`
  ([next#445]).
- `CMap.copy`, `merge`, `discard`, `noise` and `spiders` are the maps of the
  host category's own: `copy(x, 1)` is the identity, a composite type gets
  one box per atomic object, and Markov maps no longer gain identity boxes
  over round trips ([next#445]).
- `CMap.match` sends a pattern's straight wires only to the wires
  `CMap.beside` its image, so matching a box with a few wires beside it no
  longer takes time exponential in their number (about 35 s down to 0.2 s at
  five wires), with the same matches ([next#445]).
- A cup on two outputs of a state, e.g.
  `Box('s', Ty(), x @ x.r) >> Cup(x, x.r)`, decodes from its `CMap` with no
  swap ([next#445]).
- `group.Cyclic`, `Symmetric`, `Product` and `Wreath` compute each action
  once and return the same `Action` every time, so a wreath whose top is
  itself a wreath costs about as much as its factors (one multiply at nesting
  4 went from about 1 s to 0.3 ms). `Action` is a frozen dataclass, so the
  action a group shares cannot be changed under its other callers ([next#445]).
- `CMap.eval` on a map with no boxes (an identity, cup, cap or loop) uses its
  category's dtype, e.g. `tensor.Diagram[complex]`, instead of falling back
  to float, so it agrees with `Diagram.eval` ([next#445]).
- In rigid and pivotal maps, a cup wired between two outputs of one box reads
  them left to right, as `Hypergraph` does: rigid accepts the map of a cup on
  a box onto `x @ x.r` and refuses one onto `x.r @ x`, and pivotal decodes
  both ([next#445]).
- `tensor.Box` compares its winding number `z`, so on a self-dual `Dim` a
  rotated box `f.r` no longer equals or hashes like `f` ([next#445]).
- `tensor.Functor` evaluates `dtype=Expr` diagrams exactly and functorially:
  its boundary and loop identities are integers, not floats, so
  `F(f >> f) == F(f) >> F(f)` ([next#445]).
- `hopf.Representation.qdim` is the loop in `Intertwiner[H]`, twisted by the
  pivotal element, rather than `dim V`: 0, not 4, on Sweedler's regular module
  ([next#445]).
- `Matrix.transpose`, `conjugate`, `dagger`, `merge` and `round`, and
  `Tensor.transpose`, `.l`, `.r` and `round`, work under `backend('pytorch')`
  ([next#445]).
- `tensor.Bubble.grad` applies the chain rule on any boundary (states, effects,
  compound `Dim`s), where it used to raise `ValueError` ([next#445]).
- Equal `hopf.Algebra`s hash equal, so `Representation[H]` is one class per
  algebra up to equality and `Intertwiner` accepts a module over an equal
  algebra ([next#445]).
- `tensor.Diagram.to_tn` evaluates the spider with no legs to its dimension,
  the circle, as `eval` does, not to 1 ([next#445]).
- `Matrix.repeat`, and with it Boolean `Matrix.trace` and `Tensor.repeat`,
  takes ceil(log2 n) products instead of n(n+1)/2: milliseconds instead of
  seconds at n = 100 ([next#445]).
- `Matrix.is_close` gives its real `rtol` default (`1.e-8`), and
  `tensor.Diagram.jacobian` says it returns a `Sum` diagram whose `eval` is
  `Tensor.jacobian` ([next#445]).
- `Stream.delay` works on streams whose memory starts non-empty, e.g.
  `Stream.sequence(name, x, y, m)` and the tail of a feedback, instead of
  raising `AxiomError` ([next#445]).
- `feedback.Functor` sends a daggered `FollowedBy` to the dagger of its image,
  so even the identity functor now keeps its boundary ([next#445]).
- The `discopy.stream` docs check the associativity of composition for real: it
  holds as hypergraphs, i.e. up to the axioms of symmetric categories, not on
  the nose as they claimed ([next#445]).
- `feedback.Diagram.feedback` and `trace` raise `AxiomError` on a wrong `dom`
  or `cod` in the keyword form when the memory is not delayed, instead of
  silently using the diagram's own boundary ([next#445]).
- `kleisli.additive.unpack_value` and `kleisli.multiplicative.unpack_value`
  take the packed type, so a channel on a single wire passes a `Tagged` or
  `Row` value through whole instead of stripping, re-tagging or splatting it
  ([next#445]).
- Kleisli channels of different monads raise `TypeError` when composed with
  `>>` or tensored with `@`, instead of composing silently or failing only at
  call time ([next#445]).
- `stream.Ty.sequence('mem')` is one wire `mem0`, `mem1`, ... per step instead
  of splitting the name into its characters ([next#445]).
- `para.Closed.curry` raises `ValueError` ("Cannot split n atoms off dom") for
  `n < 0` or `n > len(dom)`, as `para.Compact.curry` and `para.Traced.trace`
  do, instead of currying into the parameter wires and failing with an
  `AxiomError` about an internal composite ([next#445]).
- optyx's `PercevalBackend` labels each outcome by the output modes alone, so a
  diagram with a `Select` or a non-unitary part no longer puts its amplitudes
  on the wrong outcomes once more than one outcome is non-zero ([next#445]).
- optyx's `QuimbBackend` with a hyperoptimiser keeps the result's axes in wire
  order, where it used to permute them once a result had eleven or more input
  or output wires ([next#445]).
- `optyx.classical.BitControlledPhaseShift` is controlled by its classical
  `mode` wires, where the photon number on the `qmode` it shifts used to drive
  the phase ([next#445]).
- optyx's `PermanentBackend` evaluates a sum of diagrams whose terms carry
  different numbers of photons, padding each term's amplitudes with zeros,
  where it used to add them by broadcasting or raise ([next#445]).
- `optyx.core.zx.ZBox` exports to PyZX as a `Z_BOX` vertex labelled with its
  amplitude, and `from_pyzx` reads that vertex back as a `ZBox`, where
  `to_pyzx` made it an X spider of phase twice the amplitude, so that
  `ZBox(1, 1, .5)` became a NOT gate ([next#445]).
- `optyx.core.path.Matrix` compares equal only when its creations, selections,
  normalisation and scalar agree too: matrices that evaluate differently used
  to compare equal, and matrices with different numbers of creations were
  compared by numpy broadcasting or raised `ValueError` ([next#445]).
- An `optyx.core.zw.ZBox` with no inputs keeps every amplitude of a finite
  list: its outputs have dimension `max(2, len(amplitudes))` instead of 2, so
  `ZBox(0, 1, [1, 2, 3]) >> Select(2)` is 3, as its transpose gives
  ([next#445]).
- `matrix.Matrix.permutation` and `Matrix.copy` hold integers again, so a
  `Matrix[Expr]`, and any symbolic optyx path matrix with a swap, creation or
  selection, composes instead of raising `TypeError`; optyx's
  `Permutation.to_path` and `Swap.to_path` return the dtype they are asked for
  ([next#445]).
- `optyx.core.diagram.Scalar(s).inflate(d)` is `Scalar(s)` rather than
  `s ** d`, and a `Sum` inflates term by term, so a core diagram holding a
  scalar or a sum keeps its amplitude when inflated ([next#445]).
- `optyx.core.zx.ZBox(0, 0, w)` evaluates to `1 + w`, the sum of its
  amplitudes, as pyzx and spider fusion give, where it used to be `1`
  ([next#445]).
- Evaluating a diagram no longer changes the `photon_preservation_behaviour` of
  the `optyx.core.control.BitControlledBox` boxes in it ([next#445]).
- `optyx.qubits.Circuit` converts discopy's `CRx`, `CU1` and controlled gates
  at any distance to the right unitary, converts `SWAP` and `Controlled(U1)`
  instead of raising `KeyError`, and raises `NotImplementedError` on a mixed
  scalar instead of squaring it ([next#445]).
- `optyx.channel.CQMap.inflate`, and with it `Observable`, puts each `qmode`'s
  inflated copies in the order of the inflated type, so an inflated `CQMap` on
  qmodes no longer evaluates to zero or to complex probabilities ([next#445]).
- `optyx.classical.Sub` subtracts the first number from the second, as its
  docstring says, where it computed the first minus the second ([next#445]).
- `grad` on an `optyx.channel` box that has free symbols and no gradient of its
  own (`qubits.Z`, `X`, `Scalar`, `photonic.BBS`, `Gate`, a `CQMap` or a
  feedback loop) raises `NotImplementedError` instead of recursing forever, and
  still gives zero for a variable the box does not depend on; the
  `free_symbols` of a `Channel` include those of its Kraus map and of a `CQMap`
  those of its density matrix, so a box built from a symbolic diagram raises
  too, where it gave a false zero ([next#445]).
- `subs` and `lambdify` substitute the parameter of optyx's `qubits.Scalar`,
  `photonic.Gate`, `PhotonLoss`, `PhaseShiftDR` and `classical.Z` and `X`,
  which report it in `free_symbols`: they used to leave the symbol in place,
  and their gradient was silently zero. A `Gate` with a symbolic matrix and no
  `data` is substituted too ([next#445]).
- `optyx.channel.Diagram.fix` warns that the result is truncated to `max_chi`
  only when its backend compresses: `DiscopyBackend` and a `QuimbBackend`
  without a compressed optimiser return the exact state without the false
  warning ([next#445]).
- The teleportation example of `optyx.qubits` is the standard circuit, a
  normalised Bell pair, a CNOT and a Hadamard on its control, and its doctest
  checks that it is the identity channel, where it used to be skipped with a
  note blaming the library ([next#445]).
- The docstrings of `optyx.photonic.ZMeasurementDR` and `XMeasurementDR` say
  what they measure, the Z or X spider of phase alpha, i.e. the X or Z basis at
  alpha = 0: the old text of `ZMeasurementDR` left out its `HadamardBS`
  ([next#445]).
- The docstring of `optyx.photonic.BBS` gives the matrix it computes, `i cos`
  on the diagonal and `sin` off it, where the old one had its columns swapped,
  and those of `TBS` and `MZI` say their matrices include their `global_phase`
  ([next#445]).
- `optyx.qubits.X(1, 1, .25).dual_rail()` is `BS` times `exp(-i pi / 4)`, and
  `X(1, 1, .75)`, also written `-.25`, is `BS.dagger()` times `exp(i pi / 4)`,
  where the old code returned the wrong beam splitter or raised
  `NotImplementedError` ([next#445]).
- `optyx.channel.Diagram.from_perceval` applies a `PostSelect` to the
  processor's modes, heralded ones included, as perceval does: a condition on a
  mode after a herald used to read the mode to its right ([next#445]).
- `Diagram.from_perceval` accepts a `PostSelect` that uses `!=`, which perceval
  accepts and prints back, instead of raising 'Unexpected operator'
  ([next#445]).
- `Diagram.from_perceval` creates photons only for input heralds
  (`p.in_heralds`) and selects them only for output heralds, so an INPUT-only
  or OUTPUT-only herald gives the same domain as perceval ([next#445]).
- Optyx reads a foliated diagram one box at a time: `Diagram.sample`, `dilate`,
  `get_kraus`, `explode_channel` and `BitControlledGate` no longer raise
  `ValueError` on a layer that holds several boxes ([next#445]).
- Mixed evaluation of a daggered or transposed pure box, e.g. `S.dagger()` or
  `U.r`, is the doubled pure evaluation, by `channel.Functor` and by
  `Circuit.eval(mixed=True, contractor=...)`, so circuits with a measurement
  give the right probabilities ([next#445]).
- `to_tk` emits a transposed `Y` with its sign, since `Y.r == -Y`: `CY.l` and
  `CY.r` go to tket as `CY` followed by `Z` on the control, so tket samples the
  same outcomes as `eval` ([next#445]).
- Rotating or conjugating a `Ket`, `Bra`, `Bits`, `Digits`, `Discard` or
  `MixedState` reverses its wires: `Ket(1, 0).r == Bra(0, 1)`,
  `Ket(1, 0).conjugate() == Ket(0, 1)` and
  `Discard(bit @ qubit).r == MixedState(qubit @ bit)` ([next#445]).
- `to_tk` translates `Measure(override_bits=True)` after classical
  post-processing correctly: it discards the old bits in post-processing and
  measures into fresh ones, where before the post-processing read the new value
  and a `Copy` before it raised `IndexError` ([next#445]).
- `Circuit.eval(backend=..., measure_all=True)` and `Circuit.get_counts`
  measure each open qubit into a fresh bit, so `eval` no longer raises
  `IndexError` and a circuit with a `Bra` no longer post-selects on the wrong
  qubit ([next#445]).
- `circuit2zx` maps `sqrt(x)` to the scalar of its root, conjugated for its
  dagger, so the images of `Circuit.cups`, `caps` and 0-input spiders are no
  longer off by sqrt(2) ([next#445]).
- `circuit2zx` maps `Rz(a)` and `Rx(a)` to their spiders times `exp(-i pi a)`,
  so the image of every rotation, and of a sum or gradient of them, equals the
  circuit exactly ([next#445]).
- `Scalar.grad` is the derivative of the scalar's evaluation in each mode
  (`2 Re(conj(s) s')` under mixed evaluation), and `Sqrt.grad` differentiates
  the root instead of the radicand ([next#445]).
- `eval(repr(x)) == x` now holds for `Ket`, `Bra`, `Copy`, `Match` and
  `MixedScalar` (delayed too), and for a `Scalar` with a custom name, so
  circuits that prepare, post-select, copy or match round-trip their repr
  ([next#445]).
- `Circuit.eval(*others, contractor=...)` evaluates every circuit it is given,
  so `Sum.eval(contractor=...)` returns the sum of its terms instead of one
  term's array summed along its first axis ([next#445]).
- `lambdify` on a parametrised quantum gate or scalar evaluates its phase in
  the current backend, whatever `modules` it is given, and passes its other
  keyword arguments to `sympy.lambdify`, so torch gradients flow through
  nonlinear phases and `jax.grad` works through them ([next#445]).
- `Circuit.measure` measures every open qubit when it evaluates as a channel,
  instead of discarding it, so `(Ket(0) >> H).measure(mixed=True)` is
  `[.5, .5]` and `((Ket(0) >> X) @ Bits(1)).measure()` is the joint
  distribution `[[0, 0], [0, 1]]` ([next#445]).
- A pure circuit `Bubble` evaluates under `mixed=True` as the doubling of its
  pure evaluation (single for a classical one), instead of raising
  `AttributeError` on `is_classical` ([next#445]).
- `to_pennylane` converts `U1` and `CCX` (and so every `Rydberg` ansatz)
  instead of raising `KeyError` ([next#445]).
- `Scalar(data, name=...)` and the other keyword forms of its constructor build
  the scalar instead of raising `TypeError` ([next#445]).
- `Circuit.measure` and `get_counts` without a backend accept a delayed circuit
  and agree with the undelayed one, instead of raising `AxiomError`; `to_tk`
  raises `NotImplementedError` on one, as on anything else it cannot translate
  ([next#445]).
- `Circuit.measure` and `init_and_discard` prepare a digit of any dimension in
  `Digits(0, dim=...)`, so a classical circuit on `Digit(4)` measures instead
  of raising `AxiomError` ([next#445]).
- `quantum.Measure`'s `destructive` and `Encode`'s `constructive` are
  documented the right way round, `Circuit.from_tk` says it adds logical swaps
  rather than SWAP gates, and `Controlled` says that a zero distance raises
  `ValueError` ([next#445]).
- Calling a `lambek.cfg.Tree` on arguments whose types do not tensor to its
  `dom` (all identities, an `Id` root, too many or too few arguments) raises
  `AxiomError`, where it used to return an ill-typed or truncated tree
  ([next#445]).
- `lambek.cfg.Algebra` maps `Id` and any tree with an `Id` branch to the
  identity of its codomain operad, where it used to raise `AttributeError`
  ([next#445]).
- `lambek.cfg.Id(x).to_diagram()` is `monoidal.Id(x)`, so the diagram of a
  tree with an identity branch has no spurious `Id(x)` box ([next#445]).
- `quantum.zx.Hypergraph.size` counts a phase-free spider with three or more
  ports and no box (e.g. a reduced `Z(1, 2)`), as PyZX does after its own
  `full_reduce`; only a bare wire, cup or cap counts as no spider ([next#445]).
- `lambek.categorial.tree2diagram(tree, dom=...)` gives `dom` to every word of
  the tree, not only to a tree that is a single word ([next#445]).
- `eval(repr(r)) == r` for a `lambek.thue.Rule` or `lambek.cfg.Rule` with an
  empty name, e.g. the root of `cfg.Tree.from_nltk` on an unlabelled tree
  ([next#445]).
- `lambek.categorial.FX` and `BX` name subterms that compose, `C << B` with
  `A >> B` and `B << C` with `B >> A`, where the pairs they documented raised
  `AxiomError` ([next#445]).
- `pregroup.Diagram.normal_form` passes `normalize` and its other params on to
  `rigid.Diagram.normal_form`, where it used to drop them on every input
  ([next#445]).
- The `quantum.contextuality` module docs say the gradient is constant on each
  context on the non-contextual polytope, not zero, and that the dual solution
  is not unique anywhere on it when the scenario has more than one context
  ([next#445]).
- `reservoir.Readout` compares by value: `eval(repr(r)) == r` (with `array` in
  scope), and two identical fits compare equal ([next#445]).
- `python.finset.Permutation` refuses a `Function` whose domain is not its
  codomain, so that `then` and `tensor` with a discard or a projection raise
  rather than return a permutation of the wrong size, and `Permutation.then`
  raises `AxiomError` on a `Function` that does not compose with it, as
  `Function.then` does ([next#445]).
- `Drawing.dagger` reflects a drawing with a bubble, a frame or a slot, e.g. an
  `Equation` of coloured terms, where it used to raise a bare `AssertionError`
  ([next#445]).
- The dagger of a drawing with two or more boxes has a graph of its own, not a
  frozen networkx view, so that `add_nodes`, `add_edges` and `add_box_corners`
  work on it ([next#445]).
- `draw(doctest=..., to_tikz=True)` compares the drawing against its `.tikz`
  and `.tikzstyles` baselines and raises when they differ, where it used to
  overwrite them ([next#445]).
- TikZ output with `use_tikzstyles=True` writes its `.tikzstyles` beside the
  `.tikz` file for any path, a `pathlib.Path`, a dotted folder or a name with
  no extension among them ([next#445]).
- An SVG drawn to a `BytesIO` or to an open file, text or binary, carries the
  dark-mode style, where it used to crash after Matplotlib had written it
  ([next#445]).
- `Drawing.bubble` takes a `dom` and a `cod` of plain types, e.g. symmetric,
  rigid, compact or frobenius ones, casting them with `to_drawing`: it used to
  leave nodes with no position when their length matched the inside's, so that
  drawing raised `KeyError` ([next#445]).
- `Drawing.__eq__` compares the edges of the plane graph, so that drawings with
  the same nodes and positions but different wiring are not equal ([next#445]).
- `python.additive.Function.braid` works on an instance as well as on the
  class, where it used to raise `TypeError` ([next#445]).
- `Function.no_type_checking` on a subclass of `python.function.Function`
  leaves the subclass as it found it, so that the switch on the base class
  still reaches it and nesting the two no longer turns its type checking off
  for good ([next#445]).
- The label of a box or a braket coloured `config.TRANSPARENT` is drawn black
  and turns white on a dark page, where it used to be drawn white, invisible on
  a light one ([next#445]).
- `Hypergraph.make_bijective`, `make_left_monogamous` and
  `make_right_monogamous` insert every box they need in one pass, where each
  rebuilt and re-validated the whole hypergraph once per box: a hypergraph
  with 128 spiders to fix goes from 1.1 s to 0.012 s, and one with more of
  them than the recursion limit allows no longer raises `RecursionError`
  ([next#445]).
- `Hypergraph.make_left_monogamous` reads the legs of each merge in port
  order, as `make_right_monogamous` already did, where it read them in the
  iteration order of a `set` of port indices, so the wires, `==` and `repr` of
  an affected hypergraph can change — the merge of a commutative monoid is
  symmetric, so what it evaluates to does not ([next#445]).
- `Hypergraph.make_monogamous` inserts every cup and cap it needs in one
  pass, where it rebuilt and re-validated the whole hypergraph once per pair
  of ports: a hypergraph with 128 transposes to bend goes from 4.8 s to
  0.060 s, and one with more pairs than the recursion limit allows no longer
  raises `RecursionError` ([next#471]).
- `Hypergraph.trace_backward_wires`, and so `make_causal` and `make_cocausal`,
  cuts its wires in a loop rather than one frame of recursion per cut, so a
  graph with a thousand of them no longer raises `RecursionError` and no
  longer holds every intermediate hypergraph alive at once. It is as fast as
  it was: four fifths of the time is `explicit_trace`, which this leaves
  alone ([next#471]).
- `python.Function.uncurry` takes `abc`'s `n`, splitting a nested exponential
  as every other closed category does, where `uncurry(0)` bound `0` to `left`
  and uncurried with its arguments swapped; `curry(0)` and `uncurry(0)` are
  the identity, and `uncurry(n)` raises `ValueError` when the exponent has
  more than `n` types ([next#477]).
- The TikZ backend spells a colour that matplotlib draws and xcolor does not
  know, e.g. `tab:blue`, `C0`, `0.5`, `navy` or an RGB tuple, by its RGB
  values, with or without `use_tikzstyles`, so its drawing compiles; it was
  written raw, which pdflatex rejects, and a tuple raised `TypeError`
  ([next#466]).
- A daggered bubble prints as the dagger of the bubble inside it,
  `(f).bubble()[::-1]`, where it printed the dagger on the args,
  `(f[::-1]).bubble()`: bubbling and daggering need not commute, so that
  string read back as the other value wherever a `setoid` counts `is_dagger`,
  e.g. `tensor.Bubble` ([next#467]).
- The Matplotlib backend draws a box, a spider, a ket or a bra coloured by an
  RGB list or a NumPy array, which matplotlib reads as a colour: it looked
  every colour up in `COLORS` and raised `TypeError` on an unhashable one.
  `Backend.resolve` and `Backend.is_transparent` look up and compare a colour
  only when it is a name, for both backends ([next#482]).
- `Diagram.tensor` drops a layer whose plumbing whiskers into the identity,
  e.g. a phase-free frobenius `Spider(1, 1, x)` tensored with a box: it kept
  the layer with no box, which did not serialise, foliate or draw
  ([next#488], [next#490]).

### Project

- `docs/export_notebooks.py --check` fails when a notebook in `KNOWN_BROKEN`
  executes cleanly, naming the notebook and its issue, so an exemption whose
  bug has been fixed cannot stay silently ([next#435]).
- Read the Docs embeds the notebooks the `build` workflow renders on `main`
  instead of linking to their sources, still running none itself: a
  `notebooks` job pushes them to the `rendered-notebooks` branch, whose
  tarball `docs/export_notebooks.py` downloads when `DISCOPY_RENDERED_NOTEBOOKS`
  names it, as `docs/conf.py` does on Read the Docs ([next#765]).

- `docs/notebooks/optyx/readme_example.md`, the old optyx README, is no longer
  run by CI: `UNEXECUTED` in `docs/export_notebooks.py` keeps it out of
  `--check` and the docs build, which give it a page linking to its source,
  still listed under "Optyx notebooks", and naming it runs it ([next#727]).

- `proptest/test_corpus.py` replays a committed corpus of terms written by hand
  or by a language model, `proptest/corpus/`, against the laws of the property
  matrix, deterministically and offline, with a first corpus for
  `symmetric.Diagram`: shapes the strategies draw rarely or never, e.g. boxes
  that share a name or carry `data`, bubbles and multi-wire feedback. A pilot
  on `symmetric`, `compact` and `Int` found no counterexample beyond those
  already declared ([next#707]).
- The `proptest` workflow runs every cell at `pr`'s twenty examples under
  `--hypothesis-seed=0` on `main` too, with one worker per vCPU, and no longer
  runs nightly: `explore`'s thousand examples per cell had cancelled every run
  of `main` at 30 minutes since the matrix grew past 2,900 cells, 4% of the
  way through ([next#702]).
- `build`'s `test` and `docs` jobs, the two that install Graphviz, run on
  `ubuntu-24.04`: `ubuntu-latest` resolved to two images inside one run and
  graphviz is not in the sources the Ubuntu 26.04 one ships, so a job asking
  for it passed or failed by the image it landed on. `.github/tests/workflows.py`
  keeps the pin ([next#692]).
- `test/drawing/vision.py::test_train_ocr_lowers_its_loss` seeds torch before it
  builds the `OCR` it trains: `train_ocr` seeds for its own shuffling, after a
  network it is given has drawn its weights, so the loss the training started
  from came from whatever ran before the test on its xdist worker and the ratio
  it asserts ranged 0.56 to 0.81 ([next#656]).
- `docs/export_notebooks.py` runs each notebook as the Python file
  `marimo convert` writes, not its Markdown: marimo runs that file as
  `__main__`, which a worker spawned by `multiprocessing`, e.g. by cotengra's
  optimizer, imports again, and a Markdown one failed it with a `SyntaxError`
  ([next#641]). `optyx/readme_example`, its one exemption, now runs past the
  pool and fails at `chi=1` on [next#442] instead, which it names ([next#641]).
- A push to `main` measures every Python of `build`'s matrix: with `fail-fast`
  off, one version failing in its setup leaves the other two running, so
  `Test notebooks` — which runs on a push to `main` and on no pull request —
  still runs on the versions that survived. The composite setup action gives
  each download 120 seconds, uv's default 30 having not been enough for the
  55 MiB `egglog` wheel ([next#639]).
- `build`'s Coverage step combines with `--debug=dataio`, naming each data file
  it merges, and fails with its own error when it merged fewer than two: the
  controller of `pytest -n auto` writes one and each worker one more, so the
  controller's alone measured no test and read as a 36% fail-under regression.
  `.github/tests/build_coverage.py` runs the step with and without the
  workers' files ([next#596]).
- The docs' reference API is syntax (with `testable` first), semantics (with
  `drawing` at its end), `neural`, quantum, optyx and lambek, and the notebooks
  are grouped by field: What is a diagram?, quantum, optyx, linguistics and
  machine learning. `api/testable.html` and `api/drawing.html` are gone: their
  modules are listed under syntax and semantics ([next#634]).
- The Read the Docs build fits its 15-minute limit: the sidebar shows the
  current page's branch alone, and Read the Docs links to each notebook's
  source rather than running it, as a pull request's build does: the hosted
  site no longer shows the notebooks' outputs ([next#633]).
- `proptest` groups a push to `main` by commit, as `build`, `benchmark`,
  `lean` and `paper` do, and a scheduled or dispatched run by its own run id:
  one group per ref keeps one running and one pending run, so a third merge
  cancelled the pending one before it ever reached a runner.
  `.github/tests/workflows.py` checks every one of the five ([next#591]).
- `benchmark/test_egraph.py` has the families `match`, the builder's matcher
  against the pure one on each trace, and `saturate`, `+` under
  associativity and commutativity on four to eight leaves on the builder,
  and on four and five by the pure rounds ([next#589]).
- `paper/`, the source of the tool paper in Typst: `paper/transpile.py` writes
  its LaTeX from the part of Typst it is written in, `paper/build.py` runs
  its listings and draws each figure with the Typst and the TikZ backends,
  `test/paper_build.py` checks both and the `paper` workflow uploads both
  PDFs ([next#577]).
- The sections of the tool paper on syntax, semantics and applications, with
  what the draft leaves open said in place and grouped in its last section;
  the tests that build the paper are marked `slow` ([next#581]).
- `build`'s `test` job has a 40-minute backstop instead of 20, above the
  9.7-20.3 minutes it runs in on `main` rather than inside it: a job over
  `timeout-minutes` reports `cancelled`, so the six jobs it cut over five
  runs of `main` in fifteen hours read as nothing having happened
  ([next#532]).
- The law `EGraph.building` is proved on the Lean model: for a valid
  e-graph whose nodes read spiders that are there and a history the Python
  accepts, the builder freezes into what the operations give in turn, the
  same nodes on the same spiders in the same classes, and each `add` gives
  the same outputs on both ([next#529]).
- `union` and `rebuild` keep the invariant of the builder of the Lean model,
  `rebuild` ends, and `merge` and `rebuild` on a builder are those of the
  e-graph it freezes into ([next#528]).
- The invariant of the builder of the Lean model, on the roots of its
  spiders, with the proofs that entering a node in the hash-cons, placing a
  node and a class joining another keep it ([next#527]).
- The Lean model in `lean/` has the `Builder`, method by method, with the
  proof that path halving ends on the root of a spider; the differential
  test compares what it freezes into with `History.build()`, on generated
  histories and on the 50 traces of the benchmark ([next#525]).
- The Lean model in `lean/` covers the pure `EGraph`: `merge` is reflexive,
  symmetric and transitive, `add` returns the same outputs when a
  deterministic box is added again, and `rebuild` ends on the least
  congruent equivalence containing the classes, hence idempotent and
  confluent; the differential test compares the fold of a history with
  `History.fold()` ([next#522]).
- `lean/`, a Lean 4 model of `egraph.partition` with the theorem that it
  sends each spider to the least spider related to it by pairs of spiders
  in range, and a differential test of the model against the Python
  ([next#521]).
- `lean/Premonoidal`, a Lean 4 model of the diagrams of `monoidal.Diagram`
  with one box per layer, with the theorems that they are a strict
  premonoidal category and that interchange holds for two boxes only when
  they are one and the same scalar, and a differential test of the model against the Python ([next#523]).
- `lean/Premonoidal/Functor.lean`, which proves that the diagrams of the
  Lean model are the free strict premonoidal category: generating objects
  and boxes sent into a strict premonoidal category extend to a strict
  premonoidal functor, and this functor is unique; the differential test compares it
  with `monoidal.Functor` into diagrams ([next#526]).
- `AGENTS.md`, `RULES.md` and `STYLE.md` for agents, and an LLM contribution
  needs its own handle and a human approval other than its prompter's
  ([#378], [#720]).
- Notebooks are marimo ([#404]), doc images are SVG drawing tests ([#419],
  [#470]), and `test/` mirrors `discopy/` ([#403]).
- `benchmark/` and `proptest/` suites, run on `main` and on pull requests
  labelled `benchmark` or `proptest` ([#346], [#459], [#658]).
- `pylint` fails on unused names and on a score below `fail-under` ([#768]).
- CodeRabbit reviews style, and a pull request is a draft while it has a
  `TODO.md` ([#485], [#708]).
- The notebook pages of the docs are titled by their first heading ([#825]).
- Skills for agents in `.claude/skills/`: `merge-main` with a `CHANGELOG.md`
  merge driver and a check of what `main` renamed, `next-checks`, `cubic-round`
  and `checkboxes` ([next#462]).
- Every pull request gets a preview of the docs from Read the Docs ([#824]).
- `fail-under` rises from 8.77 to 8.85 ([#443], [#639], [#767], [next#94],
  [next#121]), and pylint reads `@axiom` with no plugin ([#770], [#776],
  [next#1]).
- The `docs` extra installs torch and jax for the notebooks ([next#201]);
  a fork's docs link their own source and canonical URL.
- `no-todo-on-main.yml`'s guard says why it fails ([next#21]).
- `CONTRIBUTING.md`'s benchmark command runs the `zx` suite, which needs PyZX,
  and `test/pivotal.py` skips its sympy test instead of failing on it, so
  `--skip-extra` holds there too ([next#323], [next#350]).
- The tests keep the `--skip-extra` contract, those that could not fail can,
  `CONTRIBUTING.md` names `setuptools`, and `build.yml` drops credentials
  ([next#31]).
- Coverage measures with `sys.monitoring` on every Python, twice as fast
  as the C tracer on 3.12 and 3.13, and the docs job has 25 minutes, the
  API pages of `discopy.optyx` taking its build to about fifteen
  ([next#276]).
- Coverage's 98% gate reads `discopy/` alone, new tests bring `ehypergraph` to
  100%, and pytest imports by path, so `test/abc.py` is collected ([next#31]).
- CI runs the suite on one worker per core and the docs on every core, the
  notebooks, the tests marked `slow` and Python 3.12 and 3.13 on `main` only,
  and the property matrix on every pull request, whose laws the unit tests
  stop repeating ([next#460]).
- `ruff check` and `ty check` lint beside `pylint`, each failing on every rule
  `main` passes, the rules it breaks listed in `pyproject.toml` ([next#263]),
  and `E714` and `RUF022` leave that list ([next#438]).
- `stream.Ty.singleton` and `stream.Stream.singleton` pass the callee itself as
  `_later` instead of a lambda wrapping it, which takes two of the three
  `PLW0108` instances off `discopy/` before the rule graduates out of ruff's
  preview, the third being left with [next#443]. Equality still compares
  `_later` by identity, so those two now compare equal to a twin built the same
  way, where every other non-constant stream does not ([next#457]).
- `test_Diagram_permutation` and `test_Kauffman` patch class attributes through
  `monkeypatch`, so a failure no longer leaves them patched for the tests after
  it, and `test/balanced.py` defines `test_functor_twist_dagger` once
- Every push to `main` gets its own `build` and `benchmark` run, since a
  concurrency group per ref let a newly queued push cancel the pending one
  ([next#445]).
- The shared setup action runs setup-uv 10.2.0 and setup-python 7.0.0, the
  versions `benchmark.yml` runs, and Dependabot now scans `.github/actions/*`
  so they keep moving together ([next#445]).
- pylint's `fail-under` is raised from 9.09 to 9.33, main's score rounded
  down, so the score can no longer drop 0.25 without lint failing ([next#445]).
- The `test` extra includes `notebooks`, so `pip install -e '.[test]'` brings
  anywidget and the "Build without uv" recipe's `coverage run -m pytest` no
  longer stops at collection on `discopy/drawing/widget.py` ([next#445]).
- The benchmark commands in `CONTRIBUTING.md` and
  `benchmark/test_composition.py` create `benchmark-results/` first, so they
  run on a fresh clone ([next#445]).
- `test/readme.py` checks every relative link and anchor of the README, so a
  link to a deleted notebook or to a heading no section defines fails the suite
  ([next#445]).
- `pytest --skip-extra <file>` skips a module that needs an extra instead of
  failing at collection, for every module `--skip-extra` covers, not only
  `discopy.optyx` ([next#445]).
- `pytest --help` no longer says `--skip-extra` skips nothing once the extras
  are installed: the flag skips its fixed list whether or not they import
  ([next#445]).
- `benchmark/report.py`'s `NAME-results.md` writes medians with 3 significant
  figures, so microsecond-scale cases no longer read 0.0000 ([next#445]).
- `docs/export_notebooks.py` runs each notebook on the discopy of its own tree,
  so `--check` from a worktree no longer tests the editable install's code
  ([next#445]).
- `docs/export_notebooks.py` fails when any named notebook matches nothing,
  naming it, instead of silently checking only the names that match
  ([next#445]).
- The `shared` Hypothesis profile replays the example database of the
  repository `HYPOTHESIS_GITHUB_REPOSITORY` names, `discopy/discopy` unless
  set; CONTRIBUTING.md shows a local run setting it to `rel-int/discopy-next`,
  which replays the database this repo's `proptest` workflow uploads
  ([next#445]).
- The `docs` extra installs `discopy[optyx]` and the `notebooks` extra joblib,
  so with the `docs` group 13 of the 15 optyx notebooks render instead of
  falling back to link pages, the other two being `KNOWN_BROKEN`; the docs
  job's timeout rises to 45 minutes for them. The `dev` group installs
  egglog, so the 40 egglog checks of `test/ehypergraph.py` and its fixture
  run instead of skipping ([next#445]).
- `benchmark_comment.py` skips a pull request retargeted while its benchmark
  ran, with a `::notice::`, and exits 0, instead of failing the job as a run
  that does not belong to it, or, for a pull request from a fork, posting the
  comparison against its old base; the next run posts ([next#445]).
- `project.license` is the SPDX expression `BSD-3-Clause AND Apache-2.0`, and
  `project.license-files` lists `LICENSE`, `discopy/optyx/LICENSE` and
  `discopy/optyx/NOTICE`, replacing the TOML table setuptools deprecates: the
  built wheel and sdist carry `License-Expression` and all three
  `License-File`s ([next#445]).
- `benchmark/data/egraph-traces/` holds 50 e-graph traces of a program search
  on 1D-ARC, without values and with heads renamed: the test data of the
  e-graph builder benchmark ([next#500]).
- `benchmark/test_egraph.py` replays those traces through `egraph.Builder`
  and the bookkeeping of the search that grew them, the small ones through
  the pure `EGraph`, and times a rebuild and a freeze ([next#503]); what it
  measured against the targets it was given is in [next#504].

## [1.2.2] - 2025-12-19

See the [GitHub release](https://github.com/discopy/discopy/releases/tag/1.2.2).

## Older releases

See the [GitHub releases page](https://github.com/discopy/discopy/releases)
for the changelog of `1.2.1` and earlier.

[#306]: https://github.com/discopy/discopy/pull/306
[#311]: https://github.com/discopy/discopy/pull/311
[#312]: https://github.com/discopy/discopy/pull/312
[#322]: https://github.com/discopy/discopy/pull/322
[#324]: https://github.com/discopy/discopy/pull/324
[#326]: https://github.com/discopy/discopy/pull/326
[#329]: https://github.com/discopy/discopy/pull/329
[#330]: https://github.com/discopy/discopy/pull/330
[#331]: https://github.com/discopy/discopy/pull/331
[#332]: https://github.com/discopy/discopy/pull/332
[#338]: https://github.com/discopy/discopy/pull/338
[#341]: https://github.com/discopy/discopy/pull/341
[#346]: https://github.com/discopy/discopy/pull/346
[#351]: https://github.com/discopy/discopy/pull/351
[#353]: https://github.com/discopy/discopy/pull/353
[#354]: https://github.com/discopy/discopy/pull/354
[#355]: https://github.com/discopy/discopy/pull/355
[#357]: https://github.com/discopy/discopy/pull/357
[#358]: https://github.com/discopy/discopy/pull/358
[#360]: https://github.com/discopy/discopy/pull/360
[#362]: https://github.com/discopy/discopy/pull/362
[#363]: https://github.com/discopy/discopy/pull/363
[#364]: https://github.com/discopy/discopy/pull/364
[#365]: https://github.com/discopy/discopy/pull/365
[#366]: https://github.com/discopy/discopy/pull/366
[#369]: https://github.com/discopy/discopy/pull/369
[#378]: https://github.com/discopy/discopy/pull/378
[#379]: https://github.com/discopy/discopy/pull/379
[#387]: https://github.com/discopy/discopy/pull/387
[#393]: https://github.com/discopy/discopy/pull/393
[#400]: https://github.com/discopy/discopy/pull/400
[#402]: https://github.com/discopy/discopy/pull/402
[#403]: https://github.com/discopy/discopy/pull/403
[#404]: https://github.com/discopy/discopy/pull/404
[#405]: https://github.com/discopy/discopy/pull/405
[#408]: https://github.com/discopy/discopy/pull/408
[#415]: https://github.com/discopy/discopy/pull/415
[#419]: https://github.com/discopy/discopy/pull/419
[#420]: https://github.com/discopy/discopy/pull/420
[#431]: https://github.com/discopy/discopy/pull/431
[#438]: https://github.com/discopy/discopy/pull/438
[#439]: https://github.com/discopy/discopy/pull/439
[#440]: https://github.com/discopy/discopy/pull/440
[#442]: https://github.com/discopy/discopy/pull/442
[#443]: https://github.com/discopy/discopy/pull/443
[#445]: https://github.com/discopy/discopy/pull/445
[#448]: https://github.com/discopy/discopy/pull/448
[#457]: https://github.com/discopy/discopy/pull/457
[#459]: https://github.com/discopy/discopy/pull/459
[#466]: https://github.com/discopy/discopy/pull/466
[#467]: https://github.com/discopy/discopy/pull/467
[#469]: https://github.com/discopy/discopy/pull/469
[#470]: https://github.com/discopy/discopy/pull/470
[#472]: https://github.com/discopy/discopy/pull/472
[#484]: https://github.com/discopy/discopy/pull/484
[#485]: https://github.com/discopy/discopy/pull/485
[#489]: https://github.com/discopy/discopy/pull/489
[#494]: https://github.com/discopy/discopy/pull/494
[#514]: https://github.com/discopy/discopy/pull/514
[#519]: https://github.com/discopy/discopy/pull/519
[#526]: https://github.com/discopy/discopy/pull/526
[#529]: https://github.com/discopy/discopy/pull/529
[#532]: https://github.com/discopy/discopy/pull/532
[#533]: https://github.com/discopy/discopy/pull/533
[#535]: https://github.com/discopy/discopy/pull/535
[#538]: https://github.com/discopy/discopy/pull/538
[#539]: https://github.com/discopy/discopy/pull/539
[#546]: https://github.com/discopy/discopy/pull/546
[#559]: https://github.com/discopy/discopy/pull/559
[#561]: https://github.com/discopy/discopy/pull/561
[#564]: https://github.com/discopy/discopy/pull/564
[#566]: https://github.com/discopy/discopy/pull/566
[#575]: https://github.com/discopy/discopy/pull/575
[#578]: https://github.com/discopy/discopy/pull/578
[#584]: https://github.com/discopy/discopy/pull/584
[#586]: https://github.com/discopy/discopy/pull/586
[#587]: https://github.com/discopy/discopy/pull/587
[#588]: https://github.com/discopy/discopy/pull/588
[#590]: https://github.com/discopy/discopy/pull/590
[#594]: https://github.com/discopy/discopy/pull/594
[#595]: https://github.com/discopy/discopy/issues/595
[#603]: https://github.com/discopy/discopy/pull/603
[#606]: https://github.com/discopy/discopy/pull/606
[#614]: https://github.com/discopy/discopy/pull/614
[#618]: https://github.com/discopy/discopy/pull/618
[#622]: https://github.com/discopy/discopy/pull/622
[#623]: https://github.com/discopy/discopy/pull/623
[#625]: https://github.com/discopy/discopy/pull/625
[#626]: https://github.com/discopy/discopy/pull/626
[#629]: https://github.com/discopy/discopy/pull/629
[#637]: https://github.com/discopy/discopy/pull/637
[#639]: https://github.com/discopy/discopy/pull/639
[#644]: https://github.com/discopy/discopy/pull/644
[#646]: https://github.com/discopy/discopy/pull/646
[#652]: https://github.com/discopy/discopy/pull/652
[#658]: https://github.com/discopy/discopy/pull/658
[#664]: https://github.com/discopy/discopy/pull/664
[#677]: https://github.com/discopy/discopy/pull/677
[#683]: https://github.com/discopy/discopy/pull/683
[#688]: https://github.com/discopy/discopy/pull/688
[#690]: https://github.com/discopy/discopy/pull/690
[#692]: https://github.com/discopy/discopy/pull/692
[#693]: https://github.com/discopy/discopy/pull/693
[#699]: https://github.com/discopy/discopy/pull/699
[#701]: https://github.com/discopy/discopy/pull/701
[#702]: https://github.com/discopy/discopy/pull/702
[#708]: https://github.com/discopy/discopy/pull/708
[#719]: https://github.com/discopy/discopy/pull/719
[#720]: https://github.com/discopy/discopy/pull/720
[#725]: https://github.com/discopy/discopy/pull/725
[#727]: https://github.com/discopy/discopy/pull/727
[#731]: https://github.com/discopy/discopy/pull/731
[#732]: https://github.com/discopy/discopy/pull/732
[#733]: https://github.com/discopy/discopy/pull/733
[#735]: https://github.com/discopy/discopy/pull/735
[#736]: https://github.com/discopy/discopy/pull/736
[#739]: https://github.com/discopy/discopy/pull/739
[#743]: https://github.com/discopy/discopy/pull/743
[#744]: https://github.com/discopy/discopy/pull/744
[#747]: https://github.com/discopy/discopy/pull/747
[#749]: https://github.com/discopy/discopy/pull/749
[#754]: https://github.com/discopy/discopy/pull/754
[#760]: https://github.com/discopy/discopy/pull/760
[#761]: https://github.com/discopy/discopy/pull/761
[#763]: https://github.com/discopy/discopy/pull/763
[#767]: https://github.com/discopy/discopy/pull/767
[#768]: https://github.com/discopy/discopy/pull/768
[#770]: https://github.com/discopy/discopy/pull/770
[#773]: https://github.com/discopy/discopy/pull/773
[#775]: https://github.com/discopy/discopy/pull/775
[#776]: https://github.com/discopy/discopy/pull/776
[#780]: https://github.com/discopy/discopy/pull/780
[#794]: https://github.com/discopy/discopy/pull/794
[#795]: https://github.com/discopy/discopy/pull/795
[#812]: https://github.com/discopy/discopy/pull/812
[#824]: https://github.com/discopy/discopy/pull/824
[#825]: https://github.com/discopy/discopy/pull/825
[#829]: https://github.com/discopy/discopy/pull/829
[#830]: https://github.com/discopy/discopy/pull/830
[next#1]: https://github.com/rel-int/discopy-next/pull/1
[next#9]: https://github.com/rel-int/discopy-next/issues/9
[next#16]: https://github.com/rel-int/discopy-next/issues/16
[next#21]: https://github.com/rel-int/discopy-next/issues/21
[next#31]: https://github.com/rel-int/discopy-next/issues/31
[next#42]: https://github.com/rel-int/discopy-next/issues/42
[next#43]: https://github.com/rel-int/discopy-next/issues/43
[next#49]: https://github.com/rel-int/discopy-next/issues/49
[next#52]: https://github.com/rel-int/discopy-next/issues/52
[next#56]: https://github.com/rel-int/discopy-next/issues/56
[next#60]: https://github.com/rel-int/discopy-next/issues/60
[next#73]: https://github.com/rel-int/discopy-next/issues/73
[next#74]: https://github.com/rel-int/discopy-next/issues/74
[next#75]: https://github.com/rel-int/discopy-next/issues/75
[next#77]: https://github.com/rel-int/discopy-next/issues/77
[next#80]: https://github.com/rel-int/discopy-next/issues/80
[next#82]: https://github.com/rel-int/discopy-next/issues/82
[next#83]: https://github.com/rel-int/discopy-next/issues/83
[next#86]: https://github.com/rel-int/discopy-next/issues/86
[next#88]: https://github.com/rel-int/discopy-next/issues/88
[next#89]: https://github.com/rel-int/discopy-next/issues/89
[next#94]: https://github.com/rel-int/discopy-next/issues/94
[next#95]: https://github.com/rel-int/discopy-next/issues/95
[next#96]: https://github.com/rel-int/discopy-next/issues/96
[next#97]: https://github.com/rel-int/discopy-next/issues/97
[next#99]: https://github.com/rel-int/discopy-next/issues/99
[next#101]: https://github.com/rel-int/discopy-next/issues/101
[next#105]: https://github.com/rel-int/discopy-next/issues/105
[next#106]: https://github.com/rel-int/discopy-next/issues/106
[next#108]: https://github.com/rel-int/discopy-next/issues/108
[next#112]: https://github.com/rel-int/discopy-next/issues/112
[next#113]: https://github.com/rel-int/discopy-next/issues/113
[next#114]: https://github.com/rel-int/discopy-next/issues/114
[next#115]: https://github.com/rel-int/discopy-next/issues/115
[next#116]: https://github.com/rel-int/discopy-next/issues/116
[next#118]: https://github.com/rel-int/discopy-next/issues/118
[next#119]: https://github.com/rel-int/discopy-next/issues/119
[next#121]: https://github.com/rel-int/discopy-next/issues/121
[next#124]: https://github.com/rel-int/discopy-next/issues/124
[next#125]: https://github.com/rel-int/discopy-next/issues/125
[next#128]: https://github.com/rel-int/discopy-next/issues/128
[next#129]: https://github.com/rel-int/discopy-next/issues/129
[next#130]: https://github.com/rel-int/discopy-next/issues/130
[next#133]: https://github.com/rel-int/discopy-next/issues/133
[next#134]: https://github.com/rel-int/discopy-next/issues/134
[next#139]: https://github.com/rel-int/discopy-next/issues/139
[next#140]: https://github.com/rel-int/discopy-next/issues/140
[next#142]: https://github.com/rel-int/discopy-next/issues/142
[next#145]: https://github.com/rel-int/discopy-next/issues/145
[next#147]: https://github.com/rel-int/discopy-next/issues/147
[next#149]: https://github.com/rel-int/discopy-next/issues/149
[next#8]: https://github.com/rel-int/discopy-next/issues/8
[next#156]: https://github.com/rel-int/discopy-next/issues/156
[next#161]: https://github.com/rel-int/discopy-next/issues/161
[next#162]: https://github.com/rel-int/discopy-next/issues/162
[next#163]: https://github.com/rel-int/discopy-next/issues/163
[next#164]: https://github.com/rel-int/discopy-next/issues/164
[next#167]: https://github.com/rel-int/discopy-next/issues/167
[next#168]: https://github.com/rel-int/discopy-next/issues/168
[next#169]: https://github.com/rel-int/discopy-next/issues/169
[next#175]: https://github.com/rel-int/discopy-next/issues/175
[next#176]: https://github.com/rel-int/discopy-next/issues/176
[next#177]: https://github.com/rel-int/discopy-next/issues/177
[next#187]: https://github.com/rel-int/discopy-next/issues/187
[next#201]: https://github.com/rel-int/discopy-next/issues/201
[next#214]: https://github.com/rel-int/discopy-next/pull/214
[next#216]: https://github.com/rel-int/discopy-next/issues/216
[next#225]: https://github.com/rel-int/discopy-next/issues/225
[next#236]: https://github.com/rel-int/discopy-next/issues/236
[next#249]: https://github.com/rel-int/discopy-next/issues/249
[next#250]: https://github.com/rel-int/discopy-next/issues/250
[next#252]: https://github.com/rel-int/discopy-next/issues/252
[next#254]: https://github.com/rel-int/discopy-next/issues/254
[next#257]: https://github.com/rel-int/discopy-next/issues/257
[next#258]: https://github.com/rel-int/discopy-next/issues/258
[next#260]: https://github.com/rel-int/discopy-next/issues/260
[next#263]: https://github.com/rel-int/discopy-next/pull/263
[next#276]: https://github.com/rel-int/discopy-next/pull/276
[next#278]: https://github.com/rel-int/discopy-next/issues/278
[next#283]: https://github.com/rel-int/discopy-next/pull/283
[next#286]: https://github.com/rel-int/discopy-next/issues/286
[next#289]: https://github.com/rel-int/discopy-next/issues/289
[next#290]: https://github.com/rel-int/discopy-next/issues/290
[next#291]: https://github.com/rel-int/discopy-next/issues/291
[next#292]: https://github.com/rel-int/discopy-next/issues/292
[next#293]: https://github.com/rel-int/discopy-next/issues/293
[next#294]: https://github.com/rel-int/discopy-next/issues/294
[next#295]: https://github.com/rel-int/discopy-next/issues/295
[next#296]: https://github.com/rel-int/discopy-next/issues/296
[next#297]: https://github.com/rel-int/discopy-next/issues/297
[next#298]: https://github.com/rel-int/discopy-next/issues/298
[next#299]: https://github.com/rel-int/discopy-next/issues/299
[next#300]: https://github.com/rel-int/discopy-next/issues/300
[next#301]: https://github.com/rel-int/discopy-next/issues/301
[next#302]: https://github.com/rel-int/discopy-next/pull/302
[next#310]: https://github.com/rel-int/discopy-next/pull/310
[next#313]: https://github.com/rel-int/discopy-next/issues/313
[next#314]: https://github.com/rel-int/discopy-next/issues/314
[next#316]: https://github.com/rel-int/discopy-next/pull/316
[next#320]: https://github.com/rel-int/discopy-next/pull/320
[next#323]: https://github.com/rel-int/discopy-next/issues/323
[next#349]: https://github.com/rel-int/discopy-next/issues/349
[next#350]: https://github.com/rel-int/discopy-next/issues/350
[next#351]: https://github.com/rel-int/discopy-next/issues/351
[next#359]: https://github.com/rel-int/discopy-next/issues/359
[next#375]: https://github.com/rel-int/discopy-next/pull/375
[next#376]: https://github.com/rel-int/discopy-next/issues/376
[next#377]: https://github.com/rel-int/discopy-next/issues/377
[next#382]: https://github.com/rel-int/discopy-next/issues/382
[next#386]: https://github.com/rel-int/discopy-next/issues/386
[next#387]: https://github.com/rel-int/discopy-next/issues/387
[next#388]: https://github.com/rel-int/discopy-next/issues/388
[next#399]: https://github.com/rel-int/discopy-next/issues/399
[next#229]: https://github.com/rel-int/discopy-next/issues/229
[next#435]: https://github.com/rel-int/discopy-next/issues/435
[next#247]: https://github.com/rel-int/discopy-next/issues/247
[next#251]: https://github.com/rel-int/discopy-next/issues/251
[next#421]: https://github.com/rel-int/discopy-next/issues/421
[next#422]: https://github.com/rel-int/discopy-next/issues/422
[next#426]: https://github.com/rel-int/discopy-next/issues/426
[next#411]: https://github.com/rel-int/discopy-next/pull/411
[next#414]: https://github.com/rel-int/discopy-next/issues/414
[next#438]: https://github.com/rel-int/discopy-next/issues/438
[next#442]: https://github.com/rel-int/discopy-next/issues/442
[next#443]: https://github.com/rel-int/discopy-next/issues/443
[next#457]: https://github.com/rel-int/discopy-next/issues/457
[next#458]: https://github.com/rel-int/discopy-next/pull/458
[next#459]: https://github.com/rel-int/discopy-next/pull/459
[next#445]: https://github.com/rel-int/discopy-next/issues/445
[next#460]: https://github.com/rel-int/discopy-next/pull/460
[next#462]: https://github.com/rel-int/discopy-next/pull/462
[next#463]: https://github.com/rel-int/discopy-next/issues/463
[next#466]: https://github.com/rel-int/discopy-next/issues/466
[next#467]: https://github.com/rel-int/discopy-next/issues/467
[next#471]: https://github.com/rel-int/discopy-next/issues/471
[next#468]: https://github.com/rel-int/discopy-next/issues/468
[next#472]: https://github.com/rel-int/discopy-next/issues/472
[next#477]: https://github.com/rel-int/discopy-next/issues/477
[next#482]: https://github.com/rel-int/discopy-next/issues/482
[next#485]: https://github.com/rel-int/discopy-next/issues/485
[next#488]: https://github.com/rel-int/discopy-next/issues/488
[next#489]: https://github.com/rel-int/discopy-next/issues/489
[next#490]: https://github.com/rel-int/discopy-next/issues/490
[next#494]: https://github.com/rel-int/discopy-next/pull/494
[next#495]: https://github.com/rel-int/discopy-next/pull/495
[next#496]: https://github.com/rel-int/discopy-next/pull/496
[next#498]: https://github.com/rel-int/discopy-next/pull/498
[next#500]: https://github.com/rel-int/discopy-next/pull/500
[next#501]: https://github.com/rel-int/discopy-next/pull/501
[next#502]: https://github.com/rel-int/discopy-next/pull/502
[next#503]: https://github.com/rel-int/discopy-next/pull/503
[next#504]: https://github.com/rel-int/discopy-next/issues/504
[next#505]: https://github.com/rel-int/discopy-next/pull/505
[next#506]: https://github.com/rel-int/discopy-next/issues/506
[next#507]: https://github.com/rel-int/discopy-next/pull/507
[next#508]: https://github.com/rel-int/discopy-next/pull/508
[next#510]: https://github.com/rel-int/discopy-next/pull/510
[next#511]: https://github.com/rel-int/discopy-next/pull/511
[next#515]: https://github.com/rel-int/discopy-next/pull/515
[next#516]: https://github.com/rel-int/discopy-next/issues/516
[next#517]: https://github.com/rel-int/discopy-next/pull/517
[next#518]: https://github.com/rel-int/discopy-next/pull/518
[next#519]: https://github.com/rel-int/discopy-next/pull/519
[next#520]: https://github.com/rel-int/discopy-next/pull/520
[next#521]: https://github.com/rel-int/discopy-next/pull/521
[next#522]: https://github.com/rel-int/discopy-next/pull/522
[next#523]: https://github.com/rel-int/discopy-next/pull/523
[next#525]: https://github.com/rel-int/discopy-next/pull/525
[next#526]: https://github.com/rel-int/discopy-next/pull/526
[next#527]: https://github.com/rel-int/discopy-next/pull/527
[next#528]: https://github.com/rel-int/discopy-next/pull/528
[next#529]: https://github.com/rel-int/discopy-next/pull/529
[next#531]: https://github.com/rel-int/discopy-next/pull/531
[next#532]: https://github.com/rel-int/discopy-next/pull/532
[next#533]: https://github.com/rel-int/discopy-next/issues/533
[next#534]: https://github.com/rel-int/discopy-next/pull/534
[next#535]: https://github.com/rel-int/discopy-next/pull/535
[next#539]: https://github.com/rel-int/discopy-next/pull/539
[next#540]: https://github.com/rel-int/discopy-next/pull/540
[next#541]: https://github.com/rel-int/discopy-next/issues/541
[next#542]: https://github.com/rel-int/discopy-next/issues/542
[next#545]: https://github.com/rel-int/discopy-next/pull/545
[next#549]: https://github.com/rel-int/discopy-next/pull/549
[next#550]: https://github.com/rel-int/discopy-next/pull/550
[next#554]: https://github.com/rel-int/discopy-next/pull/554
[next#556]: https://github.com/rel-int/discopy-next/pull/556
[next#557]: https://github.com/rel-int/discopy-next/pull/557
[next#558]: https://github.com/rel-int/discopy-next/pull/558
[next#565]: https://github.com/rel-int/discopy-next/pull/565
[next#566]: https://github.com/rel-int/discopy-next/pull/566
[next#567]: https://github.com/rel-int/discopy-next/pull/567
[next#568]: https://github.com/rel-int/discopy-next/pull/568
[next#569]: https://github.com/rel-int/discopy-next/pull/569
[next#570]: https://github.com/rel-int/discopy-next/pull/570
[next#571]: https://github.com/rel-int/discopy-next/pull/571
[next#573]: https://github.com/rel-int/discopy-next/pull/573
[next#575]: https://github.com/rel-int/discopy-next/pull/575
[next#577]: https://github.com/rel-int/discopy-next/pull/577
[next#578]: https://github.com/rel-int/discopy-next/pull/578
[next#579]: https://github.com/rel-int/discopy-next/issues/579
[next#580]: https://github.com/rel-int/discopy-next/pull/580
[next#581]: https://github.com/rel-int/discopy-next/pull/581
[next#582]: https://github.com/rel-int/discopy-next/pull/582
[next#583]: https://github.com/rel-int/discopy-next/pull/583
[next#585]: https://github.com/rel-int/discopy-next/pull/585
[next#586]: https://github.com/rel-int/discopy-next/pull/586
[next#587]: https://github.com/rel-int/discopy-next/pull/587
[next#589]: https://github.com/rel-int/discopy-next/pull/589
[next#591]: https://github.com/rel-int/discopy-next/pull/591
[next#596]: https://github.com/rel-int/discopy-next/issues/596
[next#598]: https://github.com/rel-int/discopy-next/pull/598
[next#600]: https://github.com/rel-int/discopy-next/issues/600
[next#601]: https://github.com/rel-int/discopy-next/pull/601
[next#602]: https://github.com/rel-int/discopy-next/pull/602
[next#603]: https://github.com/rel-int/discopy-next/pull/603
[next#604]: https://github.com/rel-int/discopy-next/pull/604
[next#605]: https://github.com/rel-int/discopy-next/pull/605
[next#609]: https://github.com/rel-int/discopy-next/pull/609
[next#616]: https://github.com/rel-int/discopy-next/pull/616
[next#619]: https://github.com/rel-int/discopy-next/pull/619
[next#622]: https://github.com/rel-int/discopy-next/pull/622
[next#623]: https://github.com/rel-int/discopy-next/pull/623
[next#627]: https://github.com/rel-int/discopy-next/pull/627
[next#629]: https://github.com/rel-int/discopy-next/pull/629
[next#630]: https://github.com/rel-int/discopy-next/pull/630
[next#631]: https://github.com/rel-int/discopy-next/pull/631
[next#632]: https://github.com/rel-int/discopy-next/issues/632
[next#633]: https://github.com/rel-int/discopy-next/pull/633
[next#634]: https://github.com/rel-int/discopy-next/pull/634
[next#637]: https://github.com/rel-int/discopy-next/pull/637
[next#639]: https://github.com/rel-int/discopy-next/pull/639
[next#640]: https://github.com/rel-int/discopy-next/pull/640
[next#641]: https://github.com/rel-int/discopy-next/pull/641
[next#642]: https://github.com/rel-int/discopy-next/pull/642
[next#643]: https://github.com/rel-int/discopy-next/pull/643
[next#644]: https://github.com/rel-int/discopy-next/pull/644
[next#645]: https://github.com/rel-int/discopy-next/pull/645
[next#646]: https://github.com/rel-int/discopy-next/pull/646
[next#648]: https://github.com/rel-int/discopy-next/pull/648
[next#654]: https://github.com/rel-int/discopy-next/pull/654
[next#656]: https://github.com/rel-int/discopy-next/pull/656
[next#658]: https://github.com/rel-int/discopy-next/pull/658
[next#665]: https://github.com/rel-int/discopy-next/pull/665
[next#667]: https://github.com/rel-int/discopy-next/pull/667
[next#668]: https://github.com/rel-int/discopy-next/pull/668
[next#671]: https://github.com/rel-int/discopy-next/pull/671
[next#672]: https://github.com/rel-int/discopy-next/pull/672
[next#674]: https://github.com/rel-int/discopy-next/pull/674
[next#675]: https://github.com/rel-int/discopy-next/pull/675
[next#676]: https://github.com/rel-int/discopy-next/issues/676
[next#681]: https://github.com/rel-int/discopy-next/pull/681
[next#686]: https://github.com/rel-int/discopy-next/pull/686
[next#691]: https://github.com/rel-int/discopy-next/pull/691
[next#692]: https://github.com/rel-int/discopy-next/pull/692
[next#693]: https://github.com/rel-int/discopy-next/pull/693
[next#694]: https://github.com/rel-int/discopy-next/pull/694
[next#698]: https://github.com/rel-int/discopy-next/pull/698
[next#699]: https://github.com/rel-int/discopy-next/pull/699
[next#722]: https://github.com/rel-int/discopy-next/issues/722
[next#701]: https://github.com/rel-int/discopy-next/issues/701
[next#702]: https://github.com/rel-int/discopy-next/pull/702
[next#723]: https://github.com/rel-int/discopy-next/pull/723
[next#705]: https://github.com/rel-int/discopy-next/pull/705
[next#707]: https://github.com/rel-int/discopy-next/pull/707
[next#708]: https://github.com/rel-int/discopy-next/pull/708
[next#709]: https://github.com/rel-int/discopy-next/pull/709
[next#713]: https://github.com/rel-int/discopy-next/pull/713
[next#714]: https://github.com/rel-int/discopy-next/pull/714
[next#715]: https://github.com/rel-int/discopy-next/pull/715
[next#718]: https://github.com/rel-int/discopy-next/issues/718
[next#721]: https://github.com/rel-int/discopy-next/pull/721
[next#725]: https://github.com/rel-int/discopy-next/pull/725
[next#739]: https://github.com/rel-int/discopy-next/pull/739
[next#742]: https://github.com/rel-int/discopy-next/pull/742
[next#745]: https://github.com/rel-int/discopy-next/pull/745
[next#748]: https://github.com/rel-int/discopy-next/pull/748
[next#762]: https://github.com/rel-int/discopy-next/pull/762
[next#765]: https://github.com/rel-int/discopy-next/pull/765
[next#726]: https://github.com/rel-int/discopy-next/pull/726
[next#727]: https://github.com/rel-int/discopy-next/pull/727
[next#728]: https://github.com/rel-int/discopy-next/pull/728
[next#729]: https://github.com/rel-int/discopy-next/pull/729
[next#703]: https://github.com/rel-int/discopy-next/issues/703
[next#730]: https://github.com/rel-int/discopy-next/pull/730
[next#731]: https://github.com/rel-int/discopy-next/issues/731
[next#732]: https://github.com/rel-int/discopy-next/pull/732
[next#733]: https://github.com/rel-int/discopy-next/pull/733
[next#735]: https://github.com/rel-int/discopy-next/pull/735
[next#736]: https://github.com/rel-int/discopy-next/pull/736
[next#746]: https://github.com/rel-int/discopy-next/pull/746
[next#764]: https://github.com/rel-int/discopy-next/pull/764
[optyx#16]: https://github.com/rel-int/optyx/pull/16
[optyx#29]: https://github.com/rel-int/optyx/pull/29
[optyx#44]: https://github.com/rel-int/optyx/pull/44
[optyx#56]: https://github.com/rel-int/optyx/pull/56
[optyx#67]: https://github.com/rel-int/optyx/pull/67
[optyx#76]: https://github.com/rel-int/optyx/pull/76
[optyx#82]: https://github.com/rel-int/optyx/pull/82
[optyx#84]: https://github.com/rel-int/optyx/pull/84
[optyx#87]: https://github.com/rel-int/optyx/pull/87
[optyx#136]: https://github.com/rel-int/optyx/pull/136
[lambek#2]: https://github.com/rel-int/lambek/pull/2
[lambek#8]: https://github.com/rel-int/lambek/pull/8
[lambek#12]: https://github.com/rel-int/lambek/pull/12
[Recursive_GNNs#1]: https://github.com/rel-int/Recursive_GNNs/issues/1
