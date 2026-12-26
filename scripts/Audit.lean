module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Hubert1985/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, but not the
-- Challenge, which holds a copy of the paper's definitions under the library's names, and every
-- module of the libraries that this repository requires. Generate the lines with
--   { find Hubert1985 -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in NetworkScience NetSciCommunityDetection; do
--       (cd .lake/packages/$p && find $p -name '*.lean' && ls $p.lean); done; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all Hubert1985.Basic.Combinatorics.FiberCount
import all Hubert1985.Basic.GroupTheory.PermExpect
import all Hubert1985.Basic.Probability.UniformOn
import all Hubert1985.Basic.Statistics.LeastSquares
import all Hubert1985.Defs
import all Hubert1985.External.FowlkesMallows1983.Moments
import all Hubert1985.External.HubertGolledgeCostanzoGale1985.Expectation
import all Hubert1985.MatrixComparison.ChiSquare
import all Hubert1985.MatrixComparison.CrossProduct
import all Hubert1985.MatrixComparison.Normalization
import all Hubert1985.MatrixComparison.Regression
import all Hubert1985.ObjectTriples.Counts
import all Hubert1985.ObjectTriples.Normalization
import all Hubert1985.RandIndex.Chance
import all Hubert1985.RandIndex.MoreyAgresti
import all Hubert1985.RandIndex.NullModel
import all Hubert1985.RandIndex.PairTypes
import all Hubert1985.RandIndex.Probability
import all Hubert1985.RandIndex.RawIndices
import all Hubert1985.Solution
import all NetSciCommunityDetection
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `scripts/route_check.py` compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Fowlkes, Mallows 1983, the generalized hypergeometric law",
      ``External.FowlkesMallows1983.hypergeometric_law),
   ("Fowlkes, Mallows 1983, the margins",
      ``External.FowlkesMallows1983.margins),
   ("Fowlkes, Mallows 1983, the factorial moments of the cells",
      ``External.FowlkesMallows1983.factorial_moment),
   ("Fowlkes, Mallows 1983, the mean of T",
      ``External.FowlkesMallows1983.mean_T),
   ("Hubert et al. 1985, the mean of the triple index",
      ``External.HubertGolledgeCostanzoGale1985.expect_tripleProduct)]

/-- The paper's claims and the results that it cites, in the order of the paper. The paper numbers
its equations and its tables only; the labels of the other claims are those of
`docs/Hubert1985/paper_routes.tsv`. -/
meta def paperResults : List (String × Name) :=
  [("fm1983:law", ``External.FowlkesMallows1983.hypergeometric_law),
   ("fm1983:law", ``External.FowlkesMallows1983.margins),
   ("fm1983:moments", ``External.FowlkesMallows1983.factorial_moment),
   ("fm1983:moments", ``External.FowlkesMallows1983.mean_T),
   ("hgcg1985:mean", ``External.HubertGolledgeCostanzoGale1985.expect_tripleProduct),
   ("table1", ``Hubert1985.table1_row),
   ("table1", ``Hubert1985.table1_column),
   ("table1", ``Hubert1985.table1_total),
   ("table1", ``Hubert1985.existsUnique_classes),
   ("sec2-types", ``Hubert1985.agreements_add_disagreements),
   ("sec2-types", ``Hubert1985.sum_types),
   ("table2", ``Hubert1985.table2_typeI),
   ("table2", ``Hubert1985.table2_typeII),
   ("table2", ``Hubert1985.table2_typeIII),
   ("table2", ``Hubert1985.table2_typeIV),
   ("table2", ``Hubert1985.table2_disagreements),
   ("eq1", ``Hubert1985.equation1),
   ("eq1", ``Hubert1985.equation1_choose),
   ("sec2-linear", ``Hubert1985.table2_linear),
   ("sec2-linear", ``Hubert1985.table2_linear_each_other),
   ("sec2-prob", ``Hubert1985.rand_eq_probability),
   ("sec2-prob", ``Hubert1985.disagreement_eq_probability),
   ("sec2-prob", ``Hubert1985.difference_eq_probability),
   ("sec2-wallace", ``Hubert1985.wallace_eq_probability),
   ("sec2-wallace", ``Hubert1985.wallace_eq_probability'),
   ("sec2-fm", ``Hubert1985.fowlkesMallows_eq_geometric_mean),
   ("sec2-uncorrected", ``Hubert1985.rawIndex_not_corrected),
   ("sec2-bounds", ``Hubert1985.rand_mem_Icc),
   ("sec2-bounds", ``Hubert1985.disagreement_mem_Icc),
   ("sec2-bounds", ``Hubert1985.difference_mem_Icc),
   ("sec2-bounds", ``Hubert1985.wallace_mem_Icc),
   ("sec2-bounds", ``Hubert1985.wallace_mem_Icc'),
   ("sec2-bounds", ``Hubert1985.fowlkesMallows_mem_Icc),
   ("sec2-bounds", ``Hubert1985.rand_lt_one),
   ("eq2", ``Hubert1985.equation2),
   ("cell-mean", ``Hubert1985.cell_mean),
   ("eq2-cell", ``Hubert1985.equation2_cell),
   ("eq3", ``Hubert1985.equation3),
   ("eq4", ``Hubert1985.corrected_le_one),
   ("eq4", ``Hubert1985.corrected_eq_one_iff),
   ("eq4", ``Hubert1985.corrected_eq_zero_iff),
   ("eq4", ``Hubert1985.nullMean_corrected),
   ("eq5", ``Hubert1985.equation5),
   ("eq5", ``Hubert1985.adjustedRand_eq_corrected),
   ("eq5", ``Hubert1985.expected_lt_mean_iff),
   ("eq5", ``Hubert1985.adjustedRand_le_one),
   ("eq5", ``Hubert1985.nullMean_adjustedRand),
   ("eq4-invariant", ``Hubert1985.corrected_linear),
   ("eq4-invariant", ``Hubert1985.corrected_table2),
   ("eq4-reversed", ``Hubert1985.corrected_disagreements),
   ("eq4-reversed", ``Hubert1985.corrected_typeIII),
   ("eq4-reversed", ``Hubert1985.corrected_typeIV),
   ("eq4-reversed", ``Hubert1985.table3_typeIII_typeIV),
   ("sec2.1-bounds", ``Hubert1985.withinBoth_le_mean),
   ("sec2.1-bounds", ``Hubert1985.withinBoth_le_min),
   ("sec2.1-bounds", ``Hubert1985.min_within_le_mean),
   ("sec2.1-bounds", ``Hubert1985.min_within_lt_mean_iff),
   ("sec2.1-bounds", ``Hubert1985.withinBoth_le_sqrt),
   ("sec2.1-wallace", ``Hubert1985.corrected_wallace),
   ("sec2.1-wallace", ``Hubert1985.corrected_wallace'),
   ("sec2.1-fm", ``Hubert1985.geometric_mean_corrected_wallace),
   ("sec2.1-fm", ``Hubert1985.withinBoth_le_geometric_bound),
   ("sec2.1-fm", ``Hubert1985.geometric_mean_eq_corrected),
   ("sec2.1-fm", ``Hubert1985.corrected_fowlkesMallows),
   ("eq6", ``Hubert1985.equation6),
   ("eq7", ``Hubert1985.equation7),
   ("eq7-eq6", ``Hubert1985.equation7_sub_equation6),
   ("eq7-eq6", ``Hubert1985.equation6_le_equation7),
   ("eq7-eq6", ``Hubert1985.equation6_lt_equation7_iff),
   ("eq7-eq6", ``Hubert1985.equation7_sub_equation6_singletons),
   ("underadjustment", ``Hubert1985.nullMean_rand_sub_moreyAgrestiRand),
   ("underadjustment", ``Hubert1985.moreyAgrestiRand_le),
   ("underadjustment", ``Hubert1985.moreyAgrestiRand_lt_iff),
   ("underadjustment", ``Hubert1985.adjustedRand_le_moreyAgresti),
   ("table3", ``Hubert1985.table3),
   ("table3", ``Hubert1985.table3_rand),
   ("table3", ``Hubert1985.table3_moreyAgrestiRand),
   ("table3", ``Hubert1985.table3_moreyAgresti),
   ("table3", ``Hubert1985.table3_expected),
   ("table3", ``Hubert1985.table3_adjustedRand),
   ("psi0", ``Hubert1985.exists_matching),
   ("eq8-9", ``Hubert1985.crossProduct_same_eq_card),
   ("eq8-9", ``Hubert1985.equation9),
   ("bQP", ``Hubert1985.regression_bQP),
   ("bQP", ``Hubert1985.regression_bPQ),
   ("bQP", ``Hubert1985.bQP_eq_slope),
   ("bQP", ``Hubert1985.bPQ_eq_slope),
   ("bQP-bounds", ``Hubert1985.withinBoth_le_bQP_bound),
   ("bQP-bounds", ``Hubert1985.withinBoth_le_bPQ_bound),
   ("bQP-corrected", ``Hubert1985.bQP_eq_corrected),
   ("bQP-corrected", ``Hubert1985.bPQ_eq_corrected),
   ("bQP-corrected", ``Hubert1985.bQP_le_one),
   ("bQP-corrected", ``Hubert1985.bPQ_le_one),
   ("bQP-corrected", ``Hubert1985.nullMean_bQP),
   ("bQP-corrected", ``Hubert1985.nullMean_bPQ),
   ("correlation", ``Hubert1985.geometric_mean_eq_abs_correlation),
   ("correlation", ``Hubert1985.correlation_nonneg_iff),
   ("correlation", ``Hubert1985.bQP_mul_bPQ),
   ("correlation", ``Hubert1985.table3_regression),
   ("eq10", ``Hubert1985.equation10),
   ("eq10", ``Hubert1985.equation10_components),
   ("eq11", ``Hubert1985.equation11),
   ("cell-ordered", ``Hubert1985.cell_ordered_mean),
   ("eq12", ``Hubert1985.equation12),
   ("eq12-mean", ``Hubert1985.expect_relativeIndex),
   ("eq12-bound", ``Hubert1985.relativeIndex_le),
   ("eq12-adjusted", ``Hubert1985.corrected_relativeIndex),
   ("eq13", ``Hubert1985.equation13),
   ("eq13", ``Hubert1985.equation13_typeIII),
   ("eq14", ``Hubert1985.equation14),
   ("eq15", ``Hubert1985.equation15),
   ("eq15", ``Hubert1985.chiSquare_eq),
   ("eq15", ``Hubert1985.equation15_typeIII),
   ("eq16", ``Hubert1985.equation16),
   ("eq17", ``Hubert1985.equation17),
   ("sec3.2-margins", ``Hubert1985.table_margins),
   ("sec3.2-law", ``Hubert1985.table_law),
   ("sec3.2-partitions", ``Hubert1985.nullMean_eq_expect_perm),
   ("sec3.2-partitions", ``Hubert1985.index_law),
   ("sec3.3-mean", ``Hubert1985.expect_crossProduct),
   ("sec3.3-normalized", ``Hubert1985.expect_corrected),
   ("sec3.3-normalized", ``Hubert1985.normalized_max),
   ("sec3.3-normalized", ``Hubert1985.normalized_min),
   ("sec3.3-eq14", ``Hubert1985.expect_equation14),
   ("sec3.3-eq16", ``Hubert1985.expect_equation16),
   ("sec3.3-linear", ``Hubert1985.expect_chiSquare),
   ("sec3.3-linear", ``Hubert1985.expect_tauB),
   ("sec3.3-linear", ``Hubert1985.crossProduct_nonneg),
   ("sec3.3-linear", ``Hubert1985.normalized_equation14),
   ("sec3.3-linear", ``Hubert1985.normalized_equation16),
   ("sec4-triples", ``Hubert1985.card_triples),
   ("sec4-types", ``Hubert1985.concordant_iff),
   ("sec4-types", ``Hubert1985.discordant_iff),
   ("sec4-types", ``Hubert1985.tied_iff),
   ("sec4-matches", ``Hubert1985.two_mul_agreements),
   ("sec4-fisher", ``Hubert1985.fisher_exact),
   ("eq18", ``Hubert1985.equation18),
   ("eq19", ``Hubert1985.equation19),
   ("eq19", ``Hubert1985.con_eq),
   ("eq19", ``Hubert1985.dis_eq),
   ("eq20", ``Hubert1985.equation20),
   ("eq21", ``Hubert1985.equation21),
   ("sec4-cells", ``Hubert1985.factor_iff),
   ("sec4-cells", ``Hubert1985.contribution_iff),
   ("sec4-cells", ``Hubert1985.con_sub_dis_eq_sum_contribution),
   ("sec4-cells", ``Hubert1985.tripleContribution_sign),
   ("sec4-cells", ``Hubert1985.threshold_eq),
   ("sec4-cells", ``Hubert1985.tripleContribution_of_expectation),
   ("sec4.1-lambda", ``Hubert1985.con_sub_dis),
   ("sec4.1-lambda", ``Hubert1985.con_sub_dis_law),
   ("sec4.1-mean", ``Hubert1985.expect_con_sub_dis),
   ("sec4.2-ii", ``Hubert1985.bound_ii),
   ("sec4.2-ii", ``Hubert1985.con_add_dis),
   ("sec4.2-iii", ``Hubert1985.bound_iii),
   ("sec4.2-prob", ``Hubert1985.probability_i),
   ("sec4.2-prob", ``Hubert1985.probability_ii),
   ("sec4.2-prob", ``Hubert1985.probability_iii),
   ("sec4.2-prob", ``Hubert1985.probability_iv),
   ("sec4.2-one", ``Hubert1985.index_i_lt_one),
   ("sec4.2-regression", ``Hubert1985.regression_iii),
   ("sec4.2-regression", ``Hubert1985.regression_iv),
   ("sec4.2-geometric", ``Hubert1985.geometric_mean_iii_iv),
   ("sec4.2-geometric", ``Hubert1985.correlation_eq),
   ("sec4.2-bounded", ``Hubert1985.abs_con_sub_dis_le),
   ("sec4.2-bounded", ``Hubert1985.con_add_dis_le),
   ("sec4.2-bounded", ``Hubert1985.abs_index_le_one),
   ("sec4.2-corrected", ``Hubert1985.corrected_con_sub_dis),
   ("sec4.2-corrected", ``Hubert1985.expect_index),
   ("sec4.2-corrected", ``Hubert1985.expect_index_ii),
   ("sec4.2-corrected", ``Hubert1985.index_ii_not_corrected)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Hubert1985/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Hubert1985Challenge.table2,
   ``Hubert1985Challenge.rand_eq_probability,
   ``Hubert1985Challenge.equation2,
   ``Hubert1985Challenge.cell_means,
   ``Hubert1985Challenge.equation3,
   ``Hubert1985Challenge.equation5,
   ``Hubert1985Challenge.corrected_reversed,
   ``Hubert1985Challenge.equation7,
   ``Hubert1985Challenge.equation7_sub_equation6,
   ``Hubert1985Challenge.table3,
   ``Hubert1985Challenge.equation9,
   ``Hubert1985Challenge.regression_bQP,
   ``Hubert1985Challenge.equation10,
   ``Hubert1985Challenge.equation15,
   ``Hubert1985Challenge.equation17,
   ``Hubert1985Challenge.table_law,
   ``Hubert1985Challenge.nullMean_eq_expect_perm,
   ``Hubert1985Challenge.expect_crossProduct,
   ``Hubert1985Challenge.expect_equation12,
   ``Hubert1985Challenge.expect_chiSquare,
   ``Hubert1985Challenge.expect_tauB,
   ``Hubert1985Challenge.equation19,
   ``Hubert1985Challenge.equation20,
   ``Hubert1985Challenge.expect_con_sub_dis,
   ``Hubert1985Challenge.bounds,
   ``Hubert1985Challenge.bounds_ii_iii,
   ``Hubert1985Challenge.abs_index_le_one,
   ``Hubert1985Challenge.index_eq_probability,
   ``Hubert1985Challenge.regression_iii,
   ``Hubert1985Challenge.index_i_lt_one,
   ``Hubert1985Challenge.expect_index,
   ``Hubert1985Challenge.expect_index_ii]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Hubert1985` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or of a library that this repository
requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Hubert1985).isPrefixOf m && m != `Hubert1985.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
