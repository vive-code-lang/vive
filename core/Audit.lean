import Lean
import Vive
import Vive.Values.IndexedBuffer
import Vive.Values.Native
import Vive.Values.Run
import Vive.Values.Loans
import Vive.Values.CursorReference
import Vive.Values.CursorClose
import Vive.Values.CursorVacancy
import Vive.Values.WindowReference
import Vive.Values.RangeReference
import Vive.Values.CallBounds
import Vive.Values.RemainingBounds
import Vive.Values.FixedByteBounds
import Vive.Values.PackedLane.Semantics
import Vive.Values.StoredWordBounds
import Vive.Values.SignedProductBounds
import Vive.Values.LowWordBounds
import Vive.Values.StripLoopBounds
import Vive.Values.RepeatedStoreBounds
import Vive.Values.IndexedFillBounds
import Vive.Values.LiteralBranchBounds
import Vive.Values.WordInputs
import Vive.Values.ScalarForwarding
import Vive.Values.ForeignWords
import Vive.Values.WordNarrow
import Vive.Values.ResultRanges

/- Audit the transitive assumptions of the public Vive theorems in the built
   environment. This includes private helper proofs used by those theorems. -/
open Lean Elab Command

run_cmd
  let env ← getEnv
  let proofs := env.constants.toList.filterMap fun (n, c) =>
    if (`Vive).isPrefixOf n && c.isTheorem then some n else none
  if proofs.isEmpty then throwError "no Vive theorems imported"
  let (_, state) := ((proofs.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do throwError "unexpected theorem dependency: {a}"
  logInfo m!"{proofs.length} public theorem declarations checked; axioms: {state.axioms}"
