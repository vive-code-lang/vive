-- The polynomial certificate is also audited independently of native lowering.
import Vive.Core.Optimize.LinearByteFold.Product
import Lean
import Vive
import Vive.Core.IndexedBuffer
import Vive.Core.Native
import Vive.Core.Run
import Vive.Core.Loans
import Vive.Core.Proofs
import Vive.Compiler.Correspondence
import Vive.Core.RangeReference
import Vive.Core.WordInputs
import Vive.Core.WordNarrow

/- Audit the transitive assumptions of the public Vive theorems in the built
   environment. This includes private helper proofs used by those theorems. -/
open Lean Elab Command

run_cmd
  let env ← getEnv
  let proofs := env.constants.toList.filterMap fun (n, c) =>
    if (`Vive).isPrefixOf n && c.isTheorem then some n else none
  if proofs.isEmpty then throwError "no Vive theorems imported"
  -- These executable readers package private proofs into returned certificates.
  let readers := [``Vive.Core.Typing.certify, ``Vive.Core.Destination.Worker.certify?,
    ``Vive.Compiler.Correspondence.Frame.contract, ``Vive.Compiler.Correspondence.Expression.certify, ``Vive.Compiler.Correspondence.Frame.certify,
    ``Vive.Compiler.Correspondence.Selection.certify, ``Vive.Compiler.Correspondence.Move.certify,
    ``Vive.Core.Effects.Progress.certify, ``Vive.Core.Optimizer.Elision.validate,
    ``Vive.Core.Reference.FrameOccupancy.Composition.certify, ``Vive.Core.Reference.DequeRead.certify?,
    ``Vive.Core.Reference.Interleaving.certify, ``Vive.Core.Reference.Interleaving.Entry.certify,
    ``Vive.Core.Reference.Interleaving.Schedule.check]
  let (_, state) := (((readers ++ proofs).forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do throwError "unexpected theorem dependency: {a}"
  logInfo m!"{proofs.length} public theorem declarations checked; axioms: {state.axioms}"
