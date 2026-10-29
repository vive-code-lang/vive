import Vive.Values.Native.Workers
import Vive.Values.Native.WorkerBody

/-! Plan and render the native workers for an export. -/
namespace Vive.Values.Native

def renderWorkers (p : Checked) (layout : Layout) (names faulty : List String)
    (fpEnvironment : Bool) (workers : List CallBounds.Worker) (inputsByName : InputPlan)
    (inlineRoot : Option String) (admittedByteLoans : Bool) (tableWords : TableWords)
    (prepared : LinearByteFold.PreparedKernels := fun _ => none) : Result (List String) :=
  let emitters := Emitter.plan p layout names faulty fpEnvironment admittedByteLoans workers inputsByName
  WorkerBody.render p emitters inlineRoot tableWords prepared

end Vive.Values.Native
