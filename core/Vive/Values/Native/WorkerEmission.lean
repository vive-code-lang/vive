import Vive.Values.Native.WorkerRenderer
import Vive.Values.Tabulate

/-! Render C workers with the checked table initializers prepared for this export. -/
namespace Vive.Values.Native

def emitWorkers (p : Checked) (layout : Layout) (names faulty : List String)
    (fpEnvironment : Bool) (workers : List CallBounds.Worker) (inputsByName : InputPlan)
    (inlineRoot : Option String := none) (admittedByteLoans : Bool := false)
    (tables : PreparedTables := .empty) : Result (List String) :=
  renderWorkers p layout names faulty fpEnvironment workers inputsByName inlineRoot admittedByteLoans (tables.words p)

end Vive.Values.Native
