import Vive.Values.Reference.Operations

namespace Vive.Std.SliceFill
open Vive.Values Vive.Values.Reference

/-- A full destination advances one original element and opens exactly one vacancy. -/
theorem open_visit (prefix : Array Value) (x : Value) (tail : List Value) :
    let before := Compaction.mk prefix 0 (x :: tail)
    let after := Compaction.mk prefix 1 tail
    runOp policy #[some (.compact cap before), none] mem (.compactNext 0 1) =
      .ok ⟨true, #[some (.compact cap after), some x], mem⟩ := by
  rfl

/-- A caller can put back its edited original or a new value. The same operation
    consumes either value and removes the vacancy. -/
theorem put_visit (prefix : Array Value) (replacement : Value) (tail : List Value) :
    let before := Compaction.mk prefix 1 tail
    let after := Compaction.mk (prefix.push replacement) 0 tail
    runOp policy #[some (.compact cap before), some replacement] mem (.compactKeep 0 1) =
      .ok ⟨true, #[some (.compact cap after), none], mem⟩ := by
  rfl

/-- Early close keeps precisely the completed destinations and the original suffix. -/
theorem close_partial (prefix : Array Value) (tail : List Value) :
    let cur := Compaction.mk prefix 0 tail
    runOp policy #[some (.compact cap cur), none] mem (.compactClose 1 0) =
      .ok ⟨true, #[none, some (.buffer cap (prefix.toList ++ tail).toArray)], mem⟩ := by
  rfl

#print axioms open_visit
#print axioms put_visit
#print axioms close_partial
end Vive.Std.SliceFill
