-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Native.ViewC.Group.Dispatch

/-! Follow calls and guarded variants by pairs of source and C names.
    Each recursive edge contributes one member per set of entry conditions. -/
namespace Vive.Core.Native.ViewC.Group
open Analysis.Reachable
variable {p : Checked} {texts : List String}

def needed (f : Member p texts) (pc : Nat) (copies : List String) :=
  labeled f pc || (copies.isEmpty && (f.proc.code[pc]? matches some (.step (.call ..) ..)))

def locations (f : Member p texts) :=
  let extra := C.Views.Control.copies f.worker
  (List.range f.proc.code.size).flatMap fun pc =>
    let copies := C.Views.Control.labels extra pc
    let main := if needed f pc copies then [(pc,C.label pc)] else []
    main ++ copies.map (pc,·)

private def Member.children (skip : String → Bool) (f : Member p texts) : List Version :=
  f.alternate.toList ++ (locations f).filterMap fun (pc,loc) => do
    let .step (.call name ..) .. ← f.proc.code[pc]? | none
    guard (!skip name)
    let .call site ← f.worker.fetch loc | none
    return ((name,site.symbol),[])

def members (p : Checked) (texts : List String) (root : Key) (skip : String → Bool := fun _ => false)
    (idx := C.Views.Program.index texts) : Result (List (Member p texts)) := do
  let get := fun k : Version => member p idx k.1 k.2
  let keys ← reachableFromRoots [(root,[])] (fun k => (get k).map (Member.children skip))
  keys.mapM get

end Vive.Core.Native.ViewC.Group
