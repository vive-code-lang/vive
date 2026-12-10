-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects
import Vive.Core.CallEnvironment
import Vive.Core.Optimize.Entries

namespace Vive.Core.Native

/-- A protected caller can reuse every body that cannot reach a provider.
    Only workers used in both modes need a second local symbol. -/
structure WorkerControls where
  protectedOnly : Std.HashSet String
  shared : Std.HashSet String

/-- A driver installs default controls before invoking its callback.
    Cut those edges and treat the callback targets as independent roots. -/
def WorkerControls.plan (g : Checked) (root : String) (entryFP inherited : Bool) :
    Result WorkerControls := do
  let edits := Std.HashMap.ofList g.residentEdits
  let mut edges : Std.HashMap String (List String) := {}
  let mut providers := []
  let mut callbacks := []
  let mut arithmetic := []
  for q in g.procs do
    let name := q.decl.name
    if q.decl.foreignMode.establishesDefault then
      callbacks := (name,q.decl.callback.get!.1) :: callbacks
    else
      let calls := (← q.callSites).map Prod.fst
      edges := edges.insert name ((edits[name]?).elim calls fun e => e.target :: calls)
      if q.decl.nativeLeaf.any (·.clobbersFP) then providers := name :: providers
      if (CallEnvironment.localFlags q).testBit 1 then arithmetic := name :: arithmetic
  let entries := g.unitEntries root
  let visit := fun roots => Analysis.Reachable.foldFromRoots roots id
    (fun n => .ok (edges.getD n [])) (fun _ _ => ()) ()
  let calls := edges.toList.flatMap fun (caller,ns) => ns.map (caller,·)
  let needs := Std.HashSet.ofList (← dependents calls arithmetic)
  let mut guarded := if entryFP || inherited then entries else []
  let mut ambient := if entryFP then [] else entries
  let mut drivers : Std.HashSet String := {}
  for (driver,target) in callbacks do
    if needs.contains target then
      guarded := target :: guarded
      drivers := drivers.insert driver
    else
      ambient := driver :: target :: ambient
  let ordinary := (← visit ambient).members
  let strict := (← visit guarded).members
  let shared := Std.HashSet.ofList ((← dependents calls providers).filter fun n =>
    strict.contains n && ordinary.contains n)
  let protectedOnly := strict.fold (fun s n => if ordinary.contains n then s else s.insert n) drivers
  return ⟨protectedOnly,shared⟩

def protectedSymbol (name : String) := "vv_protected_" ++ name

end Vive.Core.Native
