-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.Reachable.Fold
import Vive.Core.IR.Program

namespace Vive.Core.Methods

def promiseRoots (p : Checked) : List String :=
  p.procs.filterMap fun q => if q.decl.deadlockFree then some q.decl.name else none

/-- A promise reaches every implementation of a method, including generated
    closures and receivers that specialize after linking. -/
def promiseClosure (p : Checked) : Option (Std.HashSet String) :=
  if p.methods.isEmpty then none else
  let roots := promiseRoots p
  if roots.isEmpty then none else
  let rows := Analysis.Associations.ofList p.methods
  let next := fun name => Except.ok (((rows.lookup name).map (·.implementations)).getD [])
  (Analysis.Reachable.extendFromRoots roots next {}).toOption

def inheritPromises (p : Checked) : Checked :=
  match promiseClosure p with
  | none => p
  | some promised =>
    {p with procs := p.procs.map fun q =>
      if promised.contains q.decl.name then {q with decl := {q.decl with deadlockFree := true}} else q}

end Vive.Core.Methods
