-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Core.Requirements.Types

/-! Source witnesses and calls retained by inference and public declaration queries. -/
namespace Vive.Core.Requirements

inductive Origin where
  | direct (operation : String)
  | call (procedure : String)
  deriving DecidableEq, Inhabited, Repr

def Origin.describe : Origin → String
  | .direct op => op
  | .call name => s!"call '{name}'"

structure Use where
  goal : Predicate
  location : String
  origin : Origin
  selectedBody : Option ProcInstance := none
  deriving DecidableEq, Inhabited, Repr

def Use.reported (u : Use) : Sum Predicate ProcInstance :=
  u.selectedBody.elim (.inl u.goal) .inr

def Use.insertReported (row : List Use) (u : Use) : List Use :=
  if row.any (·.reported == u.reported) then row else u :: row

def Use.rename (u : Use) (name : String → String) : Use := {u with
  goal := match u.goal with
    | .binding n ts => .binding (name n) ts
    | .isolated a => .isolated {a with name := name a.name}
    | .restricted a policy => .restricted {a with name := name a.name} policy
    | .sharedBank a i => .sharedBank {a with name := name a.name} i
    | .workerSafe a => .workerSafe {a with name := name a.name}
    | .disposeOnFault a t => .disposeOnFault {a with name := name a.name} t
    | other => other
  origin := match u.origin with | .call n => .call (name n) | other => other
  selectedBody := u.selectedBody.map fun app => {app with name := name app.name}}

structure Call where
  caller : String
  location : String
  bindings : List (String × Ty)

structure Fact where
  procedure : String
  use : Use
  deriving DecidableEq, Inhabited

instance : Hashable Fact := ⟨fun f => hash (f.procedure,f.use.goal,f.use.selectedBody,f.use.location)⟩

abbrev Table := Std.HashMap String (List Use)

end Vive.Core.Requirements
