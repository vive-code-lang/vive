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
  selectedBodies : List ProcInstance := []
  deriving DecidableEq, Inhabited, Repr

@[inline] def Use.direct (goal : Predicate) (location op : String) : Use :=
  ⟨goal,location,.direct op,[]⟩

/-- Compact declarations name the outermost application. -/
@[inline] def Use.selectedBody (u : Use) := u.selectedBodies.head?

def Use.reported (u : Use) : Sum Predicate ProcInstance :=
  u.selectedBody.elim (.inl u.goal) .inr

def Use.insertReported (row : List Use) (u : Use) : List Use :=
  if row.any (·.reported == u.reported) then row else u :: row

@[inline] def Use.map (u : Use) (ty : Ty → Ty) (app : ProcInstance → ProcInstance) : Use :=
  { u with goal := u.goal.map ty app, selectedBodies := u.selectedBodies.map app }

def Use.subst (u : Use) (bindings : List (String × Ty)) : Use :=
  u.map (·.subst bindings) (·.subst bindings)

def Use.rename (u : Use) (name : String → String) : Use :=
  let rename := fun app : ProcInstance => {app with name := name app.name}
  { u.map id rename with origin := match u.origin with | .call n => .call (name n) | other => other }

structure Call where
  caller : String
  location : String
  bindings : List (String × Ty)

structure Fact where
  procedure : String
  use : Use
  deriving DecidableEq, Inhabited

instance : Hashable Fact := ⟨fun f => hash (f.procedure,f.use.goal,f.use.selectedBodies,f.use.location)⟩

abbrev Table := Std.HashMap String (List Use)

end Vive.Core.Requirements
