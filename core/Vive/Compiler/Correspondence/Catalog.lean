-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression.Source
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Compiler.Correspondence.Selection.Instances
import Vive.Compiler.Correspondence.Tables.Source

/-! The catalog distinguishes retained Surface bodies from supplied Core
    definitions. Each declaration shares its source lookup across roots. -/
namespace Vive.Compiler.Correspondence
open Core

inductive Authored where
  | value (c : Expression.Source)
  | framed (s : Frame.Source)

abbrev Sources := String → Result Authored

/-- `none` denotes a supplied Core definition or archive boundary.
    An error interpreting a retained definition never becomes a Core body. -/
structure Catalog where
  bodies : Std.HashMap String (Thunk (Result (Option Authored)))
  tables : Tables.Pool := {}

/-- Reinterpret each reached declaration once across roots and specializations.
    An unreached or unrelated body requires no elaboration. -/
def Catalog.ofProgram (p : Checked) (read : CheckedProc → Result (Option Authored)) (tables : Tables.Pool := {}) : Catalog :=
  ⟨p.procs.foldl (fun m q => m.insert q.decl.name (Thunk.mk fun _ => read q)) {},tables⟩

def Catalog.lookup (catalog : Catalog) (name : String) : Result (Option Authored) :=
  match catalog.bodies[name]? with
  | some body => body.get
  | none => .error s!"missing source classification for '{name}'"

instance : CoeFun Catalog (fun _ => String → Result (Option Authored)) := ⟨Catalog.lookup⟩

def Catalog.missing : Result α := .error "no retained, unambiguous Surface definition for this procedure"

def Catalog.retained (catalog : Catalog) : Sources := fun name => do
  (← catalog name).elim Catalog.missing pure

def Expression.Source.concrete (c : Expression.Source) (named : Selection.Names) : Expression.Source :=
  if named.isEmpty then c else
    let names := c.names.fold (fun m key n =>
      match Selection.symbolOf named ⟨n,[]⟩ with
      | some symbol => m.insert key symbol
      | none => m) {}
    {c with names}

end Vive.Compiler.Correspondence
