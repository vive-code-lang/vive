-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic

/-! Nominal bindings and open prefixes shared by module and file scopes. -/
namespace Vive.Surface.Frame

/-- Nominal bindings exported by a module. -/
abbrev TypeBindings := Std.HashMap String String

/-- A file can also select a nominal by prefix. The index is shared with
    other files and is only queried for the short name being read. -/
structure TypeNames where
  bindings : TypeBindings := {}
  prefixes : List String := []
  provider? : String → Option String := fun _ => none
  deriving Inhabited

instance : Coe TypeBindings TypeNames := ⟨fun bindings => {bindings}⟩

namespace TypeNames

def isEmpty (s : TypeNames) := s.bindings.isEmpty && s.prefixes.isEmpty

def insert (s : TypeNames) (name target : String) := {s with bindings := s.bindings.insert name target}

def insertMany (s own : TypeNames) : TypeNames :=
  let scope := if own.prefixes.isEmpty then s else own
  {scope with bindings := s.bindings.insertMany own.bindings}

end TypeNames
end Vive.Surface.Frame
