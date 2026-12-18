-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Surface.Syntax.Scope

/-! Exact nominal bindings shared by module and file scopes. -/
namespace Vive.Surface.Frame

/-- Nominal bindings exported by a module. -/
abbrev TypeBindings := Std.HashMap String String

structure TypeCounts where
  read : Array Token → SyntaxResult (Option String)
  spelling? : String → Option String
  pending : Bool

structure TypeNames where
  bindings : TypeBindings := {}
  /-- Bare type identities of the entry file, outside this file's lexical scope. -/
  entryTypes : TypeBindings := {}
  /-- Counts in generated types can share a spelling but differ by token origin. -/
  counts : Option TypeCounts := none
  /-- A physical slot in this file uses a loan or dimension spelling. -/
  annotatedSlots : Bool := false
  deriving Inhabited

instance : Coe TypeBindings TypeNames := ⟨fun bindings => {bindings}⟩

namespace TypeNames

def isEmpty (s : TypeNames) := s.bindings.isEmpty && s.counts.isNone && (s.entryTypes.isEmpty && !s.annotatedSlots)

def insert (s : TypeNames) (name target : String) := {s with bindings := s.bindings.insert name target}

def insertMany (s own : TypeNames) : TypeNames :=
  if own.isEmpty then s else if s.isEmpty then own else
  {bindings := s.bindings.union own.bindings,
   entryTypes := if own.entryTypes.isEmpty then s.entryTypes else own.entryTypes,
   counts := if own.counts.isNone then s.counts else own.counts,
   annotatedSlots := s.annotatedSlots || own.annotatedSlots}

end TypeNames
end Vive.Surface.Frame
