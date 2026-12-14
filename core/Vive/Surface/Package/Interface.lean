-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Hex
import Vive.Source.FileNames

namespace Vive.Surface.Package

abbrev Result := Except String

/-- Each component starts with a separator outside the UTF-8 hex alphabet. -/
def appendPart (out part : String) : String :=
  part.toUTF8.foldl Core.ByteLiterals.appendHexByte (out.push '_')

def physicalName (parts : List String) : String :=
  parts.foldl appendPart "#`mixed"

def memberName (package module name : String) := physicalName [package,module,name]

/-- A package publishes names for admitted declarations. The defining file
    keeps the canonical signature, including both exits and all loan origins. -/
structure Interface where
  package : String
  name : String
  exports : Source.FileExports
  deriving Inhabited

def Interface.origin (m : Interface) := m.package ++ "/" ++ m.name

def Interface.core (m : Interface) := m.exports.procedures

def Interface.nominals (m : Interface) := m.exports.nominals

def Interface.under (m : Interface) (alias : String) :=
  if m.name.isEmpty then alias else alias ++ "." ++ m.name

def Interface.qualifiedName (m : Interface) := m.under (m.package.takeWhile (· != '@'))

/-- Index all retained declarations by their exact owner. Only manifest
    dependencies and local units enter the source name table. -/
structure Scope where
  modules : Std.HashMap String Interface := {}
  names : Std.HashMap String String := {}
  deriving Inhabited

def Scope.add (s : Scope) (m : Interface) (localModule : Bool) : Scope :=
  let name := if localModule then m.name else m.qualifiedName
  {modules := s.modules.insert m.origin m, names := s.names.insert name m.origin}

end Vive.Surface.Package
