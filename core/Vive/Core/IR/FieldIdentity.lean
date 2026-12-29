-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.IR

/-- The declaring frame, field position and owning module of a branded slot. -/
structure FieldIdentity where
  frame : String
  index : Nat
  owner : String
  deriving Repr, Inhabited, DecidableEq

/-- Changing either side of a field identity requires the original caller
    to own every frame involved, before any generated adaptation. -/
def FieldIdentity.compatible (origin : String) (actual formal : Option FieldIdentity) : Bool :=
  actual == formal || actual.all (·.owner == origin) && formal.all (·.owner == origin)

namespace FrameOrigin

def code := "S_FRAME_ORIGIN"
def rule := "S-FRAME-001"
def category := "semantic"
def heading := s!"[{rule}, {category}] "

/-- Text commands show these notes directly; the wire reader also exposes
    the declaration rows as related information. -/
def note (location message : String) := s!"\n  {location}: note: {message}"

def mismatch (callee formal location explanation : String) :=
  s!"{code}: {heading}frame mismatch calling '{callee}' at '{formal}'. {explanation}" ++
    note location s!"'{callee}' declares parameter '{formal}' here."

def incompatible (callee formal location : String) :=
  mismatch callee formal location
    "Pass a place from the required frame. Only the defining file can change a field's frame identity."

end FrameOrigin

end Vive.Core.IR
