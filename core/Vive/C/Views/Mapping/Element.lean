-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Syntax

/-! Reuse the packed field grammar for an element at offset
    i*width. All pointer expressions in the portable and native
    branches must use that same stride. -/
namespace Vive.C.Views.Mapping.Parser
open Scalar (Tokens)
open Read (skip named)
open Core (ByteLayout)

private def offsets (width : Nat) : Tokens → Option Tokens
  | [] => some []
  | .name "i" :: .symbol "*" :: .number s :: rest => do
    guard (s = width)
    return .name "offset" :: (← offsets width rest)
  | .name "offset" :: _ => none
  | t :: rest => return t :: (← offsets width rest)

/-- A packed element consumes exactly its own braced scope. -/
def scope (width : Nat) (read : Read α) : Read α := fun ts => do
  let .symbol "{" :: rest := ts | none
  let inner := rest.takeWhile (· != .symbol "}")
  let .symbol "}" :: tail := rest.drop inner.length | none
  let (x,[]) ← read (← offsets width inner) | none
  return (x,tail)

def element (store : Bool) (base : String) (width : Nat) : Read ByteLayout := fun ts => do
  let (ptr,raw,tail) ← Packed.element store ts
  let layout ← Packed.identify? raw
  guard (ptr.view = .name base ∧ ptr.displacement = 0 ∧ layout.bytes = width)
  return (layout,tail)

def start := skip "for (size_t i = 0; i < elements; ++i)"

private def sample (g : Range) := scope g.iw do
  let src ← element false g.source g.iw
  let key ← named
  skip "= value;"
  return (src,key)

private def captured : Read (String × String)
  | .name key :: .symbol "=" :: .name x :: .symbol ";" :: rest => some ((key,x),rest)
  | _ => none

private def invoke : Read (Option (String × String) × Call.Site) := do
  let cap ← optional captured
  let call ← Call.Parser.call
  guard (call.yes == (← named) && call.preflight.isNone)
  skip ":"
  return (cap,call)

private def maximum (fail : String) : Read UInt64 := do
  let bound ← Read.after "if (value >" Ordered.constant
  guard ((← Read.target ")") == fail)
  return bound

private def write (g : Range) (key fail : String) := scope g.ow do
  skip s!"const uint64_t value = {key};"
  let limit ← optional (maximum fail)
  return (← element true g.target g.ow,limit)

def loop (g : Range) : Read (ByteLayout × ByteLayout × Binding) := do
  start
  skip "{"
  let (src,key) ← sample g
  let (cap,site) ← invoke
  let (dst,max_) ← write g key site.no
  skip "}"
  return (src,dst,⟨key,cap,site,max_⟩)

end Vive.C.Views.Mapping.Parser
