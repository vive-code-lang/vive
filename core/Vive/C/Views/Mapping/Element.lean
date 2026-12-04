-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Syntax

/-! Reuse the packed field grammar for an element at offset
    i*width. All pointer expressions in the portable and native
    branches must use that same stride. -/
namespace Vive.C.Views.Mapping.Parser
open Scalar (Tokens)
open Scalar.Header (consume)
open Core (ByteLayout)

private def offsets (width : Nat) : Tokens → Option Tokens
  | [] => some []
  | .name "i" :: .symbol "*" :: .number s :: rest => do
    guard (s = width)
    return .name "offset" :: (← offsets width rest)
  | .name "offset" :: _ => none
  | t :: rest => return t :: (← offsets width rest)

def scope (width : Nat) (ts : Tokens) : Option (Tokens × Tokens) := do
  let rest ← consume "{" ts
  let inner := rest.takeWhile (· != .symbol "}")
  let tail ← consume "}" (rest.drop inner.length)
  return (← offsets width inner,tail)

def element (store : Bool) (base : String) (width : Nat) (ts : Tokens) : Option (ByteLayout × Tokens) := do
  let (ptr,raw,tail) ← Packed.element store ts
  let layout ← Packed.identify? raw
  guard (ptr.view = .name base ∧ ptr.displacement = 0 ∧ layout.bytes = width)
  return (layout,tail)

def start (ts : Tokens) := consume "for (size_t i = 0; i < elements; ++i)" ts

private def sample (g : Range) (ts : Tokens) : Option (ByteLayout × String × Tokens) := do
  let (inner,tail) ← scope g.iw ts
  let (src,.name key :: rest) ← element false g.source g.iw inner | none
  Scalar.Header.complete "= value;" rest
  return (src,key,tail)

private def captured : Tokens → Option ((String × String) × Tokens)
  | .name key :: .symbol "=" :: .name x :: .symbol ";" :: rest => some ((key,x),rest)
  | _ => none

private def invoke (ts : Tokens) : Option (Option (String × String) × Call.Site × Tokens) := do
  let cap := captured ts
  let (call,.name target :: .symbol ":" :: tail) ← Call.Parser.call ((cap.map Prod.snd).getD ts) | none
  guard (call.yes = target ∧ call.preflight.isNone)
  return (cap.map Prod.fst,call,tail)

private def maximum (fail : String) (ts : Tokens) : Option (UInt64 × Tokens) := do
  let rest ← consume "if (value >" ts
  let (bound,.symbol ")" :: rest) ← word rest | none
  let (exit,rest) ← Scalar.Parser.jump rest
  guard (exit = fail)
  return (bound,rest)

private def write (g : Range) (key fail : String) (ts : Tokens) : Option (ByteLayout × Option UInt64 × Tokens) := do
  let (inner,tail) ← scope g.ow ts
  let rest ← consume s!"const uint64_t value = {key};" inner
  let limit := maximum fail rest
  let (dst,[]) ← element true g.target g.ow ((limit.map Prod.snd).getD rest) | none
  return (dst,limit.map Prod.fst,tail)

def loop (g : Range) (ts : Tokens) : Option (ByteLayout × ByteLayout × Binding × Tokens) := do
  let ts ← consume "{" (← start ts)
  let (src,key,rest) ← sample g ts
  let (cap,site,rest) ← invoke rest
  let (dst,max_,tail) ← write g key site.no rest
  return (src,dst,⟨key,cap,site,max_⟩,← consume "}" tail)

end Vive.C.Views.Mapping.Parser
