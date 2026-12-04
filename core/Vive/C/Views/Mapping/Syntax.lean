-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Packed
import Vive.C.Views.Worker.Calls
import Vive.C.Scalar.Header.Tokens

/-! The emitted element loop captures its input count, width and
    capacity before reading. Each call consumes a packed sample
    and an optional captured word. -/
namespace Vive.C.Views.Mapping
open Core (ByteLayout)

structure Range where
  size : String
  read : String
  written : String
  source : String
  target : String
  iw : Nat
  ow : Nat
  minimum : Nat
  bound : Option (String × UInt64)
  deriving DecidableEq, Repr

structure Binding where
  sample : String
  captured : Option (String × String)
  site : Call.Site
  maximum : Option UInt64
  deriving DecidableEq, Repr

inductive Shortcut where
  | memcpy
  | direct (src dst : ByteLayout)
  | lane (width : Nat) (reverse : Bool)
  deriving DecidableEq, Repr

structure Faster where
  guardWord : Option String
  op : Shortcut
  exit : String
  deriving DecidableEq, Repr

structure Plan where
  guard_ : Range
  source : ByteLayout
  target : ByteLayout
  faster : Option Faster
  binding : Binding
  exit : String
  fallback : String
  deriving DecidableEq, Repr

namespace Parser
open Scalar (Tokens)
open Scalar.Header (consume)

def name : Tokens → Option (String × Tokens)
  | .name s :: rest => some (s,rest)
  | _ => none

private def minimum : Tokens → Option ((String × Nat × Nat) × Tokens)
  | .name id :: .symbol "/" :: .number iw :: .symbol ">=" :: .number n :: .symbol "&&" :: rest => do
    guard (n ≤ 0x7fffffff)
    return ((id,iw,n),rest)
  | _ => none

private def zero (ts : Tokens) : Option (String × Tokens) := do
  let (s,rest) ← name ts
  return (s,← consume "== 0 &&" rest)

def word : Tokens → Option (UInt64 × Tokens)
  | .name "UINT64_C" :: .symbol "(" :: .number n :: .symbol ")" :: rest => do
    guard (n < UInt64.size)
    return (n.toUInt64,rest)
  | _ => none

private def capacity (size : String) (ts : Tokens) : Option ((String × Nat × String × Nat) × Tokens) := do
  let (src,rest) ← name ts
  let .number iw :: rest ← consume (".len && " ++ size ++ " %") rest | none
  let (dst,rest) ← name (← consume s!"== 0 && {size} / {iw} <=" rest)
  let .number ow :: rest ← consume ".len /" rest | none
  return ((src,iw,dst,ow),rest)

private def upper : Tokens → Option ((String × UInt64) × Tokens)
  | .symbol "&&" :: .name key :: .symbol "<=" :: rest => do
    let (n,tail) ← word rest
    return ((key,n),tail)
  | _ => none

def guard_ (ts : Tokens) : Option (Range × Tokens) := do
  let begin_ ← consume "if (" ts
  let lower := minimum begin_
  let (read,rest) ← zero ((lower.map Prod.snd).getD begin_)
  let (written,rest) ← zero rest
  let .name size :: .symbol "==" :: rest := rest | none
  let ((src,iw,dst,ow),rest) ← capacity size rest
  guard (lower.all (fun ((id,k,_),_) => id == size && k == iw))
  let limit := upper rest
  let rest ← consume ") { const size_t elements =" ((limit.map Prod.snd).getD rest)
  let rest ← consume s!"(size_t){size} / {iw};" rest
  return (⟨size,read,written,src,dst,iw,ow,(lower.map (·.1.2.2)).getD 0,limit.map Prod.fst⟩,rest)

def output (g : Range) (ts : Tokens) : Option (String × Tokens) := do
  let rest ← consume s!"{g.read} = {g.size}; {g.written} = elements * {g.ow};" ts
  let (exit,rest) ← Scalar.Parser.jump rest
  return (exit,← consume "}" rest)

end Parser
end Vive.C.Views.Mapping
