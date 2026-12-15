-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Packed
import Vive.C.Views.Worker.Calls
import Vive.C.Reader
import Vive.C.Views.Worker.Ordered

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
  | identity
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
open Read (after named skip number)

private def minimum : Read (String × Nat × Nat)
  | .name id :: .symbol "/" :: .number iw :: .symbol ">=" :: .number n :: .symbol "&&" :: rest => do
    guard (n ≤ 0x7fffffff)
    return ((id,iw,n),rest)
  | _ => none

private def zero : Read String := do
  let s ← named
  skip "== 0 &&"
  return s

private def capacity (size : String) : Read (String × Nat × String × Nat) := do
  let src ← after "==" named
  let iw ← after s!".len && {size} %" number
  skip s!"== 0 && {size}"
  let width ← optional (after "/" number)
  let dst ← after "<=" named
  skip ".len"
  let some divisor := width | return (src,iw,dst,iw)
  let ow ← after "/" number
  guard (divisor == iw && iw != ow)
  return (src,iw,dst,ow)

private def upper : Read (String × UInt64) := do
  let key ← after "&&" named
  return (key,← after "<=" Ordered.constant)

private def dimensions (read written size : String) (lower : Option (String × Nat × Nat)) : Read Range := do
  let (src,iw,dst,ow) ← capacity size
  guard (lower.all fun (id,k,_) => id == size && k == iw)
  let limit ← optional upper
  skip ") { const size_t elements ="
  skip s!"(size_t){size} / {iw};"
  return ⟨size,read,written,src,dst,iw,ow,(lower.map (·.2.2)).getD 0,limit⟩

def guard_ : Read Range := do
  skip "if ("
  let lower ← optional minimum
  let read ← zero
  let written ← zero
  dimensions read written (← named) lower

def output (g : Range) : Read String := do
  let exit ← Read.target s!"{g.read} = {g.size}; {g.written} = elements * {g.ow};"
  skip "}"
  return exit

end Parser
end Vive.C.Views.Mapping
