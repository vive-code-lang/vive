-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Libraries.IndexedSort.Typed

/-! A mutable byte-backed view with its nominal layout. Decoding,
    permutation and writes use complete records at the declared stride. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.ViewSort
open Reference
structure Input (shape : ObjectShape) where
  data : ByteView
  mem : Memory
  policy : RunPolicy
  backed : Objects.Window.storable ⟨shape,data⟩ mem
  sized : data.length < UInt64.size
def spec (shape : ObjectShape) (key : IndexedSort.Keys.Key) (r : Input shape) : Requirement :=
  let view : Objects.Window := ⟨shape,r.data⟩
  let args := IndexedSort.input view
  ⟨args,r.mem,r.policy,fun ok out mem => out = args ∧ IndexedSort.Outcome view key.order r.mem ok mem⟩

def algorithm (shape : ObjectShape) (key : IndexedSort.Keys.Key) :=
  relation "IndexedSort.Outcome" "externally backed typed window of representable length with the declared record layout"
    "orders the decoded elements by their declared key"
    "succeeds for at most one element or when every element is readable"
    "confines writes to the window and permutes the decoded values, retaining the unreadable positions"
    (spec shape key) fun p q => do
      let g ← (IndexedSort.inspect p q shape key).toOption
      return ⟨fun r => g.run (w:=⟨shape,r.data⟩) r.backed r.sized⟩
def registry (rs : List Record) : Registry
  | "view_sort_unstable",[ty] => match ObjectShape.ofType rs ty with
    | .ok shape => match IndexedSort.Keys.readKey rs shape ty with
      | some key => some (algorithm shape key.val)
      | none => none
    | .error _ => none
  | _,_ => none
end Catalog.ViewSort

end ViveProofs.Libraries.Authored
