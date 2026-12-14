-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import Vive.Core.Reference.Library.Collection.Dense.Methods
import Vive.Compiler.Correspondence.Equality

/-! The two public dense transfer operations preserve arbitrary
    residents, including owners nested inside record values. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.DenseTransfer
open Reference.Library.Collection.Dense
def append := Rule.ofCounted Methods.append
def split := Rule.ofCounted Methods.split
def registry : Registry := Rule.countedRegistry Methods.registry

structure Family (lib : Inventory files) (ty : Ty) where
  join : Worker lib "vector_append" [ty] append
  part : Worker lib "vector_split_off" [ty] split
def certify (lib : Inventory files) (ty : Ty) : Result (Family lib ty) := do
  return ⟨←Worker.read lib "vector_append" [ty] _,←Worker.read lib "vector_split_off" [ty] _⟩
def separated (r : Split.Request) : Reference.Library.Adapter.Call :=
  ⟨Split.fields r false,r.mem,r.policy,r.units,true,Split.fields r true,r.after⟩
def assembled (r : Split.Request) : Reference.Library.Adapter.Call :=
  ⟨Append.fields r.front r.back,r.after,r.policy,r.back.len,true,Append.fields r.src r.fresh,r.after⟩
/-- Rejoining a successful split reconstructs the complete original buffer,
    leaving the suffix allocation empty and issuing zero new requests. -/
theorem Family.roundTrip (f : Family lib ty) (r : Split.Request) (ok : r.ok) :
    f.part.runs (separated r) ∧ f.join.runs (assembled r) := by
  have first := f.part.executes r
  have second := f.join.executes (Split.rejoin r)
  change f.part.runs (Split.spec r) at first
  change f.join.runs (Append.spec (Split.rejoin r)) at second
  rw [Split.spec,ok] at first
  rw [Append.spec,Split.rejoins] at second
  exact ⟨first,second⟩
end Catalog.DenseTransfer

end ViveProofs.Libraries.Authored
