-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Edits
import ViveProofs.Ownership.Termination.Models.Append
import ViveProofs.Ownership.Termination.Models.Partitions

/-!
# Construction and growth of valid word vectors

The initializer publishes a valid empty vector on success.
Push and indexed insert retain a valid receiver, including
on allocation refusal. The catalog checks their actual raw
instructions against the existing word vector models.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.Adapter (Layout)
open Library.WordVector

namespace Fresh

def layout := ViveProofs.Libraries.Authored.Catalog.packed [none,some 0] 1
def io : Interface := ⟨[.vacant,.word],fun b => if b then [.vec] else []⟩

private theorem post (r : Capacity.Init.Request) :
    ∃ data, Library.Prefix (encoded (io.post (layout.spec Capacity.Init.Request.spec r).ok) data)
      (layout.spec Capacity.Init.Request.spec r).out := by
  simp only [Layout.spec,Function.comp_apply,Capacity.Init.Request.spec,Capacity.Init.Request.output,Capacity.Init.Request.made]
  cases h : r.ok with
  | false => exact ⟨(),rfl⟩
  | true => exact ⟨(⟨r.fresh,r.valid⟩,()),rfl⟩

private theorem covered : Covered io (layout.spec Capacity.Init.Request.spec) := by
  rintro ⟨_,cap,_⟩ policy mem
  exact ⟨⟨cap,policy,mem⟩,rfl,rfl,rfl,post _⟩

def entry := fromCatalog io (spec := layout.spec Capacity.Init.Request.spec) ViveProofs.Libraries.Authored.Catalog.Vector.init.read? covered
end Fresh

namespace Grow

def width : Insert.Operation → Nat | .push => 2 | .insert => 3
def layout (op : Insert.Operation) := ViveProofs.Libraries.Authored.Catalog.scalar (width op) false [width op - 1]

private theorem well (op : Insert.Operation) (r : Library.WordVector.Request) : (op.result r).vec.Valid := by
  cases h : (op.result r).ok
  · rw [(Insert.Operation.refused h).1]; exact r.valid
  · exact (Insert.Operation.added h).1

def io (op : Insert.Operation) : Interface :=
  ⟨if op = .push then [.vec,.word] else [.vec,.word,.word],fun _ => [.vec]⟩


private theorem post (op : Insert.Operation) (r : Library.WordVector.Request) :
    ∃ data, Library.Prefix (encoded [Cell.vec] data) ((layout op).spec op.spec r).out := by
  refine ⟨(⟨_,well op r⟩,()),?_⟩
  have preserved : Keeps (layout op) := by cases op <;> exact ⟨rfl,rfl⟩
  have h := preserved.prefix_ (op.spec r)
  cases op <;> exact h

private theorem covered (op : Insert.Operation) : Covered (io op) ((layout op).spec op.spec) := by
  cases op
  · rintro ⟨⟨v,h⟩,a,_⟩ policy mem
    exact ⟨⟨v,h,a,0,policy,mem⟩,rfl,rfl,rfl,post _ _⟩
  · rintro ⟨⟨v,h⟩,a,b,_⟩ policy mem
    exact ⟨⟨v,h,a,b,policy,mem⟩,rfl,rfl,rfl,post _ _⟩

def entry (op : Insert.Operation) := fromCatalog (io op) (spec := (layout op).spec op.spec)
  (fun g q => (Insert.cases_ g op).project? (layout op) q) (covered op)
end Grow

def vectors := [Fresh.entry,Pop.entry,Grow.entry .push,Grow.entry .insert,Split.entry]

def vectorOffer : LibraryCheck := fun src name => Append.offer src name <|> find vectors src name

end ViveProofs.Ownership.Termination.Models
