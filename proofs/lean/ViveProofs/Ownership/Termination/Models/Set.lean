-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Mutable
import ViveProofs.Libraries.Authored.Catalog.Set

/-!
# Finite supplied operations on valid word sets

The library representation includes a sparse storage row,
a directory, the high-water mark and free-list links. The
constructed table and each updated receiver have distinct
residents, valid positions and the bounded allocation size
required by the next modeled operation.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.WordSet

namespace Keys

def receiver : Receiver Request := ⟨.keys,fun v a _ p m => ⟨v.val,v.property,a,m,p⟩⟩

namespace Create

def io : Interface := ⟨[.vacant,.word],fun b => if b then [.keys] else []⟩

private theorem post (r : Init.Request) :
    ∃ data, Library.Prefix (encoded (io.post (Init.Provider.spec r).ok) data) (Init.Provider.spec r).out := by
  unfold Init.Provider.spec
  cases h : r.ok with
  | false => exact ⟨(),rfl⟩
  | true => exact ⟨(⟨r.table,(r.enough h).1⟩,()),rfl⟩

private theorem covered : Covered io Init.Provider.spec := by
  rintro ⟨_,cap,_⟩ policy mem
  exact ⟨⟨cap,policy,mem⟩,rfl,rfl,rfl,post _⟩

def entry := fromCatalog io Init.Provider.certify? covered
end Create

def clear := mutation receiver .zero false (spec := Clear.Provider.spec) Clear.Provider.certify?
  (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (fun r => ⟨⟨Clear.table r.t,Clear.valid r.t r.valid⟩,rfl⟩)

def write (b : Bool) : Entry :=
  mutation receiver .one b (spec := Write.Provider.spec b) (Write.Provider.certify? b)
    (by intro _ _ _ _ _; cases b <;> exact ⟨rfl,rfl,rfl⟩)
    (fun r => ⟨⟨(Write.outcome b r).t,Write.consistent (Write.chosen b r)⟩,by cases b <;> rfl⟩)

namespace Query
open Read.Provider (Op spec)

def view := Cell.keys.borrow (fun _ => rfl)
def arg (b : Bool) := if b then Cell.key else .word

def io : Read.Provider.Op → Interface
  | .len | .cap => ⟨[view,.vacant],fun _ => []⟩
  | .get => ⟨[view,.key,.vacant],fun _ => []⟩
  | .drop => ⟨[.keys],fun _ => []⟩
  | .contains => ⟨[.keys,.word,.vacant],fun _ => [.keys]⟩
  | .erase b => ⟨[.keys,arg b],fun _ => [.keys]⟩
  | .take b => ⟨[.keys,arg b,.vacant],fun _ => [.keys]⟩

private theorem covered (op : Read.Provider.Op) : Covered (io op) (Read.Provider.spec op) := by
  cases op
  case len | cap =>
    rintro ⟨⟨v,h⟩,_,_⟩ policy mem
    exact ⟨⟨v,h,0,mem,policy⟩,rfl,rfl,rfl,(),rfl⟩
  case get =>
    rintro ⟨⟨v,h⟩,key,_,_⟩ policy mem
    exact ⟨⟨v,h,key,mem,policy⟩,rfl,rfl,rfl,(),rfl⟩
  case drop =>
    rintro ⟨⟨v,h⟩,_⟩ policy mem
    exact ⟨⟨v,h,0,mem,policy⟩,rfl,rfl,rfl,(),rfl⟩
  case contains =>
    rintro ⟨⟨v,h⟩,k,_,_⟩ policy mem
    exact ⟨⟨v,h,k,mem,policy⟩,rfl,rfl,rfl,(⟨v,h⟩,()),rfl⟩
  case take b | erase b =>
    cases b <;> rintro ⟨⟨v,h⟩,k,_⟩ policy mem <;>
      exact ⟨⟨v,h,k,mem,policy⟩,rfl,rfl,rfl,(⟨Library.WordSet.erase v k,Library.WordSet.erased h k⟩,()),rfl⟩

def entry (op : Read.Provider.Op) := fromCatalog (io op) (Read.Provider.certify? op) (covered op)
end Query

def entries := [Create.entry,write true,write false,clear] ++
  [Read.Provider.Op.len,.cap,.drop,.contains,.get,.take true,.take false,.erase true,.erase false].map Query.entry

end Keys

end ViveProofs.Ownership.Termination.Models
