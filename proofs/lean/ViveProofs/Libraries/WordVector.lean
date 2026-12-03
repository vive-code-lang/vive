-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Read
import ViveProofs.Libraries.WordVector.Edit
import ViveProofs.Libraries.WordVector.Capacity
import ViveProofs.Libraries.WordVector.Insert
import ViveProofs.Libraries.WordVector.Erase
import ViveProofs.Libraries.WordVector.Transfer
import ViveProofs.Libraries.WordVector.Resize
import ViveProofs.Libraries.WordVector.Dedup
import ViveProofs.Libraries.Module

/-! Functional contracts for the declared word-vector interface. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core.Reference.Library.WordVector

inductive Member where
  | init
  | capacity (q : {v : Capacity.Operation // v ∈ Capacity.Operation.public})
  | read (q : Read.Query)
  | edit (q : Edit.Operation)
  | insert (q : Insert.Operation)
  | erase (q : Erase.Operation)
  | transfer (q : Transfer.Operation)
  | resize
  | dedup
  deriving DecidableEq

def Member.name : Member → String
  | .init => "init"
  | .capacity q => q.val.name
  | .read q => q.name
  | .edit q => q.name
  | .insert q => q.name
  | .erase q => q.name
  | .transfer q => q.name
  | .resize => "resize"
  | .dedup => "dedup"

def Member.all : List Member :=
  [.init] ++
    Capacity.Operation.public.attach.map .capacity ++
    Read.Query.all.map .read ++
    Edit.Operation.all.map .edit ++
    Insert.Operation.all.map .insert ++
    Erase.Operation.all.map .erase ++
    Transfer.Operation.all.map .transfer ++
    [.resize] ++
    [.dedup]

theorem Member.covers (q : Member) : q ∈ Member.all := by
  cases q with
  | init => decide
  | capacity q => simp [Member.all]
  | read q => cases q <;> decide
  | edit q => cases q <;> decide
  | insert q => cases q <;> decide
  | erase q => cases q <;> decide
  | transfer q => cases q <;> decide
  | resize => decide
  | dedup => decide

def Claim (s : Supplied.Snapshot) : Member → Type
  | .init => InitCertificate s "init"
  | .capacity q => CapacityCertificate s q.val.name q.val
  | .read q => ReadCertificate s q.name q
  | .edit q => EditCertificate s q.name q
  | .insert q => InsertCertificate s q.name q
  | .erase q => EraseCertificate s q.name q
  | .transfer q => TransferCertificate s q.name q
  | .resize => ResizeCertificate s "resize"
  | .dedup => DedupCertificate s "dedup"

def spec : Interface Member where
  name := "std.vector"
  forwarding := true
  operations := Member.all
  covers := Member.covers
  root := Member.name
  Claim := Claim
  select
    | .init,t => inspectInit t
    | .capacity q,t => inspectCapacity t q.val
    | .read q,t => inspectRead t q
    | .edit q,t => inspectEdit t q
    | .insert q,t => inspectInsert t q
    | .erase q,t => inspectErase t q
    | .transfer q,t => inspectTransfer t q
    | .resize,t => inspectResize t
    | .dedup,t => inspectDedup t

/-- Check the authored module and its supplied provider, producing a
    functional certificate for each parsed public declaration. -/
def certifyModule (s : Supplied.Snapshot) := spec.certify s

end ViveProofs.Libraries.WordVector
