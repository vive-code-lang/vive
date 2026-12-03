-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Read
import ViveProofs.Libraries.WordDeque.Init
import ViveProofs.Libraries.WordDeque.Acquire
import ViveProofs.Libraries.WordDeque.Iter
import ViveProofs.Libraries.WordDeque.Pop
import ViveProofs.Libraries.WordDeque.Into
import ViveProofs.Libraries.WordDeque.Swap
import ViveProofs.Libraries.WordDeque.Reserve
import ViveProofs.Libraries.WordDeque.Insert
import ViveProofs.Libraries.WordDeque.Remove
import ViveProofs.Libraries.WordDeque.Rotate
import ViveProofs.Libraries.WordDeque.Contiguous
import ViveProofs.Libraries.WordDeque.Resize
import ViveProofs.Libraries.WordDeque.Drain
import ViveProofs.Libraries.Module

/-! Functional contracts for the declared word-deque interface. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core.Reference.Library.WordDeque

inductive Member where
  | init
  | read (q : Read.Query)
  | acquire (q : Acquire.Operation)
  | iter (q : Iter.Operation)
  | pop (q : Pop.Operation)
  | into (q : Into.Operation)
  | swap (q : Swap.Operation)
  | reserve (q : Reserve.Operation)
  | insert (q : Insert.Operation)
  | rotate (q : Rotate.Operation)
  | resize (q : Resize.Operation)
  | drain (q : Drain.Operation)
  | remove
  | contiguous
  deriving DecidableEq

def Member.name : Member → String
  | .init => "init"
  | .read q => q.name
  | .acquire q => q.name
  | .iter q => q.name
  | .pop q => q.name
  | .into q => q.name
  | .swap q => q.name
  | .reserve q => q.name
  | .insert q => q.name
  | .rotate q => q.name
  | .resize q => q.name
  | .drain q => q.name
  | .remove => "remove"
  | .contiguous => "make_contiguous"

def Member.all : List Member :=
  [.init] ++
    Read.Query.all.map .read ++
    Acquire.Operation.all.map .acquire ++
    Iter.Operation.all.map .iter ++
    Pop.Operation.all.map .pop ++
    Into.Operation.all.map .into ++
    Swap.Operation.all.map .swap ++
    Reserve.Operation.all.map .reserve ++
    Insert.Operation.all.map .insert ++
    Rotate.Operation.all.map .rotate ++
    Resize.Operation.all.map .resize ++
    Drain.Operation.all.map .drain ++
    [.remove] ++
    [.contiguous]

theorem Member.covers (q : Member) : q ∈ Member.all := by
  cases q with
  | init => decide
  | read q => cases q <;> decide
  | acquire q => cases q <;> decide
  | iter q => cases q <;> decide
  | pop q => rcases q with ⟨_ | _,_ | _⟩ <;> decide
  | into q => cases q <;> decide
  | swap q => rcases q with _ | (_ | _) <;> decide
  | reserve q => cases q <;> decide
  | insert q => rcases q with (_ | _) | _ <;> decide
  | rotate q => cases q <;> decide
  | resize q => cases q <;> decide
  | drain q => rcases q with _ | _ | (_ | _) | _ | _ <;> decide
  | remove => decide
  | contiguous => decide

def Claim (s : Supplied.Snapshot) : Member → Type
  | .init => InitCertificate s "init"
  | .read q => ReadCertificate s q.name q
  | .acquire q => AcquireCertificate s q.name q
  | .iter q => IterCertificate s q.name q
  | .pop q => PopCertificate s q.name q
  | .into q => IntoCertificate s q.name q
  | .swap q => SwapCertificate s q.name q
  | .reserve q => ReserveCertificate s q.name q
  | .insert q => InsertCertificate s q.name q
  | .rotate q => RotateCertificate s q.name q
  | .resize q => ResizeCertificate s q.name q
  | .drain q => DrainCertificate s q.name q
  | .remove => RemoveCertificate s "remove"
  | .contiguous => ContiguousCertificate s "make_contiguous"

def spec : Interface Member where
  name := "std.deque"
  forwarding := true
  operations := Member.all
  covers := Member.covers
  root := Member.name
  Claim := Claim
  select
    | .init,t => inspectInit t
    | .read q,t => inspectRead t q
    | .acquire q,t => inspectAcquire t q
    | .iter q,t => inspectIter t q
    | .pop q,t => inspectPop t q
    | .into q,t => inspectInto t q
    | .swap q,t => inspectSwap t q
    | .reserve q,t => inspectReserve t q
    | .insert q,t => inspectInsert t q
    | .rotate q,t => inspectRotate t q
    | .resize q,t => inspectResize t q
    | .drain q,t => inspectDrain t q
    | .remove,t => inspectRemove t
    | .contiguous,t => inspectContiguous t

/-- Check the authored module and its supplied provider, producing a
    functional certificate for each parsed public declaration. -/
def certifyModule (s : Supplied.Snapshot) := spec.certify s

end ViveProofs.Libraries.WordDeque
