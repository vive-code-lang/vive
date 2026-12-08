-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Optimizer

inductive StorageKind where
  | words | bytes | octets | host
  deriving BEq, DecidableEq

def StorageKind.hasHeader : StorageKind → Bool
  | .words | .bytes => true
  | .octets | .host => false

/-- An index and width in the units of its checked storage descriptor. -/
structure Access where
  kind : StorageKind
  owner : Nat
  index : Arg
  width : Nat
  deriving BEq, DecidableEq

def Access.ofOp : Op → Option Access
  | .host (.get _ s i) => some ⟨.host,s,i,1⟩
  | .load _ s i | .store s i _ => some ⟨.words,s,i,1⟩
  | .octetLoad _ s i layout => some ⟨.octets,s,i,layout.bytes⟩
  | .byteLoad _ s i layout | .byteStore s i _ layout => some ⟨.bytes,s,i,layout.bytes⟩
  | _ => none

def Access.atInstr : Instr → Option Access
  | .step op .. => Access.ofOp op
  | _ => none

/-- The stream certificate names a cell borrow in the same element
    units as a direct host-slice read. -/
def Access.streamAt (p : CheckedProc) (pc : Nat) : Option Access :=
  match p.code[pc]? with
  | some (.step (.borrowCell _ owner index) ..) => some ⟨.host,owner,index,1⟩
  | site => site.bind Access.atInstr

def Access.scalarSlice : Ty → Bool
  | .slice elem => elem.isScalar
  | _ => false

/-- Only scalar slices have the one-cell extent and representation
    required here. Compute eligibility once when indexing the worker. -/
def Access.streamCandidate (slots : Array Slot) : Instr → Bool
  | .step (.borrowCell _ owner _) .. => slots[owner]?.any (fun slot => scalarSlice slot.ty)
  | site => (Access.atInstr site).isSome

theorem Access.inStream (p : CheckedProc) {pc : Nat} {a : Access}
    (hit : p.code[pc]?.bind Access.atInstr = some a) : Access.streamAt p pc = some a := by
  unfold streamAt
  split
  · rename_i h
    rw [h] at hit
    cases hit
  · exact hit

end Vive.Core.Optimizer
