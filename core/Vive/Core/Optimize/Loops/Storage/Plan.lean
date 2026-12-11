-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Carry

namespace Vive.Core.Loops.Storage

inductive Issuance where
  | recognized
  | openRepresentation
  | input (procedure slot : String)
  | opaque (procedure : String)
  | missingPublisher
  | mutation (procedure : String) (pc : Nat)
  deriving BEq, Repr, Inhabited

def Issuance.reason? : Issuance → Option String
  | .recognized => none
  | .openRepresentation => some "the record representation is externally supplied"
  | .input proc slot => some s!"{proc} accepts the collection through input {slot}"
  | .opaque proc => some s!"{proc} can expose storage outside the checked mutation history"
  | .missingPublisher => some "the checked closure contains no collection constructor"
  | .mutation proc pc => some s!"{proc} packs the collection at PC {pc} without a recognized link update"

structure Sites extends Probe where
  linkedIndex : Bool
  readAhead : Bool
  /-- Whole-graph mutation analysis is advisory. Only loop inspection
      requests it. Sparse cells retain their capacity and occupancy test. -/
  publications : Thunk Issuance

def Sites.cellReason (s : Sites) : String :=
  if !s.linkedIndex then "the borrow does not follow a proved nonzero link" else
    s.publications.get.reason?.getD "the recognized publications lack a proof of link preservation"

structure Plan (p : CheckedProc) where
  sites : Array Sites := #[]
  checked : ∀ s ∈ sites, Cursor.checked p s.toProbe s.linkedIndex := by simp
  carries : ∀ s ∈ sites, s.readAhead = Cursor.carries p s.toProbe := by simp

instance : Inhabited (Plan p) := ⟨{}⟩

/-- The flag applies only to the directory's metadata read. -/
def Plan.guardAt? (plan : Plan p) (pc : Nat) : Option Sites :=
  plan.sites.find? (·.metadata == pc)

end Vive.Core.Loops.Storage
