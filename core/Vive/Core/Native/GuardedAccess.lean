-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Program
import Vive.Core.Native.ByteAccess

namespace Vive.Core.Native

namespace GuardedAccess

def reads (loop : CountedAccess.Loop p stored) :=
  loop.fields.map (·.pc) ++ loop.rows.toList.flatMap (·.reads)

/-- This witness is erased during compilation. It follows the entry
    through PC tables and cannot refer to another checked worker. -/
inductive Origin (p : CheckedProc) (known : Thunk CallFrame.Plan) : Nat → Option String → Prop where
  | version (v : Optimizer.Version p) (used : v.unchecked pc) : Origin p known pc none
  | lap (c : CountedAccess.Loop p stored) (used : pc ∈ reads c) : Origin p known pc none
  | point (plan : Loops.Affine.Approved p) (stage : Loops.Affine.Stage)
      (member : stage ∈ plan.stages) (used : pc ∈ stage.body) : Origin p known pc none
  | stream (c : Loops.Ordered.Approved p r) (holds : c.supported known) (used : s ∈ c.spans) :
      Origin p known s.pc cursor

end GuardedAccess

/-- A site in a fitted body of this checked worker. -/
structure GuardedAccess (p : CheckedProc) (known : Thunk CallFrame.Plan) where
  private mk ::
  pc : Nat
  cursor : Option String
  origin : GuardedAccess.Origin p known pc cursor

namespace GuardedAccess

variable {known : Thunk CallFrame.Plan}

def version? (v : Optimizer.Version p) (pc : Nat) : Option (GuardedAccess p known) :=
  if used : v.unchecked pc then some ⟨pc,none,.version v used⟩ else none

abbrev Sites (p : CheckedProc) (known : Thunk CallFrame.Plan) := Std.HashMap Nat (GuardedAccess p known)

def lap (loop : CountedAccess.Loop p stored) : Sites p known :=
  .ofList <| (reads loop).attach.map fun pc => (pc.val,⟨pc.val,none,.lap loop pc.property⟩)

/-- Only the point's own sites enter through its rectangle test. -/
def point (plan : Loops.Affine.Approved p) : Sites p known := Id.run do
  let mut sites := {}
  for member : stage in plan.stages do
    for used : pc in stage.body do
      if (p.code[pc]?.bind Optimizer.Access.atInstr).isSome then
        sites := sites.insert pc ⟨pc,none,.point plan stage member used⟩
  return sites

/-- Membership in the selected stream carries an independent proof of
    the complete address, trip and preflight, including its base and stride. -/
def stream (sites : Sites p known) (c : Loops.Ordered.Approved p r) (holds : c.supported known)
    (field : {s // s ∈ c.spans}) (cursor : Option String := none) : Sites p known :=
  sites.insert field.val.pc ⟨field.val.pc,cursor,.stream c holds field.property⟩

/-- Match the fitted body to the original element address. -/
def lends (p : CheckedProc) (pc owner : Nat) (idx : Arg) (gate : Option (GuardedAccess p known)) : Bool :=
  gate.any (fun g => g.pc == pc) &&
    decide (Optimizer.Access.streamAt p pc = some ⟨.host,owner,idx,1⟩)

/-- PC renaming does not change an address. A mismatch discards both
    the proposed shortcut and any derived cursor spelling. -/
def resolve (w : Optimizer.Procedure) (pc : Nat) (op : Op) (body : Optimizer.Body)
    (gate : Option (GuardedAccess w.proc w.elisions.descriptors)) : AccessBounds × Option String :=
  if !Optimizer.Elision.sameAddress w.proc pc op then (.checked,none) else
    let site := gate.filter (·.pc == pc)
    let bounded := site.isSome || w.inBounds pc body
    (AccessBounds.of bounded,site.bind (·.cursor))

end GuardedAccess
end Vive.Core.Native
