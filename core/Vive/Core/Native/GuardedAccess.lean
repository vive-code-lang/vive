-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Pipeline
import Vive.Core.Native.ByteAccess

namespace Vive.Core.Native

/-- A site in a guarded copy of this checked worker. A shared loop
    reuses the scalar body, so its preflight flag stays conditional. -/
structure GuardedAccess (p : CheckedProc) where
  private mk ::
  pc : Nat
  flag : Option String
  cursor : Option String

namespace GuardedAccess

def version? (v : Optimizer.Version p) (pc : Nat) : Option (GuardedAccess p) :=
  if v.unchecked pc then some ⟨pc,none,none⟩ else none

abbrev Sites (p : CheckedProc) := Std.HashMap Nat (GuardedAccess p)

def lap (loop : CountedAccess.Loop p stored) : Sites p :=
  let reads := loop.fields.map (·.pc) ++ loop.rows.toList.flatMap (·.reads)
  .ofList <| reads.map fun pc => (pc,⟨pc,none,none⟩)

/-- Only the point's own sites enter through its rectangle test. -/
def point (plan : Loops.Affine.Approved p) : Sites p := Id.run do
  let mut sites := {}
  for stage in plan.stages do
    for pc in stage.body do
      if (p.code[pc]?.bind Optimizer.Access.atInstr).isSome then sites := sites.insert pc ⟨pc,none,none⟩
  return sites

/-- Membership in the selected stream carries an independent proof of
    the complete address, trip and preflight, including its base and stride. -/
def stream (sites : Sites p) (c : Loops.Ordered.Approved p r)
    (field : {s // s ∈ c.spans}) (cursor flag : Option String := none) : Sites p :=
  sites.insert field.val.pc ⟨field.val.pc,flag,cursor⟩

/-- PC renaming does not change an address. A mismatch discards both
    the proposed shortcut and any derived cursor spelling. -/
def resolve (w : Optimizer.Procedure) (pc : Nat) (op : Op) (body : Optimizer.Body)
    (gate : Option (GuardedAccess w.proc)) : AccessBounds × Option String :=
  if !Optimizer.Elision.sameAddress w.proc pc op then (.checked,none) else
    let site := gate.filter (·.pc == pc)
    let bounded := site.any (·.flag.isNone) || w.inBounds pc body
    (AccessBounds.of bounded (site.bind (·.flag)),site.bind (·.cursor))

end GuardedAccess
end Vive.Core.Native
