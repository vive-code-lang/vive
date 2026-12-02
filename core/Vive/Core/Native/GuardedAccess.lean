-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Pipeline
import Vive.Core.Native.ByteAccess

namespace Vive.Core.Native

namespace GuardedAccess

def spanFlag (pc : Nat) := s!"span_fit_{pc}"

def reads (loop : CountedAccess.Loop p stored) :=
  loop.fields.map (·.pc) ++ loop.rows.toList.flatMap (·.reads)

/-- This witness is erased during compilation. It follows the entry
    through PC tables and cannot refer to another checked worker. -/
inductive Origin (p : CheckedProc) : Nat → Option String → Option String → Prop where
  | version (v : Optimizer.Version p) (used : v.unchecked pc) : Origin p pc none none
  | lap (c : CountedAccess.Loop p stored) (used : pc ∈ reads c) : Origin p pc none none
  | point (plan : Loops.Affine.Approved p) (stage : Loops.Affine.Stage)
      (member : stage ∈ plan.stages) (used : pc ∈ stage.body) : Origin p pc none none
  | stream (c : Loops.Ordered.Approved p r) (used : s ∈ c.spans) : Origin p s.pc none cursor
  | shared (c : Loops.Ordered.Shared p r) (used : s ∈ c.spans) : Origin p s.pc (some (spanFlag r.header)) none

end GuardedAccess

/-- A site in a guarded copy of this checked worker. A shared loop
    reuses the scalar body, so its preflight flag stays conditional. -/
structure GuardedAccess (p : CheckedProc) where
  private mk ::
  pc : Nat
  flag : Option String
  cursor : Option String
  origin : GuardedAccess.Origin p pc flag cursor

namespace GuardedAccess

def version? (v : Optimizer.Version p) (pc : Nat) : Option (GuardedAccess p) :=
  if used : v.unchecked pc then some ⟨pc,none,none,.version v used⟩ else none

abbrev Sites (p : CheckedProc) := Std.HashMap Nat (GuardedAccess p)

def lap (loop : CountedAccess.Loop p stored) : Sites p :=
  .ofList <| (reads loop).attach.map fun pc => (pc.val,⟨pc.val,none,none,.lap loop pc.property⟩)

/-- Only the point's own sites enter through its rectangle test. -/
def point (plan : Loops.Affine.Approved p) : Sites p := Id.run do
  let mut sites := {}
  for member : stage in plan.stages do
    for used : pc in stage.body do
      if (p.code[pc]?.bind Optimizer.Access.atInstr).isSome then
        sites := sites.insert pc ⟨pc,none,none,.point plan stage member used⟩
  return sites

/-- Membership in the selected stream carries an independent proof of
    the complete address, trip and preflight, including its base and stride. -/
def stream (sites : Sites p) (c : Loops.Ordered.Approved p r)
    (field : {s // s ∈ c.spans}) (cursor : Option String := none) : Sites p :=
  sites.insert field.val.pc ⟨field.val.pc,none,cursor,.stream c field.property⟩

def shared (sites : Sites p) (c : Loops.Ordered.Shared p r) (field : {s // s ∈ c.spans}) : Sites p :=
  sites.insert field.val.pc ⟨field.val.pc,some (spanFlag r.header),none,.shared c field.property⟩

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
