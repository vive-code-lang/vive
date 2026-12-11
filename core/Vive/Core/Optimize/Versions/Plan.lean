-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.Optimize.Loops.Projection

namespace Vive.Core.Optimizer

open Vive.Analysis

inductive Guard where
  | iteration (guard : LoopVersion.Guard)
  | entry (guard : RangeVersion.Guard)

def Guard.conditions : Guard → Elision.Row
  | .iteration g => (Elision.Rule.order (.reg g.index) g.limit 1).before ::
      g.owners.map (fun owner => .within owner (.reg g.index) 1)
  | .entry g => [(Elision.Rule.order (.reg g.index) g.limit 0).before,
      .within g.owner g.limit 1,.within g.owner (.reg g.index) 1]

def Guard.scope (g : Guard) (r : Loops.Projection) : Elision.Scope :=
  ⟨r.first,g.conditions,r.contains⟩

/-- The guard either enters at the actual equality header or predicts a
    comparison edge using the original operands in their original order. -/
inductive Admission (p : CheckedProc) (header first : Nat) : Guard → Prop where
  | iteration (g : LoopVersion.Guard) (cmp : Cmp) (reversed : Bool) (yes no : Nat)
      (located : let args := LoopVersion.ordered reversed (.reg g.index) g.limit
        p.code[header]? = some (.step (.cmp cmp args.1 args.2) yes no))
      (edge : (if LoopVersion.prefixArm cmp reversed then yes else no) = first) :
      Admission p header first (.iteration g)
  | entry (g : RangeVersion.Guard) (yes no : Nat)
      (located : p.code[header]? = some (.step (.cmp .eq (.reg g.index) g.limit) yes no))
      (atHeader : first = header) : Admission p header first (.entry g)

structure Version (p : CheckedProc) where
  header : Nat
  region : Loops.Projection
  guard : Guard
  admission : Admission p header region.first guard
  sites : Elision.Sites p .opaque (guard.scope region)

def Version.unchecked (v : Version p) (pc : Nat) := v.sites.pcs.contains pc

end Vive.Core.Optimizer
