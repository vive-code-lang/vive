-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls.Rounds

namespace Vive.Core.BitDemand

namespace Calls

def finish (net : Network g) (wide : List CheckedProc) (member : ∀ p ∈ wide, p ∈ g.procs)
    (current : Collected g fs) : Collected g fs := Id.run do
  let mut plans := current
  for h : p in wide do
    unless net.active.contains p.decl.name do
      plans := plans.insert p.decl.name (analyze p (fs p.decl.name)) (.single (member p h))
  return plans

def fallback (g : Checked) (fs : Formals) (wide : List CheckedProc) (source : wide = g.procs.filter hasWide) : Collected g fs :=
  ⟨batch wide fs,fun _ _ h => .fallback (source ▸ h)⟩

/-- A connected checked call graph shares one mask per exit and formal.
    Foreign observers, callback entries and call windows form opaque boundaries.
    Only a component containing a wide read runs.
    Exhausting the stabilization budget discards every provisional mask. -/
def collected (g : Checked) (root : String) (fs : Formals) : Collected g fs :=
  let wide := g.procs.filter hasWide
  if wide.isEmpty then .empty
  else if g.procs.length == 1 || g.procs.any (fun p => p.code.any fun i => i matches .step .joinStart ..) then fallback g fs wide rfl
  else
    let net := network g root wide
    match stabilize net (begin net fs) with
    | none => fallback g fs wide rfl
    | some r => finish net wide (fun _ h => (List.mem_filter.mp h).1) r.plans

end Calls

def program (g : Checked) (root : String) (formals : Formals) : Plans :=
  (Calls.collected g root formals).plans

theorem issued (hit : (program g root formals)[name]? = some v) : Issued g formals name v :=
  (Calls.collected g root formals).issued name v hit

end Vive.Core.BitDemand
