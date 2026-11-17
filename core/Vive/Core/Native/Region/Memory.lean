-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Region.Plan

namespace Vive.Core.Native.Region

/-- A constant byte count seen at a checked call window. Conflicting literal
    counts do not nominate a layout for that parameter. -/
abbrev FixedViews := Std.HashMap (String × Nat) (Option Nat)

def FixedViews.ofProcs (procs : List CheckedProc) : FixedViews := Id.run do
  let mut extents : FixedViews := {}
  for p in procs do
    for ins in p.code do
      let .step (.call name _ _ windows) .. := ins | continue
      for w in windows do
        let .lit count := w.count | continue
        let key := (name, w.position)
        let extent := some count.toNat
        match extents[key]? with
        | none => extents := extents.insert key extent
        | some previous => if previous != extent then extents := extents.insert key none
  return extents

/-- Floating accesses at constant or scaled element offsets. Checking the
    alignment of each base once covers every dynamic address at these sites. -/
structure FloatingMemory where
  sites : Array (Option IEEE.Precision)
  views : List (Nat × IEEE.Precision)
  bigEndian : Bool
  /-- Exact byte counts for a native aggregate view, by argument and precision. -/
  fixed : List ((Nat × IEEE.Precision) × Nat) := []

private def FloatingMemory.collect? (p : CheckedProc) (plan : Plan) (big : Bool) : Option FloatingMemory := Id.run do
  let mut sites := Array.replicate p.code.size none
  let mut alignments : Array (List IEEE.Precision) := Array.replicate p.decl.args.length []
  for h : pc in [:p.code.size] do
    unless plan.elements[pc]!.isSome do continue
    let (raw,view,layout) ← match p.code[pc] with
      | .step (.byteLoad d view _ l) .. | .step (.byteStore view _ (.reg d) l) .. => pure (d,view,l)
      | _ => continue
    unless layout.bigEndian == big do continue
    let some prec := plan.floatWords[raw]! | continue
    sites := sites.set! pc (some prec)
    alignments := alignments.modify view (·.insert prec)
  let views := alignments.toList.zipIdx.flatMap fun (ps,i) => ps.map (i,·)
  return if views.isEmpty then none else some ⟨sites,views,big,[]⟩

def FloatingMemory.plans (p : CheckedProc) (plan : Plan) : List FloatingMemory :=
  if plan.floatWords.any Option.isSome then [false,true].filterMap (FloatingMemory.collect? p plan) else []

def FloatingMemory.fixedLayout? (f : FloatingMemory) (name : String) (extents : FixedViews) :
    Option FloatingMemory := do
  let fixed := f.views.filterMap fun key@(i, p) => do
    let some bytes ← extents[(name, i)]? | none
    guard (bytes > 0 && bytes % (p.width / 8) == 0)
    return (key, bytes)
  guard (!fixed.isEmpty)
  return {f with fixed}

structure Configuration where
  leaves : Leaves
  fixedViews : FixedViews

def Configuration.ofProcs? (procs : List CheckedProc) : Option Configuration := do
  return ⟨← Region.leaves procs, FixedViews.ofProcs procs⟩

end Vive.Core.Native.Region
