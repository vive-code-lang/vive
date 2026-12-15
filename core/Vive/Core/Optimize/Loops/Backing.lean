-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Optimize.Loops.Backing.Descriptor

namespace Vive.Core.Loops

def Backing.common (a b : Option Backing) : Option Backing := do
  let a ← a
  let b ← b
  guard (a.root == b.root)
  return ⟨a.root, if a.offset == b.offset then a.offset else none,
    if a.size == b.size then a.size else none, a.splits.intersect b.splits⟩

private abbrev Row := Array (Option Backing)

private def parent? : Op → Option (Nat × Nat)
  | .move src dst | .openSpan dst src .. | .openSlice dst src .. | .openWindow ⟨dst,src,_,_,_⟩
  | .object (.reborrow dst src) | .borrow dst src ⟨false,[]⟩ => some (dst,src)
  | _ => none

private abbrev SplitSites := Std.HashMap Nat LoanSplit

private def splitSite? (effects : EffectPlan) (op : Op) : Option LoanSplit := do
  let .call name [] args windows := op | none
  let cut ← (effects.summary name args.length).split?
  cut.actual? args windows

private def dependencies (effects : EffectPlan) (p : CheckedProc) (width : Nat) (wanted : Array Nat) :
    Array Nat × Array (Option Nat) × SplitSites := Id.run do
  let mut sources : Array (List Nat) := Array.replicate width []
  let mut sites : SplitSites := {}
  for h : pc in [:p.code.size] do
    if let .step op .. := p.code[pc] then
      if let some (dst,src) := parent? op then sources := sources.modify dst (src :: ·)
      else if let some cut := splitSite? effects op then
        sites := sites.insert pc cut
        sources := sources.modify cut.left (cut.parent :: ·)
        sources := sources.modify cut.right (cut.parent :: ·)
  -- The projection also records which dependencies have already been visited.
  let mut indices := Array.replicate width none
  let mut pending := wanted.toList
  let mut selected := #[]
  while true do
    let i :: rest := pending | break
    pending := rest
    if indices[i]!.isNone then
      indices := indices.set! i (some selected.size)
      selected := selected.push i
      pending := sources[i]! ++ pending
  return (selected,indices,sites)

def Backing.entry (p : CheckedProc) (slots : Array Slot) (i : Nat) : Option Backing := do
  let s := slots[i]!
  if i < p.decl.args.length && s.live && !s.ty.isScalar then return {root := .formal i}
  match ← s.byteSource with
  | .input j => return {root := .formal j}
  | .literal b =>
    if let some (symbol,extent) := b.linked then
      return {root := .linked symbol, size := some extent}
    return {root := .literal b.region, size := some b.data.size}

def Backing.generated? (p : CheckedProc) (slots : Array Slot) (pc : Nat)
    (get : Nat → Option Backing) (op : Op) : Option (Nat × Backing) := do
  match op with
  | .move src dst => return (dst, ← get src)
  | .object (.reborrow dst src) =>
    match slots[src]!.ty.referent with
    | .compact _ => return (dst,(← get src).subrange none none)
    | _ => return (dst, ← get src)
  | .openSpan dst src a n | .openSlice dst src a n | .openWindow ⟨dst,src,a,n,none⟩ =>
    return (dst,(← get src).subrange (Backing.staticWord? p pc a) (Backing.staticWord? p pc n))
  | .openWindow ⟨dst,src,_,n,some _⟩ =>
    -- The origin names the first row. The selected row may start elsewhere.
    return (dst,(← get src).subrange none (Backing.staticWord? p pc n))
  | .borrow dst src ⟨false,[]⟩ =>
    if slots[src]!.ty.isScalar then return (dst,{root := .local src, size := some 1})
    return (dst, ← get src)
  | .alloc dst n | .sinit dst n => return (dst,{root := .allocation pc, size := Backing.staticWord? p pc n})
  | .fromWords dst words => return (dst,{root := .allocation pc, size := some words.length})
  | .init dst _ => return (dst,{root := .allocation pc, size := some 0})
  | .put dst _ => return (dst,{(← get dst) with size := none})
  | _ => none

@[inline] def Backing.transfer (cursor : EffectCursor) (p : CheckedProc) (slots : Array Slot)
    (indices : Array (Option Nat)) (sel : Array Nat) (sites : SplitSites)
    (pc : Nat) (incoming : Row) (exit : SSA.Exit) : Row :=
  match p.code[pc]! with
  | .step op .. =>
    let get := fun i => indices[i]!.bind fun j => incoming[j]!
    let put := fun (r : Row) (i : Nat) v => (indices[i]!).elim r fun j => r.set! j v
    let changed := cursor.onOp op exit
    let kept := if changed.external then Array.replicate sel.size none
      else if changed.descriptors != 0 then
        incoming.mapIdx fun j value => if changed.descriptors.contains sel[j]! then none else value
      else incoming
    if exit != .success then kept else
    let out := match sites[pc]? with
      | none => kept
      | some cut => if changed.external then kept else
        let child (side : Bool) := (get cut.parent).map fun b =>
          {root := b.root, offset := none, splits := b.splits.inherit pc side : Backing}
        put (put kept cut.left (child false)) cut.right (child true)
    match Backing.generated? p slots pc get op with
    | none => out
    | some (home,view) => put out home (some view)
  | _ => incoming

private abbrev Rows := Array (Option Row)
private abbrev State := List Nat × Rows

@[inline] def Backing.arrive (step : SSA.Exit → Row) (st : State) (to : Nat × SSA.Exit) : State :=
  let (work,rows) := st
  let (dst,exit) := to
  let out := step exit
  let prior := rows[dst]!
  if prior.any (· == out) then st else
  let merged := prior.elim out fun old => old.zipWith Backing.common out
  if prior != some merged then (dst :: work, rows.set! dst (some merged)) else st

@[specialize] def Backing.solve (next : Nat → Row → SSA.Exit → Row) (p : CheckedProc)
    (work : List Nat) (rows : Rows) : Option Rows :=
  match work with
  | [] => some rows
  | pc :: rest =>
    let step := next pc rows[pc]!.get!
    let state := (SSA.successors p.code[pc]!).foldl (Backing.arrive step) (rest,rows)
    solve next p state.1 state.2
partial_fixpoint

/-- Solve only the requested places and the places from which their windows
    can be derived. Each join can lose an exact offset, extent, or root once.
    A failed preflight preserves the original row, even if the callee's
    ordinary refusal replaces a descriptor at the very same destination. -/
def _root_.Vive.Core.EffectPlan.backings (effects : EffectPlan) (table : SlotTable p)
    (wanted : Array Nat) : Backings p := Id.run do
  let slots := table.val
  let cursor := effects.atProc p table
  let (selected,indices,sites) := dependencies effects p slots.size wanted
  let mut rows : Array (Option Row) := Array.replicate p.code.size none
  if p.code.isEmpty || selected.isEmpty then return ⟨indices,rows,table⟩
  rows := rows.set! 0 (some (selected.map (Backing.entry p slots)))
  let result := Backing.solve (Backing.transfer cursor p slots indices selected sites) p [0] rows
  return ⟨indices,result.getD #[],table⟩

end Vive.Core.Loops
