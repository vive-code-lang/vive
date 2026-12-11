-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Form

/-! Independent input trials can decline a demand during the search for bounds.
    They supply no evidence to the certificate checker. -/
namespace Vive.Core.Optimizer.Elision

/-- Trial values that vary independently at the indicated input. -/
private structure Sample where
  input : Nat
  left : UInt64
  right : UInt64
  nearby : UInt64

/-- Stay strictly on one side of a literal where the comparison cannot
    change. Use that side only when the opposite outcome exits. -/
private def Sample.restrict (s : Sample) (k : UInt64) (allowed : UInt64 → Bool) : Option Sample :=
  if s.left < k && allowed s.left then some { s with right := min s.right (k-1) }
  else if s.right > k && allowed s.right then some { s with left := max s.left (k+1) }
  else none

private def Sample.varies (s : Sample) := s.left != s.right || s.left != s.nearby

/-- Compose the same input trials through a pure binary expression. Held
    operands may come from any input. Two varying operands must agree on
    which input moves. -/
@[inline] private def Sample.binary? (read : Nat → Option Sample) (fn : Bin) (dst : Nat)
    (a b : Arg) : Option Sample := do
  let operand : Arg → Option Sample
    | .lit k => some ⟨dst,k,k,k⟩
    | .reg i => read i
  let x ← operand a
  let y ← operand b
  if x.input != y.input && x.varies && y.varies then none else
    return ⟨if x.varies then x.input else y.input, fn.eval x.left y.left,
      fn.eval x.right y.right, fn.eval x.nearby y.nearby⟩

private def sampleAt? (graph : SSA.Graph) (free results : Array (Option Sample))
    (pc i : Nat) : Option Sample := do
  if let some s := free[i]?.join then return s
  let .result site _ true ← graph.valueAt? pc i | none
  results[site]?.join

private structure Samples where
  free : Array (Option Sample)
  results : Array (Option Sample)
  /-- First indexed use of each input in breadth-first order and a
      trial extent for its owner that covers the preceding accesses. -/
  first : Array (Option (Nat × Nat))

private structure Inputs where
  free : Array (Option Sample)
  sizes : Array (Option Nat)

/-- Restrict independent inputs and trial extents using comparisons
    and the definitions they depend on. -/
private def independentInputs? (graph : SSA.Graph) : Option Inputs := Id.run do
  let fixed := graph.fixedInputs
  let mut sizes := fixed.map fun v => if v then some 0 else none
  let mut free := fixed.mapIdx fun i f => if f then some (Sample.mk i 0 0xffffffffffffffff 1) else none
  let mut caps := #[]
  let mut pairs := #[]
  let mut uses := Array.replicate fixed.size 0
  let mut depends := Array.replicate graph.frame.size false
  for h : pc in [:graph.frame.size] do
    if let .step (.bin _ _ (.reg i) (.reg j)) .. := graph.frame[pc] then
      if i != j && fixed[i]?.getD false && fixed[j]?.getD false then
        uses := (uses.modify i (·+1)).modify j (·+1)
        pairs := pairs.push (i,j)
    let .step (.cmp cmp a b) y n := graph.frame[pc] | continue
    let otherExits (ok : Bool) := graph.frame[if ok then n else y]! matches .ret _
    if let (.reg i,.reg j) := (a,b) then
      if cmp != .eq && otherExits true && fixed[i]?.getD false && fixed[j]?.getD false then
        caps := caps.push (cmp,i,j)
        continue
    for operand in [a,b] do
      let .reg i := operand | continue
      -- Retain the full search on unknown or coupled operands.
      unless fixed[i]?.getD false do
        let some (.result site _ true) := graph.valueAt? pc i | return none
        match graph.frame[site]! with
        | .step (.len _ s) .. =>
          let limit := match a,b with
            | .lit k,_ | _,.lit k => some (k.toNat+1)
            | _,_ => none
          sizes := sizes.modify s fun old => old.bind fun n => limit.map (max n)
        | _ => depends := depends.set! site true
        continue
      free := free.modify i fun sample => sample.bind fun s =>
        match a,b with
        | .reg _,.lit k => s.restrict k fun v => otherExits (cmp.eval v k)
        | .lit k,.reg _ => s.restrict k fun v => otherExits (cmp.eval k v)
        | _,_ => none
  -- Follow only the SSA dependencies of computed tests. For a merge or
  -- a reordered dependency retain the full search.
  for i in [:depends.size] do
    let site := depends.size - (i+1)
    if !depends[site]! then continue
    for (v,_) in graph.sites[site]!.homes do
      match v with
      | .input i =>
        free := free.setIfInBounds i none
        sizes := sizes.setIfInBounds i none
      | .result prev .. =>
        if prev ≥ site then return none
        depends := depends.set! prev true
      | .param .. => return none
      | _ => pure ()
  -- Freeze a common upper bound without imposing an order on its users.
  for (cmp,i,j) in caps do
    let some x := free[i]?.join | return none
    let some y := free[j]?.join | return none
    unless cmp.eval x.left y.right do return none
    let high := if cmp == .lt then y.right - 1 else y.right
    free := free.set! i (some {x with right := min x.right high})
    free := free.set! j (some {y with left := y.right})
  -- Hold the more frequently shared operand fixed on either side.
  for (i,j) in pairs do
    let held := if uses[i]! > uses[j]! then i else j
    free := free.modify held (·.map fun s => {s with right := s.left})
  -- The adjacent trial can still vary when wrapping maps the endpoints
  -- to the same value or reverses their order.
  free := free.map (·.map fun s =>
    {s with nearby := if s.left < s.right then s.left + 1 else s.left})
  return some ⟨free,sizes⟩

/-- Propagate the restricted inputs in breadth-first order. -/
private def propagate (graph : SSA.Graph) (order : Array Nat) (inputs : Inputs) : Samples := Id.run do
  let free := inputs.free
  let mut sizes := inputs.sizes
  let mut results := Array.replicate graph.frame.size none
  -- Each earlier access fits when its index takes the first trial value.
  -- On the first use of an independent input we may also test the second.
  let mut first := Array.replicate free.size none
  for pc in order do
    let read := sampleAt? graph free results pc
    if let .step (.bin fn d a b) .. := graph.frame[pc]! then
      if let some s := Sample.binary? read fn d a b then
        results := results.set! pc (some s)
      continue
    let some a := Access.atInstr graph.frame[pc]! | continue
    let some extent := sizes[a.owner]?.join | continue
    let index ← match a.index with
      | .lit n => pure n
      | .reg i =>
        let some s := read i | sizes := sizes.setIfInBounds a.owner none; continue
        if first[s.input]!.isNone then first := first.set! s.input (some (pc,extent))
        pure s.left
    sizes := sizes.set! a.owner (some (max extent (index.toNat + a.width)))
  return ⟨free,results,first⟩

private def Sample.low (s : Sample) (k : Int) :=
  let v := if s.right ≤ s.left then s.nearby else s.right
  min (k*s.left.toNat) (k*v.toNat)

/-- Keep the SSA graph outside the cached samples. A word lookup uses
    the same definitions as the propagation pass. -/
structure Trials where
  private mk ::
  private graph : SSA.Graph
  private values : Thunk (Option Samples)

def Trials.prepare (p : CheckedProc) (order : Array Nat) : Trials :=
  let graph := p.graph
  ⟨graph,Thunk.mk fun _ => (independentInputs? graph).map (propagate graph order)⟩

@[inline] private def Trials.test (cache : Trials) (pc i : Nat)
    (check : Samples → Sample → Bool) : Bool :=
  cache.values.get.any fun t => (sampleAt? cache.graph t.free t.results pc i).any (check t)

def Trials.refutes (cache : Trials) (pc : Nat) (g : Form) : Bool :=
  match g.terms with
  | [(.word i,k)] => cache.test pc i fun _ x => g.offset + x.low k < 0
  | [(.word i,k),(.word j,m)] => cache.test pc i fun t x =>
    (sampleAt? cache.graph t.free t.results pc j).any fun y =>
      x.input != y.input && g.offset + x.low k + y.low m < 0
  | [(.word i,k),(.size j,1)] =>
    (cache.graph.frame[pc]?.bind Access.atInstr).any (·.owner == j) &&
      cache.test pc i fun t x => t.first[x.input]?.join.any fun (site,size) =>
        pc == site && g.offset + x.low k + size < 0
  | _ => false

end Vive.Core.Optimizer.Elision
