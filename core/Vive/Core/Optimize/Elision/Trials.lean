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
  word? : Nat → Nat → Option Sample := fun _ _ => none
  /-- First indexed use of each input in breadth-first order, with the
      owner and a trial extent covering the preceding accesses. -/
  first : Array (Option (Nat × Nat × Nat)) := #[]

private def samples (p : CheckedProc) (order : Array Nat) : Samples := Id.run do
  let fixed := p.graph.fixedInputs
  let mut sizes := fixed.map fun v => if v then some 0 else none
  let mut free := fixed.mapIdx fun i f => if f then some (Sample.mk i 0 0xffffffffffffffff 1) else none
  let mut caps := #[]
  let mut pairs := #[]
  let mut uses := Array.replicate fixed.size 0
  let mut depends := Array.replicate p.code.size false
  for h : pc in [:p.code.size] do
    if let .step (.bin _ _ (.reg i) (.reg j)) .. := p.code[pc] then
      if i != j && fixed[i]?.getD false && fixed[j]?.getD false then
        uses := (uses.modify i (·+1)).modify j (·+1)
        pairs := pairs.push (i,j)
    let .step (.cmp cmp a b) y n := p.code[pc] | continue
    let otherExits (ok : Bool) := p.code[if ok then n else y]! matches .ret _
    if let (.reg i,.reg j) := (a,b) then
      if cmp != .eq && otherExits true && fixed[i]?.getD false && fixed[j]?.getD false then
        caps := caps.push (cmp,i,j)
        continue
    for operand in [a,b] do
      let .reg i := operand | continue
      -- Retain the full search on unknown or coupled operands.
      unless fixed[i]?.getD false do
        let some (.result site _ true) := p.graph.valueAt? pc i | return {}
        match p.code[site]! with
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
    for (v,_) in p.graph.sites[site]!.homes do
      match v with
      | .input i =>
        free := free.setIfInBounds i none
        sizes := sizes.setIfInBounds i none
      | .result prev .. =>
        if prev ≥ site then return {}
        depends := depends.set! prev true
      | .param .. => return {}
      | _ => pure ()
  -- Freeze a common upper bound without imposing an order on its users.
  for (cmp,i,j) in caps do
    let some x := free[i]?.join | return {}
    let some y := free[j]?.join | return {}
    unless cmp.eval x.left y.right do return {}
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
  let mut results := Array.replicate p.code.size none
  -- Each earlier access fits when its index takes the first trial value.
  -- On the first use of an independent input we may also test the second.
  let mut first := Array.replicate fixed.size none
  for pc in order do
    let read := sampleAt? p.graph free results pc
    if let .step (.bin fn d a b) .. := p.code[pc]! then
      if let some s := Sample.binary? read fn d a b then
        results := results.set! pc (some s)
      continue
    let some a := Access.atInstr p.code[pc]! | continue
    let some extent := sizes[a.owner]?.join | continue
    let index ← match a.index with
      | .lit n => pure n
      | .reg i =>
        let some s := read i | sizes := sizes.setIfInBounds a.owner none; continue
        if first[s.input]!.isNone then first := first.set! s.input (some (pc, a.owner, extent))
        pure s.left
    sizes := sizes.set! a.owner (some (max extent (index.toNat + a.width)))
  return ⟨sampleAt? p.graph free results, first⟩

private def Sample.low (s : Sample) (k : Int) :=
  let v := if s.right ≤ s.left then s.nearby else s.right
  min (k*s.left.toNat) (k*v.toNat)

/-- Compute a single set of input trials on the first word demand. -/
structure Trials where
  private mk ::
  private values : Thunk Samples

def Trials.prepare (p : CheckedProc) (order : Array Nat) : Trials :=
  ⟨Thunk.mk fun _ => samples p order⟩

def Trials.refutes (cache : Trials) (pc : Nat) (g : Form) : Bool := Id.run do
  let (.word i,k) :: rest := g.terms | return false
  let trials := cache.values.get
  let some x := trials.word? pc i | return false
  match rest with
  | [] => return g.offset + x.low k < 0
  | [(.word j,m)] =>
    let some y := trials.word? pc j | return false
    return x.input != y.input && g.offset + x.low k + y.low m < 0
  | [(.size j,1)] =>
    let some (site,owner,size) := trials.first[x.input]?.join | return false
    return pc == site && j == owner && g.offset + x.low k + size < 0
  | _ => return false

end Vive.Core.Optimizer.Elision
