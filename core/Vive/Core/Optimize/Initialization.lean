-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Initialization

/-- Definitely written word offsets. A consecutive run costs one counter,
    independent of allocation size. Out-of-order writes use the sparse set. -/
structure Written where
  contiguous : Nat := 0
  other : Std.HashSet Nat := {}
  deriving Inhabited

def Written.contains (s : Written) (i : Nat) := i < s.contiguous || s.other.contains i

def Written.size (s : Written) := s.contiguous + s.other.size

def Written.write (s : Written) (i : Nat) : Written := Id.run do
  if i < s.contiguous then return s
  if i > s.contiguous then return {s with other := s.other.insert i}
  let mut next := i+1
  let mut other := s.other
  for _ in [:other.size] do
    unless other.contains next do break
    other := other.erase next
    next := next+1
  return ⟨next,other⟩

def Written.meet (a b : Written) : Written :=
  let (short,long) := if a.contiguous ≤ b.contiguous then (a,b) else (b,a)
  {short with other := short.other.filter long.contains}

private structure Point where
  proc : CheckedProc
  stack : List (String × Nat) := []
  pc : Nat
  owner : Nat
  written : Written := {}
  deriving Inhabited

/-- Follow one fresh allocation, including moves of its frame home. A read of
    an initialized word or of the descriptor is harmless. Other observations
    require full initialization. An in-bounds store cannot take its refusal
    edge; an out-of-bounds store leaves the written set intact. -/
private abbrev Procedures := Thunk (Std.HashMap String CheckedProc)

private def advances (program : Procedures) (words : Nat) (point : Point) : Option (List Point) := do
  let p := point.proc
  if point.written.contiguous == words then return []
  let ins ← p.code[point.pc]?
  let next := fun pc => {point with pc}
  match ins with
  | .jump pc => return [next pc]
  | .ret ok =>
    let (caller,site) :: rest := point.stack | none
    let parent ← program.get[caller]?
    let .step (.call _ _ args _) yes no ← parent.code[site]? | none
    let actual ← args[point.owner]?
    return [{point with proc := parent, pc := if ok then yes else no, owner := actual, stack := rest}]
  | .fault => none
  | .step op yes no =>
    match op with
    | .call name _ args windows =>
      if let some formal := args.idxOf? point.owner then
        guard (args.count point.owner == 1 && name != p.decl.name &&
          !(point.stack.any fun (caller,_) => caller == name))
        let callee ← program.get[name]?
        guard (callee.decl.foreignSymbol.isNone && (callee.decl.args[formal]?).any fun a => a.live && a.ty == .owner)
        let stack := (p.decl.name,point.pc) :: point.stack
        let entered := {point with proc := callee, pc := 0, owner := formal, stack}
        return if windows.isEmpty then [entered] else [entered,next no]
    | .drop i => if i == point.owner then return []
    | .move src dst => if src == point.owner then return [{point with owner := dst, pc := yes}]
    | .len _ i => if i == point.owner then return [next yes]
    | .store i (.lit offset) _ =>
      if i == point.owner then
        let at_ := offset.toNat
        if at_ ≥ words then return [next no]
        return [{point with pc := yes, written := point.written.write at_}]
    | .store i _ _ => if i == point.owner then return [next yes,next no]
    | .load _ i (.lit offset) =>
      if i == point.owner then
        let at_ := offset.toNat
        if at_ ≥ words then return [next no]
        return [next yes]
    | _ => pure ()
    guard (!op.foldOperands false (fun hit _ i => hit || i == point.owner) (fun hit _ => hit))
    return (Instr.successors ins).map next

abbrev ZeroRanges := List (Nat × Nat)
abbrev Plan := Std.HashMap Nat ZeroRanges

private structure Observed where
  reads : Std.HashSet Nat := {}
  /-- Intersection of completed writes at every opaque use or publication. -/
  escapes : Option Written := none

/-- Missing defaults are emitted on allocation success, before any branch can
    replace one. Distinguish a literal observation from publication of the
    whole owner. Preserve demand-zero allocation for default-heavy storage. -/
private def Observed.ranges (o : Observed) (words : Nat) : Option ZeroRanges := Id.run do
  let sparse := o.reads.toList.filter fun i => o.escapes.all (·.contains i)
  let missing := sparse.length + o.escapes.elim 0 (fun w => words-w.size)
  if missing == 0 then return some []
  -- Charge an explicit zero store and its possible first touch against the
  -- default stores the overwrite route can avoid.
  if missing > words-missing then return none
  let mut ranges := sparse.map fun i => (i,i+1)
  if let some w := o.escapes then
    let mut at_ := w.contiguous
    for i in w.other.toList.mergeSort do
      if at_ < i then ranges := (at_,i) :: ranges
      at_ := i+1
    if at_ < words then ranges := (at_,words) :: ranges
  let mut merged : ZeroRanges := []
  for (lo,hi) in ranges.mergeSort (fun a b => a.1 ≤ b.1) do
    match merged with
    | (first,last) :: rest =>
      if lo ≤ last then merged := (first,max hi last) :: rest else merged := (lo,hi) :: merged
    | [] => merged := [(lo,hi)]
  return some merged.reverse

private def defaults (program : Procedures) (p : CheckedProc) (owner words start : Nat) : Option ZeroRanges := Id.run do
  let mut pending : List Point := [{proc := p, pc := start, owner}]
  let mut seen : Std.HashMap (List (String × Nat) × Nat × Nat) Written := {}
  let mut observed : Observed := {}
  for _ in [:(4 * p.code.size + 1)] do
    let point :: rest := pending | return observed.ranges words
    pending := rest
    let key := (point.stack,point.pc,point.owner)
    let mut state := point.written
    if let some old := seen[key]? then
      state := old.meet state
      if state.size == old.size then continue
    seen := seen.insert key state
    if let some (.step (.load _ src (.lit i)) ..) := point.proc.code[point.pc]? then
      if src == point.owner && i.toNat < words && !state.contains i.toNat then
        observed := {observed with reads := observed.reads.insert i.toNat}
    if let some successors := advances program words {point with written := state} then
      pending := successors ++ pending
    else
      let common := observed.escapes.elim state (·.meet state)
      if common.size == 0 then return none
      observed := {observed with escapes := some common}
  return if pending.isEmpty then observed.ranges words else none

/-- Each entry lists the original default words that still need a physical
    store. Unlisted sites retain the original allocator and zero policy. -/
def select (program : Thunk (Std.HashMap String CheckedProc)) (p : CheckedProc) : Plan := Id.run do
  let mut result := {}
  for h : pc in [:p.code.size] do
    if let .step (.alloc owner (.lit words)) start _ := p.code[pc] then
      if words != 0 then
        if let some ranges := defaults program p owner words.toNat start then result := result.insert pc ranges
  return result

end Vive.Core.Initialization
