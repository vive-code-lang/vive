import Vive.Core.Optimize.WordUpdate

namespace Vive.Core.CounterCycles

structure Key where
  index : Nat
  limit : Arg
  finish : Nat
  deriving DecidableEq

/-- One source lap consists of a strict test, a unit increment and a jump
    to another header. Only the counter changes. -/
structure Leg (p : CheckedProc) (pc : Nat) where
  key : Key
  next : Nat
  stable : key.limit ≠ .reg key.index
  edges : ∃ inc back no, p.code[pc]? = some (.step (.cmp .lt (.reg key.index) key.limit) inc key.finish) ∧
    WordUpdate.At p inc key.index 1 back no ∧
    p.code[back]? = some (.jump next)

private def leg? (p : CheckedProc) (pc : Nat) : Option (Leg p pc) :=
  match head : p.code[pc]? with
  | some (.step (.cmp .lt (.reg i) limit) inc finish) => do
    let bump ← WordUpdate.read? p inc
    match latch : p.code[bump.yes]? with
    | some (.jump next) =>
      if shape : bump.slot = i ∧ bump.delta = 1 ∧ limit ≠ .reg i then
        return ⟨⟨i,limit,finish⟩,next,shape.2.2,
          inc,bump.yes,bump.no,head,shape.1 ▸ shape.2.1 ▸ bump.atPC,latch⟩
      none
    | _ => none
  | _ => none

private def follow (legs : Std.HashMap Nat (Key × Nat)) (known : Std.HashMap Nat Bool)
    (start : Nat) (key : Key) : List Nat × Bool := Id.run do
  let mut pc := start
  let mut seen : Std.HashSet Nat := {}
  let mut path := []
  while true do
    let some (nextKey,next) := legs[pc]? | return (path,false)
    if nextKey != key then return (path,false)
    if let some status := known[pc]? then return (path,status)
    if seen.contains pc then return (path,true)
    seen := seen.insert pc
    path := pc :: path
    pc := next
  return (path,false)

private def closedAt (p : CheckedProc) (keys : Std.HashMap Nat Key) (row : Nat × Key) :=
  (leg? p row.1).any fun leg => leg.key == row.2 && keys[leg.next]? == some row.2

structure Analysis (p : CheckedProc) where
  private mk ::
  private keys : Std.HashMap Nat Key
  private closed : ∀ row ∈ keys.toList, closedAt p keys row = true

private def empty (p : CheckedProc) : Analysis p := ⟨{},by simp⟩

/-- Close each connected group independently. An unrelated broken leg with
    the same index and stop cannot invalidate a closed group. A straight-line
    prefix entering a group can use the same jump-to-limit transformation. -/
def analyze (p : CheckedProc) (cyclic : Array Nat) : Analysis p := Id.run do
  unless cyclic.any (fun pc => (leg? p pc).isSome) do return empty p
  let mut legs : Std.HashMap Nat (Key × Nat) := {}
  for pc in [:p.code.size] do
    if let some leg := leg? p pc then legs := legs.insert pc (leg.key,leg.next)
  let mut known : Std.HashMap Nat Bool := {}
  let mut keys : Std.HashMap Nat Key := {}
  for (pc,key,_) in legs do
    unless known.contains pc do
      let (path,closed) := follow legs known pc key
      for next in path do
        known := known.insert next closed
        if closed then keys := keys.insert next key
  if checked : keys.toList.all (closedAt p keys) = true then
    return ⟨keys,List.all_eq_true.mp checked⟩
  return empty p

def Analysis.at? (a : Analysis p) (pc : Nat) : Option Key := a.keys[pc]?

def Analysis.isEmpty (a : Analysis p) : Bool := a.keys.isEmpty

/-- Either edge enters the same finite counter update and the same exit. -/
def Analysis.sameEntry (a : Analysis p) (yes no : Nat) : Bool :=
  (a.at? yes).any fun key => a.at? no == some key

inductive Rewrite where
  | advance (key : Key)
  | jump (target : Nat)

def Analysis.rewrite? (a : Analysis p) (pc : Nat) (op : Op) (yes no : Nat) : Option Rewrite :=
  match op with
  | .cmp .. =>
    if let some key := a.at? pc then some (.advance key)
    else if a.sameEntry yes no then some (.jump yes) else none
  | _ => none

/-- Every selected header has its original three instructions, and their
    successor is selected with exactly the same counter, bound and exit. -/
theorem Analysis.step (a : Analysis p) (chosen : a.at? pc = some k) :
    ∃ leg : Leg p pc, leg.key = k ∧ a.at? leg.next = some k := by
  have h := a.closed (pc,k) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr chosen)
  cases found : leg? p pc with
  | none => simp [closedAt,found] at h
  | some leg => exact ⟨leg,by simpa [closedAt,found,Analysis.at?] using h⟩

end Vive.Core.CounterCycles
