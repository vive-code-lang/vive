import Vive.Values.Optimize.WordUpdate
import Vive.Values.WrittenSlots

/-! Checked cursor changes used to follow byte fields within a fixed-size group. -/
namespace Vive.Values.FixedGroups

inductive Change (slot : Nat) (op : Op) (ok : Bool) : UInt64 → Prop where
  | update (matched : WordUpdate.Matches op slot delta) : Change slot op ok delta
  | unchanged (known : Range.writtenSlots ok op = some writes) (apart : slot ∉ writes) :
      Change slot op ok 0

private theorem matchesAt (update : WordUpdate.Step proc pc)
    (atPC : proc.code[pc]? = some (.step op yes no)) :
    WordUpdate.Matches op update.slot update.delta := by
  obtain ⟨actual, same, matched⟩ := update.atPC
  rw [atPC] at same
  cases same
  exact matched

/-- A known modular update or an unchanged slot on this particular outcome. -/
def change? (proc : CheckedProc) (pc slot : Nat) (op : Op) (yes no : Nat)
    (atPC : proc.code[pc]? = some (.step op yes no)) (ok : Bool) :
    Option { delta : UInt64 // Change slot op ok delta } := do
  if let some update := WordUpdate.read? proc pc then
    if same : update.slot = slot then
      return ⟨update.delta,.update (same ▸ matchesAt update atPC)⟩
  match known : Range.writtenSlots ok op with
  | some writes =>
    if apart : slot ∉ writes then return ⟨0,.unchanged known apart⟩
    else none
  | none => none


inductive Describes (proc : CheckedProc) (pc slot : Nat) (ok : Bool) : Nat → UInt64 → Prop where
  | jump (atPC : proc.code[pc]? = some (.jump dst)) : Describes proc pc slot ok dst 0
  | step (atPC : proc.code[pc]? = some (.step op yes no)) (change : Change slot op ok delta) :
      Describes proc pc slot ok (if ok then yes else no) delta

structure Edge (proc : CheckedProc) (pc slot : Nat) (ok : Bool) where
  target : Nat
  delta : UInt64
  source : Describes proc pc slot ok target delta

def edge? (proc : CheckedProc) (pc slot : Nat) (ok : Bool) : Option (Edge proc pc slot ok) :=
  match atPC : proc.code[pc]? with
  | some (.jump dst) => some ⟨dst,0,.jump atPC⟩
  | some (.step op yes no) => do
    let change ← change? proc pc slot op yes no atPC ok
    return ⟨if ok then yes else no, change.val,.step atPC change.property⟩
  | _ => none


def targets (proc : CheckedProc) (pc : Nat) : List (Nat × Bool) :=
  ((proc.code[pc]?).map fun i => i.mapEdges true fun ok _ => ok).getD []

abbrev Phases := Array (Option Nat)

def inside (head finish pc : Nat) := head < pc && pc < finish

def untouched (proc : CheckedProc) (pc slot : Nat) (ok : Bool) : Bool :=
  match proc.code[pc]? with
  | some (.jump _) => true
  | some (.step op ..) => (Range.writtenSlots ok op).any fun written => !written.contains slot
  | _ => false

def stable (proc : CheckedProc) (head finish slot : Nat) : Bool :=
  (List.range' (head+1) (finish-(head+1))).all fun pc =>
    (targets proc pc).all fun pair =>
      !(pair.1 == head || inside head finish pair.1) || untouched proc pc slot pair.2

def agrees (proc : CheckedProc) (head finish slot stride : Nat) (phases : Phases)
    (pc phase : Nat) (pair : Nat × Bool) : Bool :=
  if pair.1 == head || inside head finish pair.1 then
    (edge? proc pc slot pair.2).any fun e =>
      e.target == pair.1 && (if pair.1 == head then phase + e.delta.toNat == stride
        else pc < pair.1 && (phases[pair.1]?).join == some (phase + e.delta.toNat))
  else true

def closed (proc : CheckedProc) (head finish slot stride : Nat) (phases : Phases) :=
  (List.range' (head+1) (finish-(head+1))).all fun pc =>
    ((phases[pc]?).join.map fun phase => (targets proc pc).all (agrees proc head finish slot stride phases pc phase)).getD true

structure Lap (proc : CheckedProc) (head finish slot : Nat) where
  stride : Nat
  phases : Phases
  first : (phases[head+1]?).join = some 0
  checked : closed proc head finish slot stride phases = true

/-- Straight-line regions may branch and rejoin. Every continuing path must
    give the same offset at a join and the same total advance at the latch. -/
def readLap? (proc : CheckedProc) (head finish slot : Nat) : Option (Lap proc head finish slot) := do
  guard (head+1 < finish && finish ≤ proc.code.size)
  let mut phases := (Array.replicate proc.code.size none).set! (head+1) (some 0)
  let mut stride := none
  for pc in [head+1:finish] do
    let some phase := (phases[pc]?).join | continue
    for (dst,ok) in targets proc pc do
      if dst == head || inside head finish dst then
        let e ← edge? proc pc slot ok
        let next := phase + e.delta.toNat
        if dst == head then
          if let some k := stride then guard (k == next)
          stride := some next
        else
          guard (pc < dst)
          if let some k := (phases[dst]?).join then guard (k == next)
          phases := phases.set! dst (some next)
  let some total := stride | none
  if first : (phases[head+1]?).join = some 0 then
    if valid : closed proc head finish slot total phases = true then return ⟨total,phases,first,valid⟩
  none

end Vive.Values.FixedGroups
