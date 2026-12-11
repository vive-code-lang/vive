-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.PartitionPoint
import Vive.Analysis.Flow.Solver
import Vive.Core.WrittenSlots
import Vive.Core.Difference.Coordinates

/-! A gap certificate checks the projected edges of a procedure.
    Accesses and loop entries query the same certified widths. -/
namespace Vive.Core.GapPlan
open Vive.Analysis.Difference

structure Demand where
  pc : Nat
  high : Value
  low : Value
  width : Nat
  deriving Inhabited

def Demand.indexed (pc view : Nat) (index : Arg) (width : Nat) : Demand := match index with
  | .reg i => ⟨pc,.extent view,.word i,width⟩
  | .lit i => ⟨pc,.extent view,.zero,i.toNat + width⟩

structure Slice where
  words : Std.HashSet Nat
  extents : Std.HashSet Nat
  names : SSA.Values := #[]

def Slice.tracks (s : Slice) : Value → Bool
  | .zero => true | .word i => s.words.contains i | .extent i => s.extents.contains i
  | _ => false

private def Slice.tracksOperand (s : Slice) : Value → Bool
  | .result i | .version i _ => s.words.contains i
  | v => s.tracks v

def operation (names : Names) (ok : Bool) : Op → Action
  | .len d v => if d != v then .establish (.result d) (.extent v) 0 else .keep
  | .openWindow ⟨d,_,_,(.lit n),_⟩ => if ok then .establish .zero (.extent d) n.toNat else .keep
  | .openWindow ⟨d,_,_,(.reg n),_⟩ => if ok then .establish (key names n) (.extent d) 0 else .keep
  | .set d (.lit k) => if k == 0 then .establish (.result d) .zero 0 else .keep
  | .set d (.reg src) => .copy (.result d) (key names src)
  | .bin .sub d (.reg src) (.lit k) => .retreat (.result d) (key names src) k.toNat
  | .bin .sub d (.reg hi) (.reg lo) => .subtract (.result d) (key names lo) (key names hi)
  | .bin .add d (.reg src) (.lit k) | .bin .add d (.lit k) (.reg src) =>
    .advance (.result d) (key names src) k.toNat
  | .cmp c (.reg a) (.reg b) => .compare (key names a) (key names b) (c.edge ok)
  | .cmp c (.reg a) (.lit k) => .establish .zero (key names a) ((c.edge ok).lowerBound k.toNat)
  | .cmp c (.lit k) (.reg a) => .establish .zero (key names a) ((c.edge ok).flip.lowerBound k.toNat)
  | _ => .keep

/-- A fixed valuation of the abstract frame. A word has the same value
    under every SSA name. -/
structure Model where
  word : Nat → Nat
  extent : Nat → Nat

def Model.value (m : Model) : Values
  | .zero => 0
  | .word i | .result i | .version i _ => m.word i
  | .extent i => m.extent i

/-- Follow only edges whose unprojected premises hold in this model.
    Dropping an operation during projection can only relax its premises. -/
def Model.successors (m : Model) (p : CheckedProc) (pc : Nat) : List Nat :=
  match p.code[pc]? with
  | some (.jump dst) => [dst]
  | some (.step op yes no) => [true,false].filterMap fun side =>
    if (operation ⟨0,{}⟩ side op).Permits m.value m.value then some (if side then yes else no) else none
  | _ => []

def Model.reached (m : Model) (p : CheckedProc) : Array Bool :=
  (ControlFlow.reachable p.code.size (m.successors p)).toOption.getD #[]

/-- Refute a width only on a reachable path. There is no need to
    traverse the graph when the valuation satisfies every request. -/
def Model.remaining (m : Model) (p : CheckedProc) (uses : Array Demand) : Array Demand :=
  let fits := fun (u : Demand) => decide (m.value u.low + u.width ≤ m.value u.high)
  if uses.all fits then uses else
    let reached := m.reached p
    uses.filter fun u => reached[u.pc]? != some true || fits u

def Model.rulesOut (p : CheckedProc) (models : List Model) (uses : Array Demand) : Bool :=
  (models.foldl (fun pending m => m.remaining p pending) uses).isEmpty

@[inline] def Slice.atPC (s : Slice) (pc : Nat) : Names := ⟨s.names.size,s.names[pc]?.getD {}⟩

def Slice.transfer (s : Slice) (pc dst : Nat) (op : Op) (ok : Bool) : EdgeTransfer :=
  let writes := Range.writtenSlots ok op
  let before := s.atPC pc
  let action := operation before ok op
  ⟨⟨writes.map (·.flatMap fun i => [.result i,.extent i]),
    if action.operands.all s.tracksOperand then action else .keep⟩,writes,before,s.atPC dst⟩

def Slice.exits (s : Slice) (pc : Nat) (op : Op) (yes no : Nat) :=
  let good := s.transfer pc yes op true
  let bad := s.transfer pc no op false
  if yes == no && good.effect == bad.effect && good.writes == bad.writes then [(yes,good)] else [(yes,good),(no,bad)]

def Slice.jump (s : Slice) (pc dst : Nat) : EdgeTransfer :=
  ⟨⟨some [],.keep⟩,some [],s.atPC pc,s.atPC dst⟩

def Slice.project (s : Slice) (p : CheckedProc) := p.code.mapIdx fun pc ins =>
  match ins with
  | .jump dst => [(dst,s.jump pc dst)]
  | .step op yes no => s.exits pc op yes no
  | _ => []

def propagate (graph : Array (List (Nat × EdgeTransfer))) (pc : Nat) (input : Facts) :=
  (graph[pc]?.getD []).map fun (dst,t) => (dst,t.apply input)

/-- A projection retains only changes of incoming facts in source order.
    All widths, loop-entry queries and diagnostic walks share these states. -/
structure States where
  size : Nat
  changes : Array (Nat × Option Facts)

def States.atPC (states : States) (pc : Nat) : Option Facts := Id.run do
  if pc ≥ states.size then return none
  let lo := Analysis.partitionPoint states.changes (·.1 ≤ pc)
  if lo == 0 then return none
  return states.changes[lo-1]!.2

def States.expand (s : States) := Array.ofFn fun pc : Fin s.size => s.atPC pc

theorem States.lookup (s : States) {pc : Nat} {f : Facts}
    (hit : s.expand[pc]?.join = some f) : s.atPC pc = some f := by
  by_cases h : pc < s.size
  · simpa [expand,Array.getElem?_eq_getElem,h] using hit
  · have outside : ¬pc < s.expand.size := by simpa [expand] using h
    simp [getElem?_neg s.expand pc outside] at hit

structure Certificate (p : CheckedProc) where
  basis : Slice
  states : States
  closed : Analysis.closedBy Facts.coveredBy {} (propagate (basis.project p)) states.expand = true

/-- Query the incoming SSA names of a tracked pair at this site. -/
@[inline] def Certificate.width? (c : Certificate p) (pc : Nat) (high low : Value) : Option Nat :=
  if c.basis.tracks low && c.basis.tracks high then
    (c.states.atPC pc).bind fun f =>
      let names := c.basis.atPC pc
      f.bound (atNames names low) (atNames names high)
  else none

structure Answers (p : CheckedProc) where
  facts : Std.HashMap (Nat × Value × Value) Nat := {}
  certified : ∀ pc hi lo k, facts[(pc,hi,lo)]? = some k →
    ∃ c : Certificate p, c.width? pc hi lo = some k := by simp

def Answers.remember (s : Answers p) (c : Certificate p) (u : Demand) : Answers p :=
  match bound : c.width? u.pc u.high u.low with
  | none => s
  | some k =>
    if (s.facts[(u.pc,u.high,u.low)]?).any (k ≤ ·) then s else
    ⟨s.facts.insert (u.pc,u.high,u.low) k, by
      intro pc high low width found
      rw [Std.HashMap.getElem?_insert] at found
      split at found
      · rename_i same
        have eq := beq_iff_eq.mp same
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        cases found
        exact ⟨c,bound⟩
      · exact s.certified _ _ _ _ found⟩

/-- Retain only the projection and how to solve it, so a finished
    certificate can be released before the next group is visited. -/
structure ReplayGroup (p : CheckedProc) where
  basis : Slice
  solve : Unit → List (Certificate p)

structure Replay (p : CheckedProc) where
  groups : Thunk (Array (ReplayGroup p))
  /-- All widths at or above this threshold need no further replay. -/
  known : Std.HashMap (Nat × Value × Value) Nat := {}
  /-- No replayed slice can supply a positive width to these extents. -/
  noExtentBound : Std.HashSet Nat := {}

def Replay.certificates (r : Replay p) (hi lo : Value) :=
  r.groups.get.toList.reverse.flatMap fun g =>
    if g.basis.tracks hi && g.basis.tracks lo then g.solve () else []

/-- Share a solve across all the relevant sites, for both stored answers
    and diagnostic walks. -/
@[specialize] def Replay.fold (r : Replay p) (uses : Array Demand) (initial : α)
    (add : α → Array Demand → Certificate p → α) : α := Id.run do
  let mut result := initial
  for g in r.groups.get do
    let relevant := uses.filter (fun u => g.basis.tracks u.high && g.basis.tracks u.low)
    unless relevant.isEmpty do
      for c in g.solve () do result := add result relevant c
  return result

def Replay.query (r : Replay p) (uses : Array Demand) (answers : Answers p) :=
  r.fold uses answers fun a relevant c => relevant.foldl (fun acc u => acc.remember c u) a

structure Plan (p : CheckedProc) where
  certificates : List (Certificate p) := []
  projectedEdges : Nat := 0
  visits : Nat := 0
  /-- A further client can replay the original slices that track its endpoints. -/
  additional : Option (Replay p) := none
  /-- A successful answer remembered at a demanded site. Its dense proof is
      erased after certification and can be replayed for inspection. -/
  answers : Answers p := {}
  replayCount : Nat := 0

def Plan.certificatesFor (plan : Plan p) (hi lo : Value) :=
  plan.certificates ++ (plan.additional.map (·.certificates hi lo)).getD []

private def established (c : Certificate p) (pc : Nat) (high low : Value) (width : Nat) :=
  (c.width? pc high low).any (width ≤ ·)

/-- Zero-width queries can use implicit bounds even without an explicit gap. -/
private def Replay.needed (r : Replay p) (pc : Nat) (high low : Value) (width : Nat) :=
  let possible := match high with
    | .extent i => width == 0 || !r.noExtentBound.contains i
    | _ => true
  possible && !(r.known[(pc,high,low)]?).any (· ≤ width)

def Plan.proveGap (plan : Plan p) (pc : Nat) (high low : Value) (width : Nat) : Bool :=
  (plan.answers.facts[(pc,high,low)]?).any (width ≤ ·) || plan.certificates.any (established · pc high low width) ||
    plan.additional.any fun extra =>
      extra.needed pc high low width && (extra.certificates high low).any (established · pc high low width)

theorem Plan.witness (plan : Plan p) (hit : plan.proveGap pc high low width = true) :
    ∃ c : Certificate p, (c.width? pc high low).any (width ≤ ·) := by
  rcases Bool.or_eq_true_iff.mp hit with first | other
  · rcases Bool.or_eq_true_iff.mp first with saved | direct
    · cases h : plan.answers.facts[(pc,high,low)]? with
      | none => simp [h] at saved
      | some k =>
        obtain ⟨c,found⟩ := plan.answers.certified _ _ _ _ h
        exact ⟨c, by simpa [found,h] using saved⟩
    · obtain ⟨c,_,h⟩ := List.any_eq_true.mp direct
      exact ⟨c,h⟩
  · cases h : plan.additional with
    | none => simp [h] at other
    | some extra =>
      simp only [h,Option.any_some,Bool.and_eq_true] at other
      obtain ⟨c,_,proof⟩ := List.any_eq_true.mp other.2
      exact ⟨c,proof⟩

def Plan.proves (plan : Plan p) (q : Demand) := plan.proveGap q.pc q.high q.low q.width

def Replay.record (extra : Replay p) (uses : Array Demand)
    (fromWidth : Demand → Nat := fun _ => 0) : Replay p :=
  {extra with known := uses.foldl (fun ks u => ks.insert (u.pc,u.high,u.low) (fromWidth u)) extra.known}

/-- Replay once per original slice for new query sites. Remember strongest
    bounds and misses, retaining no additional certificates. -/
def Plan.atSites (plan : Plan p) (uses : Array Demand) : Plan p := Id.run do
  let some extra := plan.additional | return plan
  let basic := {plan with additional := none}
  let needed := uses.filter fun u => extra.needed u.pc u.high u.low u.width && !basic.proves u
  if needed.isEmpty then return plan
  return {plan with answers := extra.query needed plan.answers, additional := some (extra.record needed)}

end Vive.Core.GapPlan
