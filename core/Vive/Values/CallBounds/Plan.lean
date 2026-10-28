import Vive.Values.Clamped
import Vive.Values.OwnerCapacity.Plan
import Vive.Values.ReferenceHistory
import Vive.Values.ConservedBounds

namespace Vive.Values.CallBounds
open Reference

private def covered (cut : Clamped.Split caller pc) (capacity : OwnerCapacity.Certificate p caller cut.left.cap)
    (args : List Nat) (guard : Nat × Nat) : Bool :=
  ((args[guard.1]?).any fun owner => capacity.admits pc owner) &&
    ((args[guard.2]?).any fun i => [cut.left.base,cut.left.dst,cut.right.dst].contains i)

structure Site (p : Checked) (caller : CheckedProc) (pc : Nat) (args : List Nat)
    (cfg : Conserved.Config) (guards : List (Nat × Nat)) where
  cut : Clamped.Split caller pc
  inFrame : cut.right.dst < caller.decl.slots.length
  arity : incomingArity p caller = true
  capacity : OwnerCapacity.Certificate p caller cut.left.cap
  first : args[cfg.first]? = some cut.left.base
  middle : args[cfg.middle]? = some cut.left.dst
  stop : args[cfg.stop]? = some cut.right.dst
  covers : (cfg.fullGuards guards).all (covered cut capacity args) = true

def certify (p : Checked) (caller : CheckedProc) (pc : Nat) (args : List Nat)
    (cut : Clamped.Split caller pc) (cfg : Conserved.Config) (guards : List (Nat × Nat)) :
    Option (Site p caller pc args cfg guards) := do
  if bounded : cut.right.dst < caller.decl.slots.length then
    if roles : args[cfg.first]? = some cut.left.base ∧ args[cfg.middle]? = some cut.left.dst ∧
        args[cfg.stop]? = some cut.right.dst then
      match done : OwnerCapacity.solve p caller cut.left.cap with
      | some table =>
        let capacity : OwnerCapacity.Certificate p caller cut.left.cap := ⟨table,done⟩
        if safe : (cfg.fullGuards guards).all (covered cut capacity args) = true ∧ incomingArity p caller = true then
          return ⟨cut,bounded,safe.2,capacity,roles.1,roles.2.1,roles.2.2,safe.1⟩
        else none
      | none => none
    else none
  else none

/-- A plain call preceded by a provable pair of clamped endpoints. -/
private structure Call where
  caller : CheckedProc
  pc : Nat
  args : List Nat
  cut : Clamped.Split caller pc

private def clampedCalls (p : Checked) : Std.HashMap String (List Call) := Id.run do
  let mut calls := {}
  for caller in p.procs do
    if caller.code.size > 96 || caller.decl.slots.length > 32 then continue
    unless caller.code.any (fun | .step (.select .lt ..) .. | .step (.select .le ..) .. => true | _ => false) do continue
    for (instr,pc) in caller.code.toList.zipIdx do
      let .step (.call name _ args []) .. := instr | continue
      let some cut := Clamped.split? caller pc | continue
      calls := calls.insert name (⟨caller,pc,args,cut⟩ :: calls.getD name [])
  return calls

/-- Native code generation consumes the same solved range and store tables that
    authorized callers to enter this procedure's specialized body. -/
structure Worker where
  proc : CheckedProc
  ranges : Range.Plan proc
  stores : Option (Conserved.Plan proc) := none
  callers : List (String × Nat) := []

private def planWorker (p : Checked) (calls : List Call) (proc : CheckedProc) : Worker := Id.run do
  if proc.decl.foreignSymbol.isSome then return ⟨proc,{},none,[]⟩
  let ranges := Range.select proc
  let base : Worker := ⟨proc,ranges,none,[]⟩
  if calls.isEmpty then return base
  let some full := Conserved.select proc ranges | return base
  let sites := calls.filterMap fun c =>
    if (certify p c.caller c.pc c.args c.cut full.config ranges.guards).isSome then
      some (c.caller.decl.name,c.pc) else none
  if sites.isEmpty then return base
  return ⟨proc,ranges,some full,sites⟩

def plan (p : Checked) : List Worker :=
  let calls := clampedCalls p
  p.procs.map fun proc => planWorker p (calls.getD proc.decl.name []) proc

def directCalls (workers : List Worker) : Std.HashMap String (List Nat) := Id.run do
  let mut pcs := {}
  for w in workers do
    for (name,pc) in w.callers do
      pcs := pcs.insert name (pc :: pcs.getD name [])
  return pcs

end Vive.Values.CallBounds
