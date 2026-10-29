-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.SlotUse

namespace Vive.Values.Native.OutputCommit

/-- These instructions select only the success edge when they execute. -/
def returnsOk (p : CheckedProc) (pc : Nat) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    match p.code[pc]? with
    | some (.ret ok) => ok
    | some (.jump dst) | some (.step (.pack ..) dst _) => returnsOk p dst fuel
    | _ => false

abbrev Key := String × Nat

def descriptor : Ty → Bool
  | .owner | .slots _ | .buf _ => true
  | _ => false

def carriesLoan (s : Slot) : Bool :=
  s.ty.isBorrowed || s.loanFrom.isSome || !s.otherOrigins.isEmpty || s.secondView.isSome

/-- A touching instruction must either produce only on a successful suffix,
    delegate refusal to one named formal, or have no normally refusing suffix. -/
def requirement (p : CheckedProc) (slot : Nat) : Instr → Option (Option Key)
  | .step op yes no => do
    if SlotUse.disjoint slot op then return none
    guard (returnsOk p yes p.code.size)
    match op with
    | .pack dst _ | .move _ dst =>
      guard (dst == slot)
      return none
    | .call name _ args [] =>
      guard (args.count slot == 1)
      let pos ← args.findIdx? (· == slot)
      return some (name,pos)
    | _ =>
      guard (returnsOk p no p.code.size)
      return none
  | _ => some none

def scan (p : CheckedProc) (slot : Nat) : List Instr → List Key → Option (List Key)
  | [], deps => some deps
  | instr :: rest, deps => do
    let target ← requirement p slot instr
    scan p slot rest (target.elim deps (· :: deps))

def eligible (p : CheckedProc) (output : Slot) : Bool :=
  !output.live && descriptor output.ty && p.decl.liveOnExit true output &&
  !p.decl.liveOnExit false output && !p.decl.args.any carriesLoan

/-- Each dependency names a callee's output slot. Foreign vacant outputs
    already stage their writes. -/
def dependencies (program : Checked) (key : Key) : Option (List Key) :=
  (program.findProc? key.1).bind fun p =>
    if p.decl.args[key.2]?.any (eligible p) then
      if p.decl.foreignSymbol.isSome then some [] else scan p key.2 p.code.toList []
    else none

def pendingKeys (seen : List Key) : List Key → List Key → List Key
  | [], added => added
  | key :: rest, added =>
    pendingKeys seen rest (if seen.contains key then added else added.insert key)

/-- Process each distinct (procedure, formal) once, including shared producers
    and recursive call graphs. Missing or unsupported producers stay staged. -/
def close (program : Checked) (seen pending : List Key) : Nat → Option (List Key)
  | 0 => if pending.isEmpty then some seen else none
  | fuel+1 => do
    let key :: rest := pending | return seen
    let deps ← dependencies program key
    let fresh := pendingKeys seen deps []
    close program (fresh ++ seen) (fresh ++ rest) fuel

def preservesOnRefusal (program : Checked) (name : String) (slot : Nat) : Bool :=
  let key := (name,slot)
  let budget := program.procs.foldl (fun n p => n+p.decl.args.length) 0
  (close program [key] [key] budget).isSome

end Vive.Values.Native.OutputCommit
