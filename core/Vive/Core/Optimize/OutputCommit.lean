-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SlotUse
import Vive.Analysis.Reachable.Fold

namespace Vive.Core.OutputCommit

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
  s.ty.isBorrowed || s.origins.isSome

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
      if p.decl.nativeLeaf.isSome then some [] else scan p key.2 p.code.toList []
    else none

/-- Follow only the producers of this descriptor. Recursive edges revisit
    the same procedure and formal. An unsupported producer keeps the output staged. -/
def preservesOnRefusal (program : Checked) (name : String) (slot : Nat) : Bool :=
  (Analysis.Reachable.extendFromRoots [(name,slot)]
    (fun key => (dependencies program key).elim (.error "unsupported producer") .ok) {}).isOk

end Vive.Core.OutputCommit
