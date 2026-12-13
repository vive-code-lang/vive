-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask
import Vive.Core.Check.LenderNames
import Vive.Core.IR.ExitMasks
import Vive.Core.IR.Operands

/-! A read, write or loan binding at one instruction, before lifetime insertion. -/
namespace Vive.Core.Check.LoanLiveness

/-- Reads before an operation and definitions on each exit. Failure of a primitive
    preserves its inputs. Calls use the callee's two occupancy signatures. -/
structure Edge where
  written : BitMask := 0
  live : BitMask := 0
  deriving Inhabited

structure Uses where
  read : BitMask := 0
  yes : Edge := {}
  no : Edge := {}
  parents : List (Nat × Nat) := []
  deriving Inhabited

open BitMask (bit)

export Vive.BitMask (without)

private def Edge.define (e : Edge) (mask : BitMask) (live : Bool) : Edge :=
  ⟨e.written ||| mask, if live then e.live ||| mask else e.live⟩

abbrev maskOf := BitMask.ofList

/-- Candidate parent links introduced by a primitive. A declared origin
    takes precedence over the link inferred from the instruction. -/
private def parentLinks (slots : Array Slot) : Op → List (Nat × Nat)
  | .host (.shareBytes dst src) | .lendOctets dst src
  | .object (.reborrow dst src)
  | .object (.lend dst src ..) | .object (.view dst src ..) | .object (.project dst src ..)
  | .borrow dst src _ | .borrowCell dst src _
  | .openSlice dst src .. | .openSpan dst src .. | .openWindow ⟨dst,src,_,_,_⟩
  | .compactLast dst src | .move src dst => [(dst,src)]
  | .host (.table dst home rows) => (home :: rows).map (dst, ·)
  | .host (.get dst src _) => if slots[dst]!.ty == Ty.bytes then [(dst,src)] else []
  | .caseOf src _ fields _ | .unpack src fields => fields.map (·,src)
  | _ => []

private def primitiveUses (slots : Array Slot) (op : Op) : Uses :=
  let info := op.foldOperands ({} : Uses) (fun u role i =>
    let mask := bit i
    match role with
    | .read | .address | .actual => {u with read := u.read ||| mask}
    | .update => {u with read := u.read ||| mask, yes := u.yes.define mask true}
    | .write => {u with yes := u.yes.define mask true}
    | .take => {u with read := u.read ||| mask, yes := u.yes.define mask false}
    | .clear => {u with yes := u.yes.define mask false}) (fun u _ => u)
  let parents := (parentLinks slots op).filter fun (i,_) => slots[i]!.ty.isLoan && slots[i]!.origins.isNone
  {info with parents}

def uses (callees : Std.HashMap String Proc) (d : Proc) (slots : Array Slot) : Instr → Uses
  | .ret ok => d.withExitMask ok d.args.length fun kept =>
    {read := Analysis.Indexed.foldl d.args 0 fun bits i s =>
      if kept s.name then bits ||| bit i else bits}
  | .step (.call name _ args windows) .. =>
    let callee := callees.get! name
    let bindings := callee.args.zip args
    let width := args.length
    let bound := callee.boundLenders width bindings
    callee.withExitMasks width fun yes no => Id.run do
      let mut info : Uses := {}
      for (formal,i) in bindings do
        let mask := bit i
        if formal.live then info := {info with read := info.read ||| mask}
        info := {info with yes := info.yes.define mask (yes formal.name), no :=
          if windows.isEmpty then info.no.define mask (no formal.name) else
            {info.no with live := info.no.live ||| (if no formal.name then mask else 0)}}
        if slots[i]!.origins.isNone then
          for n in formal.roots do
            if let some parent := bound.get n then
              info := {info with parents := (i,parent) :: info.parents}
      return info
  | .step (.endLoans loans) .. =>
    let read := maskOf loans
    {read, yes := {written := read}}
  | .step op .. => primitiveUses slots op
  | _ => {}

end Vive.Core.Check.LoanLiveness
