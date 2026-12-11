-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.Core.IR.Declarations
import Vive.Analysis.NameIndex

/-! Convert procedure declarations to callee occupancy and ordered return
    slots. The graph itself stores these facts without source declarations. -/
namespace Vive.Core.SSA

def signature (d : Proc) (typeAt : Ty → Ty := id) : Array Formal :=
  let args := d.args.toArray
  -- Each formal needs both ordinary exit masks.
  let queries := 2 * args.size
  Analysis.NameIndex.withMembers queries d.yes fun yes =>
    Analysis.NameIndex.withMembers queries d.no fun no =>
      args.map fun arg =>
        let s := {arg with ty := typeAt arg.ty}
        ⟨s.live,yes arg.name,no arg.name,s.sharedReferenceInput⟩

def signatures (procs : List Proc) : Signatures :=
  procs.foldl (fun calls d => calls.insert d.name (signature d)) {}

/-- Create this pair before walking the instructions. Each used exit
    computes its live formal slots once, in declaration order. -/
structure ExitSlots where
  success : Thunk (List Nat)
  refusal : Thunk (List Nat)

def ExitSlots.read (slots : ExitSlots) : Core.Instr → List Nat
  | .ret true => slots.success.get | .ret false => slots.refusal.get | _ => []

def ExitSlots.ofDecl (d : Proc) : ExitSlots :=
  let formals := d.args.zipIdx
  let onExit := fun ok => Thunk.mk fun _ =>
    Analysis.NameIndex.withMembers d.args.length (if ok then d.yes else d.no) fun kept =>
      formals.filterMap fun (s,i) => if kept s.name then some i else none
  ⟨onExit true,onExit false⟩

abbrev Builder.returned (d : Proc) : Core.Instr → List Nat := (ExitSlots.ofDecl d).read

end Vive.Core.SSA
