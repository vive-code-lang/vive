-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.Core.IR.ExitMasks
import Vive.Analysis.Indexed

/-! Convert procedure declarations to callee occupancy and ordered return
    slots. The graph itself stores these facts without source declarations. -/
namespace Vive.Core.SSA

def signature (d : Proc) (typeAt : Ty → Ty := id) : Array Formal :=
  let args := d.args.toArray
  -- Each formal needs both ordinary exit masks.
  d.withExitMasks (2 * args.size) fun yes no =>
    args.map fun arg =>
      let s := {arg with ty := typeAt arg.ty}
      ⟨s.live,yes arg.name,no arg.name,s.sharedReferenceInput⟩

/-- Reading a declaration in order gives the occupancy and loan roles
    carried by its call sites, independently of the mask indexes. -/
theorem signature_toList (d : Proc) : (signature d).toList = d.args.map fun s =>
    ⟨s.live,d.liveOnExit true s,d.liveOnExit false s,s.sharedReferenceInput⟩ := by
  simp only [signature,Proc.withExitMasks,Proc.withExitMask,Analysis.withMembers,
    Array.toList_map,List.toList_toArray]
  rfl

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
  let onExit := fun ok => Thunk.mk fun _ =>
    d.withExitMask ok d.args.length fun kept =>
      Analysis.Indexed.filterMap d.args fun i s => if kept s.name then some i else none
  ⟨onExit true,onExit false⟩

abbrev Builder.returned (d : Proc) : Core.Instr → List Nat := (ExitSlots.ofDecl d).read

end Vive.Core.SSA
