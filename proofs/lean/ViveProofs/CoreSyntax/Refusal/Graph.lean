-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Refusal.Resolve

/-! VC-003. Relate the instructions produced by body resolution to a
    request in its original prepared body. Temporary place lowering
    and later scheduling may relocate these addresses further. -/
namespace ViveProofs.CoreSyntax.Refusal
open Vive.Core
open Check (expandRefusals resolveLine)
open Admission (resolution)

variable {p : Program} {scope : ProcedureScope} {prepared : Check.Elaboration.Body}
variable {code : Array Instr} {pc : Nat}

private theorem resolved (rows : Decode.Rows (resolution p scope prepared) code)
    (src : (expandRefusals prepared.decl).body[pc]? = some line) :
    ∃ ins, code[pc]? = some ins ∧
      resolveLine p (resolution p scope prepared).operands (Decode.index (expandRefusals prepared.decl).labels)
        prepared.decl.body.size pc line (prepared.callAt pc) = .ok ins := by
  obtain ⟨ins,at_,h,_⟩ := rows.at_index src
  rw [← Decode.resolveLine_iff,Decode.label_index] at h
  exact ⟨ins,at_,h⟩

theorem Target.returns (target : Target prepared.decl (expandRefusals prepared.decl) dest)
    (rows : Decode.Rows (resolution p scope prepared) code) (ordinary : prepared.callAt dest = none) :
    code[dest]? = some (.ret false) := by
  obtain ⟨line,s,src⟩ := target.instruction
  obtain ⟨ins,addr,hit⟩ := resolved rows s
  rw [ordinary] at hit
  have ret : Decode.Control (Decode.Label (Decode.index (expandRefusals prepared.decl).labels)) line.words (.ret false) :=
    src.symm ▸ .err
  cases Except.ok.inj (hit.symm.trans ret.read)
  exact addr

def Observed (prepared : Check.Elaboration.Body) (code : Array Instr) (pc : Nat) (op : Op) :=
  ∃ dest, Target prepared.decl (expandRefusals prepared.decl) dest ∧ op.mayFail = true ∧
    pc+1 < prepared.decl.body.size ∧ code[pc]? = some (.step op (pc+1) dest) ∧
    (prepared.callAt dest = none → code[dest]? = some (.ret false))

private theorem available (src : prepared.decl.body[pc]? = some line) (ask : Request line) :
    ∃ dest, Target prepared.decl (expandRefusals prepared.decl) dest :=
  (expanded _).target ⟨line,Array.mem_of_getElem? src,ask⟩

theorem call_request (done : (resolution p scope prepared).code = .ok code)
    (src : prepared.decl.body[pc]? = some line) (ask : Request line)
    (call : prepared.callAt pc = some (op,.propagate)) : Observed prepared code pc op := by
  have rows := Decode.decoded _ done
  obtain ⟨dest,target⟩ := available src ask
  obtain ⟨ins,at_,rule⟩ := resolved rows ((expanded _).original src)
  rw [call,Decode.prepared_iff,propagate_iff target.named] at rule
  obtain ⟨possible,inside,rfl⟩ := rule
  exact ⟨dest,target,possible,inside,at_,target.returns rows⟩

theorem raw_request (done : (resolution p scope prepared).code = .ok code)
    (src : prepared.decl.body[pc]? = some line) (ask : Request line) (words_ : line.words = words ++ ["?"])
    (args : ∀ w ∈ words, Decode.operand w) (ordinary : prepared.callAt pc = none) :
    ∃ op, Decode.Primitive p (resolution p scope prepared).operands words op line.resolvedCall line.literalTable ∧
      Observed prepared code pc op := by
  have rows := Decode.decoded _ done
  obtain ⟨dest,target⟩ := available src ask
  obtain ⟨ins,at_,rule⟩ := resolved rows ((expanded _).original src)
  rw [ordinary,raw_iff ask words_ args target.named] at rule
  obtain ⟨op,primitive,possible,inside,rfl⟩ := rule
  exact ⟨op,primitive,dest,target,possible,inside,at_,target.returns rows⟩

theorem prepared_label (n : String) (source : n ≠ Check.refusalLabel) :
    (resolution p scope prepared).labels[n]? = prepared.decl.labels.lookup n := by
  rw [Decode.label_index,Decode.index_lookup,(expanded _).lookup source]

theorem resolved_bounded (done : (resolution p scope prepared).code = .ok code)
    (labels : ∀ addr ∈ prepared.decl.labels, addr.2 < prepared.decl.body.size) :
    ∀ ins ∈ code, Decode.Bounded code.size ins := by
  have rows := Decode.decoded _ done
  have expanded := expanded prepared.decl
  refine rows.bounded ?_ expanded.length.1
  rw [Decode.label_index]
  exact Decode.index_bounds (expanded.bounds labels)

end ViveProofs.CoreSyntax.Refusal
