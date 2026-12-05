-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Clone.Instruction
import ViveProofs.Diagnostics.SourceRows.Invocations
import ViveProofs.Diagnostics.Signatures.Origin

/-! Distinguish an explicit fault from ordinary reified operations and generated control edges. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open KeyLower
open Vive.Source (Instruction)

def raw (row : Line) := row.words.takeWhile fun w => w != "->" && w != "else"

inductive FaultOrCall : Instr → Prop where
  | fault : FaultOrCall .fault
  | call (inv : SourceRows.IsCall op) : FaultOrCall (.step op y n)

abbrev ResultRows := List Instruction × Option (Slot × String)

private def Present (items : List Instruction) := ∃ i ∈ items, i.words = ["fault"]

private def Bound (line : Line) (ins : Instr) (pair : ResultRows) :=
  Present pair.1 → ins = .fault ∨ raw line = ["fault"]

private theorem explicit : Bound line .fault pair := fun _ => .inl rfl

private theorem safe {pair : ResultRows} (wide : pair.1.all fun ins => Signatures.multiple ins.words) :
    Bound line op pair := by
  rintro ⟨cmd,found,eq⟩
  have long := List.all_eq_true.mp wide cmd found
  simp [eq,Signatures.multiple] at long

private theorem direct : Bound line op ([.text (raw line)],extra) := by
  simp [Bound,Present,Instruction.words]
  exact .inr

private theorem jump : Bound line op ([.text (raw line),.text ["jump",name]],extra) := by
  simp [Bound,Present,Instruction.words]
  exact .inr

private theorem branch : Bound line op ([.text (raw line ++ ["->",a,b])],extra) := by
  rintro ⟨cmd,mem,eq⟩
  cases List.mem_singleton.mp mem
  change raw line ++ ["->",a,b] = ["fault"] at eq
  have size := congrArg List.length eq
  simp at size

private theorem bound (p named keyName d bindings locals line ins next) :
    Result.Ensures (Bound line ins) (reifyInstruction p named keyName d bindings locals line ins next) := by
  unfold reifyInstruction
  repeat' first
    | exact explicit
    | exact direct
    | exact jump
    | exact branch
    | exact safe rfl
    | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
    | split
    | intro _

private theorem no_call (call : SourceRows.IsCall op)
    (run : reifyInstruction p named keyName d bindings locals line (.step op y n) next = .ok result) :
    ¬ Present result.1 := by
  cases call
  simp only [reifyInstruction] at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  split at run <;> try contradiction
  cases Except.ok.inj run
  simp [Present,Instruction.words]

private theorem present {written : Line} (mem : written ∈ Clone.segment bindings line code extra)
    (eq : written.words = ["fault"]) : Present code := by
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    simp [Clone.snapshot,Line.words,Instruction.words] at eq
  obtain ⟨item,hit,rfl⟩ := List.mem_map.mp right
  exact ⟨item,hit,eq⟩

/-- An emitted fault requires an explicit source fault at the PC.
    The structural keys, temporaries and fallthrough jumps cannot
    introduce one on a body whose fault spellings were decoded. -/
theorem reified (typed : raw line = ["fault"] → FaultOrCall ins)
    (run : reifyInstruction p named keyName d bindings locals line ins next = .ok (code,extra))
    (mem : written ∈ Clone.segment bindings line code extra) (words : written.words = ["fault"]) :
    ins = .fault ∧ written = Clone.written bindings line (.text ["fault"]) := by
  have h := bound p named keyName d bindings locals line ins next
  unfold Result.Ensures at h
  have has := present mem words
  have cause : ins = .fault := by
    rcases h _ run has with yes|token
    · exact yes
    cases typed token with
    | fault => rfl
    | call x => exact (no_call x run has).elim
  subst ins
  rw [Clone.fault] at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
  exact ⟨rfl,by simpa [Clone.segment] using mem⟩

end ViveProofs.Diagnostics.Specialization
