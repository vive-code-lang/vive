import Vive.Core.IR.Program

/-! Rejoin two constant assignments when the selected words differ in one bit.
    Other incoming edges may still enter either source arm. -/
namespace Vive.Core.LiteralBranches

inductive Hop (p : CheckedProc) : Nat → Nat → Prop where
  | stay : Hop p pc pc
  | jump (hit : p.code[pc]? = some (.jump dst)) : Hop p pc dst

structure Arm (p : CheckedProc) (pc : Nat) where
  dst : Nat
  value : UInt64
  finish : Nat
  source : ∃ next failed, p.code[pc]? = some (.step (.set dst (.lit value)) next failed) ∧ Hop p next finish

private def arm? (p : CheckedProc) (pc : Nat) : Option (Arm p pc) :=
  match write : p.code[pc]? with
  | some (.step (.set dst (.lit value)) next failed) =>
    match exit : p.code[next]? with
    | some (.jump finish) => some ⟨dst,value,finish,⟨next,failed,write,.jump exit⟩⟩
    | _ => some ⟨dst,value,next,⟨next,failed,write,.stay⟩⟩
  | _ => none

structure Select (p : CheckedProc) (yes no : Nat) where
  onTrue : Arm p yes
  onFalse : Arm p no
  sameSlot : onFalse.dst = onTrue.dst
  sameFinish : onFalse.finish = onTrue.finish

def mask (onTrue onFalse : UInt64) := onTrue ^^^ onFalse

def find? (p : CheckedProc) (yes no : Nat) : Option (Select p yes no) := do
  let onTrue ← arm? p yes
  let onFalse ← arm? p no
  if same : onFalse.dst = onTrue.dst then
    if finish : onFalse.finish = onTrue.finish then
      let bits := mask onTrue.value onFalse.value
      guard (bits != 0 && bits &&& (bits - 1) == 0)
      return ⟨onTrue,onFalse,same,finish⟩
  none

end Vive.Core.LiteralBranches
