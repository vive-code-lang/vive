-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

/-! Find the two assignments that rejoin after a comparison. The
    emitter selects one-bit literal differences. Validation can
    start from operands that become literals in the calling context. -/
namespace Vive.Core.LiteralBranches
structure Form where
  Input : Type
  arg : Input → Arg
  read : (a : Arg) → Option {v // arg v = a}

abbrev Form.literals : Form where
  Input := UInt64
  arg := .lit
  read
    | .lit v => some ⟨v,rfl⟩
    | .reg _ => none

abbrev Form.operands : Form := ⟨Arg,id,fun a => some ⟨a,rfl⟩⟩

inductive Hop (p : CheckedProc) : Nat → Nat → Prop where
  | stay : Hop p pc pc
  | jump (hit : p.code[pc]? = some (.jump dst)) : Hop p pc dst

def joinPoint (p : CheckedProc) (pc : Nat) : {n // Hop p pc n} :=
  match edge : p.code[pc]? with
  | some (.jump dst) => ⟨dst,.jump edge⟩
  | _ => ⟨pc,.stay⟩

def join? (p : CheckedProc) (a b : Nat) : Option {pc // Hop p a pc ∧ Hop p b pc} := do
  if same : a = b then return ⟨b,by subst a; exact .stay,.stay⟩
  let ⟨x,hx⟩ := joinPoint p a
  if h : x = b then return ⟨b,h ▸ hx,.stay⟩
  let ⟨y,hy⟩ := joinPoint p b
  if h : y = a then return ⟨a,.stay,h ▸ hy⟩
  if h : x = y then return ⟨y,h ▸ hx,hy⟩
  none

structure Arm (p : CheckedProc) (pc : Nat) (form : Form := .literals) where
  dst : Nat
  value : form.Input
  finish : Nat
  source : ∃ next failed, p.code[pc]? = some (.step (.set dst (form.arg value)) next failed) ∧ Hop p next finish

@[specialize] private def arm? (form : Form) (p : CheckedProc) (pc : Nat) : Option (Arm p pc form) :=
  match write : p.code[pc]? with
  | some (.step (.set dst a) next failed) => do
    let ⟨value,eq⟩ ← form.read a
    have found : p.code[pc]? = some (.step (.set dst (form.arg value)) next failed) := by rwa [eq]
    let ⟨finish,hop⟩ := joinPoint p next
    some ⟨dst,value,finish,⟨next,failed,found,hop⟩⟩
  | _ => none

def literalArm? (p : CheckedProc) (pc : Nat) : Option (Arm p pc) :=
  arm? .literals p pc

structure Select (p : CheckedProc) (yes no : Nat) (form : Form := .literals) where
  onTrue : Arm p yes form
  onFalse : Arm p no form
  sameSlot : onFalse.dst = onTrue.dst
  sameFinish : onFalse.finish = onTrue.finish

@[specialize] private def pair? (form : Form) (test : form.Input → form.Input → Bool)
    (p : CheckedProc) (yes no : Nat) : Option (Select p yes no form) := do
  let onTrue ← arm? form p yes
  let onFalse ← arm? form p no
  if same : onFalse.dst = onTrue.dst then
    if finish : onFalse.finish = onTrue.finish then
      guard (test onTrue.value onFalse.value)
      return ⟨onTrue,onFalse,same,finish⟩
  none

def assignments? (p : CheckedProc) (yes no : Nat) : Option (Select p yes no .operands) :=
  pair? .operands (fun _ _ => true) p yes no

def mask (onTrue onFalse : UInt64) := onTrue ^^^ onFalse

def find? (p : CheckedProc) (yes no : Nat) : Option (Select p yes no) :=
  pair? .literals (fun x y =>
    let bits := mask x y
    bits != 0 && bits &&& (bits - 1) == 0) p yes no

end Vive.Core.LiteralBranches
