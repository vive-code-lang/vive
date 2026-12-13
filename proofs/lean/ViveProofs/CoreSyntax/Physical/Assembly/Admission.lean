-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Operands
import ViveProofs.Grammar.Identifier
import Vive.Core.Check.Names

/-! Conditions imposed on each native assembly leaf. Capability
    probes contain only target requirements. Refusal retains input
    occupancy and success publishes every fresh output. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core (Proc Record ForeignMode Slot)
open Vive.Core.Assembly (InputMode Variant)
open Vive.Core.Foreign (assemblyNames checkOperands checkInstruction checkReadOnly checkShape)
open Grammar.Lexical (Name)

def Probe (d : Proc) (vs : List Variant) :=
  (∃ v ∈ vs, v.instructions.isEmpty) → d.args = [] ∧ ∀ v ∈ vs, v.instructions.isEmpty ∧ v.clobbers = []

def Live (d : Proc) :=
  ∀ s ∈ d.args, d.liveOnExit false s = s.live ∧ (s.live = true ∨ d.liveOnExit true s = true)

def Names (d : Proc) :=
  (∀ n ∈ assemblyNames d.args, Name n) ∧ (assemblyNames d.args).Nodup

def NamedInput (s : Slot) (name : String) (mode : InputMode) :=
  s.live = true ∧ ((Vive.Core.Foreign.assemblyInteger s.ty = true ∧ name = s.name) ∨
    (mode = .scratch ∧ Vive.Core.Foreign.assemblyView s.ty = true ∧ (name = s.name ∨ name = s.name ++ "_len")))

def InputModes (args : List Slot) (v : Variant) :=
  ∀ input ∈ v.inputModes, v.inputMode? input.1 = some input.2 ∧ ∃ s ∈ args, NamedInput s input.1 input.2

def Conditions (d : Proc) (vs : List Variant) :=
  Probe d vs ∧ Live d ∧ Names d ∧ (∀ v ∈ vs, Operands d.args (assemblyNames d.args) v) ∧
    ∀ v ∈ vs, InputModes d.args v

def Interface (d : Proc) (vs : List Variant) :=
  d.isPrivate = true ∧ d.foreignMode = .noescape ∧ Conditions d vs

def ReadOnly (d : Proc) :=
  ∀ i ∈ d.requiredReadOnly, (d.args[i]?.map (·.ty.byteCarrier)) ≠ some .mutbytes

def Admitted (d : Proc) (records : List Record) (vs : List Variant) :=
  d.isPrivate = true ∧ d.foreignMode = .noescape ∧ checkShape d records = .ok () ∧ ReadOnly d ∧ Conditions d vs

theorem Admitted.frame (h : Admitted d rs vs) : Interface d vs := ⟨h.1,h.2.1,h.2.2.2.2⟩

theorem unit_bind (a : Except String Unit) (f : Unit → Except String α) :
    (a >>= f) = .ok x ↔ a = .ok () ∧ f () = .ok x := by
  cases a with
  | ok u => cases u; simp [bind,Except.bind]
  | error _ => simp [bind,Except.bind]

theorem all_iff (xs : List α) (f : α → Except String Unit) :
    forM xs f = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  induction xs <;> simp [List.forM_cons,unit_bind, *, pure,Except.pure]

theorem branch (q : Prop) [Decidable q] (a b : Except String Unit) :
    (if q then a else b) = .ok () ↔ (q ∧ a = .ok ()) ∨ (¬q ∧ b = .ok ()) := by split <;> simp_all

private theorem read_only_iff (arg : Option Slot) :
    checkReadOnly arg = .ok () ↔ arg.map (·.ty.byteCarrier) ≠ some .mutbytes := by
  cases arg <;> simp [checkReadOnly,branch,pure,Except.pure,throw]

theorem input_modes_iff : Vive.Core.Foreign.checkInputModes args v = .ok () ↔ InputModes args v := by
  have input_ok (s : Slot) (name : String) (mode : InputMode) :
      Vive.Core.Foreign.assemblyInput s name mode = true ↔ NamedInput s name mode := by
    simp [Vive.Core.Foreign.assemblyInput, NamedInput, and_assoc]
  simp [Vive.Core.Foreign.checkInputModes, InputModes, input_ok, all_iff, unit_bind, branch, pure, Except.pure, throw]

theorem admitted_iff (selected : (d : Proc).nativeLeaf = some (.assembly vs)) :
    checkInstruction d records = .ok () ↔ Admitted d records vs := by
  by_cases p : ∃ v ∈ vs, v.instructions = #[] <;>
    simp [p,Admitted,ReadOnly,read_only_iff,Conditions,checkInstruction,selected,unit_bind,branch,all_iff,Probe,Names,Live,pure,Except.pure,throw,
    operands_iff,input_modes_iff,Grammar.Lexical.name_iff,Vive.allDistinct_iff,and_assoc]

theorem Interface.output (ok : Interface d vs) (target : v ∈ vs) (arg : s ∈ d.args) (fresh : s.live = false) :
    d.liveOnExit false s = false ∧ d.liveOnExit true s = true ∧
      ∃ line ∈ v.instructions.toList, Written s.name line.toList := by
  obtain ⟨_,_,_,live,_,refs,_⟩ := ok
  obtain ⟨hold,ret⟩ := live s arg
  exact ⟨hold.trans fresh,ret.resolve_left (by simp [fresh]),(refs v target).output arg fresh⟩

end ViveProofs.CoreSyntax.Physical.Assembly
