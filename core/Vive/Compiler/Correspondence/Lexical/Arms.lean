-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Scalar

/-! A pattern selects an alternative by its declared ordinal. Each bound
    name snapshots one projection of the scrutinee in the arm's scope.
    A catch-all arm or a record unpack needs no tag test. -/
namespace Vive.Compiler.Correspondence.Lexical
structure Arm where
  tag : Option Nat := none
  names : Bindings := []
  deriving Inhabited

abbrev Arms := Array Arm

def Pattern.arm (p : Pattern) : Arm := ⟨some p.ordinal,p.bindings⟩

def Arm.accepts (a : Arm) (ws : Packet) := a.tag.all (fun i => ws.head?.map UInt64.toNat == some i)

def Arms.select (arms : Arms) (ws : Packet) :=
  (List.finRange arms.size).find? fun i => arms[i].accepts ws

theorem Arms.selected {arms : Arms} {i : Fin arms.size} (h : arms.select ws = some i) :
    ∀ k ∈ arms[i].tag, ws.head?.map UInt64.toNat = some k := by
  have ok := List.find?_some h
  change arms[i].accepts ws = true at ok
  cases htag : arms[i].tag with
  | none => simp
  | some t => rw [Arm.accepts,htag] at ok; simpa using ok

def Bindings.capture (ns : Bindings) (xs : Packet α) : Scope (Packet α) :=
  ns.map (fun (name,p) => (.named name.text,p.get xs))

def Arm.scope (a : Arm) (ws : Packet α) (vars : Scope (Packet α)) : Scope (Packet α) :=
  a.names.capture ws ++ vars

@[simp] theorem Arm.closes (a : Arm) (ws : Packet α) (vars : Scope (Packet α)) :
    (a.scope ws vars).drop a.names.length = vars := by simp [scope,Bindings.capture]

theorem Arm.maps (a : Arm) (ws : Packet α) (vars : Scope (Packet α)) (f : α → β) :
    (a.scope ws vars).mapValues (List.map f) = a.scope (ws.map f) (vars.mapValues (List.map f)) := by
  simp [scope,Bindings.capture,Scope.mapValues,Function.comp_def]

end Vive.Compiler.Correspondence.Lexical
