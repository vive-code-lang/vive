-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Model
import Vive.Core.Reference.FrameOccupancy.Composition.Contract

/-! A typed pair adapter starts with a live buffer and one word
    per declared coordinate. Separate this public header from
    the arbitrary remaining state columns. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference FrameOccupancy
open Composition (Layout layout)
variable {k : Kind} {n : Nat} {rs : List Record} {d : Proc} {s : Slots}

def Header (rs : List Record) (d : Proc) (k : Kind) (n : Nat) :=
  d.args.length = k.width+n ∧ d.args[0]?.any (fun a => a.live && (a.ty matches .buf _)) = true ∧
    ∀ i ∈ List.range' 1 (k.width-1), d.args[i]?.any (fun a => a.live && layout rs a.ty == .word) = true

instance : Decidable (Header rs d k n) := by unfold Header; infer_instance

def number (s : Slots) (i : Nat) := match s[i]! with | some (.word x) => x | _ => 0

private theorem root (h : Header rs d k n) (typed : Composition.Inputs rs d s) :
    ∃ cap cells, s[0]! = some (.buffer cap cells) := by
  have present := h.2.1
  cases slot : d.args[0]? with
  | none => simp [slot] at present
  | some a =>
    simp only [slot,Option.any_some,Bool.and_eq_true] at present
    obtain ⟨v,hit,shape⟩ := typed.stored _ _ slot present.1
    split at present <;> try contradiction
    · rename_i t ty
      rw [ty] at shape
      cases shape
      exact ⟨_,_,hit⟩
    · cases present.2

private theorem coordinate_read (h : Header rs d k n) (typed : Composition.Inputs rs d s) (i : Nat) (lo : i > 0) (hi : i < k.width) :
    s[i]! = some (.word (number s i)) := by
  have present := h.2.2 i (by rw [List.mem_range']; exact ⟨i-1,by omega,by omega⟩)
  cases slot : d.args[i]? with
  | none => simp [slot] at present
  | some a =>
    simp only [slot,Option.any_some,Bool.and_eq_true,beq_iff_eq] at present
    obtain ⟨v,hit,shape⟩ := typed.stored _ _ slot present.1
    rw [present.2] at shape
    cases shape
    simp only [number,hit]

def Input.read (k : Kind) (cap : Nat) (cells : Array Reference.Value) (s : Slots) (policy : RunPolicy) (mem : Memory) : Input :=
  let i := if k.child then 3 else 1
  ⟨cap,cells,⟨number s 1,number s 2⟩,number s i,number s (i+1),number s (i+2),number s (i+3),fun j => s[k.width+j]!,policy,mem⟩

private theorem head (input : s[0]! = some (.buffer cap cells)) (h : Header rs d k n) (typed : Composition.Inputs rs d s) :
    let x := Input.read k cap cells s policy mem
    some x.owner :: (x.header k).map (fun w => some (.word w)) = (List.range k.width).map (fun i => s[i]!) := by
  let x := Input.read k cap cells s policy mem
  have order : x.header k = (List.range' 1 (k.width-1)).map (number s) := by cases k <;> rfl
  have positions : List.range k.width = 0 :: List.range' 1 (k.width-1) := by cases k <;> decide
  change some x.owner :: _ = _
  rw [positions,List.map_cons,order,List.map_map]
  rw [input]
  apply congrArg (List.cons (some x.owner))
  apply List.map_congr_left
  intro i mem
  obtain ⟨j,within,rfl⟩ := List.mem_range'.mp mem
  exact (coordinate_read h typed _ (by omega) (by omega)).symm

theorem Header.input (h : Header rs d k n) (typed : Composition.Inputs rs d s) (policy : RunPolicy) (mem : Memory) :
    ∃ x : Input, x.policy = policy ∧ x.mem = mem ∧ x.args k n = s := by
  obtain ⟨cap,cells,start⟩ := root h typed
  refine ⟨Input.read k cap cells s policy mem,rfl,rfl,?_⟩
  have first := head (policy:=policy) (mem:=mem) start h typed
  unfold Input.args frame
  rw [first]
  have cols : (List.range s.size).map (fun i => s[i]!) = s.toList := by
    apply List.ext_getElem
    · simp
    · intro i _ hit
      simp
      exact getElem!_pos s i hit
  rw [typed.arity,h.1,List.range_add,List.map_append,List.map_map] at cols
  exact (congrArg List.toArray cols).trans Array.toArray_toList

end Vive.Compiler.Correspondence.SlicePair
