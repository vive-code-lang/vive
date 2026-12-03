-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Supply
import Vive.Compiler.Correspondence.Lexical.Pins
import Vive.Compiler.Correspondence.Lexical.Publication

/-! Reconstruct the ordered argument list at a call site. Each word
    equals its evaluated source operand. Each view refers to the
    named incoming descriptor with the callee's storage medium. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Borrowed (Actuals Formals)
abbrev gather (slots : Slots) (args : List Nat) := args.map fun i => slots[i]!
abbrev wires (args : Actuals) := args.map (some ∘ Borrowed.Actual.encode)

def supplies (s : State) (get : Roots → Packet → Option Actuals) (ins : List Nat) (values : Terms) :=
  ∀ {v slots width}, s.Valid v slots width →
    ∃ xs, get v.roots (values.eval v) = some xs ∧ gather slots ins = wires xs

private theorem live {slots : Slots} {i : Nat} (ok : slots[i]? = some v) : (slots : Slots)[i]! = v := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,ok]

private def matchInputs (s : State) : (fs : Formals) → (loans : List Loan) → (ins : List Nat) → (ts : Terms) →
    Result (PLift (supplies s (fun ctx ws => fs.supply ctx loans ws) ins ts))
  | [],[],[],[] => .ok ⟨fun _ => ⟨[],rfl,rfl⟩⟩
  | .word::fs,ls,i::ins,t::ts => do
    let ⟨x,read⟩ ← s.bank.operand (.reg i)
    let eq ← s.same x t
    let tail ← matchInputs s fs ls ins ts
    return ⟨fun {v} {slots} _ hv => by
      obtain ⟨xs,ok,match_⟩ := tail.down hv
      have present : slots[i]! = some (.word (t.eval v)) := by rw [←eq.down v hv.facts]; exact live (Bank.value hv.bank read)
      refine ⟨.word (t.eval v)::xs,?_,congr (congrArg List.cons present) match_⟩
      change (Formals.supply v.roots fs ls (Terms.eval v ts)).map _ = _
      rw [show Formals.supply _ _ _ _ = _ from ok]; rfl⟩
  | .view n k::fs,⟨root,false⟩::ls,i::ins,ts => do
    if fresh : n ∉ Formals.names fs then
      let head ← s.checkPort ⟨root,.ofView k,i⟩
      let tail ← matchInputs s fs ls ins ts
      return ⟨fun {v} {slots} _ hv => by
        obtain ⟨xs,ok,match_⟩ := tail.down hv
        obtain ⟨d,see,k,at_⟩ := head.down hv
        refine ⟨.view d::xs,?_,congr (congrArg List.cons (live at_)) match_⟩
        dsimp only at see k ok
        simp [Formals.supply,Loan.take,see,k,fresh,ok]⟩
    throw "repeated view name"
  | _,_,_,_ => .error "call argument layouts differ"

def givenAt (s : State) (fs : Formals) (key : Request) (ins : List Nat) (ts : Terms) :=
  supplies s (fun ctx ws => fs.provide ctx key ws) ins ts

def State.preflight (s : State) (fs : Formals) (key : Request) (ins : List Nat) (ts : Terms) :
    Result (PLift (givenAt s fs key ins ts)) :=
  match key with
  | .procedure _ loans => matchInputs s fs loans ins ts
  | _ => .error "expected a procedure request"

private theorem gather_vacant (vac : vacant slots outs) :
    gather slots outs = List.replicate outs.length none := by
  induction outs with
  | nil => rfl
  | cons i tail ih =>
    have head := live (vac i (by simp))
    have rest := ih (fun j hj => vac j (by simp [hj]))
    simp only [gather,List.map_cons,List.length_cons,List.replicate_succ,head]
    exact congrArg (List.cons _) rest

theorem preflight (terms : gather slots ins = wires args) (vac : vacant slots outs) :
    prepareCall slots (ins ++ outs) [] = .ok (some (Borrowed.callArgs args outs.length,[])) := by
  change Except.ok (some ((gather slots (ins ++ outs)).toArray,[])) = _
  rw [show gather slots (ins++outs) = gather slots ins ++ gather slots outs from List.map_append,terms,gather_vacant vac]
  rfl

end Vive.Compiler.Correspondence.Lexical
