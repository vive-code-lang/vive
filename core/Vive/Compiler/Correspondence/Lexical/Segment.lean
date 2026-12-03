-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Target

/-! Validate a straight-line region and its alternative exits. Each
    successor can stop at an independently checked continuation.
    Reaching the same instruction twice belongs to a loop obligation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (Span)

abbrev Goal := Inputs → Site → Slots → Prop

def Settled (q : CheckedProc) (goal : Goal) (x : Node) : Prop :=
  ∀ {v s}, x.state.Valid v s q.decl.slots.length → goal v x.site s

def Delivers (q : CheckedProc) (goal : Goal) (minimum : Nat) (x : Node) : Prop :=
  ∀ {v s}, x.state.Valid v s q.decl.slots.length → ∃ n y t, goal v y t ∧ minimum ≤ n ∧
    ∀ p policy m, Span p policy n (x.site.target q s m) (y.target q t m)

private theorem finish (h : Settled q goal x) : Delivers q goal 0 x :=
  fun seen => ⟨0,_,_,h seen,Nat.le_refl _,fun _ _ _ => .nil⟩

private theorem visit (m : Move q pc s)
    (valid : ∀ next ∈ m.children, Delivers q goal (minimum-1) next) :
    Delivers q goal minimum (.here pc s) := by
  intro v t seen
  obtain ⟨next,inside,u,facts,first⟩ := m.valid seen
  obtain ⟨n,y,w,res,bnd,rest⟩ := valid next inside facts
  exact ⟨n+1,y,w,res,by omega,fun p policy m => .next (first p policy m) (rest p policy m)⟩

def verifyAll {P : α → Prop} (check : (x : α) → Result (PLift (P x))) :
    (xs : List α) → Result (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let p ← check x
    let q ← verifyAll check xs
    return ⟨List.forall_mem_cons.mpr ⟨p.down,q.down⟩⟩

def search (q : CheckedProc) (goal : Goal) (accept : (x : Node) → Result (PLift (Settled q goal x)))
    (stops : List Nat) (fuel minimum : Nat) (x : Node) : Result (PLift (Delivers q goal minimum x)) := do
  let boundary := match x.site with | .stop _ => true | .here pc => stops.contains pc
  if ok : minimum = 0 then
    if boundary then
      let h ← accept x
      return ⟨ok ▸ finish h.down⟩
  match fuel, x with
  | 0, _ => throw "cycle before the next lexical boundary"
  | k+1, ⟨.here pc,s⟩ =>
    let m ← Move.read q pc s
    let all ← verifyAll (search q goal accept stops k (minimum-1)) m.children
    return ⟨visit m all.down⟩
  | _, ⟨.stop _,_⟩ => throw "no step before a terminal exit"

end Vive.Compiler.Correspondence.Lexical
