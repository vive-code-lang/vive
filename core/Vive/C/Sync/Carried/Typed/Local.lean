-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Sample
import Vive.C.Sync.Carried.Script

/-! The inline operations of the shared cell are ordinary typed buffer instructions. A successful allocation reserves one credit, a put or take moves the entire value and leaves the ledger unchanged, and release retires that credit. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (world Cells atom)

abbrev Local := Carried.Local

def Local.permitted (policy : Core.RunPolicy) (mem : Memory) : Local → Prop
  | .init ok => (Core.Reference.request policy mem 1).1 = ok
  | _ => True

def Local.after_ (policy : Core.RunPolicy) (mem : Memory) : Local → Memory
  | .init _ => (Core.Reference.request policy mem 1).2
  | .free => Core.Reference.Library.SharedCell.dispose mem
  | _ => mem

abbrev Local.allowed (x : Sample) (s : Local) := s.permitted x.policy x.mem
abbrev Local.memory (x : Sample) (s : Local) := s.after_ x.policy x.mem

structure EffectAt (op : Core.Op) (s : Cells) (action : Local) where
  ok : Bool
  out : Cells
  simple : Segments.simple op
  exact_ : ∀ x : Sample, action.allowed x →
    runOp x.policy ((world x).slots s) x.mem op = .ok ⟨ok,(world x).slots out,action.memory x⟩

private def changeAt (op : Core.Op) (s : Cells) (act : Local) (simple : Segments.simple op)
    (i : Nat) (ledger : ∀ x : Sample, (world x).memory i = act.memory x) : Option (EffectAt op s act) := do
  let eff ← SharedCell.primitive op s 0
  if exact_ : eff.final = i ∧ eff.ok = true then
    return ⟨true,eff.out,simple,fun x _ => by
      have eq := eff.sound x
      dsimp only at eq
      rw [exact_.1,exact_.2,ledger] at eq
      exact eq⟩
  none

def effect? (op : Core.Op) (s : Cells) (event : Local) :
    Option (EffectAt op s event) :=
  match op,event with
  | .init i (.lit size),.init ok =>
    if one : size = 1 then
      some ⟨ok,if ok then s.set! i (atom .empty) else s,rfl,
        fun x h => one ▸ Segments.init_cell (world x) (v := atom .empty) rfl h _⟩
    else none
  | .put i j,.put => changeAt (.put i j) s .put rfl 0 (fun _ => rfl)
  | .take i j,.take => changeAt (.take i j) s .take rfl 0 (fun _ => rfl)
  | .releaseEmpty i,.free => changeAt (.releaseEmpty i) s .free rfl 1 (fun _ => rfl)
  | _,_ => none

end Vive.C.Sync.Carried.Typed
