-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Sample
import Vive.C.Sync.Carried.Script

/-! The inline operations of the shared cell are ordinary typed buffer instructions. A successful allocation reserves one credit, a put or take moves the entire value and leaves the ledger unchanged, and release retires that credit. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {s : Scenario} {d : Decision}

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

private theorem init_ (yes : (Core.Reference.request x.policy x.mem 1).1 = ok) (slots : Cells) :
    runOp x.policy ((world x).slots slots) x.mem (.init i (.lit 1)) =
      .ok ⟨ok,(world x).slots (if ok then slots.set! i (atom .empty) else slots),(Core.Reference.request x.policy x.mem 1).2⟩ := by
  simp only [runOp,readArg,bind,Except.bind,pure,Except.pure]
  change (let (allowed,mem) := Core.Reference.request x.policy x.mem 1
    if !allowed then Except.ok (Core.Reference.Effect.mk false ((world x).slots slots) mem)
    else Except.ok ⟨true,((world x).slots slots).set! i (some (.buffer 1 #[])),mem⟩) = _
  cases h : Core.Reference.request x.policy x.mem 1
  rw [h] at yes
  cases ok <;> simp_all [Env.put,atom,SharedCell.empty,-Array.set!_eq_setIfInBounds] <;> rfl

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
      some ⟨ok,if ok then s.set! i (atom .empty) else s,rfl,fun _ h => one ▸ init_ h _⟩
    else none
  | .put i j,.put => changeAt (.put i j) s .put rfl 0 (fun _ => rfl)
  | .take i j,.take => changeAt (.take i j) s .take rfl 0 (fun _ => rfl)
  | .releaseEmpty i,.free => changeAt (.releaseEmpty i) s .free rfl 1 (fun _ => rfl)
  | _,_ => none

theorem EffectAt.turn {w : World} {loc : Cursor p} {event : Local}
    (act : EffectAt op loc.current.slots event) (site : loc.code = some (.step op yes no))
    (mem : w.memory = x.mem) (ok : loc.at (world x) a) (allows : event.allowed x) :
    ∃ next, Hosted.select drv p options x.policy permit a (w,h) = .ok (.active next,{w with memory := event.memory x},h) ∧
      (loc.goto (if act.ok then yes else no) act.out).at (world (x.withMem (event.memory x))) next := by
  have here := Segments.Cursor.instruction site ok
  obtain ⟨banks,saved,kept,rfl⟩ := ok
  have call := act.exact_ x allows
  rw [←mem] at call
  obtain ⟨bs,moved⟩ := Segments.local_ (p := p) (cfg := options) here act.simple call
  exact ⟨_,Segments.selected (Segments.simple_ordinary here act.simple) moved,
    retained (cur := loc.goto (if act.ok then yes else no) act.out) (x := x) ⟨bs,saved,kept,rfl⟩ _⟩

end Vive.C.Sync.Carried.Typed
