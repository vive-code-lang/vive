-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Interaction
import Vive.Compiler.Correspondence.Lexical.Passage

/-! An internal frame can carry out a single pending source request.
    Its preparation and both cleanup paths are checked by symbolic
    execution of the selected instructions. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World Activated activation)

structure Bridge (w : Worker) (s : State) (key : Request) (args : Terms) where
  modes : List (Option Row)
  out : Option Row → Passage.Exit
  sound : ∀ {σ : Type} {v slots p policy} {oracle : Provider.Oracle σ} {calls meaning world},
    Agreement w.imports p policy oracle calls meaning (Valuation.roots v) → s.Valid v slots w.proc.decl.slots.length →
    Follows (activation p policy oracle calls) meaning (.ask key (args.eval v) .done)
      world ((Site.here 0).pack w.proc slots world) (receipt w.proc modes (fun r => (out r).node) v) 0

namespace Bridge

def read (w : Worker) (s : State) (key : Request) (args : Terms) : Result (Bridge w s key args) := do
  let pending := fun x => match x with | Site.here pc => Interaction.atPC w.proc pc | _ => false
  let ⟨⟨.here i,t⟩,start⟩ ← Passage.seek w.proc args pending (w.proc.code.size+1) (.here 0 s) | throw "missing inner request"
  let d ← Interaction.read w i t key args
  let ⟨out,ends⟩ ← Passage.exits w.proc d.next d.modes
  return ⟨d.modes,out,by
    intro σ v slots p policy oracle calls meaning world agree valid
    apply start valid
    intro _ ready
    apply d.issue agree ready
    rintro value after_ stop ⟨r,mem,fit,store,h,rfl⟩
    exact ends r mem h fun carried => .done ⟨r,mem,fit,_,carried,rfl⟩⟩

variable {w : Worker} {s : State} {args : Terms} (b : Bridge w s key args)

def returns (v : Valuation) (value : Option Packet) (stop : Machine.Stop) :=
  ∃ r ∈ b.modes, fitsReply r value ∧ ∃ ret, (b.out r).state.Valid (v.next value) ret w.proc.decl.slots.length ∧
    stop = .returned (b.out r).flag ret

theorem forward (a : Agreement w.imports p policy oracle calls meaning (Valuation.roots v))
    (h : s.Valid v slots w.proc.decl.slots.length) (r : meaning ⟨key,args.eval v,value⟩ world last) :
    ∃ stop, Activated p policy oracle calls ⟨w.proc,0,slots⟩ world.1 world.2 stop last.1 last.2 ∧ b.returns v value stop := by
  obtain ⟨n,_,run,⟨mode,mem,fit,ret,valid,rfl⟩,_⟩ := (b.sound a h).forward (.ask .done) (.cons r .nil)
  exact ⟨_,⟨n,run⟩,mode,mem,fit,ret,valid,rfl⟩

theorem backward (a : Agreement w.imports p policy oracle calls meaning (Valuation.roots v))
    (h : s.Valid v slots w.proc.decl.slots.length) (run : Activated p policy oracle calls ⟨w.proc,0,slots⟩ m host stop result z) :
    ∃ value, meaning ⟨key,args.eval v,value⟩ (m,host) (result,z) ∧ b.returns v value stop := by
  obtain ⟨n,path⟩ := run
  obtain ⟨val,log,world,i,_,j,events,trace,⟨mode,mem,fit,ret,valid,rfl⟩,_,tail,_⟩ :=
    (b.sound (world := (m,host)) a h).backward path True.intro
  have eq : log = [⟨key,args.eval v,val⟩] := by cases events with | ask e => cases e; rfl
  rw [eq] at trace
  have r : meaning ⟨key,args.eval v,val⟩ (m,host) world := by cases trace with | cons r rest => cases rest; exact r
  rcases world with ⟨last,final⟩
  generalize words : ([] : List Empty) = rest at tail
  cases tail with
  | nil => exact ⟨_,r,mode,mem,fit,ret,valid,rfl⟩
  | cons bad _ => cases bad

end Bridge

end Vive.Compiler.Correspondence.Lexical
