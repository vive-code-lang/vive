-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Sample
import Vive.C.Sync.Lock.Typed.Message

/-! Check the four singleton instructions at the actual source cursor. Initial allocation consumes the source policy’s request; a successful put consumes a word, a take moves it to the destination, and release of the empty buffer returns its reservation credit. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
variable {cfg : Config} {b : Bool} {x : Sample cfg b}

def Local.permitted (policy : Core.RunPolicy) (mem : Memory) : Local W → Prop
  | .init ok => (Core.Reference.request policy mem 1).1 = ok
  | _ => True

def Local.after_ (policy : Core.RunPolicy) (mem : Memory) : Local W → Memory
  | .init _ => (Core.Reference.request policy mem 1).2
  | .free => Core.Reference.Library.SharedCell.dispose mem
  | _ => mem

abbrev Local.allowed (x : Sample cfg b) (s : Local Term) := s.permitted x.policy x.mem
abbrev Local.memory (x : Sample cfg b) (s : Local Term) := s.after_ x.policy x.mem

theorem Local.allowed_map (s : Local Term) :
    (s.map x.eval).permitted x.policy x.mem = s.allowed x := by cases s <;> rfl

theorem Local.after_map (s : Local Term) :
    (s.map x.eval).after_ x.policy x.mem = s.memory x := by cases s <;> rfl

structure EffectAt (cfg : Config) (b : Bool) (op : Core.Op) (s : Frame) (action : Local Term) where
  ok : Bool
  out : Frame
  simple : Segments.simple op
  exact_ : ∀ x : Sample cfg b, action.allowed x →
    runOp x.policy ((env x).slots s) x.mem op = .ok ⟨ok,(env x).slots out,action.memory x⟩

def effect? (cfg : Config) (b : Bool) (op : Core.Op) (s : Frame) (event : Local Term) :
    Option (EffectAt cfg b op s event) :=
  match op,event with
  | .init i (.lit size),.init ok =>
    if one : size = 1 then
      some ⟨ok,if ok then s.set! i (item none) else s,rfl,
        fun x h => one ▸ Segments.init_cell (env x) (v := item none) rfl h _⟩
    else none
  | .put i j,.put val =>
    if h : s[i]? = some (item none) ∧ s[j]? = some (field val) then
      some ⟨true,(s.set! j .vacant).set! i (item (some val)),rfl,fun x _ => by
        have get : liveAt ((env x).slots s) i = .ok (.buffer 1 #[]) := (env x).live h.1 rfl
        have word_ := (env x).live h.2 (word x val)
        rw [put_at get word_,Env.put,Env.put]
        rfl⟩
    else none
  | .take i j,.take val =>
    if h : s[i]? = some (item (some val)) then
      some ⟨true,(s.set! i (item none)).set! j (field val),rfl,fun x _ => by
        have get : liveAt ((env x).slots s) i = .ok (.buffer 1 #[.word (x.eval val)]) := (env x).live h rfl
        rw [take_buffer get,Env.put,Env.put,word]
        rfl⟩
    else none
  | .releaseEmpty i,.free =>
    if h : s[i]? = some (item none) then
      some ⟨true,s.set! i .vacant,rfl,fun x _ => by
        have get : liveAt ((env x).slots s) i = .ok (.buffer 1 #[]) := (env x).live h rfl
        simp only [runOp,get,Env.put,bind,Except.bind,pure,Except.pure]
        rfl⟩
    else none
  | _,_ => none

end Vive.C.Sync.Lock.Typed
