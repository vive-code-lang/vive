-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Sample
import Vive.C.Sync.Lock.Typed.Message

/-! Check the four singleton instructions at the actual source cursor. Initial allocation consumes the source policy’s request; a successful put consumes a word, a take moves it to the destination, and release of the empty buffer returns its reservation credit. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}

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

private theorem init_ (yes : (Core.Reference.request x.policy x.mem 1).1 = ok) (slots : Frame) :
    runOp x.policy ((env x).slots slots) x.mem (.init i (.lit 1)) =
      .ok ⟨ok,(env x).slots (if ok then slots.set! i (item none) else slots),(Core.Reference.request x.policy x.mem 1).2⟩ := by
  simp only [runOp,readArg,bind,Except.bind,pure,Except.pure]
  change (let (allowed,mem) := Core.Reference.request x.policy x.mem 1
    if !allowed then Except.ok (Core.Reference.Effect.mk false ((env x).slots slots) mem)
    else Except.ok ⟨true,((env x).slots slots).set! i (some (.buffer 1 #[])),mem⟩) = _
  cases h : Core.Reference.request x.policy x.mem 1
  rw [h] at yes
  cases ok <;> simp_all [Env.put,content,Core.Reference.Library.SharedCell.empty,-Array.set!_eq_setIfInBounds]

def effect? (cfg : Config) (b : Bool) (op : Core.Op) (s : Frame) (event : Local Term) :
    Option (EffectAt cfg b op s event) :=
  match op,event with
  | .init i (.lit size),.init ok =>
    if one : size = 1 then
      some ⟨ok,if ok then s.set! i (item none) else s,rfl,fun x h => one ▸ init_ h _⟩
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

theorem EffectAt.turn {w : World} {loc : Cursor p} {event : Local Term}
    (act : EffectAt cfg b op loc.current.slots event) (site : loc.code = some (.step op yes no))
    (mem : w.memory = x.mem) (ok : loc.at (env x) a) (allows : event.allowed x) :
    ∃ next, Hosted.select drv p options x.policy permit a (w,h) = .ok (.active next,{w with memory := event.memory x},h) ∧
      (loc.goto (if act.ok then yes else no) act.out).at (env (x.withMem (event.memory x))) next := by
  have here := Segments.Cursor.instruction site ok
  obtain ⟨banks,saved,kept,rfl⟩ := ok
  have call := act.exact_ x allows
  rw [←mem] at call
  obtain ⟨bs,moved⟩ := Segments.local_ (p := p) (cfg := options) here act.simple call
  exact ⟨_,Segments.selected (Segments.simple_ordinary here act.simple) moved,
    retained (cur := loc.goto (if act.ok then yes else no) act.out) x ⟨bs,saved,kept,rfl⟩ _⟩

end Vive.C.Sync.Lock.Typed
