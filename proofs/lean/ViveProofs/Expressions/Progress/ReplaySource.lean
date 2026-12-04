-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Replay

/-! The lexical transition enters a nested computation with the same
    world. The replay index advances on receipt of a provider effect.
    A trace may have any number of intervening silent transitions. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Region.Reference (World)
open Lexical (Packet)
open Lexical.Borrowed (Channel)
open Lexical.SmallStep (Activation Code Tick Next dispatch Diverges)
namespace Source

variable {oracle : Provider.Oracle σ} {p : Lexical.Borrowed.Program}

private abbrev run (p : Lexical.Borrowed.Program) (o : Provider.Oracle σ) := p.on (.host true o)
private def lift (a : World σ) (i : Nat) : World (σ × Nat) := (a.1,a.2,i)
private def drop (a : World (σ × Nat)) : World σ := (a.1,a.2.1)

private theorem issue (h : dispatch (run p oracle) site req args a c b) :
    ∃ choice, ∀ (plan : Responses σ) i, Allowed plan i choice →
      dispatch (run p (resolve oracle plan)) site req args (lift a i) c (lift b (bump i choice)) := by
  cases req with
  | procedure n loans =>
    obtain ⟨k,d,xs,found,body,roles,values,rfl,rfl⟩ := h
    exact ⟨none,fun _ _ _ => ⟨k,d,xs,found,body,roles,values,rfl,rfl⟩⟩
  | launch g n =>
    obtain ⟨v,⟨val,rfl⟩,rfl⟩ := h
    exact ⟨none,fun _ _ _ => ⟨v,⟨val,rfl⟩,rfl⟩⟩
  | access name op =>
    obtain ⟨v,⟨allowed,d,get,act⟩,rfl⟩ := h
    obtain ⟨m,s⟩ := a
    obtain ⟨z,t⟩ := b
    obtain ⟨obs,rfl⟩ := Channel.host_perform.mp act
    exact ⟨none,fun _ _ _ => ⟨v,⟨allowed,d,get,Channel.host_perform.mpr ⟨obs,rfl⟩⟩,rfl⟩⟩
  | foreign f =>
    obtain ⟨v,⟨yes,size,ret,call,shape,val,mem⟩,rfl⟩ := h
    exact ⟨some (ret,b.2),fun _ _ ok => ⟨v,⟨yes,size,ret,resolve.recorded call (ok rfl),shape,val,mem⟩,rfl⟩⟩

private theorem forget (h : dispatch (run p (resolve oracle plan)) site req args a c b) :
    dispatch (run p oracle) site req args (drop a) c (drop b) := by
  cases req with
  | procedure n loans =>
    obtain ⟨k,d,xs,found,body,roles,values,rfl,rfl⟩ := h
    exact ⟨k,d,xs,found,body,roles,values,rfl,rfl⟩
  | launch g n =>
    obtain ⟨v,⟨val,rfl⟩,rfl⟩ := h
    exact ⟨v,⟨val,rfl⟩,rfl⟩
  | access name op =>
    obtain ⟨v,⟨allowed,d,get,act⟩,rfl⟩ := h
    obtain ⟨m,s⟩ := a
    obtain ⟨z,t⟩ := b
    obtain ⟨obs,rfl⟩ := Channel.host_perform.mp act
    exact ⟨v,⟨allowed,d,get,Channel.host_perform.mpr ⟨obs,rfl⟩⟩,rfl⟩
  | foreign f =>
    obtain ⟨v,⟨yes,size,ret,call,shape,val,mem⟩,rfl⟩ := h
    exact ⟨v,⟨yes,size,ret,resolve.forget call,shape,val,mem⟩,rfl⟩

private theorem evolve {x : Code Activation α} (h : Tick (dispatch (run p oracle)) x a y b) :
    ∃ choice, ∀ (plan : Responses σ) i, Allowed plan i choice →
      Tick (dispatch (run p (resolve oracle plan))) x (lift a i) y (lift b (bump i choice)) := by
  induction h with
  | request open_ =>
    obtain ⟨v,how⟩ := issue open_
    exact ⟨v,fun q n yes => .request (how q n yes)⟩
  | enter _ rec =>
    obtain ⟨v,how⟩ := rec
    exact ⟨v,fun q n yes => .enter (how q n yes)⟩
  | resume => exact ⟨none,fun _ _ _ => .resume⟩
  | loop => exact ⟨none,fun _ _ _ => .loop⟩

private def states (p : Lexical.Borrowed.Program) (o : Provider.Oracle σ) :=
  Next (α := Option Packet) (dispatch (run p o))

private def encode (x : Code Activation (Option Packet) × World σ) (n : Nat) := (x.1,lift x.2 n)

private theorem one (t : states p oracle x y) : Reissue (fun plan => states p (resolve oracle plan)) encode x y :=
  evolve (oracle := oracle) t

theorem recorded : Diverges (run p oracle) key xs a ↔ ∃ plan, Diverges (run p (resolve oracle plan)) key xs (lift a 0) := by
  let replay := fun plan => states p (resolve oracle plan)
  constructor
  · intro h
    exact record (original := states p oracle) (play := replay) (encode := encode) (fun t => one t) h
  · rintro ⟨plan,h⟩
    have maps : Lexical.SmallStep.Maps (dispatch (run p (resolve oracle plan))) (dispatch (run p oracle)) drop :=
      fun _ {_ _ _ _ _} w => forget w
    exact project (original := states p oracle) (replay := replay plan) (drop := fun x => (x.1,drop x.2))
      (fun {x y} t => Tick.map maps t) h

end Source

end ViveProofs.Expressions.Progress
