-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Process

/-! A lexical step either performs local computation or invokes a
    host operation. A private arbiter for task launches contributes
    its response at the point of admission. The original prepared
    slots and the complete reply are part of each receipt. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

namespace Source
open Lexical (Packet)
open Lexical.Borrowed (Channel Actuals)
open Lexical.SmallStep (Activation Tick Code dispatch start Diverges)
open Region.Reference (World)

variable {enabled : Bool} {arbiter : Option String} {p : Lexical.Borrowed.Program} {o : Provider.Oracle σ}

abbrev State := Code Activation (Option Packet) × Memory

def run (p : Lexical.Borrowed.Program) (enabled : Bool) (arbiter : Option String) (o : Provider.Oracle σ) :=
  p.on (.host enabled o arbiter)

def rule (p : Lexical.Borrowed.Program) (enabled : Bool) (arbiter : Option String) : Rule State :=
  fun _ o x a y b => Tick (dispatch (run p enabled arbiter o)) x.1 (x.2,a) y.1 (y.2,b)

private theorem request (h : dispatch (run p enabled arbiter o) env req args a child b) :
    ∃ e, provided o a.2 e b.2 ∧ ∀ {τ} (other : Provider.Oracle τ) s t, provided other s e t →
      dispatch (run p enabled arbiter other) env req args (a.1,s) child (b.1,t) := by
  cases req with
  | procedure n loans =>
    obtain ⟨k,d,xs,found,body,roles,values,rfl,rfl⟩ := h
    exact ⟨none,rfl,fun _ _ _ say => by cases say; exact ⟨k,d,xs,found,body,roles,values,rfl,rfl⟩⟩
  | launch g n =>
    cases arbiter with
    | none =>
      obtain ⟨v,⟨val,rfl⟩,rfl⟩ := h
      exact ⟨none,rfl,fun _ _ _ say => by cases say; exact ⟨v,⟨val,rfl⟩,rfl⟩⟩
    | some key =>
      obtain ⟨v,⟨ret,call,val,mem⟩,rfl⟩ := h
      exact ⟨some ⟨_,_,_,ret⟩,call,fun _ _ _ say => ⟨v,⟨ret,say,val,mem⟩,rfl⟩⟩
  | access name op =>
    obtain ⟨v,⟨allowed,d,get,act⟩,rfl⟩ := h
    obtain ⟨mem,s⟩ := a
    obtain ⟨last,t⟩ := b
    obtain ⟨obs,rfl⟩ := Channel.host_perform.mp act
    exact ⟨none,rfl,fun _ _ _ say => by cases say; exact ⟨v,⟨allowed,d,get,Channel.host_perform.mpr ⟨obs,rfl⟩⟩,rfl⟩⟩
  | foreign f =>
    obtain ⟨v,⟨yes,size,ret,call,shape,val,mem⟩,rfl⟩ := h
    exact ⟨some ⟨_,_,_,ret⟩,call,fun _ _ _ say => ⟨v,⟨yes,size,ret,say,shape,val,mem⟩,rfl⟩⟩

private theorem emits {x : Code Activation α} (h : Tick (dispatch (run p enabled arbiter o)) x a y b) :
    ∃ e, provided o a.2 e b.2 ∧ ∀ {τ} (other : Provider.Oracle τ) s t, provided other s e t →
      Tick (dispatch (run p enabled arbiter other)) x (a.1,s) y (b.1,t) := by
  induction h with
  | request child =>
    obtain ⟨v,response,how⟩ := request child
    exact ⟨v,response,fun _ s t ok => .request (how _ s t ok)⟩
  | enter _ rec =>
    obtain ⟨v,response,how⟩ := rec
    exact ⟨v,response,fun _ s t ok => .enter (how _ s t ok)⟩
  | resume => exact ⟨none,rfl,fun _ _ _ ok => by cases ok; exact .resume⟩
  | loop => exact ⟨none,rfl,fun _ _ _ ok => by cases ok; exact .loop⟩

def process (p : Lexical.Borrowed.Program) (enabled : Bool) (arbiter : Option String) : Process State where
  rule := rule p enabled arbiter
  factors := by intro σ o x a y b t; exact emits (o := o) t
  unique := by
    rintro _ o ok _ ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩ a b
    obtain ⟨eq,m⟩ := Tick.unique (Lexical.SmallStep.fixed (p := run p enabled arbiter o) (Progress.fixed (oracle := o) ok enabled arbiter)) a b
    cases eq; cases m; rfl

theorem diverges : (process p enabled arbiter).diverges o (start p key args,mem) host ↔
    Diverges (run p enabled arbiter o) key args (mem,host) := by
  constructor
  · rintro ⟨s,h,steps⟩
    exact ⟨fun i => ((s i).1.1,(s i).1.2,(s i).2),by simp only [h]; rfl,steps⟩
  · rintro ⟨s,h,steps⟩
    exact ⟨fun i => (((s i).1,(s i).2.1),(s i).2.2),by simp only [h]; rfl,steps⟩

def history (p : Lexical.Borrowed.Program) (enabled : Bool) (arbiter : Option String) (oracle : Provider.Oracle σ)
    (name : String) (xs : Actuals) (world : World σ) (t : Journal σ) :=
  (process p enabled arbiter).history oracle (start p name xs,world.1) world.2 t

theorem all : Diverges (run p enabled arbiter o) key xs w ↔ ∃ t, history p enabled arbiter o key xs w t :=
  diverges.symm.trans (process p enabled arbiter).observed

theorem precise : history p enabled arbiter o key xs w t ↔
    Minimal (fun k => Diverges (run p enabled arbiter (replay o k)) key xs (w.1,w.2,0)) t :=
  (process p enabled arbiter).precise.trans (Minimal.transfer fun _ => diverges)

end Source

end ViveProofs.Expressions.History
