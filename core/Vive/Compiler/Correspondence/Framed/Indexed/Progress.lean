-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Approach
import Vive.Compiler.Correspondence.ProviderEffects
import Vive.Compiler.Correspondence.Regions.Reference
import Vive.Core.Reference.ObjectCodec.Active

/-! Follow the approach in the actual activation. The lexical
    position is fixed while physical transfers prepare its slots. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core Reference FrameOccupancy
open Interleaving.Bridge (declarations)
open Region.Reference (Span)
open Frame.Order (Projected)
open Frame.Order.Serial (Entry Activation Stack)
local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes

structure Current (g : Checked) (f : Machine.Frame) (m : Memory) : Prop where
  view : ObjectCodec.Current g f m
  slots : ∃ values, Composition.Matches g.records values (Composition.factsAt g.records f.proc.decl (states g f.proc) f.pc) f.slots

def Typed (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (root : Entry σ) :=
  ∀ f ks n h, Provider.Prefix g policy oracle root.proc root.args root.mem root.host f ks n h → Current g f n

theorem typed {name : String} (objects : ObjectCodec.Plan g) (frames : Composition.Certificate (declarations g) g name hosted)
    (resolved : g.findProc? name = some root) (inputs : Composition.Inputs g.records root.decl args)
    (views : ByteOrigin.Backing g args mem (ByteOrigin.stride g root)) (packed : (OctetLifetime.store mem).Packed)
    (replies : ByteOrigin.Replies g oracle) : Typed g policy oracle ⟨root,args,mem,state⟩ := by
  intro f ks m h prefix_
  have physical := (objects.views.active frames resolved inputs views packed replies prefix_).1
  obtain ⟨rows,flow,_,fits⟩ := Composition.suppliedCurrent frames resolved inputs physical
  refine ⟨objects.serial frames resolved inputs views packed replies prefix_,?_⟩
  rw [Indexed.states,flow]
  exact fits

theorem Typed.current {root worker : Entry σ} (ok : Typed g policy oracle root) (stack : Stack g policy oracle root worker ks)
    (active : Activation g policy oracle worker pc slots log m h) : Current g ⟨worker.proc,pc,slots⟩ m :=
  ok _ _ _ _ (active.actual.extend active.effects stack.entered)

structure Cursor (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (entry : Entry σ) (i pc : Nat) (slots : Slots) (log : List Frame.Order.Event) (m : Memory) (h : σ) : Prop where
  active : Activation p.graph policy oracle entry pc slots log m h
  lexical : Projected p entry.proc policy (entrySlots entry.proc entry.args) i slots log

theorem Approach.reaches {p : Frame.Order.Program} {root worker : Entry σ} {slots : Slots}
    (route : Approach p worker.proc i claim pc) (types : Typed p.graph policy oracle root)
    (stack : Stack p.graph policy oracle root worker ks) (current : Cursor p policy oracle worker i pc slots events m h) :
    ∃ j out after log steps, claim j ∧ events <+: log ∧
      Span p.graph policy steps (.next ⟨worker.proc,pc,slots⟩ ks m) (.next ⟨worker.proc,j,out⟩ ks after) ∧
      Cursor p policy oracle worker i j out log after h := by
  induction route generalizing slots m events with
  | here result => exact ⟨_,_,_,_,0,result,by simp,.nil,current⟩
  | jump hit _ ih =>
    obtain ⟨j,out,after,log,n,done,ordered,span,path⟩ := ih ⟨⟨.jump current.active.actual hit,current.active.effects⟩,current.lexical⟩
    exact ⟨j,out,after,log,n+1,done,ordered,.next (by simp [Machine.advance,hit,pure,Except.pure]) span,path⟩
  | @transfer pc op dst hit permit ready _ ih =>
    obtain ⟨backed,_,fits⟩ := types.current stack current.active
    obtain ⟨effect,ran⟩ := fits.runs (policy:=policy) (mem:=m) (ready (fits.realizes.size_eq.trans backed.backed.width))
    let e := Frame.Order.Event.primitive m effect
    have next : Cursor p policy oracle worker i dst effect.slots (events++[e]) effect.mem h := by
      refine ⟨⟨?_,current.active.effects.append (.cons .primitive .nil)⟩,current.lexical.localTransfer permit (.primitive ran)⟩
      simpa only [ite_self] using current.active.actual.act hit (.primitive ran)
    obtain ⟨j,out,after,log,n,done,ordered,span,path⟩ := ih next
    have step := Frame.Order.proceed (p:=p.graph) (policy:=policy) (ks:=ks) (f:=⟨worker.proc,pc,slots⟩) hit ran
    rw [ite_self] at step
    exact ⟨j,out,after,log,n+1,done,(List.prefix_append ..).trans ordered,.next step span,path⟩

end Vive.Compiler.Correspondence.Framed.Indexed
