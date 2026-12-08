-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Fill
import Vive.Core.Reference.Library.Bytes.Reverse
import Vive.Core.Reference.Library.Adapter.Cases

/-! Both mutable edits return the view’s length. Their
    exact post-memory is a pointwise fill or a reversal of
    the input bytes, confined to the selected view. -/
namespace Vive.Core.Reference.Library.Bytes.Edit

open Adapter
inductive Query where | fill | reverse deriving DecidableEq
def Query.name : Query → String | .fill => "fill" | .reverse => "reverse"
structure Request where
  v : ByteView
  m : Memory
  policy : RunPolicy
  b : UInt8
  valid : Backed m v
  external : v.external
  size : sized v
def content (q : Query) (x : Request) : Nat → UInt8 := match q with
  | .fill => fun _ => x.b
  | .reverse => Reverse.content x.v x.m
def final (q : Query) (x : Request) := paint x.v x.m (content q x)
theorem edited (q) (x : Request) : Edited x.v x.m (final q x) (content q x) := painted x.valid x.external _
def args (q : Query) (x : Request) := match q with
  | .fill => Fill.inputs x.v x.b.toUInt64
  | .reverse => Reverse.inputs x.v
def output (q : Query) (x : Request) := match q with
  | .fill => Fill.outputs x.v x.b.toUInt64
  | .reverse => Reverse.outputs x.v
def units (q : Query) (v : ByteView) := match q with
  | .fill => v.length
  | .reverse => (v.length+1)/2
def spec (q : Query) (x : Request) : Call := ⟨args q x,x.m,x.policy,units q x.v,true,output q x,final q x⟩
def price : Query → Cost | .fill => ⟨8,4⟩ | .reverse => ⟨6,13⟩
def raw : Query → CheckedProc → Prop | .fill => Fill.Certificate | .reverse => Reverse.Certificate
def raw? [DecidableEq Instr] (q : Query) (proc : CheckedProc) : Option (PLift (raw q proc)) := match q with
  | .fill => Fill.certify? proc
  | .reverse => Reverse.certify? proc

theorem run (q : Query) (w : raw q proc) (x : Request) : (spec q x).runs p proc ((price q).bound (units q x.v)) := by
  cases q
  · obtain ⟨m,e,h⟩ := Fill.Certificate.forView (p:=p) (policy:=x.policy) w x.valid x.external x.size x.b
    have same : m=final .fill x := e.unique (edited .fill x)
    rw [same,Fill.steps,Nat.add_comm] at h; exact h
  · obtain ⟨m,e,h⟩ := Reverse.Certificate.forView (p:=p) (policy:=x.policy) w x.valid x.external x.size
    have same : m=final .reverse x := e.unique (edited .reverse x)
    rw [same,Reverse.steps,Nat.add_comm (13*_)] at h; exact h

end Vive.Core.Reference.Library.Bytes.Edit
