-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Document.Packets

/-! The selected procedure is the common point of the lexical and
    native proofs. Their arguments encode the same descriptors;
    their output vectors occupy the same suffix of its frame. -/
namespace ViveProofs.Renderer.Views.Document
open Vive Vive.Core Reference
open Compiler.Correspondence.Lexical
open Renderer.Optimization (Completed)
open ABI (Caller)
variable {origin : Checked} (a : Artifact req graph target origin profile) (l : Borrowed.Certificate program graph root target)
variable {h : Caller} {m final : Memory} {policy : RunPolicy} {v : Option Packet}

theorem original : l.entry.proc = a.original := Option.some.inj (l.selected.symm.trans a.selected)

private theorem signature : ABI.Signature l.entry.proc.decl a.header.wrapper :=
  (original a l).symm ▸ ABI.signature a.header.layout

private theorem counts : l.entry.profile.arity = a.header.wrapper.inputs.length ∧
    l.entry.profile.result.width = a.header.wrapper.outputs.length := by
  have physical := (signature a l).arity
  have lexical : l.entry.proc.decl.args.length = l.entry.profile.arity + l.entry.profile.result.width := l.entry.valid.abi.arity
  have width_ : l.entry.profile.result.width = a.header.wrapper.outputs.length :=
    l.entry.valid.abi.width.symm.trans (width (signature a l))
  exact ⟨by omega,width_⟩

private theorem initial : Borrowed.start l.entry.proc (arguments h) (resultWidth l.entry.proc) =
    Machine.frame a.original (h.logical a.header.wrapper.outputs.length) := by
  rw [width (signature a l),Borrowed.start,launch,original a l]

variable (supplied : ABI.Supplied a.header.wrapper h m)
include l supplied

theorem selected_iff : (program.serial policy).produces root (arguments h) m v final ↔
    ∃ seen, Completed graph a.original policy (h.logical a.header.wrapper.outputs.length) m seen final ∧
      packet a.header.wrapper seen = v := by
  have arity := (ABI.signature a.header.layout).arity
  constructor
  · intro h_
    obtain ⟨_,fuel,slots,run,emit,_⟩ := l.emits_iff.mp h_
    rw [initial a l] at run
    rw [length_args,supplied.args.size,width (signature a l)] at emit
    exact ⟨_,⟨fuel,_,run,rfl⟩,extracted arity emit⟩
  · rintro ⟨_,⟨_,_,run,rfl⟩,eq⟩
    change Machine.exec _ _ _ (Machine.frame a.original _) [] _ = _ at run
    rw [← initial a l] at run
    have invoked := Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) run
    obtain ⟨v',slots,src,_,rfl,out⟩ := l.backward (aligned (signature a l) supplied.args) invoked
    have emit : emitted l.entry.profile.arity l.entry.profile.result.width v' slots := out.1.1
    rw [(counts a l).1,(counts a l).2] at emit
    rw [extracted arity emit] at eq
    rwa [eq] at src

variable (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
include rt

theorem lexical_iff (policy : RunPolicy) :
    (∃ fuel, ABI.run a.product clang header macros fuel h m.regions = .returned reply heap) ↔
      ∃ value final, (program.serial policy).produces root (arguments h) m value final ∧
        Delivery a.header.wrapper h m final value reply heap := by
  constructor
  · intro returned_
    obtain ⟨seen,final,run,fx⟩ := (ABI.source_iff a rt macros supplied policy).mp returned_
    exact ⟨_,final,(selected_iff a l supplied).mpr ⟨seen,run,rfl⟩,deliver fx supplied.admitted⟩
  · rintro ⟨value,final,done,delivery⟩
    obtain ⟨seen,run,rfl⟩ := (selected_iff a l supplied).mp done
    obtain ⟨fuel,reply',heap',out,fx⟩ := ABI.returns a rt macros supplied run
    obtain ⟨rfl,rfl⟩ := (deliver fx supplied.admitted).unique delivery
    exact ⟨fuel,out⟩

theorem lexical_return (done : (program.serial policy).produces root (arguments h) m v final) :
    ∃ fuel reply heap, ABI.run a.product clang header macros fuel h m.regions = .returned reply heap ∧
      Delivery a.header.wrapper h m final v reply heap := by
  obtain ⟨seen,run,rfl⟩ := (selected_iff a l supplied).mp done
  obtain ⟨fuel,reply,heap,out,fx⟩ := ABI.returns a rt macros supplied run
  exact ⟨fuel,reply,heap,out,deliver fx supplied.admitted⟩

end ViveProofs.Renderer.Views.Document
