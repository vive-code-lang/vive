-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Half
import ViveProofs.Arithmetic.Ambient.Half
import ViveProofs.Renderer.Floating.Ambient.Formula.Install

/-!
# Execution of the emitted binary16 feature branch

The C guard at widening accepts the mathematical unsigned 16-bit
domain. Both source and C issue the same typed cast at the same
host state under the declared policy, or both refuse before the
cast. The source result frame and the C output-pointer write carry
the resulting bits. Refusal preserves the entire C store.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Half

open Vive.Core.Reference (Memory Effect)
open Vive.Core.Reference.Ambient.Half (frame oracle)
open Vive.IEEE.Ambient (Supplied)
open Vive.IEEE.Ambient.Half (Cast Backend)
open Vive.Core.Native.FloatingC.Ambient.Half (Certificate)
open Vive.C.Scalar (Store)
open Vive.C.Floating.Ambient (capture)
open Vive.C.Floating.Ambient.Half (admitted publish Adapter)
open Formula (Writable install)
open Arithmetic.Ambient.Half (returned returned_frame frame_unique output_fit)

theorem preflight (op : Cast) (x : UInt64) : admitted op x = op.accepts x := by
  cases op
  · have eq : (65535 : UInt64) < x ↔ ¬x.toNat < 65536 := by
      change (65535 < x.toNat ↔ _)
      omega
    unfold admitted Cast.accepts
    by_cases h : x.toNat < 65536 <;> simp [eq,h]
  · rfl

theorem execution (a : Adapter) : a.Exec env xs pre out post ↔ a.method.Exec env xs pre out post := by
  unfold Cast.Exec Adapter.Exec
  rw [preflight]

def updated (s : Store) (op : Cast) : Option (List UInt64) → Store
  | none => s
  | some ys => install s op.inputs.length op.outputs ys

def resumed (op : Cast) (store : Store) (out : Effect) := updated store op (returned op out)

variable {c : Certificate p ts name sym} {env : Backend σ} {op : Cast} {a : Adapter}

theorem published (w : Writable s op.inputs.length op.outputs) (exec : op.Exec env xs pre ys post) :
    publish s op ys = some (updated s op ys) := by
  cases ys
  · rfl
  · exact Formula.write_all w (output_fit exec)

theorem effects_iff (arg : capture store 0 a.method.inputs = some xs) (dst : Writable store a.method.inputs.length a.method.outputs) :
    a.Run env store pre ok next post ↔ ∃ ys, a.method.Exec env xs pre ys post ∧ ys.isSome = ok ∧ updated store a.method ys = next := by
  constructor
  · rintro ⟨_,ys,loaded,run,status,pub⟩
    cases Option.some.inj (arg.symm.trans loaded)
    have exec := (execution a).mp run
    exact ⟨ys,exec,status,Option.some.inj ((published dst exec).symm.trans pub)⟩
  · rintro ⟨ys,run,status,rfl⟩
    exact ⟨xs,ys,arg,(execution a).mpr run,status,published dst run⟩

theorem run_iff (c : Certificate p ts name sym) (mem : Memory) (valid : Supplied c.adapter.method.inputs xs)
    (entry : args = frame c.adapter.method xs none)
    (arg : capture store 0 c.adapter.method.inputs = some xs)
    (dst : Writable store c.adapter.method.inputs.length c.adapter.method.outputs) :
    c.adapter.Run env store pre ok next post ↔ ∃ out, oracle env (.ambient c.op) args mem pre out post ∧
      out.ok = ok ∧ resumed c.adapter.method store out = next := by
  rw [effects_iff arg dst]
  constructor
  · rintro ⟨ys,exec,status,rfl⟩
    exact ⟨_,⟨_,xs,ys,c.operation,entry,exec,rfl⟩,status,by simp [resumed,returned_frame exec]⟩
  · rintro ⟨_,⟨op,input,ys,method,load,exec,rfl⟩,status,rfl⟩
    cases Option.some.inj (c.operation.symm.trans method)
    cases frame_unique valid exec.1 (entry.symm.trans load)
    exact ⟨ys,exec,status,by simp [resumed,returned_frame exec]⟩

theorem refusal (h : a.Run env store pre false next post) : next = store ∧ post = pre := by
  obtain ⟨_,ys,_,exec,status,pub⟩ := h
  cases ys <;> try contradiction
  exact ⟨(Option.some.inj pub).symm,(Arithmetic.Ambient.Half.refusal.mp ((execution a).mp exec)).2.2⟩

theorem outside (arg : capture store 0 a.method.inputs = some xs) (dst : Writable store a.method.inputs.length a.method.outputs)
    (run : a.Run env store pre ok next post) (apart : i < a.method.inputs.length ∨ a.method.inputs.length + a.method.outputs.length ≤ i) :
    next i = store i := by
  obtain ⟨ys,_,_,rfl⟩ := (effects_iff arg dst).mp run
  cases ys
  · rfl
  · exact Formula.install_other apart

end ViveProofs.Renderer.Floating.Ambient.Half
