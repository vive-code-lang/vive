-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Leaves.Reply

/-!
# Typing and representation after a numeric provider response

The actual reply supplies the declared physical shape at every
success or refusal parameter. Its original inputs retain their
values. At a successful result the placed C object carries the
same typed value as the returned logical slot. The projected
handler state therefore satisfies the caller’s resumption contract.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Leaves

open Vive.IEEE.Ambient (Supplied Port)
open Vive.Core.Reference (Resources)
open Vive.Core.Reference.Typed (Parameters Payload)
open Vive.Core.Reference.Ambient (typeOf box)
open Vive.Core.Native.FloatingC.Ambient (Leaf)
open Vive.C.Floating.Ambient (Handler storage object)
open Group (Carries)

variable (c : Leaf p ts n sym)

private theorem live_exit (role : Role d i port true a) : d.liveOnExit ok a = true := by
  cases ok <;> first | exact role.refusal | exact role.success

theorem frame_parameters [Resources] (shape : Vive.Core.Native.FloatingC.Ambient.FrameShape d ins outs) (valid : Supplied ins xs) (fit : Fit outs out) :
    Parameters rs d (d.liveOnExit out.isSome) (packet ins outs xs out) := by
  intro i a declared
  obtain ⟨p,port,role⟩ := frame_slot shape declared
  rw [role.kind,Vive.Core.Reference.CallInventory.value_eq_join]
  by_cases before : i < ins.length
  · have pp : ins[i]? = some p := by rwa [List.getElem?_append_left before] at port
    have h : Role d i p true a := by simpa [before] using role
    obtain ⟨x,word,_⟩ := supply_at valid pp
    rw [live_exit h, input_at valid pp word]
    exact Payload.live (boxed p x)
  · let k := i-ins.length
    have pos : i = ins.length+k := by dsimp [k]; omega
    have pp : outs[k]? = some p := by rwa [List.getElem?_append_right (by omega)] at port
    have h : Role d i p false a := by simpa [before] using role
    cases out with
    | none =>
      have hi := (List.getElem?_eq_some_iff.mp pp).1
      rw [Option.isSome_none,h.refusal,pos,vacant_at valid hi]
      exact Payload.vacant
    | some values =>
      obtain ⟨x,word,_⟩ := supply_at (fit _ rfl) pp
      rw [Option.isSome_some,h.success,pos,filled_at valid pp word]
      exact Payload.live (boxed p x)

theorem parameters [Resources] (valid : Supplied c.handler.inputs xs) (fit : Fitted c.handler out) :
    Parameters rs c.proc.decl (c.proc.decl.liveOnExit out.isSome) (slots c.handler xs out) :=
  frame_parameters c.shape valid fit

theorem typed [Resources] (r : Ready c.handler args store xs) (reply : Reply c.handler m xs store out) :
    Parameters rs c.proc.decl (c.proc.decl.liveOnExit out.ok) out.slots := by
  obtain ⟨_,fit,rfl,_⟩ := reply
  exact parameters c r.valid fit

private theorem object_carries {p : Port} (fit : x.toNat < 2^p.width) :
    Carries (storage p) (some (some (box p x))) (some (object p x)) := by
  refine ⟨_,rfl,?_⟩
  intro v n eq rep
  cases Option.some.inj (Option.some.inj eq)
  rw [representation_box fit] at rep
  cases Option.some.inj rep
  cases p <;> exact ⟨rfl,rfl⟩

theorem carries (r : Ready h args store xs) (align : Aligned h args store) (reply : Reply h m xs store out) :
    Aligned h out.slots (resumed h store out) := by
  obtain ⟨ws,fit,rfl,installed_⟩ := reply
  rw [installed_]
  cases ws with
  | none => rw [r.logical] at align; exact align
  | some values =>
    intro i p port
    by_cases original : i < h.inputs.length
    · have same : (slots h xs (some values))[i]? = (initial h xs)[i]? := retained r.valid original
      rw [same,installed_outside (Or.inl original),← r.logical]
      exact align i p port
    · let k := i-h.inputs.length
      have pos : i = h.inputs.length+k := by dsimp [k]; omega
      have pp : h.outputs[k]? = some p := by rwa [List.getElem?_append_right (by omega)] at port
      obtain ⟨_,word,bound⟩ := supply_at (fit _ rfl) pp
      rw [pos,filled_at r.valid pp word,installed_result pp word]
      exact object_carries bound

theorem preserved {i : Nat} (role : c.proc.decl.args[i]? = some a) (live : a.live)
    (r : Ready c.handler args store xs) (reply : Reply c.handler m xs store out) : out.slots[i]? = args[i]? := by
  obtain ⟨_,_,data⟩ := at_slot c role
  rw [data.entry] at live
  exact retained_input r reply i (of_decide_eq_true live)

theorem aligned_params (r : Aligned c.handler args store) (hit : c.handler.params[i]? = some v) :
    Carries v.ty args[i]? (store i) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [count c,length c] at lt
  have pp := getElem?_pos (ports c.handler) i lt
  rw [carrier_at c pp hit]
  exact r _ _ pp

theorem aligned_of_params (r : ∀ (i : Nat) v, c.handler.params[i]? = some v → Carries v.ty args[i]? (store i)) :
    Aligned c.handler args store := by
  intro i p pp
  have lt := (List.getElem?_eq_some_iff.mp pp).1
  rw [← length c,← count c] at lt
  have hit := getElem?_pos c.handler.params i lt
  rw [← carrier_at c pp hit]
  exact r _ _ hit

end ViveProofs.Renderer.Floating.Ambient.Leaves
