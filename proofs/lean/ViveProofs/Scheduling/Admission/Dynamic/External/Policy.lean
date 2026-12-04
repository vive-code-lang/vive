-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Serial
import ViveProofs.Scheduling.Admission.Dynamic.History.Reader

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.Borrowed (Channel Executable)
open Lexical (HostFrame)
open Lexical.Task (answer)
open Dynamic.History (Plain stream)

abbrev Stored (α σ : Type) := Memory × α × σ

/-- Two independent state components. A native call updates
    the supplier state. A launch consults the next decision. -/
def governed (f : Plain α) (base : Provider.Oracle σ) : Channel where
  carrier := Stored α σ
  memory := Prod.fst
  replace := fun x m => (m,x.2)
  external := fun hdr args x v y => hdr.response base args (x.1,x.2.2) v (y.1,y.2.2) ∧ y.2.1 = x.2.1
  launch := fun grant x v y => match f x.2.1 with
    | some (bit,last) => v = answer (grant && bit) ∧ y = (x.1,last,x.2.2)
    | none => False

def sourceWith (src : Lexical.Borrowed.Program) (pol : RunPolicy) (f : Plain α) (base : Provider.Oracle σ) :=
  (src.serial pol).on (governed f base)

instance (f : Plain α) (send : HostFrame.ProviderFn σ) : Executable (governed f (HostFrame.oracle send)) where
  send := fun hdr args x => (hdr.send send args (x.1,x.2.2)).map (fun r => (r.1,r.2.1,x.2.1,r.2.2))
  propose := fun grant x => (f x.2.1).map (fun r => (answer (grant && r.1),x.1,r.2,x.2.2))
  admitted := by
    intro grant m v z
    cases eq : f m.2.1 <;> simp [governed,eq,eq_comm]
  received := by
    rintro hdr args ⟨m,b,h⟩ v ⟨n,r,k⟩
    change ((hdr.send send args (m,h)).map _) = some (v,n,r,k) ↔ hdr.response (HostFrame.oracle send) args (m,h) v (n,k) ∧ r = b
    rw [←HostFrame.send_iff]
    cases hdr.send send args (m,h) with
    | none => simp
    | some ss => obtain ⟨w,u,t⟩ := ss; simp [governed,Stored,Prod.mk.injEq,and_left_comm,and_comm,and_assoc,eq_comm]

end ViveProofs.Scheduling.Admission.Dynamic.External
