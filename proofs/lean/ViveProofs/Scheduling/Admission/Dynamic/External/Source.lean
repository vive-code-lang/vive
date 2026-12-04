-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Serial

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Stop Next)
open ViveProofs.Concurrency.Serial (Known)

variable {p : Checked} {pol : RunPolicy} {f : Frame} {driver : Provider.Oracle σ}
open Vive.Compiler.Correspondence.Lexical (Packet HostFrame emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program Actuals aligned returned)
open Vive.Compiler.Correspondence.Lexical.Task (answer)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Channel Executable)
open Vive.Compiler.Correspondence.Lexical.SmallStep (Activation dispatch permission)
open Vive.Compiler.Correspondence

variable {src : Lexical.Borrowed.Program}

/-- The two independent effects of a task program. A launch reads
    the next proposal. A native call uses its declared supplier,
    which may change the source store and its own state. -/
def channel (base : Provider.Oracle σ) : Channel where
  carrier := Store σ
  memory := Prod.fst
  replace := fun x m => (m,x.2)
  external := fun hdr args x v y => hdr.response base args (x.1,x.2.2) v (y.1,y.2.2) ∧ y.2.1 = x.2.1
  launch := fun grant x v y => v = answer (grant && x.2.1 0) ∧ y = (x.1,x.2.1.tail,x.2.2)

def source (src : Lexical.Borrowed.Program) (pol : RunPolicy) (base : Provider.Oracle σ) :=
  (src.serial pol).on (channel base)

instance (send : HostFrame.ProviderFn σ) : Executable (channel (HostFrame.oracle send)) where
  send := fun hdr args x => (hdr.send send args (x.1,x.2.2)).map (fun r => (r.1,r.2.1,x.2.1,r.2.2))
  propose := fun grant x => some (answer (grant && x.2.1 0),x.1,x.2.1.tail,x.2.2)
  admitted := by simp [channel,eq_comm]
  received := by
    rintro hdr args ⟨m,b,h⟩ v ⟨n,r,k⟩
    change ((hdr.send send args (m,h)).map _) = some (v,n,r,k) ↔ hdr.response (HostFrame.oracle send) args (m,h) v (n,k) ∧ r = b
    rw [←HostFrame.send_iff]
    cases hdr.send send args (m,h) with
    | none => simp
    | some ss => obtain ⟨w,u,t⟩ := ss; simp [channel,Store,Cursor,Prod.mk.injEq,and_left_comm,and_comm,and_assoc,eq_comm]

theorem grant {x y : Store σ} : (program src pol marker_ driver).reply calls fn env ⟨.launch scope name,args,v⟩ x y ↔
    v = answer (pol.admitParallel && x.2.1 0) ∧ y = (x.1,x.2.1.tail,x.2.2) := by
  change (∃ effect, offered marker_ pol driver (.external marker_) #[] x.1 x.2 effect y.2 ∧
    v = answer effect.ok ∧ y.1 = effect.mem) ↔ _
  constructor
  · rintro ⟨out,ok,v,m⟩
    obtain ⟨rfl,z⟩ := own.mp ok
    exact ⟨v,Prod.ext m z⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,own.mpr ⟨rfl,rfl⟩,v,rfl⟩

theorem reply {hdr : HostFrame} (ne : hdr.symbol ≠ marker_) {x y : Store σ} :
    hdr.response (offered marker_ pol driver) args x v y ↔
      hdr.response driver args (x.1,x.2.2) v (y.1,y.2.2) ∧ y.2.1 = x.2.1 := by
  have unique : (NativeLeaf.external hdr.symbol) ≠ .external marker_ := fun same => ne (NativeLeaf.external.inj same)
  constructor
  · rintro ⟨size,r,got,rest⟩
    obtain ⟨effect,bits⟩ := (other unique).mp got
    exact ⟨⟨size,r,effect,rest⟩,bits⟩
  · rintro ⟨⟨size,r,effect,rest⟩,bits⟩
    exact ⟨size,r,(other unique).mpr ⟨effect,bits⟩,rest⟩

def Original (key : String) (_ : Activation) (request_ : Lexical.Request) (_ : Lexical.Packet) :=
  ∀ hdr, request_ = .foreign hdr → hdr.symbol ≠ key

theorem offers {b : Lexical.Borrowed.Family true (some marker_)} (hidden : b.reserved = some marker_)
    (allowed : permission b site request_ xs) : Original marker_ site request_ xs := by
  intro hdr eq
  cases eq
  cases allowed with
  | call picked _ _ => cases picked
  | foreign offer _ =>
    have different := (HostFrame.public_service offer).2
    exact fun h => different (hidden.trans (congrArg some h.symm))

theorem agrees {x y : Store σ} {req : Lexical.Request} {site : Activation} (orig : Original marker_ site req args) :
    dispatch (program src pol marker_ driver) site req args x child y ↔
      dispatch (source src pol driver) site req args x child y := by
  cases req with
  | procedure => rfl
  | access => rfl
  | launch group name =>
    apply exists_congr
    intro v
    exact and_congr grant Iff.rfl
  | foreign hdr =>
    apply exists_congr
    intro v
    refine and_congr ?_ Iff.rfl
    exact ⟨fun h => (reply (orig hdr rfl)).mp h.2,fun h => ⟨rfl,(reply (orig hdr rfl)).mpr h⟩⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
