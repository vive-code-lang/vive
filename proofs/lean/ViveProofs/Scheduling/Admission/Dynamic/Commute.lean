-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Action
import ViveProofs.Concurrency.Interference.Reads

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions}
open Interference (Commute)
variable {a c : Thread} {b : Bits}

/-- A turn that does not consume a choice is independent
    of the choice stream. -/
private theorem passive (quiet : request a.frame = false) :
    action p cfg pol a (m,b) = .ok (u,r) ↔
      Interference.advance p cfg pol a m = .ok (u,r.1) ∧ r.2 = b := by
  simp only [action,mode,consume,Bits.next,quiet,Bool.false_eq_true,↓reduceIte]
  cases r
  cases Interference.advance p cfg pol a m <;> simp [Except.map,Prod.ext_iff,eq_comm,and_assoc]

private theorem charged (on : request a.frame) (go : action p cfg pol a (m,b) = .ok (u,r)) :
    r = (m,b.tail) ∧ ∀ n, action p cfg pol a (n,b) = .ok (u,n,b.tail) := by
  obtain ⟨_,_,point,_⟩ := gate on
  simp only [action,consume,Interference.advance,point,on,Bits.next,↓reduceIte] at go ⊢
  cases result_ : Confluence.fork p (mode pol a.frame b) a _ <;> simp only [result_,Except.map] at go ⊢
  · contradiction
  cases go
  exact ⟨rfl,fun _ => rfl⟩

private theorem separate (on : request a.frame) (quiet : request c.frame = false) :
    Commute (action p cfg pol) a c (m,b) := by
  intro u v x y go other
  obtain ⟨rfl,same⟩ := charged on go
  obtain ⟨move,keep⟩ := (passive quiet).mp other
  cases y with
  | mk n bits =>
    change bits = b at keep
    subst bits
    exact ⟨(n,b.tail),(passive quiet).mpr ⟨move,rfl⟩,same n⟩

/-- If simultaneously enabled workers cannot both ask for a
    grant, the stream preserves their commutation law. -/
theorem commute (ok : Commute (Interference.advance p cfg pol) a c m)
    (distinct : request a.frame = false ∨ request c.frame = false) :
    Commute (action p cfg pol) a c (m,b) := by
  cases left : request a.frame <;> cases right : request c.frame
  · rintro u v ⟨n,x⟩ ⟨z,y⟩ l r
    obtain ⟨go,refl_⟩ := (passive left).mp l
    obtain ⟨run,refl'⟩ := (passive right).mp r
    change x = b at refl_
    change y = b at refl'
    subst x; subst y
    obtain ⟨after,first_,second_⟩ := ok go run
    exact ⟨(after,b),(passive right).mpr ⟨first_,rfl⟩,(passive left).mpr ⟨second_,rfl⟩⟩
  · exact Commute.symm (separate right left)
  · exact separate left right
  · simp [left,right] at distinct

end ViveProofs.Scheduling.Admission.Dynamic
