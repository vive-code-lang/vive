-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.ReadField
import ViveProofs.Renderer.Views.Mapping.WriteLane

/-! The final memory after all output lanes is the memory of one
    packed field store. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {v : ByteView} {m : Memory} {i : Nat} {x : UInt64}
variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)
variable (keep : Retained c t x) (fit : fits c.route.limit.bound x)
variable (same : Encodes j.output v) (ok : Backed m v)

def committing (t : Locals) (i : Nat) (last : Option Value) := {t with written := i.toUInt64,element := last}

include c a keep fit same ok in
private theorem advance (hit : i+p.target.bytes ≤ v.length) (go : k ≤ p.target.bytes)
    (sample : t.sample = atom x) (at_ : t.written = i.toUInt64) :
    ∃ last, (k=0 → last=t.element) ∧ Steps find w s ks (4*k) (c.route.label (c.route.writeLane p 0)) t m.regions (c.route.label (c.route.writeLane p k))
      (committing t (i+k) last) (partialField m v i p.target x k).regions := by
  have positive := (ByteIO.width p.target).1
  have live := ok.nonempty (by omega : i < v.length)
  induction k with
  | zero =>
    refine ⟨t.element,fun _ => rfl,?_⟩
    simp only [Nat.add_zero,Nat.mul_zero,committing,←at_,noField live.1]
    exact .done
  | succ k ih =>
    let out := partialField m v i p.target x k
    obtain ⟨last,init_,path⟩ := ih (by omega)
    let u := committing t (i+k) last
    have round := offset same (by omega : i+k ≤ v.length)
    have lt : (i+k).toUInt64.toNat < v.length := by omega
    have valid : Core.Reference.Interleaving.valid out v := partial_valid live (by omega)
    have write := same.store valid lt (lane p.target x k)
    unfold out at write
    rw [round,moreField live.1] at write
    have same : k=0 → Retained c u x := fun start ptr one => (init_ start).trans (keep ptr one)
    have path' := oneWrite (ks:=ks) c a u (k:=k) (x:=x) same fit go write sample
    refine ⟨atom (lane p.target x k).toUInt64,by omega,?_⟩
    rw [show 4*(k+1) = 4+4*k by omega]
    have end_ : (i+(k+1)).toUInt64 = (i+k).toUInt64+1 := by rw [←Nat.add_assoc]; simp
    simpa only [committing,u,end_] using path.then_ path'

include c a keep fit same ok in
theorem writeField (hit : i+p.target.bytes ≤ v.length) (sample : t.sample = atom x) (at_ : t.written = i.toUInt64) :
    ∃ last, Steps find w s ks (4*p.target.bytes) (c.route.label (c.route.writeLane p 0)) t m.regions
      (c.route.label (c.route.writeLane p p.target.bytes)) (committing t (i+p.target.bytes) last)
      (Core.RepeatedStores.writeField v m i x p.target).regions := by
  obtain ⟨last,_,pass⟩ := advance (ks:=ks) c a t keep fit same ok hit (Nat.le_refl _) sample at_
  exact ⟨last,pass⟩

end ViveProofs.Renderer.Views.Mapping
