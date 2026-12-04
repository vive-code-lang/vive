-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.ReadLane
import ViveProofs.Renderer.Views.Packed.Memory

/-! One packed load agrees with the four scalar instructions per
    byte in the residual path, including accesses through a
    nonzero descriptor offset. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {v : ByteView} {m : Memory} {i : Nat}

theorem offset (enc : Encodes d v) (fit : i ≤ v.length) : i.toUInt64.toNat = i := by
  apply UInt64.toNat_ofNat_of_lt'
  exact Nat.lt_of_le_of_lt (enc.length.symm ▸ fit) (UInt64.toNat_lt d.len)

variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)
variable (same : Encodes j.input v) (ok : Backed m v)

def fetching (t : Locals) (i : Nat) (v : UInt64) (last : Option Value) :=
  {t with read := i.toUInt64,sample := atom v,element := last}

def coincides (width : Nat) (v : UInt64) (last : Option Value) := width = 1 → last = atom v

include c a same ok in
private theorem advance (hit : i+p.source.bytes ≤ v.length) (go : k ≤ p.source.bytes)
    (sample : t.sample = atom 0) (at_ : t.read = i.toUInt64) :
    ∃ last, coincides k (acc p.source (ByteIO.fetch v m i) k) last ∧ Steps find w s ks (4*k) (c.route.label (readLane 0)) t m.regions (c.route.label (readLane k))
      (fetching t (i+k) (acc p.source (ByteIO.fetch v m i) k) last) m.regions := by
  induction k with
  | zero =>
    refine ⟨t.element,by simp [coincides],?_⟩
    simp only [Nat.add_zero,Nat.mul_zero,fetching,acc,←at_,←sample]
    exact .done
  | succ k ih =>
    let f := ByteIO.fetch v m i
    obtain ⟨last,_,path⟩ := ih (by omega)
    let u := fetching t (i+k) (acc p.source f k) last
    have round := offset same (by omega : i+k ≤ v.length)
    have lt : (i+k).toUInt64.toNat < v.length := by omega
    have read := same.read (ok.live lt) lt
    rw [round] at read
    have eq : j.input.load? m.regions u.read = some (f k) := by
      simpa [Core.Reference.Library.Bytes.byte,f,ByteIO.fetch,u,fetching,Nat.add_assoc] using read
    have path' := oneRead (ks:=ks) c a u (k:=k) (f:=f) go eq rfl
    refine ⟨atom (shifted p.source f k),?_,?_⟩
    · intro only
      have zero : k=0 := by omega
      simp [zero,acc,f]
    rw [show 4*(k+1) = 4+4*k by omega]
    have end_ : (i+(k+1)).toUInt64 = (i+k).toUInt64+1 := by rw [←Nat.add_assoc]; simp
    simpa only [fetching,u,end_] using path.then_ path'

include c a same ok in
theorem readField (hit : i+p.source.bytes ≤ v.length) (sample : t.sample = atom 0) (at_ : t.read = i.toUInt64) :
    ∃ last, coincides p.source.bytes (v.wordAt m i p.source) last ∧ Steps find w s ks (4*p.source.bytes) (c.route.label 2) t m.regions
      (c.route.label (readLane p.source.bytes)) (fetching t (i+p.source.bytes) (v.wordAt m i p.source) last) m.regions := by
  have all_ := advance (ks:=ks) c a t same ok hit (Nat.le_refl _) sample at_
  rw [pack] at all_
  exact all_

end ViveProofs.Renderer.Views.Mapping
