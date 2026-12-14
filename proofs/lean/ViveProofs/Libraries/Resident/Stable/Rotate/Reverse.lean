-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Mirror
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident.Stable
open Vive.Core Reference Library IndexedSort
namespace Reverse

def code (swap_ grant : String) : List Instr :=
  [.step (.bin .sub 5 (.reg 4) (.reg 3)) 1 1,
   .step (.cmp .lt (.reg 5) (.lit 2)) 2 3,
   .ret true,
   .step (.cmp .le (.reg 5) (.lit 3)) 4 7,
   .step (.bin .sub 6 (.reg 4) (.lit 1)) 5 5,
   .step (.call swap_ [] [0,1,2,3,6] []) 6 9,
   .jump 8,
   .step (.call grant [] [0,1,2,3,5] []) 8 9,
   .ret true, .ret false]

def window (target_ : String) : List Instr :=
  [.step (.cmp .le (.reg 3) (.reg 2)) 1 7,
   .step (.bin .sub 5 (.reg 2) (.reg 3)) 2 2,
   .step (.cmp .le (.reg 4) (.reg 5)) 3 7,
   .step (.bin .add 6 (.reg 1) (.reg 3)) 4 4,
   .step (.call target_ [] [0,6,4] []) 5 6,
   .ret true, .ret false, .ret false]

def child : List Instr :=
  [.step (.reverseRange 0 (.reg 1) (.reg 2)) 1 2, .ret true, .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  swap_ : Target p
  grant : Target p
  part : Target p
  body : Body q (code swap_.name grant.name) 2
  exchange : Body swap_.proc Exchange.code 2
  adapter : Body grant.proc (window part.name) 2
  reverse : Body part.proc child 0

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 5
  let u ← target p q 7
  let v ← target p u.proc 4
  return ⟨t,u,v,(← body? q (code t.name u.name) 2).down,(← body? t.proc Exchange.code 2).down,
    (← body? u.proc (window v.name) 2).down,(← body? v.proc child 0).down⟩

abbrev args := Window.swapArgs

def base (w : Window) (data : Storage) (first stop : Nat) :=
  ((w.bank data Bank.empty).set 3 (reg first)).set 4 (reg stop)

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} (g : Layout p q)

private def done (fields : Slots) (mem : Memory) : Post :=
  fun ok out after => ok = true ∧ out = fields ∧ after = mem

private theorem granted (valid : w.Valid data) (low : lo < hi) (high : hi ≤ w.n) :
    ∃ fuel ys, Returns p pol fuel (Machine.frame g.grant.proc (args w data lo (hi-lo))) m true
      (args w ys lo (hi-lo)) m ∧ w.Valid ys ∧ w.read ys = w.read data ∘ reflect lo hi := by
  obtain ⟨ys,action,live,order⟩ := Mirror.range valid (by omega) high (lo := lo)
  let start := w.first + lo.toUInt64
  let row := fun xs => #[w.root xs,word start,reg (hi-lo)]
  let s := (((Bank.empty.set 0 (w.root data)).put 1 start).set 2 (reg (hi-lo)))
  have size := w.sized
  have fits : hi-lo < UInt64.size := by omega
  have inner : Produces p pol (Machine.frame g.part.proc (row data)) m (done (row ys) m) := by
    refine Produces.start g.reverse (s := s) (n := 3) ?_ rfl
    refine At.advance (g.reverse.site 0) (ok := true) (t := s.set 0 (w.root ys)) ?_
      (At.finish (g.reverse.site 1) (row ys) rfl ⟨rfl,rfl,rfl⟩)
    have act := reverseRange_at (policy := pol) (mem := m)
      (show liveAt (packed 3 s) 0 = .ok (.buffer w.cap data) from rfl)
      (show readArg (packed 3 s) (.reg 1) = .ok start from rfl)
      (show readArg (packed 3 s) (.reg 2) = .ok (hi-lo).toUInt64 from rfl)
    rw [show start.toNat = w.start+lo from w.index (by omega),UInt64.toNat_ofNat_of_lt' fits,action] at act
    simpa only [packed_set] using act
  obtain ⟨cost,_,_,mem,ran,rfl,rfl,same⟩ := inner
  subst mem
  have outer : Produces p pol (Machine.frame g.grant.proc (args w data lo (hi-lo))) m (done (args w ys lo (hi-lo)) m) := by
    refine Produces.start g.adapter (s := base w data lo (hi-lo)) (n := 7) ?_ rfl
    refine testLE (g.adapter.site 0) (show lo < UInt64.size by omega) size rfl rfl ?_ (by omega)
    intro within
    refine At.bin (g.adapter.site 1) (word_sub within) rfl ?_
    refine testLE (g.adapter.site 2) fits (show w.n-lo < UInt64.size by omega) rfl rfl ?_ (by omega)
    intro _
    refine At.bin (g.adapter.site 3) (Eq.refl start) rfl ?_
    refine At.call g.part (g.adapter.site 4) (·.set 0 (w.root ys)) ran rfl (restore_set rfl) ?_
    exact At.finish (g.adapter.site 5) (args w ys lo (hi-lo)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,_,_,_,outer,rfl,rfl,rfl⟩ := outer
  exact ⟨fuel,ys,outer,live,order⟩

include g in
theorem worker (valid : w.Valid data) (low : lo ≤ hi) (high : hi ≤ w.n) :
    ∃ fuel ys, Returns p pol fuel (Machine.frame q (args w data lo hi)) m true (args w ys lo hi) m ∧
      w.Valid ys ∧ Edits lo hi (w.read data) (w.read ys) ∧ w.read ys = w.read data ∘ reflect lo hi := by
  have size := w.sized
  have fits : hi-lo < UInt64.size := by omega
  have out : Produces p pol (Machine.frame q (args w data lo hi)) m (fun ok fields mem =>
      ∃ ys, done (args w ys lo hi) m ok fields mem ∧ w.Valid ys ∧ w.read ys = w.read data ∘ reflect lo hi) := by
    refine Produces.start g.body (s := base w data lo hi) (n := 7) ?_ rfl
    refine At.bin (g.body.site 0) (word_sub low) rfl ?_
    refine At.lt (g.body.site 1) fits (show 2 < UInt64.size by decide) rfl rfl ?_ ?_
    · intro short
      exact At.finish (g.body.site 2) (args w data lo hi) rfl ⟨data,⟨rfl,rfl,rfl⟩,valid,by rw [Reflect.empty (by omega)]; rfl⟩
    intro wide
    refine testLE (g.body.site 3) fits (show 3 < UInt64.size by decide) rfl rfl ?_ ?_
    · intro small
      refine At.bin (g.body.site 4) (word_sub (show 1 ≤ hi by omega)) rfl ?_
      obtain ⟨ys,ran,live,order⟩ := Exchange.six (m := m) (pol := pol) g.exchange valid
        (show lo < w.n by omega) (show hi-1 < w.n by omega)
      refine At.call g.swap_ (g.body.site 5) (·.set 0 (w.root ys)) ran rfl (restore_set rfl) (At.jump (g.body.site 6) ?_)
      have rev := Reflect.peel (xs := w.read data) (show lo+1 < hi by omega)
      rw [Reflect.empty (show hi-1 ≤ (lo+1)+1 by omega)] at rev
      exact At.finish (g.body.site 8) (args w ys lo hi) rfl ⟨ys,⟨rfl,rfl,rfl⟩,live,order.trans rev⟩
    · intro large
      obtain ⟨_,ys,ran,live,rev⟩ := granted (m := m) (pol := pol) g valid (show lo < hi by omega) high
      refine At.call g.grant (g.body.site 7) (·.set 0 (w.root ys)) ran rfl (restore_set rfl) ?_
      exact At.finish (g.body.site 8) (args w ys lo hi) rfl ⟨ys,⟨rfl,rfl,rfl⟩,live,rev⟩
  obtain ⟨cost,_,_,_,ran,ys,⟨rfl,rfl,rfl⟩,live,rev⟩ := out
  exact ⟨cost,ys,ran,live,rev.symm ▸ Reflect.edits _ lo hi,rev⟩

end Reverse
end ViveProofs.Libraries.Resident.Stable
