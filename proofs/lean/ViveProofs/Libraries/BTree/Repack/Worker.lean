-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Walk

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def post (x : Source) (w : Indices) (m : Memory) : Post := fun ok values mem =>
  ∃ h out stop, ok=true ∧ values = x.args out 20 stop.toUInt64 ∧ mem=m ∧
    Size 20 h x.data.n ∧ Built x.data w 20 40 0 x.data.n h out stop

private def digits (x : Source) (w : Indices) (root top : UInt64) (k : Nat) (s : Bank) :=
  ((x.inputs w root top s).set 42 (reg (previous x.data x.data.n))).set 7 (reg (10^k))

variable {x : Source} {w : Indices} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem construct (g : Layout q) (sp : Space w 20 40 x.data.n) (size : Size 20 k x.data.n)
    (fit : 10^k < UInt64.size) :
    Runs p pol q m (post x w m) 6 (digits x w root top k) := by
  have build : Runs p pol q m (post x w m) 11 (x.active w 40 (0+x.data.n) 0 20 x.data.n k) := by
    refine walk g x k sp size (by omega) fit (by decide) ?_
    intro out stop proof s
    refine At.test (g.down.site 26) true rfl ?_
    exact At.finish (g.down.site 27) (x.args out 20 stop.toUInt64) rfl ⟨k,out,stop,rfl,rfl,rfl,size,proof⟩
  rw [Nat.zero_add] at build
  intro s
  refine At.write (g.down.site 6) 5 20 rfl ?_
  refine At.write (g.down.site 7) 6 40 rfl ?_
  refine At.write (g.down.site 8) 9 20 rfl ?_
  refine At.write (g.down.site 9) 10 x.data.n.toUInt64 rfl ?_
  refine At.write (g.down.site 10) 11 0 rfl ?_
  exact At.rebase build rfl

private theorem count (g : Layout q) (sp : Space w 20 40 x.data.n) (root top : UInt64)
    (low : k=0 ∨ 10^k ≤ x.data.n)
    (step : 10^(k+1) ≤ x.data.n → Runs p pol q m (post x w m) 2 (digits x w root top (k+1))) :
    Runs p pol q m (post x w m) 2 (digits x w root top k) := by
  have width : 40+5*x.data.n < UInt64.size := Nat.lt_of_le_of_lt sp.rest sp.fit
  have limit : 10^k ≤ max 1 x.data.n := by rcases low with rfl|yes <;> omega
  have high := digitFits width limit
  have fit : 10^k < UInt64.size := by omega
  have mul : (10^k : Nat).toUInt64 * 10 = (10^(k+1) : Nat).toUInt64 := by simp [Nat.pow_succ]
  intro s
  refine At.bin (g.down.site 2) mul rfl ?_
  refine Resident.testLE (g.down.site 3) high x.data.fit rfl rfl ?_ ?_
  · intro more
    refine At.bin (g.down.site 4) mul rfl ?_
    refine At.jump (g.down.site 5) ?_
    exact At.rebase (step more) rfl
  intro done
  exact At.rebase (construct (root:=root) (top:=top) g sp ⟨low,done⟩ fit) rfl

private theorem findHeight (g : Layout q) (sp : Space w 20 40 x.data.n) (root top : UInt64) :
    Runs p pol q m (post x w m) 2 (digits x w root top 0) := by
  have grows (k : Nat) : 10^k < 10^(k+1) := by
    have : 0 < 10^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega
  have steps (fuel : Nat) : ∀ k, x.data.n ≤ 10^k+fuel → (k=0 ∨ 10^k ≤ x.data.n) →
      Runs p pol q m (post x w m) 2 (digits x w root top k) := by
    induction fuel with
    | zero =>
      intro k bound low
      exact count g sp root top low (fun more => by have := grows k;omega)
    | succ fuel ih =>
      intro k bound low
      exact count g sp root top low (fun more => ih (k+1) (by have := grows k;omega) (.inr more))
  exact steps x.data.n 0 (by omega) (.inl rfl)

/-- Rebuild the entire node index in place from a backward slot
    chain or dense slot order. Entries and links are unchanged. -/
theorem worker (g : Layout q) (x : Source) (w : Indices) (root top : UInt64)
    (room : 40+5*x.data.n ≤ w.size) (fit : w.size < UInt64.size) :
    Produces p pol (Machine.frame q (x.args w root top)) m (post x w m) := by
  let bank := x.inputs w root top Bank.empty
  have init : x.args w root top ++ Array.replicate 36 none = packed 43 bank := by
    refine Traversal.initialSlots (n:=7) _ bank rfl ?_ 36
    intro i low
    simp [bank,Source.inputs,Bank.empty,Bank.put,Bank.set,show 0≠i by omega,show 1≠i by omega,
      show 2≠i by omega,show 3≠i by omega,show 4≠i by omega,show 5≠i by omega,show 6≠i by omega]
  refine Produces.start g.down (n:=43) (s:=bank) ?_ init
  refine At.write (g.down.site 0) 42 (previous x.data x.data.n).toUInt64 rfl ?_
  refine At.write (g.down.site 1) 7 1 rfl ?_
  have sp : Space w 20 40 x.data.n := ⟨by decide,by decide,room,fit,by decide,by decide⟩
  exact findHeight g sp root top Bank.empty

end ViveProofs.Libraries.BTree.Repack
