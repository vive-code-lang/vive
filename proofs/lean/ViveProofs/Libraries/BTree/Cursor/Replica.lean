-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Empty

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

open Resident.Stable (Indices)
open Resident.Stable.Scratch (fresh permits grant deny size_fresh)

structure Replica (src copy : Tape) : Prop where
  size : copy.path.size = src.path.size
  used : copy.used = src.used
  saved : ∀ i, i < src.used → copy.path.map i = src.path.map i

theorem Replica.valid (rp : Replica src copy) (h : Prepared v r src k) : Prepared v r copy k := by
  refine ⟨h.bound,?_,Nat.le_refl _,?_⟩
  · rw [rp.size]; exact h.ready.fits
  · change Stack v r 0 copy.path.size copy.path.map copy.used (after v r k)
    rw [rp.size,rp.used]
    exact h.ready.stack.agree fun i _ d => rp.saved i d

inductive Copied (src : Tape) (pol : RunPolicy) (m : Memory) : Option Tape → Memory → Prop where
  | failed (no : Path.Granted pol m src.path.size none mem) : Copied src pol m none mem
  | made (grant_ : Path.Granted pol m src.path.size (some fresh_) mem)
      (same : fresh_.Same copy.path) (data : Replica src copy) : Copied src pol m (some copy) mem

theorem Copied.available (cp : Copied src pol m out mem) (h : Prepared v r src k) :
    Acquired v r k pol src.path.size m out mem := by
  cases cp with
  | failed no => exact .unavailable no
  | made g same eq => exact .available g same (eq.valid h)

namespace Replica

def code : List Instr :=
  [.step (.unpack 0 [4, 5]) 1 1,
   .step (.len 6 4) 2 2,
   .step (.alloc 2 (.reg 6)) 3 17,
   .jump 7,
   .step (.drop 2) 5 5,
   .step (.pack 0 [4, 5]) 6 6,
   .ret false,
   .step (.set 7 (.lit 0)) 8 8,
   .step (.cmp .lt (.reg 7) (.reg 5)) 9 13,
   .step (.load 3 4 (.reg 7)) 10 4,
   .step (.store 2 (.reg 7) (.reg 3)) 11 4,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 12 12,
   .jump 8,
   .step (.set 8 (.reg 5)) 14 14,
   .step (.pack 1 [2, 8]) 15 15,
   .step (.pack 0 [4, 5]) 16 16,
   .ret true,
   .step (.pack 0 [4, 5]) 18 18,
   .ret false]

def args (s : Tape) (copy : Option Tape) := #[some s.value,copy.map Tape.value]
def answer (s : Tape) (pol : RunPolicy) (m : Memory) : Post := fun ok vals mem =>
  ∃ out, ok = out.isSome ∧ vals = args s out ∧ Copied s pol m out mem

def state (s : Tape) (b : Bank) := ((((b.set 0 none).set 1 none).set 4 s.path.slot).set 5 (reg s.used)).set 6 (reg s.path.size)
def moving (s : Tape) (out : Indices) (i : Nat) (b : Bank) := ((state s b).set 2 out.slot).set 7 (reg i)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m mem : Memory}
  (g : Body q code 7) (s : Tape) (used : s.used ≤ s.path.size) (fit : s.path.size < UInt64.size)
include g used fit

private theorem loop (init : Indices) (receipt : Path.Granted pol m s.path.size (some init) mem)
    (out : Indices) (same : init.Same out) (i : Nat) (low : i ≤ s.used)
    (pres : ∀ j, j < i → out.map j = s.path.map j) (b : Bank) :
    At p pol q 9 8 mem (moving s out i b) (answer s pol m) := by
  have size := same.size.trans receipt.size
  have here : i < UInt64.size := by omega
  refine At.lt (g.site 8) here (Nat.lt_of_le_of_lt used fit) rfl rfl ?_ ?_
  · intro inside
    let value := s.path.map i
    let next := out.write i value
    refine Indices.load (g.site 9) s.path rfl rfl (by omega) here ?_
    refine Indices.store (g.site 10) out (j:=value) rfl rfl rfl (by omega) here ?_
    refine At.compute (g.site 11) 7 (inc i) rfl (At.jump (g.site 12) ?_)
    have sent : ∀ j, j < i+1 → next.map j = s.path.map j := by
      intro j d
      by_cases eq : i=j
      · subst j; exact out.at_write (by omega) (s.path.sized i)
      · exact (out.kept eq).trans (pres _ (by omega))
    exact At.rebase (loop init receipt next (same.trans ⟨rfl,Indices.size_write⟩) (i+1)
      (by omega) sent) rfl
  · intro stop
    let t := Tape.mk out s.used
    let x := ((moving s out i b).set 8 none).set 2 none |>.set 1 (some t.value)
    refine At.write (g.site 13) 8 s.used.toUInt64 rfl ?_
    refine At.advance (g.site 14) (ok:=true) (t:=x) (after:=mem) rfl ?_
    refine At.advance (g.site 15) (ok:=true) (t:=((x.set 4 none).set 5 none).set 0 (some s.value)) (after:=mem) rfl ?_
    exact At.finish (g.site 16) (args s (some t)) rfl
      ⟨some t,rfl,rfl,.made receipt same ⟨size,rfl,fun j l => pres j (by omega)⟩⟩
termination_by s.used-i

private theorem begin_ (init : Indices) (receipt : Path.Granted pol m s.path.size (some init) mem) :
    At p pol q 9 3 mem ((state s Bank.empty).set 2 init.slot) (answer s pol m) := by
  refine At.jump (g.site 3) (At.write (g.site 7) 7 0 rfl ?_)
  exact loop g s used fit init receipt init (.refl _) 0 (by omega) (by omega) Bank.empty

theorem worker :
    ∃ fuel out after_, Returns p pol fuel (Machine.frame q (args s none)) m out.isSome (args s out) after_ ∧
      Copied s pol m out after_ := by
  let base := (Bank.empty.set 4 s.path.slot).set 5 (reg s.used)
  have ran : Produces p pol (Machine.frame q (args s none)) m (answer s pol m) := by
    refine Produces.start g (n:=9) (s:=Bank.empty.set 0 (some s.value)) ?_ rfl
    refine At.advance (g.site 0) (ok:=true) (t:=base) (after:=m) rfl ?_
    refine At.write (g.site 1) 6 s.path.size.toUInt64 rfl ?_
    by_cases zero_ : s.path.size = 0
    · refine Resident.KeySort.Planning.zero (g.site 2) (by rw [zero_]; rfl) ?_
      exact begin_ g s used fit (fresh m 0) (by rw [zero_]; exact .empty)
    refine Resident.Stable.Scratch.allocate (g.site 2) rfl (Nat.pos_of_ne_zero zero_) fit ?_ ?_
    · intro yes
      exact begin_ g s used fit _ (.full (Nat.pos_of_ne_zero zero_) yes)
    · intro no
      refine At.advance (g.site 17) (ok:=true) (t:=(Bank.empty.set 0 (some s.value)).set 6 (reg s.path.size))
        (after:=deny m) rfl ?_
      exact At.finish (g.site 18) (args s none) rfl ⟨none,rfl,rfl,.failed (.declined (Nat.pos_of_ne_zero zero_) no)⟩
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,mem⟩ := ran
  exact ⟨cost,out,_,run_,mem⟩

end Replica

end Cursor

end ViveProofs.Libraries.BTree
