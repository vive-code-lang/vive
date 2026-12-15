-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Empty
import ViveProofs.Libraries.IndexedSort.Records
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Passes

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
  [.step (.borrow 4 0 ⟨false,[0]⟩) 1 1,
   .step (.len 3 4) 2 2,
   .step (.drop 4) 3 3,
   .step (.alloc 2 (.reg 3)) 4 19,
   .step (.scalar 5 (.project 0 ⟨false,[1]⟩)) 5 5,
   .step (.set 7 (.lit 0)) 6 6,
   .step (.cmp .lt (.reg 7) (.reg 5)) 7 14,
   .step (.set 6 (.reg 7)) 8 8,
   .step (.borrow 9 0 ⟨false,[0]⟩) 9 9,
   .step (.load 8 9 (.reg 7)) 10 20,
   .step (.drop 9) 11 11,
   .step (.store 2 (.reg 7) (.reg 8)) 12 18,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 13 13,
   .jump 6,
   .step (.scalar 10 (.project 0 ⟨false,[1]⟩)) 15 15,
   .step (.pack 11 [2, 10]) 16 16,
   .step (.move 11 1) 17 17,
   .ret true,
   .step (.drop 2) 19 19,
   .ret false,
   .step (.endLoans [9]) 18 18]

def args (s : Tape) (copy : Option Tape) := #[some s.value,copy.map Tape.value]
def answer (s : Tape) (pol : RunPolicy) (m : Memory) : Post := fun ok vals mem =>
  ∃ out, ok = out.isSome ∧ vals = args s out ∧ Copied s pol m out mem

def state (s : Tape) (b : Bank) := ((b.set 0 (some s.value)).set 1 none).set 3 (reg s.path.size)
def moving (s : Tape) (out : Indices) (i : Nat) (b : Bank) := (((state s b).set 2 out.slot).set 5 (reg s.used)).set 7 (reg i)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m mem : Memory}
  (g : Body q code 10) (s : Tape) (used : s.used ≤ s.path.size) (fit : s.path.size < UInt64.size)
include g used fit

private theorem loop (init : Indices) (receipt : Path.Granted pol m s.path.size (some init) mem)
    (out : Indices) (same : init.Same out) (i : Nat) (low : i ≤ s.used)
    (pres : ∀ j, j < i → out.map j = s.path.map j) (b : Bank) :
    At p pol q 12 6 mem (moving s out i b) (answer s pol m) := by
  have size := same.size.trans receipt.size
  have here : i < UInt64.size := by omega
  refine At.lt (g.site 6) here (Nat.lt_of_le_of_lt used fit) rfl rfl ?_ ?_
  · intro inside
    let value := s.path.map i
    let next := out.write i value
    refine At.set (g.site 7) i.toUInt64 rfl ?_
    refine At.borrow (g.site 8) (.owner s.path.id_ s.path.table) rfl ?_
    refine At.write (g.site 9) 8 value.toUInt64 ?_ ?_
    · rw [Resident.Stable.loadTable (xs:=s.path.table) rfl rfl (Nat.lt_of_lt_of_le inside used) here,packed_set]
    refine Resident.dropRef (g.site 10) (.owner s.path.id_ s.path.table) rfl ?_
    refine Indices.store (g.site 11) out (j:=value) rfl rfl rfl (by omega) here ?_
    refine At.bin (g.site 12) (inc i) rfl (At.jump (g.site 13) ?_)
    have sent : ∀ j, j < i+1 → next.map j = s.path.map j := by
      intro j d
      by_cases eq : i=j
      · subst j; exact out.at_write (by omega) (s.path.sized i)
      · exact (out.kept eq).trans (pres _ (by omega))
    exact At.rebase (loop init receipt next (same.trans ⟨rfl,Indices.size_write⟩) (i+1)
      (by omega) sent) rfl
  · intro stop
    let t := Tape.mk out s.used
    refine At.write (g.site 14) 10 s.used.toUInt64 rfl ?_
    refine Records.pack (g.site 15) [.owner out.id_ out.table,.word s.used.toUInt64] rfl ?_
    refine Resident.Stable.move (g.site 16) (val:=t.value) rfl ?_
    exact At.finish (g.site 17) (args s (some t)) rfl
      ⟨some t,rfl,rfl,.made receipt same ⟨size,rfl,fun j l => pres j (by omega)⟩⟩
termination_by s.used-i

private theorem begin_ (init : Indices) (receipt : Path.Granted pol m s.path.size (some init) mem) :
    At p pol q 12 4 mem ((state s Bank.empty).set 2 init.slot) (answer s pol m) := by
  refine At.write (g.site 4) 5 s.used.toUInt64 rfl ?_
  refine At.set (g.site 5) 0 rfl ?_
  exact loop g s used fit init receipt init (.refl _) 0 (by omega) (by omega) Bank.empty

theorem worker :
    ∃ fuel out after_, Returns p pol fuel (Machine.frame q (args s none)) m out.isSome (args s out) after_ ∧
      Copied s pol m out after_ := by
  have ran : Produces p pol (Machine.frame q (args s none)) m (answer s pol m) := by
    refine Produces.start g (n:=12) (s:=Bank.empty.set 0 (some s.value)) ?_ rfl
    refine At.borrow (g.site 0) (.owner s.path.id_ s.path.table) rfl ?_
    refine At.write (g.site 1) 3 s.path.size.toUInt64 rfl ?_
    refine Resident.dropRef (g.site 2) (.owner s.path.id_ s.path.table) rfl ?_
    by_cases zero_ : s.path.size = 0
    · refine Resident.KeySort.Planning.zero (g.site 3) (by rw [zero_]; rfl) ?_
      exact begin_ g s used fit (fresh m 0) (by rw [zero_]; exact .empty)
    refine Resident.Stable.Scratch.allocate (g.site 3) rfl (Nat.pos_of_ne_zero zero_) fit ?_ ?_
    · intro yes
      exact begin_ g s used fit _ (.full (Nat.pos_of_ne_zero zero_) yes)
    · intro no
      exact At.finish (g.site 19) (args s none) rfl ⟨none,rfl,rfl,.failed (.declined (Nat.pos_of_ne_zero zero_) no)⟩
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,mem⟩ := ran
  exact ⟨cost,out,_,run_,mem⟩

end Replica

end Cursor

end ViveProofs.Libraries.BTree
