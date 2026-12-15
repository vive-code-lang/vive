-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Retain.Remove
import ViveProofs.Libraries.BinaryHeap.Range.Build

namespace ViveProofs.Libraries.BinaryHeap.Retain

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def discardCode (remove : String) : List Instr :=
  [.step (.call remove [] [0, 1] []) 1 3,
   .step (.drop 1) 2 2,
   .ret true,
   .ret false]
def closeCode (build : String) : List Instr :=
  [.step (.set 6 (.lit 0)) 1 1,
   .step (.unpack 0 [2, 3, 4]) 2 2,
   .step (.cmp .eq (.reg 4) (.lit 0)) 5 3,
   .step (.len 5 2) 4 4,
   .step (.call build [] [2, 6, 5] []) 5 7,
   .step (.pack 1 [2]) 6 6,
   .ret true,
   .step (.pack 0 [2, 3, 4]) 8 8,
   .ret false]

abbrev Discard (p : Checked) (q : CheckedProc) := Delegate p q discardCode 1 (fun q => PLift (Body q removeCode 6))
def discard? (p : Checked) (q : CheckedProc) := delegate p q 0 discardCode 1 (fun q => body? q removeCode 6)
abbrev Close (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q closeCode 5 (fun q => Range.Build p q k)
def close? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 4 closeCode 5 (fun q => Range.build? p q k)

def without (s : State) := if h : 0<s.todo then s.remove h else s
def after (s : State) (m : Memory) := if pending s then release s.item m else m

theorem discard (g : Discard p q) (s : State) :
    ∃ n, Returns p pol n (Machine.frame q (owns s)) m (pending s) (owns (without s)) (after s m) := by
  obtain ⟨_,ran⟩ := remove (pol:=pol) (m:=m) g.inner.down s
  apply Produces.returns
  refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some s.owner)) ?_ rfl
  by_cases on : 0<s.todo
  · have hit : pending s=true := by simp [pending,on]
    rw [hit,output,dif_pos on] at ran
    rw [without,dif_pos on,after,hit]
    refine At.call g.target (g.body.site 0) (fun b => (b.set 0 (some (s.remove on).owner)).set 1 (some s.item))
      ran rfl (restore_pair rfl) ?_
    refine At.advance (g.body.site 1) (ok:=true) (t:=Bank.empty.set 0 (some (s.remove on).owner))
      (after:=release s.item m) rfl ?_
    exact At.finish (g.body.site 2) (owns (s.remove on)) rfl ⟨rfl,rfl,rfl⟩
  have miss : pending s=false := by simp [pending,on]
  rw [miss,output,dif_neg on] at ran
  rw [without,dif_neg on,after,miss]
  refine At.call g.target (g.body.site 0) id ran rfl (restore_keep rfl) ?_
  exact At.finish (g.body.site 3) (owns s) rfl ⟨rfl,rfl,rfl⟩

def result (k : Plan) (s : State) (m : Memory) : Post := fun ok fields mem =>
  ∃ ys, ok=true ∧ fields=#[none,some (object s.cap ys)] ∧ mem=m ∧ Repaired k s.xs.size s.xs ys ∧
    (s.dirty=false → ys=s.xs)

theorem close (g : Close p q k) (v : Valid k s) :
    Produces p pol (Machine.frame q (args s)) m (result k s m) := by
  refine Produces.start g.body (n:=7) (s:=Bank.empty.set 0 (some s.owner)) ?_ rfl
  refine At.write (g.body.site 0) 6 0 rfl ?_
  refine Records.unpack (g.body.site 1) s.fields rfl ?_
  refine At.zero (g.body.site 2) (if s.dirty then 1 else 0) rfl ?_ ?_
  · intro no
    have clean : s.dirty=false := by cases eq : s.dirty <;> simp_all
    refine Records.pack (g.body.site 5) [.buffer s.cap s.xs] rfl ?_
    exact At.finish (g.body.site 6) #[none,some (object s.cap s.xs)] rfl
      ⟨s.xs,rfl,rfl,rfl,.done v.ready (v.clean clean),fun _ => rfl⟩
  intro yes
  obtain ⟨_,_,_,mem,ran,ys,rfl,rfl,eq,change,built⟩ :=
    Range.build (b:=0) (n:=s.xs.size) (m:=m) (pol:=pol) (cap:=s.cap) g.inner v.ready (Nat.le_refl _)
  subst mem
  refine At.write (g.body.site 3) 5 s.xs.size.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 4) (·.set 2 (some (.buffer s.cap ys))) ran rfl (restore_set rfl) ?_
  refine Records.pack (g.body.site 5) [.buffer s.cap ys] rfl ?_
  exact At.finish (g.body.site 6) #[none,some (object s.cap ys)] rfl
    ⟨ys,rfl,rfl,rfl,⟨change.size,change.ready,built.moves,built.heap .empty rfl⟩,fun no => by simp [no] at yes⟩

end ViveProofs.Libraries.BinaryHeap.Retain
