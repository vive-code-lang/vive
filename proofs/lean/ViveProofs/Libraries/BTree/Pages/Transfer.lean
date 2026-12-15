-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Move

namespace ViveProofs.Libraries.BTree.Pages

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

structure Uses (p : Checked) (q : CheckedProc) (code : String → List Instr) (locals : Nat) where
  cp : Target p
  proof : WordCopy.Layout cp.proc
  body : Body q (code cp.name) locals

def inspect (p : Checked) (q : CheckedProc) (code : String → List Instr) (locals pc : Nat) :
    Option (Uses p q code locals) := do
  let t ← target p q pc
  return ⟨t,← WordCopy.inspect t.proc,(← body? q (code t.name) locals).down⟩

def bank (w : Indices) (src dst n : Nat) :=
  (((Bank.empty.set 0 w.slot).set 1 (reg src)).set 2 (reg dst)).set 3 (reg n)

namespace Shift

def code (name : String) : List Instr :=
  [.step (.bin .add 4 (.reg 1) (.lit 1)) 1 1,
   .step (.bin .add 5 (.reg 2) (.lit 1)) 2 2,
   .step (.call name [] [0, 4, 5, 3] []) 3 7,
   .step (.bin .add 6 (.reg 1) (.lit 11)) 4 4,
   .step (.bin .add 7 (.reg 2) (.lit 11)) 5 5,
   .step (.call name [] [0, 6, 7, 3] []) 6 7,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Uses p q code 4
def inspect (p : Checked) (q : CheckedProc) := Pages.inspect p q code 4 2

def post (w : Indices) (src dst n : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ u, b = true ∧ ys = fields u src dst n ∧ after = m ∧ Shifted w u src dst n

theorem worker (g : Layout p q) (h : Fits w src dst n) :
    Produces p pol (Machine.frame q (fields w src dst n)) m (post w src dst n m) := by
  have a := h.left
  have b := h.right
  refine Produces.start g.body (n:=8) (s:=bank w src dst n) ?_ rfl
  refine At.bin (g.body.site 0) (add src 1) rfl ?_
  refine At.bin (g.body.site 1) (add dst 1) rfl ?_
  refine copy g.cp g.proof (g.body.site 2) (src:=src+1) (dst:=dst+1) (n:=n) h.width
    (by unfold WordCopy.fits;omega) rfl (fun _ => restore_set rfl) ?_
  intro v keys
  have := keys.size
  refine At.bin (g.body.site 3) (add src 11) rfl ?_
  refine At.bin (g.body.site 4) (add dst 11) rfl ?_
  refine copy g.cp g.proof (g.body.site 5) (w:=v) (src:=src+11) (dst:=dst+11) (n:=n)
    (keys.size ▸ h.width) (by unfold WordCopy.fits;omega) rfl (fun _ => restore_set rfl) ?_
  intro u links
  exact At.finish (g.body.site 6) (fields u src dst n) rfl ⟨u,rfl,rfl,rfl,⟨v,keys,links⟩⟩

end Shift

namespace Slice

def code (name : String) : List Instr :=
  [.step (.bin .add 5 (.reg 1) (.lit 1)) 1 1,
   .step (.bin .add 6 (.reg 2) (.lit 1)) 2 2,
   .step (.call name [] [0, 5, 6, 3] []) 3 9,
   .step (.cmp .eq (.reg 4) (.lit 0)) 8 4,
   .step (.bin .add 7 (.reg 1) (.lit 10)) 5 5,
   .step (.bin .add 8 (.reg 2) (.lit 10)) 6 6,
   .step (.bin .add 9 (.reg 3) (.lit 1)) 7 7,
   .step (.call name [] [0, 7, 8, 9] []) 8 9,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Uses p q code 5
def inspect (p : Checked) (q : CheckedProc) := Pages.inspect p q code 5 2
def args (w : Indices) (src dst n first : Nat) := #[w.slot,reg src,reg dst,reg n,reg first]
def post (w : Indices) (src dst n first : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ u, b = true ∧ ys = args u src dst n first ∧ after = m ∧ Sliced w u src dst n first

theorem worker (g : Layout p q) (h : Fits w src dst n) (fit : first < UInt64.size) :
    Produces p pol (Machine.frame q (args w src dst n first)) m (post w src dst n first m) := by
  have a := h.left
  have b := h.right
  refine Produces.start g.body (n:=10) (s:=(bank w src dst n).set 4 (reg first)) ?_ rfl
  refine At.bin (g.body.site 0) (add src 1) rfl ?_
  refine At.bin (g.body.site 1) (add dst 1) rfl ?_
  refine copy g.cp g.proof (g.body.site 2) (src:=src+1) (dst:=dst+1) (n:=n) h.width
    (by unfold WordCopy.fits;omega) rfl (fun _ => restore_set rfl) ?_
  intro v keys
  have := keys.size
  refine Resident.testEq (g.body.site 3) (j:=0) rfl rfl fit (by decide) ?_ ?_
  · intro leaf
    have result : Sliced w v src dst n first := by
      unfold Sliced
      rw [if_pos leaf]
      exact ⟨v,keys,.empty _⟩
    exact At.finish (g.body.site 8) (args v src dst n first) rfl ⟨v,rfl,rfl,rfl,result⟩
  intro live
  refine At.bin (g.body.site 4) (add src 10) rfl ?_
  refine At.bin (g.body.site 5) (add dst 10) rfl ?_
  refine At.bin (g.body.site 6) (add n 1) rfl ?_
  refine copy g.cp g.proof (g.body.site 7) (w:=v) (src:=src+10) (dst:=dst+10) (n:=n+1)
    (keys.size ▸ h.width) (by unfold WordCopy.fits;omega) rfl (fun _ => restore_set rfl) ?_
  intro u links
  have result : Sliced w u src dst n first := by
    unfold Sliced
    rw [if_neg live]
    exact ⟨v,keys,links⟩
  exact At.finish (g.body.site 8) (args u src dst n first) rfl ⟨u,rfl,rfl,rfl,result⟩

end Slice

end ViveProofs.Libraries.BTree.Pages
