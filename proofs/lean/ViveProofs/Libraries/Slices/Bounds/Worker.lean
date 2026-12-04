-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Bounds.Model

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Bounds

def code (compare : String) : List Instr :=
  [.step (.len 6 0) 1 1,
   .step (.set 3 (.lit 0)) 2 2,
   .step (.cmp .eq (.reg 6) (.lit 0)) 19 3,
   .step (.cmp .lt (.lit 1) (.reg 6)) 4 13,
   .step (.bin .shr 7 (.reg 6) (.lit 1)) 5 5,
   .step (.bin .add 8 (.reg 3) (.reg 7)) 6 6,
   .step (.borrowCell 5 0 (.reg 8)) 7 20,
   .step (.set 4 (.lit 1)) 8 8,
   .step (.call compare [] [5, 1, 4] []) 9 9,
   .step (.drop 5) 10 10,
   .step (.select .lt 3 (.reg 4) (.reg 2) (.reg 8) (.reg 3)) 11 11,
   .step (.bin .sub 6 (.reg 6) (.reg 7)) 12 12,
   .jump 3,
   .step (.borrowCell 5 0 (.reg 3)) 14 20,
   .step (.set 4 (.lit 1)) 15 15,
   .step (.call compare [] [5, 1, 4] []) 16 16,
   .step (.drop 5) 17 17,
   .step (.bin .add 8 (.reg 3) (.lit 1)) 18 18,
   .step (.select .lt 3 (.reg 4) (.reg 2) (.reg 8) (.reg 3)) 19 19,
   .ret true,
   .step (.drop 3) 21 21,
   .ret false]

abbrev Worker := Keyed .order code 5
def inspect := Keyed.inspect .order code 5 8

def args (v : View) (x : Value) (side : Side) (out : Option Value) := #[v.slot,ref x,word side.limit,out]

private def state (v : View) (x : Value) (side : Side) (pos len : Nat) (b : Bank) :=
  let head := ((b.set 0 v.slot).set 1 (ref x)).put 2 side.limit
  ((head.set 3 (reg pos)).set 5 none).set 6 (reg len)

def returns (w : StructuralKeys.Plan) (v : View) (x : Value) (side : Side) (m : Memory) : Post := fun ok out t =>
  ∃ i, ok = true ∧ out = args v x side (reg i) ∧ t = m ∧ Answer side w v x i

private theorem select (site : q.code[pc]? = some (.step (.select .lt 3 (.reg 4) (.reg 2) (.reg 8) (.reg 3)) next next))
    (rank : Rank o x key r) (read : readArg (packed 9 s) (.reg 4) = .ok r)
    (bound : readArg (packed 9 s) (.reg 2) = .ok side.limit)
    (one : readArg (packed 9 s) (.reg 8) = .ok j.toUInt64) (two : readArg (packed 9 s) (.reg 3) = .ok i.toUInt64)
    (set : earlier side o x key → At p pol q 9 next m (s.set 3 (reg j)) P)
    (keep : ¬earlier side o x key → At p pol q 9 next m (s.set 3 (reg i)) P) :
    At p pol q 9 pc m s P := by
  have equiv := earlier_iff (side := side) rank
  by_cases first : r < side.limit
  · refine At.write site _ _ ?_ (set (equiv.mpr first))
    simp [runOp,IR.Cmp.eval,first,read,bound,one,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · refine At.write site _ _ ?_ (keep (fun h => first (equiv.mp h)))
    simp [runOp,IR.Cmp.eval,first,read,bound,two,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

abbrev Active (side : Side) (key : StructuralKeys.Plan) (v : View) (x : Value) :=
  Cursor (fun i => earlier side key.order (v.read i) x) v.n

variable {v : View} {side : Side} (g : Worker rs p q ty) (valid : v.Valid g.key) (ready : g.key.Ready x)

include valid ready in
private theorem last (c : Active side g.key v x i 1) (s : Bank) :
    At p pol q 9 13 m (state v x side i 1 s) (returns g.key v x side m) := by
  let b := g.body
  have low : i < v.n := c.bound
  refine fetch (b.site 13) low rfl rfl ?_
  refine At.write (b.site 14) 4 1 rfl ?_
  refine g.invoke (b.site 15) (valid i low) ready rfl (fun _ => rfl) ?_
  intro r rank
  refine Resident.dropRef (b.site 16) (v.read i) rfl ?_
  refine At.compute (b.site 17) 8 (inc i) rfl ?_
  refine select (side := side) (i := i) (j := i+1) (b.site 18) rank rfl rfl rfl rfl ?_ ?_
  · intro early
    have ok := Cursor.accept (k := 0) (j := 1) c (by decide) early (by decide) (by decide)
    exact At.finish (b.site 19) (args v x side (reg (i+1))) rfl ⟨i+1,rfl,rfl,rfl,ok.done⟩
  · intro late
    have ok := Cursor.reject (k := 0) (j := 0) c late (by decide) (by decide)
    exact At.finish (b.site 19) (args v x side (reg i)) rfl ⟨i,rfl,rfl,rfl,ok.done⟩

private theorem advance (pos len : Nat) (s : Bank)
    (next : ∀ t, At p pol q 9 3 m (state v x side pos (len-len/2) t) (returns g.key v x side m)) :
    At p pol q 9 11 m ((state v x side pos len s).set 7 (reg (len/2))) (returns g.key v x side m) := by
  refine At.compute (g.body.site 11) 6 (Library.word_sub (Nat.div_le_self len 2)) rfl (At.jump (g.body.site 12) ?_)
  exact At.rebase next rfl

include valid ready in
private theorem loop {i len : Nat} (c : Active side g.key v x i len) (has : 0 < len) (s : Bank) :
    At p pol q 9 3 m (state v x side i len s) (returns g.key v x side m) := by
  have bound := c.bound
  have size := v.sized
  have width : len < UInt64.size := by omega
  let b := g.body
  refine At.lt (b.site 3) (i := 1) (by decide) width rfl rfl ?_ ?_
  · intro large
    let mid := i+len/2
    have low : mid < v.n := by omega
    refine At.compute (b.site 4) 7 (half width) rfl ?_
    refine At.compute (b.site 5) 8 (add i (len/2)) rfl ?_
    refine fetch (b.site 6) low rfl rfl ?_
    refine At.write (b.site 7) 4 1 rfl ?_
    refine g.invoke (b.site 8) (valid mid low) ready rfl (fun _ => rfl) ?_
    intro r rank
    refine Resident.dropRef (b.site 9) (v.read mid) rfl ?_
    have more (pos) (h : Active side g.key v x pos (len-len/2)) : ∀ b,
        At p pol q 9 11 m ((state v x side pos len b).set 7 (reg (len/2))) (returns g.key v x side m) :=
      fun t => advance g pos len t (loop h (by omega))
    refine select (side := side) (i := i) (j := mid) (b.site 10) rank rfl rfl rfl rfl ?_ ?_
    · intro yes
      exact At.rebase (more mid (c.accept (k := len/2) (j := len/2) (by omega) yes (by omega) (by omega))) rfl
    · intro no
      exact At.rebase (more i (c.reject (k := len/2) no (by omega) (by omega))) rfl
  · intro done
    have : len = 1 := by omega
    subst len
    exact last g valid ready c s
termination_by len

include valid ready in
theorem run (side : Side) :
    ∃ fuel pos, Returns p pol fuel (Machine.frame q (args v x side none)) m true (args v x side (reg pos)) m ∧
      Answer side g.key v x pos := by
  have h : Produces p pol (Machine.frame q (args v x side none)) m (returns g.key v x side m) := by
    let s := ((Bank.empty.set 0 v.slot).set 1 (ref x)).put 2 side.limit
    refine Produces.start g.body (s := s) (n := 9) ?_ rfl
    refine length (g.body.site 0) (v := v) rfl ?_
    refine At.write (g.body.site 1) 3 0 rfl ?_
    refine At.zero (g.body.site 2) v.n.toUInt64 rfl ?_ ?_
    · intro empty
      have zero : v.n = 0 := by simpa [UInt64.toNat_ofNat_of_lt' v.sized] using congrArg UInt64.toNat empty
      exact At.finish (g.body.site 19) (args v x side (reg 0)) rfl ⟨0,rfl,rfl,rfl,Nat.zero_le _,by omega⟩
    · intro full
      have positive : 0 < v.n := Nat.pos_of_ne_zero (fun h => full (by rw [h]; rfl))
      exact At.rebase (loop g valid ready (side := side) .begin_ positive) rfl
  obtain ⟨fuel,_,_,_,ran,i,rfl,rfl,rfl,answer⟩ := h
  exact ⟨fuel,i,ran,answer⟩

end Bounds

end ViveProofs.Libraries.Slices
