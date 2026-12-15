-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Position
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree.Bound.Closest

open Vive.Core Reference Library IndexedSort

def code (locate : String) : List Instr :=
  [.step (.load 10 0 (.reg 3)) 1 28,
   .step (.bin .add 11 (.reg 3) (.lit 10)) 2 2,
   .step (.load 12 0 (.reg 11)) 3 28,
   .step (.call locate [] [0, 1, 2, 3, 10, 13, 14] []) 4 28,
   .step (.scalar 15 (.wordOfBool 14)) 5 5,
   .step (.cmp .lt (.lit 0) (.reg 15)) 6 18,
   .step (.cmp .eq (.reg 4) (.lit 0)) 7 16,
   .step (.set 16 (.reg 10)) 8 8,
   .step (.set 17 (.reg 12)) 9 9,
   .step (.select .eq 19 (.reg 5) (.lit 0) (.lit 0) (.lit 1)) 10 10,
   .step (.bin .add 18 (.reg 13) (.reg 19)) 11 11,
   .step (.set 6 (.reg 10)) 12 12,
   .step (.set 7 (.reg 12)) 13 13,
   .step (.set 8 (.reg 18)) 14 14,
   .step (.set 9 (.lit 0)) 15 15,
   .ret true,
   .step (.cmp .eq (.reg 5) (.lit 0)) 17 18,
   .step (.bin .add 13 (.reg 13) (.lit 1)) 18 18,
   .step (.cmp .eq (.reg 12) (.lit 0)) 19 21,
   .step (.set 20 (.lit 0)) 20 20,
   .jump 23,
   .step (.bin .add 21 (.reg 11) (.reg 13)) 22 22,
   .step (.load 20 0 (.reg 21)) 23 28,
   .step (.set 6 (.reg 10)) 24 24,
   .step (.set 7 (.reg 12)) 25 25,
   .step (.set 8 (.reg 13)) 26 26,
   .step (.set 9 (.reg 20)) 27 27,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 12 (Locate.Layout p · key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 3 code 12 (Locate.inspect p · key)

def args (x : Query v) (_t : Node v a l h) (width first edge below : Option Value) :=
  #[ref v.table,ref v.entries,ref x.needle,reg a,word x.exclusive,word x.reverse,width,first,edge,below]

def base (x : Query v) (_t : Node v a l h) (s : Bank) :=
  let fields := (((s.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref x.needle)).set 3 (reg a)
  (((((fields.put 4 x.exclusive).put 5 x.reverse).set 6 none).set 7 none).set 8 none).set 9 none

def middle (x : Query v) (t : Node v a l h) (i : Nat) (s : Bank) :=
  ((((base x t s).set 10 (reg t.count)).set 11 (reg (a+10))).set 12 (reg (t.child 0))).set 13 (reg i)

def below (t : Node v a l h) (i : Nat) := if t.child 0 = 0 then 0 else t.child i

/-- The cut separates candidates on the two sides. An inclusive hit ends
    the descent. Otherwise the selected child contains the query's cut. -/
inductive Decision (x : Query v) (t : Node v a l h) (k : Nat) : Nat → Nat → Prop where
  | done (live : Locate.candidate x.reverse i < t.count)
      (hit : x.answer k = some (t.rank (Locate.candidate x.reverse i))) : Decision x t k i 0
  | follow (edge : i ≤ t.count) (inside : t.inside_ i k) : Decision x t k i (below t i)

theorem Decision.fits (atCut : Decision x t k i child) : Locate.candidate x.reverse i < UInt64.size := by
  have bound := Nat.lt_of_le_of_lt t.width (show 9 < UInt64.size by decide)
  cases atCut with
  | done live _ => exact Nat.lt_trans live bound
  | follow edge _ => exact Locate.fits _ (Nat.lt_of_le_of_lt edge bound)

def out (x : Query v) (t : Node v a l h) (i next : Nat) :=
  args x t (reg t.count) (reg (t.child 0)) (reg i) (reg next)

def post (x : Query v) (t : Node v a l h) (k : Nat) (m : Memory) : Post :=
  fun ok vals mem => ∃ i next, ok=true ∧ vals=out x t i next ∧ mem=m ∧ Decision x t k i next

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Query v} {t : Node v a l h} (g : Layout p q v.projection)
include g

private theorem follow (edge : i ≤ t.count) (inside : t.inside_ i k) (s : Bank) :
    At p pol q 22 18 m (middle x t i s) (post x t k m) := by
  have end_ (u : Bank) :
      At p pol q 22 23 m ((middle x t i u).set 20 (reg (below t i))) (post x t k m) := by
    refine At.set (g.body.site 23) t.count.toUInt64 rfl ?_
    refine At.set (g.body.site 24) (t.child 0).toUInt64 rfl ?_
    refine At.set (g.body.site 25) i.toUInt64 rfl ?_
    refine At.set (g.body.site 26) (below t i).toUInt64 rfl ?_
    exact At.finish (g.body.site 27) (out x t i (below t i)) rfl ⟨_,_,rfl,rfl,rfl,.follow edge inside⟩
  refine testZero (g.body.site 18) (show t.child 0 < UInt64.size from v.nodes.sized _) rfl ?_ ?_
  · intro leaf
    simp only [below,if_pos leaf] at end_
    refine At.set (g.body.site 19) 0 rfl ?_
    exact At.jump (g.body.site 20) (At.rebase end_ rfl)
  · intro branch
    simp only [below,if_neg branch] at end_
    refine At.bin (g.body.site 21) (add (a+10) i) rfl ?_
    refine v.load (g.body.site 22) (t.links edge) (show v.cell _ = t.child i from rfl) rfl rfl ?_
    exact At.rebase end_ rfl

private theorem equal (cut : x.Cut k) (live : i < t.count) (tie : v.Tied x.needle (t.rank i)) (s : Bank) :
    At p pol q 22 6 m (middle x t i s) (post x t k m) := by
  have rank := (t.points live).rank
  refine At.zero (g.body.site 6) x.exclusive rfl ?_ ?_
  · intro inclusive
    let e := if x.reverse = 0 then i else i+1
    have step : i.toUInt64 + (if x.reverse = 0 then 0 else 1) = e.toUInt64 := by
      by_cases fwd : x.reverse = 0 <;> simp [fwd,e]
    have idx : Locate.candidate x.reverse e = i := by
      by_cases fwd : x.reverse = 0 <;> simp [Locate.candidate,e,fwd]
    refine At.set (g.body.site 7) t.count.toUInt64 rfl ?_
    refine At.set (g.body.site 8) (t.child 0).toUInt64 rfl ?_
    refine Locate.select (g.body.site 9) x.reverse rfl ?_
    refine At.bin (g.body.site 10) step rfl ?_
    refine At.set (g.body.site 11) t.count.toUInt64 rfl ?_
    refine At.set (g.body.site 12) (t.child 0).toUInt64 rfl ?_
    refine At.set (g.body.site 13) e.toUInt64 rfl ?_
    refine At.set (g.body.site 14) 0 rfl ?_
    exact At.finish (g.body.site 15) (out x t e 0) rfl
      ⟨e,0,rfl,rfl,rfl,.done (idx.symm ▸ live) (idx.symm ▸ cut.inclusive rank tie inclusive)⟩
  · intro strict
    have pos := cut.tie rank tie
    refine At.zero (g.body.site 16) x.reverse rfl ?_ ?_
    · intro forward
      have eq : k = t.rank i+1 := by simpa [Query.equalLeft,strict,forward] using pos
      refine At.bin (g.body.site 17) (inc i) rfl ?_
      exact At.rebase (follow g live (eq ▸ t.equalNext live)) rfl
    · intro back
      have eq : k = t.rank i := by simpa [Query.equalLeft,strict,back] using pos
      exact At.rebase (follow g (Nat.le_of_lt live) (eq ▸ t.equalHere live)) rfl

theorem worker (cut : x.Cut k) (lo : l ≤ k) (hi : k ≤ h) :
    ∃ n i next, Returns p pol n (Machine.frame q (args x t none none none none)) m true
      (out x t i next) m ∧ Decision x t k i next := by
  have run : Produces p pol (Machine.frame q (args x t none none none none)) m (post x t k m) := by
    obtain ⟨_,i,slot,ran,trace⟩ := Locate.worker (m:=m) (pol:=pol) (t:=t) g.inner x.valid (Nat.le_refl _)
    let input := base x t Bank.empty
    have init := Traversal.initialSlots (n:=10) (args x t none none none none) input rfl (by
      intro j lo
      simp [input,base,Bank.set,Bank.put,Bank.empty,show 0≠j by omega,show 1≠j by omega,
        show 2≠j by omega,show 3≠j by omega,show 4≠j by omega,show 5≠j by omega]) 12
    refine Produces.start g.body (n:=22) (s:=input) ?_ init
    refine v.load (g.body.site 0) t.base t.header rfl rfl ?_
    refine At.bin (g.body.site 1) (add a 10) rfl ?_
    refine v.load (g.body.site 2) (t.links (Nat.zero_le _)) (show v.cell _ = t.child 0 from rfl) rfl rfl ?_
    refine At.call g.target (g.body.site 3) (fun s => (s.set 13 (reg i)).put 14 (Locate.bit slot.isSome))
      ran rfl (restore_pair rfl) ?_
    refine At.write (g.body.site 4) 15 (Locate.bit slot.isSome) rfl ?_
    cases Locate.match_ cut trace lo hi with
    | gap edge inside =>
      refine At.test (g.body.site 5) false rfl ?_
      exact At.rebase (follow g edge inside) rfl
    | equal live tie =>
      refine At.test (g.body.site 5) true rfl ?_
      exact At.rebase (equal g cut live tie) rfl
  obtain ⟨n,_,_,_,ran,i,next,rfl,rfl,rfl,choice⟩ := run
  exact ⟨n,i,next,ran,choice⟩

end ViveProofs.Libraries.BTree.Bound.Closest
