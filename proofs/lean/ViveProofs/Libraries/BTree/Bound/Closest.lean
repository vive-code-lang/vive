-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Position
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Passes

namespace ViveProofs.Libraries.BTree.Bound.Closest

open Vive.Core Reference Library IndexedSort

def code (locate : String) : List Instr :=
  [.step (.set 10 (.lit 0)) 1 1,
   .step (.set 11 (.lit 0)) 2 2,
   .step (.call locate [] [0, 1, 2, 3, 4, 10, 11, 12] []) 3 21,
   .step (.scalar 13 (.wordOfBool 12)) 4 4,
   .step (.cmp .lt (.lit 0) (.reg 13)) 5 13,
   .step (.cmp .eq (.reg 5) (.lit 0)) 6 11,
   .step (.scalar 14 (.boolSet true)) 7 7,
   .step (.set 7 (.reg 10)) 8 8,
   .step (.set 8 (.reg 10)) 9 9,
   .step (.move 14 9) 10 10,
   .ret true,
   .step (.select .eq 15 (.reg 6) (.lit 0) (.lit 1) (.lit 0)) 12 12,
   .step (.bin .add 10 (.reg 10) (.reg 15)) 13 13,
   .step (.set 16 (.reg 10)) 14 14,
   .step (.select .eq 18 (.reg 6) (.lit 0) (.lit 0) (.lit 1)) 15 15,
   .step (.bin .sub 17 (.reg 10) (.reg 18)) 16 16,
   .step (.scalar 19 (.boolSet false)) 17 17,
   .step (.set 7 (.reg 10)) 18 18,
   .step (.set 8 (.reg 17)) 19 19,
   .step (.move 19 9) 20 20,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  locate : Target p
  body : Body q (code locate.name) 10
  read : Locate.Layout p locate.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let t ← target p q 2
  return ⟨t,(← body? q (code t.name) 10).down,← Locate.inspect p t.proc key⟩

def args (x : Query v) (t : Node v a l h) (edge pos same : Option Value) :=
  #[ref v.table,ref v.entries,ref x.needle,reg a,reg t.count,word x.exclusive,word x.reverse,edge,pos,same]

def base (x : Query v) (t : Node v a l h) (s : Bank) :=
  let fields := ((((s.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref x.needle)).set 3 (reg a)).set 4 (reg t.count)
  ((((fields.put 5 x.exclusive).put 6 x.reverse).set 7 none).set 8 none).set 9 none

inductive Decision (x : Query v) (t : Node v a l h) (k : Nat) : Bool → Nat → Nat → Prop where
  | done (live : i < t.count) (hit : x.answer k = some (t.rank i)) : Decision x t k true i i
  | follow (edge : i ≤ t.count) (inside : t.inside_ i k) : Decision x t k false i (Locate.candidate x.reverse i)

def post (x : Query v) (t : Node v a l h) (k : Nat) (m : Memory) : Post :=
  fun ok vals mem => ∃ b i j, ok=true ∧ vals=args x t (reg i) (reg j) (word (Locate.bit b)) ∧
    mem=m ∧ Decision x t k b i j

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Query v} {t : Node v a l h} (g : Layout p q v.projection)
include g

private theorem follow (edge : i ≤ t.count) (inside : t.inside_ i k) (s : Bank) :
    At p pol q 20 13 m ((base x t s).set 10 (reg i)) (post x t k m) := by
  let j := Locate.candidate x.reverse i
  refine At.set (g.body.site 13) i.toUInt64 rfl ?_
  refine Locate.select (g.body.site 14) x.reverse rfl ?_
  refine At.bin (g.body.site 15) (Locate.edge x.reverse i) rfl ?_
  refine At.write (g.body.site 16) 19 0 rfl ?_
  refine At.set (g.body.site 17) i.toUInt64 rfl ?_
  refine At.set (g.body.site 18) j.toUInt64 rfl ?_
  refine Resident.Stable.move (g.body.site 19) (val:=.word 0) rfl ?_
  exact At.finish (g.body.site 20) (args x t (reg i) (reg j) (word 0)) rfl
    ⟨false,i,j,rfl,rfl,rfl,.follow edge inside⟩

private theorem equal (cut : x.Cut k) (live : i < t.count) (tie : v.Tied x.needle (t.rank i)) (s : Bank) :
    At p pol q 20 5 m ((base x t s).set 10 (reg i)) (post x t k m) := by
  have rank := (t.points live).rank
  refine At.zero (g.body.site 5) x.exclusive rfl ?_ ?_
  · intro inclusive
    refine At.write (g.body.site 6) 14 1 rfl ?_
    refine At.set (g.body.site 7) i.toUInt64 rfl ?_
    refine At.set (g.body.site 8) i.toUInt64 rfl ?_
    refine Resident.Stable.move (g.body.site 9) (val:=.word 1) rfl ?_
    exact At.finish (g.body.site 10) (args x t (reg i) (reg i) (word 1)) rfl
      ⟨true,i,i,rfl,rfl,rfl,.done live (cut.inclusive rank tie inclusive)⟩
  · intro strict
    have pos := cut.tie rank tie
    refine At.selectEq (g.body.site 11) x.reverse 1 0 rfl rfl rfl ?_ ?_
    · intro forward
      have eq : k = t.rank i+1 := by simpa [Query.equalLeft,strict,forward] using pos
      refine At.bin (g.body.site 12) (inc i) rfl ?_
      exact At.rebase (follow g live (eq ▸ t.equalNext live)) rfl
    · intro back
      have eq : k = t.rank i := by simpa [Query.equalLeft,strict,back] using pos
      refine At.bin (g.body.site 12) (add i 0) rfl ?_
      exact At.rebase (follow g (Nat.le_of_lt live) (eq ▸ t.equalHere live)) rfl

theorem worker (cut : x.Cut k) (lo : l ≤ k) (hi : k ≤ h) :
    ∃ n b i j, Returns p pol n (Machine.frame q (args x t none none none)) m true
      (args x t (reg i) (reg j) (word (Locate.bit b))) m ∧ Decision x t k b i j := by
  have run : Produces p pol (Machine.frame q (args x t none none none)) m (post x t k m) := by
    obtain ⟨_,b,i,slot,ran,trace⟩ := Locate.worker (m:=m) (pol:=pol) (t:=t) g.read x.valid (Nat.le_refl _) 0 0
    refine Produces.start g.body (n:=20) (s:=base x t Bank.empty) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.set (g.body.site 1) 0 rfl ?_
    refine At.call g.locate (g.body.site 2) (fun s => ((s.set 10 (reg i)).put 11 slot).put 12 (Locate.bit b))
      ran rfl (restore_three rfl) ?_
    refine At.write (g.body.site 3) 13 (Locate.bit b) rfl ?_
    cases Locate.match_ cut trace lo hi with
    | gap edge inside =>
      refine At.test (g.body.site 4) false rfl ?_
      exact At.rebase (follow g edge inside) rfl
    | equal live tie =>
      refine At.test (g.body.site 4) true rfl ?_
      exact At.rebase (equal g cut live tie) rfl
  obtain ⟨n,_,_,_,ran,b,i,j,rfl,rfl,rfl,choice⟩ := run
  exact ⟨n,b,i,j,ran,choice⟩

end ViveProofs.Libraries.BTree.Bound.Closest
