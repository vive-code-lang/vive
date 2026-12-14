-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.RankKey
import ViveProofs.Libraries.BTree.Model.Position

namespace ViveProofs.Libraries.BTree.Locate

open Vive.Core Reference Library IndexedSort

/-- Comparisons made while looking for the lower bound in a node prefix.
    Only equality needs the identity of the returned slot. -/
inductive Trace (t : Node v a l h) (key : Value) (limit : Nat) : Nat → Bool → Nat → UInt64 → Prop where
  | past : Trace t key limit limit false limit slot
  | above (live : i < limit) (cmp : Rank v.order (v.key (t.rank i)) key 2) :
      Trace t key limit i false i slot
  | tied (live : i < limit) (cmp : Rank v.order (v.key (t.rank i)) key 1) :
      Trace t key limit i true i (v.slot (t.rank i)).toUInt64
  | skip (live : i < limit) (cmp : Rank v.order (v.key (t.rank i)) key 0)
      (rest : Trace t key limit (i+1) same pos slot) : Trace t key limit i same pos slot

def bit (b : Bool) : UInt64 := if b then 1 else 0

def code (pick : String) : List Instr :=
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.set 8 (.lit 0)) 2 2,
   .step (.cmp .lt (.reg 5) (.reg 4)) 3 10,
   .step (.bin .add 10 (.reg 3) (.lit 1)) 4 4,
   .step (.bin .add 9 (.reg 10) (.reg 5)) 5 5,
   .step (.call pick [] [0, 1, 2, 9, 6, 8] []) 6 13,
   .step (.cmp .eq (.reg 8) (.lit 0)) 8 7,
   .jump 10,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 9 9,
   .jump 2,
   .step (.select .eq 11 (.reg 8) (.lit 1) (.lit 1) (.lit 0)) 11 11,
   .step (.scalar 7 (.integer ⟨.eq,IntDomain.word.rep,.word⟩ (.reg 11) (.lit 1))) 12 12,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  pick : Target p
  body : Body q (code pick.name) 4
  pickJob : Entry.RankKey.Layout p pick.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let pick ← target p q 5
  return ⟨pick,(← body? q (code pick.name) 4).down,← Entry.RankKey.inspect p pick.proc key⟩

def args (v : Arena) (key : Value) (node limit pos : Nat) (hit : UInt64) (eq : Option Value) :=
  #[ref v.table,ref v.entries,ref key,reg node,reg limit,reg pos,word hit,eq]

def base (v : Arena) (key : Value) (node limit pos : Nat) (hit : UInt64) (s : Bank) :=
  (((((((s.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref key)).set 3 (reg node)).set 4 (reg limit)).set 5 (reg pos)).put 6 hit).set 7 none

def post (t : Node v a l h) (key : Value) (limit i : Nat) (m : Memory) : Post :=
  fun ok vals mem => ∃ same pos slot, ok=true ∧ vals=args v key a limit pos slot (word (bit same)) ∧
    mem=m ∧ Trace t key limit i same pos slot

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {t : Node v a l h} (g : Layout p q v.projection)
include g

set_option maxRecDepth 2048 in
private theorem stop (done : Trace t key limit i same i slot) (tag : UInt64)
    (correct : (tag = 1 ↔ same = true)) (s : Bank) :
    At p pol q 12 10 m ((base v key a limit i slot s).put 8 tag) (post t key limit i m) := by
  refine At.selectEq (g.body.site 10) tag 1 0 rfl rfl rfl ?_ ?_
  · intro yes
    have eq := correct.mp yes
    subst same
    refine At.write (g.body.site 11) 7 1 rfl ?_
    exact At.finish (g.body.site 12) (args v key a limit i slot (word 1)) rfl ⟨true,i,slot,rfl,rfl,rfl,done⟩
  · intro no
    have eq : same = false := Bool.eq_false_iff.mpr (fun yes => no (correct.mpr yes))
    subst same
    refine At.write (g.body.site 11) 7 0 rfl ?_
    exact At.finish (g.body.site 12) (args v key a limit i slot (word 0)) rfl ⟨false,i,slot,rfl,rfl,rfl,done⟩

private theorem search (ready : v.projection.Ready key) (width : limit ≤ t.count)
    (i : Nat) (inside : i ≤ limit) (old : UInt64) (s : Bank) :
    At p pol q 12 2 m ((base v key a limit i old s).put 8 0) (post t key limit i m) := by
  have small : limit < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_trans width t.width) (by decide)
  refine At.lt (g.body.site 2) (Nat.lt_of_le_of_lt inside small) small rfl rfl ?_ ?_
  · intro live
    obtain ⟨_,r,ran,cmp⟩ := Entry.RankKey.worker (m:=m) (pol:=pol) g.pickJob ready
      (t.points (Nat.lt_of_lt_of_le live width)) old 0
    let hit := (v.slot (t.rank i)).toUInt64
    refine At.bin (g.body.site 3) (inc a) rfl ?_
    refine At.bin (g.body.site 4) (add (a+1) i) rfl ?_
    refine At.call g.pick (g.body.site 5) (fun z => (z.put 6 hit).put 8 r) ran rfl
      (restore_pair rfl) ?_
    refine At.eq (g.body.site 6) r rfl ?_ ?_
    · intro low
      subst r
      refine At.bin (g.body.site 8) (inc i) rfl (At.jump (g.body.site 9) ?_)
      refine At.weaken (At.rebase (search ready width (i+1) live hit) rfl) ?_
      rintro _ _ _ ⟨b,pos,slot,yes,vals,mem,rest⟩
      exact ⟨b,pos,slot,yes,vals,mem,.skip live cmp rest⟩
    · intro ne
      refine At.jump (g.body.site 7) ?_
      rcases cmp.values with low | eq | high
      · contradiction
      · subst r
        exact At.rebase (stop g (.tied live cmp) 1 (by decide)) rfl
      · subst r
        exact At.rebase (stop g (.above (slot:=hit) live cmp) 2 (by decide)) rfl
  · intro past
    have eq : i=limit := by omega
    subst i
    exact stop g (.past (slot:=old)) 0 (by decide) s
termination_by limit-i

theorem worker (ready : v.projection.Ready key) (width : limit ≤ t.count) (pos : Nat) (old : UInt64) :
    ∃ n b i hit, Returns p pol n (Machine.frame q (args v key a limit pos old none)) m true
      (args v key a limit i hit (word (bit b))) m ∧ Trace t key limit 0 b i hit := by
  have run : Produces p pol (Machine.frame q (args v key a limit pos old none)) m (post t key limit 0 m) := by
    refine Produces.start g.body (n:=12) (s:=base v key a limit pos old Bank.empty) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.set (g.body.site 1) 0 rfl ?_
    exact At.rebase (search g ready width 0 (Nat.zero_le _) old) rfl
  obtain ⟨n,_,_,_,ran,b,i,hit,rfl,rfl,rfl,trace⟩ := run
  exact ⟨n,b,i,hit,ran,trace⟩

end ViveProofs.Libraries.BTree.Locate
