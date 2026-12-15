-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.RankKey
import ViveProofs.Libraries.BTree.Model.Position

namespace ViveProofs.Libraries.BTree.Locate

open Vive.Core Reference Library IndexedSort

/-- Comparisons made while looking for the lower bound in a node prefix.
    On equality the trace identifies the slot at the cut. -/
inductive Trace (t : Node v a l h) (key : Value) (limit : Nat) : Nat → Nat → Option UInt64 → Prop where
  | past : Trace t key limit limit limit none
  | above (live : i < limit) (cmp : Rank v.order (v.key (t.rank i)) key 2) :
      Trace t key limit i i none
  | tied (live : i < limit) (cmp : Rank v.order (v.key (t.rank i)) key 1) :
      Trace t key limit i i (some (v.slot (t.rank i)).toUInt64)
  | skip (live : i < limit) (cmp : Rank v.order (v.key (t.rank i)) key 0)
      (rest : Trace t key limit (i+1) pos slot) : Trace t key limit i pos slot

def bit (b : Bool) : UInt64 := if b then 1 else 0

def code (pick : String) : List Instr :=
  [.step (.set 7 (.lit 0)) 1 1,
   .step (.cmp .lt (.reg 7) (.reg 4)) 2 14,
   .step (.bin .add 9 (.reg 3) (.lit 1)) 3 3,
   .step (.bin .add 10 (.reg 9) (.reg 7)) 4 4,
   .step (.load 8 0 (.reg 10)) 5 18,
   .step (.clear 11) 6 6,
   .step (.call pick [] [1, 2, 8, 11] []) 7 18,
   .step (.cmp .eq (.reg 11) (.lit 0)) 12 8,
   .step (.scalar 12 (.integer ⟨.eq,IntDomain.word.rep,.word⟩ (.reg 11) (.lit 1))) 9 9,
   .step (.set 5 (.reg 7)) 10 10,
   .step (.move 12 6) 11 11,
   .ret true,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 13 13,
   .jump 1,
   .step (.scalar 13 (.boolSet false)) 15 15,
   .step (.set 5 (.reg 4)) 16 16,
   .step (.move 13 6) 17 17,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 7 (Entry.RankKey.Layout p · key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 6 code 7 (Entry.RankKey.inspect p · key)

def args (v : Arena) (key : Value) (node limit : Nat) (pos same : Option Value) :=
  #[ref v.table,ref v.entries,ref key,reg node,reg limit,pos,same]

def base (v : Arena) (key : Value) (node limit : Nat) (s : Bank) :=
  ((((((s.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref key)).set 3 (reg node)).set 4 (reg limit)).set 5 none).set 6 none

def post (t : Node v a l h) (key : Value) (limit i : Nat) (m : Memory) : Post :=
  fun ok vals mem => ∃ pos hit, ok=true ∧ vals=args v key a limit (reg pos) (word (bit hit.isSome)) ∧
    mem=m ∧ Trace t key limit i pos hit

private theorem publish (site : q.code[pc]? = some (.step (.move src 6) y z))
    (has : liveAt (packed n s) src = .ok (.word b))
    (next : At p pol q n y m ((Bank.set s src none).put 6 b) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,has,pure,bind,Except.pure,Except.bind,Bank.put,packed_set,-Array.set!_eq_setIfInBounds]

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {t : Node v a l h} (g : Layout p q v.projection)
include g

set_option maxRecDepth 2048 in
private theorem stop (done : Trace t key limit i i hit) (s : Bank) :
    At p pol q 14 8 m (((base v key a limit s).set 7 (reg i)).put 11 (if hit.isSome then 1 else 2))
      (post t key limit i m) := by
  let same := bit hit.isSome
  refine At.write (g.body.site 8) 12 same ?_ ?_
  · cases hit <;> rfl
  refine At.set (g.body.site 9) i.toUInt64 rfl ?_
  refine publish (g.body.site 10) (b:=same) rfl ?_
  exact At.finish (g.body.site 11) (args v key a limit (reg i) (word same)) rfl
    ⟨i,hit,rfl,rfl,rfl,done⟩

private theorem search (ready : v.projection.Ready key) (width : limit ≤ t.count)
    (i : Nat) (inside : i ≤ limit) (s : Bank) :
    At p pol q 14 1 m ((base v key a limit s).set 7 (reg i)) (post t key limit i m) := by
  have small : limit < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_trans width t.width) (by decide)
  refine At.lt (g.body.site 1) (Nat.lt_of_le_of_lt inside small) small rfl rfl ?_ ?_
  · intro live
    have point := t.points (Nat.lt_of_lt_of_le live width)
    obtain ⟨_,r,ran,cmp⟩ := Entry.RankKey.worker (m:=m) (pol:=pol) g.inner ready point.rank
    refine At.bin (g.body.site 2) (inc a) rfl ?_
    refine At.bin (g.body.site 3) (add (a+1) i) rfl ?_
    refine v.load (g.body.site 4) point.inside point.equal rfl rfl ?_
    refine At.clear (g.body.site 5) 11 rfl ?_
    refine At.call g.target (g.body.site 6) (·.put 11 r) ran rfl (restore_set rfl) ?_
    refine At.eq (g.body.site 7) r rfl ?_ ?_
    · intro low
      subst r
      refine At.bin (g.body.site 12) (inc i) rfl (At.jump (g.body.site 13) ?_)
      refine At.weaken (At.rebase (search ready width (i+1) live) rfl) ?_
      rintro _ _ _ ⟨pos,slot,ok,vals,mem,rest⟩
      exact ⟨pos,slot,ok,vals,mem,.skip live cmp rest⟩
    · intro ne
      rcases cmp.values.resolve_left ne with rfl | rfl
      · exact At.rebase (stop g (.tied live cmp)) rfl
      · exact At.rebase (stop g (.above live cmp)) rfl
  · intro past
    have eq : i=limit := by omega
    subst i
    refine At.write (g.body.site 14) 13 0 rfl ?_
    refine At.set (g.body.site 15) limit.toUInt64 rfl ?_
    refine publish (g.body.site 16) (b:=0) rfl ?_
    exact At.finish (g.body.site 17) (args v key a limit (reg limit) (word 0)) rfl
      ⟨limit,none,rfl,rfl,rfl,.past⟩
termination_by limit-i

theorem worker (ready : v.projection.Ready key) (width : limit ≤ t.count) :
    ∃ (n i : Nat) (hit : Option UInt64), Returns p pol n (Machine.frame q (args v key a limit none none)) m true
      (args v key a limit (reg i) (word (bit hit.isSome))) m ∧ Trace t key limit 0 i hit := by
  have run : Produces p pol (Machine.frame q (args v key a limit none none)) m (post t key limit 0 m) := by
    refine Produces.start g.body (n:=14) (s:=base v key a limit Bank.empty) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    exact At.rebase (search g ready width 0 (Nat.zero_le _)) rfl
  obtain ⟨n,_,_,_,ran,i,hit,rfl,rfl,rfl,trace⟩ := run
  exact ⟨n,i,hit,ran,trace⟩

end ViveProofs.Libraries.BTree.Locate
