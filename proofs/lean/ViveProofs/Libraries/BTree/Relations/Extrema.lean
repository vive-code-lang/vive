-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Model
import ViveProofs.Libraries.BTree.Edge.Map

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Extrema

def code (pick rank : String) : List Instr :=
  [.step (.call pick [] [0, 1, 5] []) 1 5,
   .step (.call pick [] [2, 3, 6] []) 2 6,
   .step (.set 4 (.lit 1)) 3 3,
   .step (.call rank [] [5, 6, 4] []) 8 8,
   .ret true,
   .ret false,
   .step (.endLoans [5]) 7 7,
   .jump 5,
   .step (.endLoans [5, 6]) 9 9,
   .jump 4]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  pick : Target p
  rank : Target p
  body : Body q (code pick.name rank.name) 2
  pickJob : Edge.SelectKey.Layout p pick.proc
  rankJob : StructuralKeys.Related .order p rank.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let pick ← target p q 0
  let rank ← target p q 3
  let body ← body? q (code pick.name rank.name) 2
  return ⟨pick,rank,body.down,
    ← Edge.SelectKey.inspect p pick.proc,
    (← StructuralKeys.relate p rank.proc .order key).down⟩

def pos (v : Arena) (last : Bool) := if last then v.n-1 else 0

theorem inside (v : Arena) (last : Bool) (positive : 0 < v.n) : pos v last < v.n := by
  cases last <;> simp [pos] <;> omega

theorem get (read_ : Edge.SelectKey.Layout p q) (v : Arena) (last : Bool) (valid : Valid v) (ok : 0 < v.n) :
    ∃ n, Returns p pol n (Machine.frame q (Edge.SelectKey.args v last none)) m true
      (Edge.SelectKey.args v last (ref (v.key (pos v last)))) m := by
  have eq : Edge.rank v last = some (pos v last) := by cases last <;> simp [Edge.rank,Edge.endpoint,pos,Edge.flag,ok]
  simpa [Edge.key,member,eq,ref] using Edge.SelectKey.worker (m:=m) (pol:=pol) read_ v last valid

def args (t : Trees) (i j : Bool) (out : Option Value) :=
  #[ref t.a.object,word (Edge.flag i),ref t.b.object,word (Edge.flag j),out]

theorem worker (t : Trees) (g : Layout p q t.a.projection) (ha : 0 < t.a.n) (hb : 0 < t.b.n) (i j : Bool) :
    ∃ n tag, Returns p pol n (Machine.frame q (args t i j none)) m true (args t i j (word tag)) m ∧
      t.tieRank (pos t.a i) (pos t.b j) tag := by
  let a := t.a.key (pos t.a i)
  let b := t.b.key (pos t.b j)
  let bank := (((Bank.empty.set 0 (ref t.a.object)).put 1 (Edge.flag i)).set 2 (ref t.b.object)).put 3 (Edge.flag j)
  obtain ⟨_,l⟩ := get (m:=m) (pol:=pol) g.pickJob t.a i (checked t.left) ha
  obtain ⟨_,r⟩ := get (m:=m) (pol:=pol) g.pickJob t.b j (checked t.right) hb
  obtain ⟨_,tag,cmp,rank⟩ := g.rankJob pol m a b (t.a.valid _ (inside _ i ha))
    (by rw [t.order];exact t.b.valid _ (inside _ j hb))
  have proof : ∃ n, Returns p pol n (Machine.frame q (args t i j none)) m true (args t i j (word tag)) m := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=7) (s:=bank) ?_ rfl
    refine At.call g.pick (g.body.site 0) (·.set 5 (ref a)) l rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    refine At.call g.pick (g.body.site 1) (·.set 6 (ref b)) r rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    refine At.write (g.body.site 2) 4 1 rfl ?_
    refine At.call g.rank (g.body.site 3) (·.put 4 tag) cmp rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    refine At.advance (g.body.site 8) (ok:=true) (t:=bank.put 4 tag) (after:=m) rfl (At.jump (g.body.site 9) ?_)
    exact At.finish (g.body.site 4) (args t i j (word tag)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨n,ran⟩ := proof
  exact ⟨n,tag,ran,rank⟩

end Extrema

end Relations

end ViveProofs.Libraries.BTree
