-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Ticket

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor.Set

open Traversal Entry

abbrev wrap (x : Value) := Value.record [x]

namespace Next

def code (take : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,
   .step (.call take [] [3,4,2] []) 2 4,
   .step (.pack 1 [4]) 3 3,.ret true,
   .step (.pack 0 [3]) 5 5,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 3 (Mutable.Cursor.Next.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 1 code 3 (Mutable.Cursor.Next.inspect p)

def args (v : Arena) (r : UInt64) (s : Tape) : Option Nat → Slots
  | none => #[some (wrap (image v r s)),none]
  | some i => #[none,some (wrap (ticket v r s i))]

theorem worker (g : Layout p q) (ready : Current v r s k) :
    Produces p pol (Machine.frame q (args v r s none)) m (stepPost args v r s k m) := by
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,rfl,pos,same,none_⟩ := Mutable.Cursor.Next.worker (pol:=pol) (m:=m) g.inner ready
  refine Produces.start g.body (n:=5) (s:=Bank.empty.set 0 (some (wrap (image v r s)))) ?_ rfl
  refine Records.unpack (g.body.site 0) [image v r s] rfl ?_
  cases sel : visit v r k with
  | none =>
    have eq := none_ sel
    subst out
    rw [sel] at ran
    refine At.call g.target (g.body.site 1) id ran rfl (restore_keep rfl) ?_
    refine Records.pack (g.body.site 4) [image v r s] rfl ?_
    exact At.finish (g.body.site 5) (args v r s none) rfl ⟨s,by simp [sel],by rw [sel],rfl,pos,same,none_⟩
  | some i =>
    rw [sel] at ran
    refine At.call g.target (g.body.site 1)
      (fun b => ((b.set 3 none).set 4 (some (ticket v r out i))).set 2 (some (v.value i)))
      ran rfl (Resident.restore_three rfl) ?_
    refine Records.pack (g.body.site 2) [ticket v r out i] rfl ?_
    exact At.finish (g.body.site 3) (args v r out (some i)) rfl ⟨out,by simp [sel],by rw [sel],rfl,pos,same,none_⟩

end Next

namespace Put

def code (put : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,.step (.set 2 (.lit 0)) 2 2,
   .step (.call put [] [3,2,4] []) 3 5,
   .step (.pack 1 [4]) 4 4,.ret true,
   .step (.pack 0 [3]) 6 6,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 3 (Mutable.Cursor.Put.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 2 code 3 (Mutable.Cursor.Put.inspect p)

private theorem restored (v : Arena) (live : i < v.n) (unit_ : v.value i = .word 0) :
    (Replace.tree v i live (.word 0)).object = v.object := by
  have eq : v.cells.set! (v.slot i) (some (.record [v.key i,.word 0])) = v.cells := by
    apply Array.ext_getElem?
    intro j
    by_cases hit : v.slot i = j
    · subst j
      simp [v.inside live,v.resident i live,unit_]
    · simp [hit]
  simp only [Arena.object,Arena.table,Store.entries,Replace.tree,Replace.updated,Replace.Keys.keep,eq]

/-- Putting back the private unit preserves the entire physical map. -/
theorem worker (g : Layout p q) (ok : Valid v) (ready : Current v r s k) (live : i < v.n)
    (unit_ : v.value i = .word 0) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (wrap (ticket v r s i)),none]) m true
      #[none,some (wrap (image v r s))] m := by
  obtain ⟨_,_,_,_,ran,rfl,rfl,rfl,_,_⟩ := Mutable.Cursor.Put.worker (pol:=pol) (m:=m) g.inner ok ready live (.word 0)
  have eq : image (Replace.tree v i live (.word 0)) r s = image v r s := by
    simp only [image,restored v live unit_]
  rw [eq] at ran
  apply Produces.returns
  refine Produces.start g.body (n:=5) (s:=Bank.empty.set 0 (some (wrap (ticket v r s i)))) ?_ rfl
  refine Records.unpack (g.body.site 0) [ticket v r s i] rfl ?_
  refine At.set (g.body.site 1) 0 rfl ?_
  refine At.call g.target (g.body.site 2) (fun b => ((b.set 3 none).set 2 none).set 4 (some (image v r s)))
    ran rfl (Resident.restore_three rfl) ?_
  refine Records.pack (g.body.site 3) [image v r s] rfl ?_
  exact At.finish (g.body.site 4) #[none,some (wrap (image v r s))] rfl ⟨rfl,rfl,rfl⟩

end Put

namespace Close

def code (close : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,.step (.call close [] [2,3] []) 2 2,.step (.pack 1 [3]) 3 3,.ret true]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 2 Mutable.Cursor.Close.Layout
def inspect (p : Checked) (q : CheckedProc) := delegate p q 1 code 2 (fun t => body? t Mutable.Cursor.Close.code 3)

theorem worker (g : Layout p q) (v : Arena) (r : UInt64) (s : Tape) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (wrap (image v r s)),none]) m true
      #[none,some (wrap v.object)] (release (path s) m) := by
  obtain ⟨_,ran⟩ := Mutable.Cursor.Close.worker (pol:=pol) (m:=m) g.inner v r s
  apply Produces.returns
  refine Produces.start g.body (n:=4) (s:=Bank.empty.set 0 (some (wrap (image v r s)))) ?_ rfl
  refine Records.unpack (g.body.site 0) [image v r s] rfl ?_
  refine At.call g.target (g.body.site 1) (fun b => (b.set 2 none).set 3 (some v.object))
    ran rfl (restore_pair rfl) ?_
  refine Records.pack (g.body.site 2) [v.object] rfl ?_
  exact At.finish (g.body.site 3) #[none,some (wrap v.object)] rfl ⟨rfl,rfl,rfl⟩

end Close

end Mutable.Cursor.Set

end ViveProofs.Libraries.BTree
