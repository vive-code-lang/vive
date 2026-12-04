-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Next.Code
import ViveProofs.Libraries.BTree.Algebra.Side.End

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

open Relations.Merge (test)

def one (t : Trees) (k : Mode) (i : Nat) (s : Tape) (b : Arm) := State.mk k (active t.a i s) b

private theorem drainOK (ca : Prepared t.a 0 a i) (cb : b.Valid t.b) : Good t (one t .drain i a b) :=
  ⟨Arm.good ca,cb,fun _=>rfl,by simp [one,Mode.rightOn],True.intro⟩
private theorem skipOK (l : i < t.a.n) (ca : Prepared t.a 0 a i) (cb : b.Valid t.b) : Good t (one t (.skip true) i a b) :=
  ⟨Arm.good ca,cb,fun _=>rfl,by simp [one,Mode.rightOn],l⟩

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (g : Layout p q t.a.projection) {i : Nat} {a : Tape} {b : Arm}
include g

private theorem take (k : Mode) (l : i<t.a.n) (ca : Prepared t.a 0 a i)
    (next : ∀ u, Prepared t.a 0 u (i+1) → Good t (one t k (i+1) u b))
    (effect : Effect t (k.contents t i b.i) (k.contents t (i+1) b.i) (some (.left i))) :
    PC p q pol m t (one t k i a b) 23 s := by
  let c := one t k i a b
  let out := some (Origin.left i)
  obtain ⟨_,u,run_,ready,same⟩ := Side.Take.worker (pol:=pol) (m:=m) g.takeJob ca l
  let d := one t k (i+1) u b
  refine At.call g.take (g.body.site 23) (fun z => ((z.set 4 (Side.own t.a (i+1) u)).set 7 (reg d.a.n)).set 3 (Algebra.output t out)) run_ rfl
    (by exact Nat.le_refl 4) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
  exact At.rebase (finish (c:=c) g d out (next _ ready) ⟨same,.refl _⟩ effect) rfl

private theorem drain (ca : Prepared t.a 0 a i) (cb : b.Valid t.b) (s : Bank) : PC p q pol m t (one t .drain i a b) 23 s := by
  let c := one t .drain i a b
  by_cases lt : i < t.a.n
  · refine take t g .drain lt ca (fun u hu => drainOK hu cb) ⟨lt,firstKey lt,?_⟩
    constructor <;> simp [Mode.contents,count_,count] <;> omega
  have ge : t.a.n ≤ i := by omega
  obtain ⟨_,u,run_,ready,same⟩ := Side.Take.spent (pol:=pol) (m:=m) g.takeJob ca ge
  let d := one t .drain i u b
  have lack : Effect t (c.report t) (d.report t) none :=
    ⟨emptySuffix ge,show count_ t.a i = 0 by unfold count_;omega⟩
  refine At.call g.take (g.body.site 23) (·.set 4 (Side.own t.a i u)) run_ rfl
    (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
  exact At.rebase (finish (c:=c) g d none (drainOK ready cb) ⟨same,.refl _⟩ lack) rfl

theorem all (h : Good t (one t .drain i a b)) : PC p q pol m t (one t .drain i a b) 23 s :=
  drain t g h.ca.1 h.cb s

theorem omitLast (h : Good t (one t (.skip true) i a b)) : PC p q pol m t (one t (.skip true) i a b) 22 s := by
  let c := one t (.skip true) i a b
  refine At.lt (g.body.site 22) (i:=1) (by decide) (left_fit t.a i) rfl rfl ?_ ?_
  · intro pos
    have l : i+1<t.a.n := by unfold count_ at pos;omega
    refine take t g (.skip true) (by omega) h.ca.1 (fun u hu => skipOK l hu h.cb) ⟨h.aux,Selection.first_trimmed l,?_⟩
    constructor <;> simp [Mode.contents,count_,count] <;> omega
  · intro no
    have l : t.a.n ≤ i+1 := by unfold count_ at no;omega
    have lack : Effect t (c.report t) (c.report t) none :=
      ⟨Selection.trimmed_nil l,show count_ t.a (i+1) = 0 by unfold count_;omega⟩
    exact finish (c:=c) g c none h (State.refl _) lack s

theorem omitFirst (h : Good t (one t (.skip false) i a b)) : PC p q pol m t (one t (.skip false) i a b) 18 s := by
  let c := one t (.skip false) i a b
  obtain ⟨_,u,run_,ready,same⟩ := Side.Skip.worker (pol:=pol) (m:=m) g.skipJob h.ca.1 h.aux
  let d := one t .drain (i+1) u b
  refine At.call g.skip (g.body.site 18) (fun z => (z.set 4 (Side.own t.a (i+1) u)).set 7 (reg d.a.n)) run_ rfl
    (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
  refine At.write (g.body.site 19) 6 10 rfl (At.jump (g.body.site 20) ?_)
  refine At.weaken (At.rebase (drain (b:=b) t g ready h.cb) rfl) ?_
  rintro _ _ _ ⟨v,out,done_,eq,mem,ok⟩
  exact ⟨v,out,done_,eq,mem,ok.valid,⟨same.trans ok.same.1,ok.same.2⟩,ok.response,ok.spent⟩

end Next

end Algebra

end ViveProofs.Libraries.BTree
