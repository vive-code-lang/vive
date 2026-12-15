-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Route

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort

variable {right : Bool} {g : Layout p q key}

private theorem available (f : Route q g.take.name right pc full empty) (s : Side v i) (live : i < v.n)
    (next : ∀ out : Side v (i+1), At p pol q 45 full m (side right out (some (v.pair i)) b) P) :
    At p pol q 45 pc m (side right s none b) P := by
  obtain ⟨_,out,ran⟩ := Take.worker (pol:=pol) (m:=m) g.read s live
  let change_ := fun u : Bank => (u.set (recSlot right) (some out.image)).set (pairSlot right) (some (v.pair i))
  refine Records.pack f.pack s.fields (by cases right <;> rfl) ?_
  refine At.call g.take f.call change_ ran (by cases right <;> rfl)
    (restore_pair (by cases right <;> rfl)) ?_
  refine Records.unpack f.unpack out.fields (by cases right <;> rfl) ?_
  apply f.pass.follow
  exact At.rebase (fun _ => next out) (by cases right <;> rfl)

private theorem ended (f : Route q g.take.name right pc full empty) (s : Side v v.n)
    (done : At p pol q 45 empty m (side right s none b) P) :
    At p pol q 45 pc m (side right s none b) P := by
  obtain ⟨_,ran⟩ := Take.empty (pol:=pol) (m:=m) g.read s
  refine Records.pack f.pack s.fields (by cases right <;> rfl) ?_
  refine At.call g.take f.call id ran (by cases right <;> rfl) (restore_keep (by cases right <;> rfl)) ?_
  refine Records.unpack f.spent s.fields (by cases right <;> rfl) ?_
  apply f.stop.follow
  exact At.rebase (fun _ => done) (by cases right <;> rfl)

theorem Fetch.run (g : Layout p q key) (f : Fetch) (s : Side v i) (b : Bank)
    (more : i < v.n → ∀ out : Side v (i+1), At p pol q 45 f.full m (side f.right out (some (v.pair i)) b) P)
    (done : i=v.n → At p pol q 45 f.empty m (side f.right s none b) P) :
    At p pol q 45 f.pc m (side f.right s none b) P := by
  by_cases live : i < v.n
  · exact available (f.route g) s live (more live)
  have bound : i ≤ v.n := s.items.lo
  have : i=v.n := by omega
  subst i
  exact ended (f.route g) s (done rfl)

theorem Fetch.fromLeft (g : Layout p q key) (f : Fetch) (dir : f.right=false)
    (a : Side v i) (b : Side w j)
    (more : i < v.n → ∀ out : Side v (i+1), Runs p pol q m P f.full (bank res dst out b (some (v.pair i)) item))
    (done : i=v.n → Runs p pol q m P f.empty (bank res dst a b none item)) :
    Runs p pol q m P f.pc (bank res dst a b none item) := by
  intro s
  have go := Fetch.run (pol:=pol) (m:=m) (P:=P) g f a (side true b item (base res dst s))
  rw [dir] at go
  refine At.rebase (fun _ => go ?_ ?_) rfl
  · intro live out; exact At.rebase (fun _ => more live out s) rfl
  · intro eq; exact At.rebase (fun _ => done eq s) rfl

theorem Fetch.fromRight (g : Layout p q key) (f : Fetch) (dir : f.right=true)
    (a : Side v i) (b : Side w j)
    (more : j < w.n → ∀ out : Side w (j+1), Runs p pol q m P f.full (bank res dst a out item (some (w.pair j))))
    (done : j=w.n → Runs p pol q m P f.empty (bank res dst a b item none)) :
    Runs p pol q m P f.pc (bank res dst a b item none) := by
  intro s
  have go := Fetch.run (pol:=pol) (m:=m) (P:=P) g f b (side false a item (base res dst s))
  rw [dir] at go
  exact go (fun live out => more live out s) (fun eq => done eq s)

end ViveProofs.Libraries.BTree.Append
