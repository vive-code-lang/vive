-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Shared

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Window

def childArgs (w : Window) (xs : Storage) := w.args xs ++ #[w.policyRef]
def child (w : Window) (xs : Storage) (s : Bank) := (w.bank xs s).set 3 w.policyRef
def cmpArgs (w : Window) (xs : Storage) (i j : Nat) (r : Option UInt64) :=
  w.childArgs xs ++ #[reg i,reg j,r.map Value.word]

end Window

theorem openSlice (site : q.code[pc]? = some (.step (.openSlice dst src pos len) y z))
    (valid : Window.Valid w xs) (root_ : liveAt (packed n s) src = .ok (.buffer w.cap xs))
    (a : readArg (packed n s) pos = .ok w.first) (b : readArg (packed n s) len = .ok w.n.toUInt64)
    (next : At p pol q n y m (Bank.set s dst (w.slice xs)) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  have bound : w.first.toNat + w.n ≤ xs.size := valid.fits
  have count := UInt64.toNat_ofNat_of_lt' w.sized
  simp [runOp,root_,a,b,count,Span.project,Array.toSubarray,Subarray.size,bound,Window.slice,Window.stop,
    bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem dropSlice (site : q.code[pc]? = some (.step (.drop i) y z)) (w : Window) (xs : Storage)
    (source : liveAt (packed n s) i = .ok (.slice xs w.start w.stop))
    (next : At p pol q n y m (Bank.set s i none) P) : At p pol q n pc m s P := by
  refine At.clear site i ?_ next
  simp [runOp,source,release,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

namespace Child

def code (shared : String) : List Instr :=
  [.step (.set 8 (.reg 4)) 1 1,
   .step (.set 9 (.reg 5)) 2 2,
   .step (.openSlice 7 0 (.reg 1) (.reg 2)) 3 7,
   .step (.call shared [] [7, 3, 8, 9, 6] []) 4 6,
   .step (.drop 7) 5 5,
   .ret true,
   .step (.drop 7) 7 7,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  shared : Target p
  body : Body q (code shared.name) 3
  view_ : Shared.Layout p shared.proc

def read [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let shared ← target p q 3
  let body ← body? q (code shared.name) 3
  let view_ ← Shared.read p shared.proc
  return ⟨shared,body.down,view_⟩

def Compares (p : Checked) (q : CheckedProc) (w : Window) :=
  ∀ pol m xs, w.Valid xs → ∀ i j, i < w.n → j < w.n → ∃ fuel r,
    Returns p pol fuel (Machine.frame q (w.cmpArgs xs i j none)) m r.isSome (w.cmpArgs xs i j r) m ∧
      Response w (w.read xs i) (w.read xs j) r

theorem Layout.reply (g : Layout p q) {w : Window} (valid : w.Valid xs)
    (ran : Returns p pol fuel (Machine.frame g.shared.proc (w.sharedArgs xs i j none)) m
      r.isSome (w.sharedArgs xs i j r) m) :
    ∃ n, Returns p pol n (Machine.frame q (w.cmpArgs xs i j none)) m r.isSome (w.cmpArgs xs i j r) m := by
  apply StructuralKeys.Owned.returns
  let s := ((w.child xs Bank.empty).set 4 (reg i)).set 5 (reg j)
  let body := g.body
  refine Produces.start body (n := 10) (s := s) ?_ rfl
  refine At.write (body.site 0) 8 i.toUInt64 rfl ?_
  refine At.write (body.site 1) 9 j.toUInt64 rfl ?_
  refine openSlice (body.site 2) valid rfl rfl rfl ?_
  refine At.call g.shared (body.site 3) (·.set 6 (r.map Value.word)) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases r with
  | none =>
    refine dropSlice (body.site 6) w xs rfl ?_
    exact At.finish (body.site 7) (w.cmpArgs xs i j none) rfl ⟨rfl,rfl,rfl⟩
  | some r =>
    refine dropSlice (body.site 4) w xs rfl ?_
    exact At.finish (body.site 5) (w.cmpArgs xs i j (some r)) rfl ⟨rfl,rfl,rfl⟩

theorem Layout.compares (g : Layout p q) (cmp : Callable p g.view_.cmp.proc w g.view_.fallible) : Compares p q w := by
  intro pol m xs valid i j a b
  obtain ⟨fuel,r,ran,post⟩ := g.view_.compares cmp pol m xs valid i j a b
  obtain ⟨n,out⟩ := g.reply valid ran
  exact ⟨n,r,out,post⟩

end Child

end ViveProofs.Libraries.Resident
