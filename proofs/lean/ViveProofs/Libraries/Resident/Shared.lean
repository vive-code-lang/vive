-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Policy

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Window

def sharedArgs (w : Window) (xs : Storage) (i j : Nat) (r : Option UInt64) : Slots :=
  #[w.slice xs,w.policyRef,reg i,reg j,r.map Value.word]

def sharedBank (w : Window) (xs : Storage) (i j : Nat) : Bank :=
  (((Bank.empty.set 0 (w.slice xs)).set 1 w.policyRef).set 2 (reg i)).set 3 (reg j)

end Window

theorem dropRef (site : q.code[pc]? = some (.step (.drop i) y z)) (v : Value)
    (source : liveAt (packed n s) i = .ok (.reference v))
    (next : At p pol q n y m (Bank.set s i none) P) : At p pol q n pc m s P := by
  refine At.clear site i ?_ next
  simp [runOp,source,release,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem borrow (site : q.code[pc]? = some (.step (.borrowCell dst src idx) y z))
    (valid : Window.Valid w xs) (bound : i < w.n) (view_ : liveAt (packed n s) src = .ok (.slice xs w.start w.stop))
    (number : readArg (packed n s) idx = .ok i.toUInt64)
    (next : At p pol q n y m (Bank.set s dst (ref (w.read xs i))) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,view_,number,Window.load valid bound,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans bound w.sized),
    bind,pure,Except.bind,Except.pure,ref,Keys.packed_set,-Array.set!_eq_setIfInBounds]

namespace Shared

def code (cmp decode : String) (fallible : Bool) : List Instr :=
  [.step (.set 8 (.reg 2)) 1 1,
   .step (.set 9 (.reg 3)) 2 2,
   .step (.borrowCell 5 0 (.reg 2)) 3 11,
   .step (.borrowCell 6 0 (.reg 3)) 4 10,
   .step (.call cmp [] [1, 5, 6, 7] []) 5 (if fallible then 9 else 5),
   .step (.drop 6) 6 6,
   .step (.drop 5) 7 7,
   .step (.call decode [] [7, 4] []) 8 8,
   .ret true,
   .step (.drop 6) 10 10,
   .step (.drop 5) 11 11,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  decode : Target p
  fallible : Bool
  body : Body q (code cmp.name decode.name fallible) 5
  decoder : Body decode.proc Natural.decodeCode 0

def read [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let cmp ← target p q 4
  let decode ← target p q 7
  let fallible := hasRefusal q 4
  let body ← body? q (code cmp.name decode.name fallible) 5
  let dec ← body? decode.proc Natural.decodeCode 0
  return ⟨cmp,decode,fallible,body.down,dec.down⟩

def Compares (p : Checked) (q : CheckedProc) (w : Window) :=
  ∀ pol m xs, w.Valid xs → ∀ i j, i < w.n → j < w.n → ∃ fuel r,
    Returns p pol fuel (Machine.frame q (w.sharedArgs xs i j none)) m r.isSome (w.sharedArgs xs i j r) m ∧
      Response w (w.read xs i) (w.read xs j) r

theorem Layout.reply (g : Layout p q) {w : Window} (valid : w.Valid xs) (a : i < w.n) (b : j < w.n)
    (ran : Returns p pol fuel (Machine.frame g.cmp.proc (callback w.policy (w.read xs i) (w.read xs j) none)) m
      r.isSome (callback w.policy (w.read xs i) (w.read xs j) r) m) (permit : r = none → g.fallible = true) :
    ∃ n, Returns p pol n (Machine.frame q (w.sharedArgs xs i j none)) m r.isSome (w.sharedArgs xs i j r) m := by
  let x := w.read xs i
  let y := w.read xs j
  apply StructuralKeys.Owned.returns
  let body := g.body
  refine Produces.start body (n := 10) (s := w.sharedBank xs i j) ?_ rfl
  refine At.write (body.site 0) 8 i.toUInt64 rfl ?_
  refine At.write (body.site 1) 9 j.toUInt64 rfl ?_
  refine borrow (body.site 2) valid a rfl rfl ?_
  refine borrow (body.site 3) valid b rfl rfl ?_
  refine At.call g.cmp (body.site 4) (·.set 7 (tag r)) ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
  cases r with
  | none =>
    rw [permit rfl]
    refine dropRef (body.site 9) y rfl ?_
    refine dropRef (body.site 10) x rfl ?_
    exact At.finish (body.site 11) (w.sharedArgs xs i j none) rfl ⟨rfl,rfl,rfl⟩
  | some r =>
    refine dropRef (body.site 5) y rfl ?_
    refine dropRef (body.site 6) x rfl ?_
    refine At.call g.decode (body.site 7) (fun s => (s.set 7 none).put 4 r) (Natural.decode g.decoder r)
      rfl (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
    exact At.finish (body.site 8) (w.sharedArgs xs i j (some r)) rfl ⟨rfl,rfl,rfl⟩

theorem Layout.compares (g : Layout p q) (worker_ : Callable p g.cmp.proc w g.fallible) : Compares p q w := by
  intro pol m xs valid i j a b
  let x := w.read xs i
  let y := w.read xs j
  obtain ⟨fuel,r,ran,post⟩ := worker_ pol m x y (valid.members i a) (valid.members j b)
  obtain ⟨post,permit⟩ := allowedReply post
  obtain ⟨n,out⟩ := g.reply valid a b ran permit
  exact ⟨n,r,out,post⟩

end Shared

end ViveProofs.Libraries.Resident
