-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Model.Extreme
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Endpoint

def code (cmp decode : String) (fallible : Bool) : List Instr :=
  [.step (.set 11 (.reg 2)) 1 1,
   .step (.set 12 (.reg 3)) 2 2,
   .step (.set 5 (.lit 0)) 3 3,
   .step (.set 6 (.lit 1)) 4 4,
   .step (.cmp .lt (.reg 6) (.reg 2)) 5 13,
   .step (.borrowCell 7 0 (.reg 6)) 6 15,
   .step (.borrowCell 8 0 (.reg 5)) 7 16,
   .step (.call cmp [] [1, 7, 8, 9] []) 17 (if fallible then 18 else 17),
   .step (.clear 10) 9 9,
   .step (.call decode [] [9, 10] []) 10 10,
   .step (.select .eq 5 (.reg 10) (.reg 3) (.reg 6) (.reg 5)) 11 11,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 12 12,
   .jump 4,
   .step (.set 4 (.reg 5)) 14 14,
   .ret true, .ret false,
   .step (.endLoans [7]) 15 15,
   .step (.endLoans [7, 8]) 8 8,
   .step (.endLoans [7, 8]) 15 15]

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  decode : Target p
  fallible : Bool
  body : Body q (code cmp.name decode.name fallible) 8
  decoder : Body decode.proc Natural.decodeCode 0

def args (w : Window) (xs : Storage) (edge : Side) (r : Option Nat) : Slots :=
  #[w.slice xs,w.policyRef,reg w.n,word edge.wanted,r.bind reg]

private def entry (w : Window) (xs : Storage) (edge : Side) (s : Bank) :=
  ((((s.set 0 (w.slice xs)).set 1 w.policyRef).set 2 (reg w.n)).put 3 edge.wanted).set 4 none

private def state (w : Window) (xs : Storage) (edge : Side) (i best : Nat) (t : Bank) :=
  (((entry w xs edge t).set 9 none).set 5 (reg best)).set 6 (reg i)

def Result (w : Window) (xs : Storage) (edge : Side) : Option Nat → Prop
  | some best => Extreme edge w.order (w.read xs) w.n best
  | none => w.mayRefuse

private def post (w : Window) (xs : Storage) (edge : Side) (m : Memory) : Post := fun ok out t =>
  ∃ r, ok = r.isSome ∧ out = args w xs edge r ∧ t = m ∧ Result w xs edge r

variable {w : Window} (layout : Layout p q) (cmp : Callable p layout.cmp.proc w layout.fallible) (live : w.Valid xs)
  (edge : Side)

include cmp live in
private theorem advance (good : Extreme edge w.order (w.read xs) i best) (low : i < w.n) (t : Bank)
    (next : ∀ k, Extreme edge w.order (w.read xs) (i+1) k → ∀ s,
      At p pol q 13 4 m (state w xs edge (i+1) k s) (post w xs edge m)) :
    At p pol q 13 5 m (state w xs edge i best t) (post w xs edge m) := by
  let x := w.read xs i
  let y := w.read xs best
  have previous := Nat.lt_trans good.inside low
  let body := layout.body
  refine borrow (body.site 5) live low rfl rfl ?_
  refine borrow (body.site 6) live previous rfl rfl ?_
  obtain ⟨_,r,ran,answer⟩ := cmp pol m x y (live.members i low) (live.members best previous)
  obtain ⟨answer,permit⟩ := allowedReply answer
  refine At.call layout.cmp (body.site 7) (·.set 9 (tag r)) ran rfl
    (restore_set rfl) ?_
  cases r with
  | none =>
    rw [permit rfl]
    refine At.endLoans (body.site 18) rfl ?_
    exact At.finish (body.site 15) (args w xs edge none) rfl ⟨none,rfl,rfl,rfl,answer⟩
  | some r =>
    refine At.endLoans (body.site 17) rfl ?_
    refine At.clear (body.site 8) 10 ?_ ?_
    · simp only [runOp,packed_set,pure,Except.pure]
    refine At.call layout.decode (body.site 9) (fun s => (s.set 9 none).put 10 r) (Natural.decode layout.decoder r)
      rfl (restore_pair rfl) ?_
    refine choose (body.site 10) (x := r) (v := edge.wanted) (i := i) (j := best) rfl rfl rfl rfl ?_
    refine At.bin (body.site 11) (inc i) rfl ?_
    refine At.jump (body.site 12) ?_
    exact At.rebase (next _ (good.step answer)) rfl

include cmp live in
private theorem scan (good : Extreme edge w.order (w.read xs) i best) (end_ : i ≤ w.n) (t : Bank) :
    At p pol q 13 4 m (state w xs edge i best t) (post w xs edge m) := by
  have fits := Nat.lt_of_le_of_lt end_ w.sized
  let body := layout.body
  refine At.lt (body.site 4) fits w.sized rfl rfl ?_ ?_
  · intro lt
    apply advance layout cmp live edge good lt t
    exact fun k established s => scan established lt s
  · intro ge
    have last : i = w.n := by omega
    refine At.set (body.site 13) best.toUInt64 rfl ?_
    exact At.finish (body.site 14) (args w xs edge (some best)) rfl ⟨some best,rfl,rfl,rfl,by rw [last] at good; exact good⟩
termination_by w.n-i

include cmp live in
theorem run (nonempty : 0 < w.n) :
    ∃ fuel r, Returns p pol fuel (Machine.frame q (args w xs edge none)) m r.isSome (args w xs edge r) m ∧
      Result w xs edge r := by
  have out : Produces p pol (Machine.frame q (args w xs edge none)) m (post w xs edge m) := by
    let body := layout.body
    refine Produces.start body (n := 13) (s := entry w xs edge Bank.empty) ?_ rfl
    refine At.set (body.site 0) w.n.toUInt64 rfl ?_
    refine At.set (body.site 1) edge.wanted rfl ?_
    refine At.set (body.site 2) 0 rfl ?_
    refine At.set (body.site 3) 1 rfl ?_
    exact At.rebase (scan layout cmp live edge Extreme.start nonempty) rfl
  obtain ⟨fuel,_,_,_,ran,r,rfl,rfl,rfl,established⟩ := out
  exact ⟨fuel,r,ran,established⟩

end Endpoint

end ViveProofs.Libraries.Resident
