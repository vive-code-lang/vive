-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Reader
import ViveProofs.Libraries.Authored.Numbers.Rows.Finite.Effects

/-! The loop header carries the maximum of the fields already written.
    The longer branch updates it, costing one additional instruction. -/
namespace ViveProofs.Libraries.Authored.Numbers.Rows.Finite
open Vive.Core Reference Reference.Library

variable {p : Checked} {q : CheckedProc} {r : Windows} {i : Nat} {prev : Option Nat}
local notation "mem" => image r i
local notation "op" => runOp r.policy
local notation "ss" => state r i prev
local notation "go" => run p r.policy q

private theorem next (site : q.code[j]? = some (.step instr (j+1) err))
    (ran : op (ss j) mem instr = .ok ⟨true,ss (j+1),mem⟩) :
    go mem (n+1) j (ss j) = go mem n (j+1) (ss (j+1)) :=
  step site ran

variable (b : Body q code 28)
include b
private theorem start (ready : r.ready .narrow) :
    Machine.exec p r.policy (n+12) (Machine.frame q r.args) [] r.mem =
      go r.mem n 12 (state r 0 none 12) := by
  let s := Guard.slots r .narrow 22 7
  let init := s.set! 8 (val 0)
  let size := init.set! 10 (r.w .narrow)
  let counted := (size.set! 9 (r.n .narrow)).set! 11 (word (r.src.length.toUInt64 % 4))
  have a : op s r.mem (.scalar 8 (.integer setMax (.lit 0) (.lit 0))) = .ok ⟨true,init,r.mem⟩ := rfl
  have l : op init r.mem (.len 10 1) = .ok ⟨true,size,r.mem⟩ := rfl
  have d : op size r.mem (.divmod 9 11 (.reg 10) (.lit 4)) = .ok ⟨true,counted,r.mem⟩ := by
    have div : r.src.length.toUInt64 / 4 = (r.count .narrow).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' r.srcSize,UInt64.toNat_ofNat_of_lt' (r.count_size .narrow)]
      rfl
    change (Except.ok ⟨true,(size.set! 9 (word (r.src.length.toUInt64 / 4))).set! 11 _,_⟩ : Result Effect) = _
    rw [div]
    rfl
  have zero : op counted r.mem (.set 13 (.lit 0)) = .ok ⟨true,state r 0 none 12,r.mem⟩ := rfl
  rw [Guard.passed (spare:=22) b ready,step (b.site 8) a,if_pos rfl,step (b.site 9) l,if_pos rfl,
    step (b.site 10) d,if_pos rfl]
  exact step (b.site 11) zero

private theorem load (ready : r.ready .narrow) (hit : i < r.count .narrow) :
    go mem (n+11) 12 (ss 12) = go mem n (if largest r i < mag r i then 23 else 24) (ss 23) := by
  rw [step (b.site 12) (test (Nat.le_of_lt hit)),decide_eq_true hit,if_pos rfl]
  change go mem (n+10) 13 (ss 13) = _
  rw [next (b.site 13) rfl,next (b.site 14) (high hit),next (b.site 15) rfl,
    next (b.site 16) offset,next (b.site 17) (fetched ready hit),next (b.site 18) mask,
    next (b.site 19) narrowed,next (b.site 20) compared,next (b.site 21) rfl,step (b.site 22) larger]
  simp only [decide_eq_true_eq]

private theorem store (ready : r.ready .narrow) (hit : i < r.count .narrow) :
    go mem (n+10) 24 (ss 24) = go (image r (i+1)) n 12 (state r (i+1) (some i) 12) := by
  rw [next (b.site 24) rfl,next (b.site 25) rfl,next (b.site 26) rfl,next (b.site 27) rfl,
    next (b.site 28) rfl,next (b.site 29) (dest hit),next (b.site 30) half,
    step (b.site 31) (wrote ready hit),if_pos rfl,step (b.site 32) bump,if_pos rfl]
  exact jump (b.site 33)

local notation "end_" => image r (r.count Format.narrow)
local notation "ok" => decide (largest r (r.count Format.narrow) < limit)

private theorem more (ready : r.ready .narrow) (hit : i < r.count .narrow)
    (rest : Returns p r.policy n ⟨q,12,state r (i+1) (some i) 12⟩ (image r (i+1)) ok r.args end_) :
    Returns p r.policy (n+22) ⟨q,12,ss 12⟩ mem ok r.args end_ := by
  have tail := rest.before (store (prev:=prev) b ready hit)
  by_cases raise : largest r i < mag r i
  · have front := load (p:=p) (prev:=prev) (n:=n+11) b ready hit
    rw [if_pos raise,next (b.site 23) (raised raise)] at front
    exact tail.before front
  · have front := load (p:=p) (prev:=prev) (n:=n+10) b ready hit
    rw [if_neg raise,kept raise] at front
    exact (tail.before front).extend (by omega)

private theorem done : Returns p r.policy 5 ⟨q,12,state r (r.count .narrow) prev 12⟩ end_ ok r.args end_ := by
  let k := r.count .narrow
  let s := state r k prev 12
  let result := flag (largest r k) limit
  let tested := s.set! 28 (word result)
  let marked := tested.set! 29 (word result)
  have stop := test (r:=r) (prev:=prev) (Nat.le_refl k)
  rw [decide_eq_false (Nat.lt_irrefl _)] at stop
  have a : op s end_ (.scalar 28 (.integer lt (.reg 8) (.lit limit.toUInt64))) = .ok ⟨true,tested,end_⟩ :=
    integer (lt_eval (bounded r k) (by decide : limit < 2^31)) rfl rfl
  have v : op tested end_ (.scalar 29 (.wordOfBool 28)) = .ok ⟨true,marked,end_⟩ := rfl
  have c : op marked end_ (.cmp .eq (.reg 29) (.lit 1)) = .ok ⟨ok,marked,end_⟩ := by
    rw [←test_flag]
    rfl
  refine ⟨marked,?_,rfl⟩
  change go end_ 5 12 s = _
  rw [step (b.site 12) stop,if_neg Bool.false_ne_true,step (b.site 34) a,if_pos rfl,
    step (b.site 35) v,if_pos rfl,step (b.site 36) c]
  cases ok
  · exact ret (b.site 38)
  · exact ret (b.site 37)

theorem scan (ready : r.ready .narrow) (n : Nat) (bound : i+n = r.count .narrow) :
    Returns p r.policy (5+22*n) ⟨q,12,ss 12⟩ mem ok r.args end_ := by
  induction n generalizing i prev with
  | zero =>
    replace bound : i = r.count .narrow := bound
    subst i
    exact done b
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact more b ready (by omega) (ih (by omega))

def build : Adapter.Implementation spec p q where
  cost := ⟨17,22⟩
  executes r := by
    change Returns p r.policy (17+22*r.count .narrow) (Machine.frame q r.args) r.mem (status r) r.args (final r)
    by_cases h : r.ready .narrow
    · simp only [status,final,h,↓reduceIte,true_and]
      have loop := scan (p:=p) (prev:=none) b h (r.count .narrow) (Nat.zero_add _)
      exact (loop.before (start b h)).extend (by omega)
    · obtain ⟨no,same⟩ := mismatch r h
      rw [show status r = false from no,show final r = r.mem from same]
      exact (Guard.rejected (spare:=22) b (b.site 38) h).extend (by omega)
omit b
def read? (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let b ← body? q code 28
  return build b.down

end ViveProofs.Libraries.Authored.Numbers.Rows.Finite
