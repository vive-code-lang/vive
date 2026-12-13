-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Read.Reader
import Vive.Core.Reference.Library.WordDeque.Ends
import Vive.Core.Reference.Library.WordDeque.Arithmetic
import Vive.Core.Reference.Library.Adapter.Specialize

/-! A front or back loan projects the indexed reader at the logical endpoint.
    The empty test also guards the unsigned predecessor at the back. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Endpoint
open Adapter

def observed (s : Side) (r : Request Value) : Call :=
  let result := r.deq.observed s
  ⟨#[some r.deq.view,none],r.mem,r.policy,0,result.isSome,#[some r.deq.view,result.map Value.reference],r.mem⟩

private def live (r : Request Value) := decide (r.deq.len ≠ 0)
private abbrev Input := Sample live
private def parameter (s : Side) (r : Request Value) := {r with a := (r.deq.endIndex s).toUInt64}

private theorem fits (s : Side) (r : Request Value) : (parameter s r).a.toNat = r.deq.endIndex s := by
  apply UInt64.toNat_ofNat_of_lt'
  change r.deq.endIndex s < 2^64
  have h := r.valid.length
  cases s <;> simp [Ring.endIndex,Ring.last] <;> omega

private def input (s : Side) (x : Input b) : Read.Input Value b :=
  ⟨parameter s x.val,by
    unfold Read.hit
    rw [fits]
    change decide (x.val.deq.endIndex s < x.val.deq.len)=b
    by_cases z : x.val.deq.len=0
    · have h : false=b := by simpa [live,z] using x.property
      simp [z,←h]
    · have h : true=b := decide_eq_true z |>.symm.trans x.property
      simp [Ring.end_live z,←h]⟩

private abbrev env (s : Side) (b : Bool) := Read.env ∘ input s (b:=b)
private theorem empty (x : Input b) : IR.Cmp.eq.eval x.val.deq.len.toUInt64 0 = !b := by
  rw [isZero x.val.valid.length]
  apply Eq.trans _ (congrArg Bool.not x.property)
  simp [live]

private def reader [DecidableEq Instr] (p : Checked) (s : Side) (b : Bool) : Reader (env s b) p :=
  let main := (Read.reader p b).specialize (input s)
  { main with
    compare op a c := match op,a,c with
      | .eq,.ref .len,.lit n => if h : n=0 then some ⟨!b,fun x => by subst n; exact empty x⟩ else none
      | .lt,.lit n,.ref .len =>
        if h : n=0 then some ⟨b,fun x => by
          subst n
          change IR.Cmp.lt.eval 0 x.val.deq.len.toUInt64=b
          change IR.Cmp.lt.eval (Nat.toUInt64 0) x.val.deq.len.toUInt64=b
          rw [cmp_lt (by decide) x.val.valid.length]
          apply Eq.trans _ x.property
          simp [live,Nat.pos_iff_ne_zero]⟩ else none
      | op,a,c => main.compare op a c
    calculate op a c := match op,a,c with
      | .add,.ref .head,.lit n =>
        if h : n=0 ∧ s=.front then some ⟨.ref .sum,fun x => by
          obtain ⟨rfl,rfl⟩ := h
          change x.val.deq.head.toUInt64 + 0 = x.val.deq.head.toUInt64
          simp⟩ else none
      | .sub,.ref .len,.lit n =>
        if h : n=1 ∧ s=.back ∧ b then some ⟨.ref .index,fun x => by
          obtain ⟨rfl,rfl,ok⟩ := h
          exact word_sub (Nat.pos_of_ne_zero (of_decide_eq_true (x.property.trans ok)))⟩ else none
      | op,a,c => main.calculate op a c }

private def pattern (b : Bool) : Pattern Read.Mark (Payload Read.Mark Bool) :=
  ⟨#[Read.ref,.vacant],b,#[Read.ref,if b then Read.loan Value else .vacant],0⟩
def paths [DecidableEq Instr] (p : Checked) (s : Side) : Cases (observed s) Bool Read.Mark (Payload Read.Mark Bool) p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := live
  world := env s
  pattern := pattern
  meaning b x := by
    unfold observed
    cases b
    · have z : x.val.deq.len=0 := Classical.byContradiction (of_decide_eq_false x.property)
      rw [Ring.empty_observation z]; rfl
    · have nz : x.val.deq.len≠0 := of_decide_eq_true x.property
      rw [Ring.live_observation nz,←fits]; rfl
  reader := reader p s

def isEmpty (r : Request Value) : Call :=
  ⟨#[some r.deq.view,none],r.mem,r.policy,0,true,#[some r.deq.view,word (if live r then 0 else 1)],r.mem⟩

def emptyPaths [DecidableEq Instr] (p : Checked) : Cases isEmpty Bool Read.Mark (Payload Read.Mark Bool) p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := live
  world := env .front
  pattern b := ⟨#[Read.ref,.vacant],true,#[Read.ref,Read.lit (if b then 0 else 1)],0⟩
  meaning b x := by unfold isEmpty; rw [x.property]; rfl
  reader := reader p .front
end Endpoint

end Vive.Core.Reference.Library.WordDeque
