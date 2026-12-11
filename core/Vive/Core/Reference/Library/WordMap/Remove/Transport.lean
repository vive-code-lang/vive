-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallExecution
import Vive.Core.Reference.Library.WordMap.Remove.Conformance

/-! A pair-returning binding hands off exactly the original map and a
    retained query. Upon the borrowed call’s return, both the loan and
    its private key snapshot end before the caller processes the tag. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

open Machine

structure Transport (p : Checked) (q : CheckedProc) (b : Bool) where
  binding : Binding.Certificate p q b
  provider : Conformance p binding.target.proc (.provider b)

def Transport.certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (b : Bool) : Option (Transport p q b) := do
  let binding ← Binding.certify? p q b
  let provider ← conforms? p binding.target.proc (.provider b)
  return ⟨binding,provider⟩

namespace Binding

def resume (t : Table) (k : UInt64) (b : Bool) :=
  restoreArgs (moveArgs (ready t k b) (slots b)) (slots b) (providerResult t k b)

def returned (b yes : Bool) := if yes then (if b then 4 else 3) else (if b then 7 else 9)

theorem invocation (c : Transport p q b) {t : Table} (v : t.Valid) (k : UInt64) :
    let n := c.provider.cost.bound t.width
    ∃ unused < n, ∀ extra,
      exec p policy (n+1+extra+pc b) (frame q (input t k)) [] m =
        run p policy q m (unused+extra) (returned b (t.get k).isSome) (resume t k b) := by
  obtain ⟨out,run_,keep⟩ := c.provider.executes t v k policy m
  let caller : Machine.Frame := ⟨q,pc b,ready t k b⟩
  obtain ⟨n,lt,done⟩ := Machine.prepared_call_exec caller c.binding.call (prepared t k b)
    c.binding.target.found c.binding.target.ordinary run_ []
  refine ⟨n,lt,fun extra => ?_⟩
  have enough : (slots b).length ≤ (providerResult t k b).size := by cases b <;> simp [slots,providerResult]
  have restored : restoreArgs (moveArgs (ready t k b) (slots b)) (slots b) (restoreParents [] out) = resume t k b :=
    keep.restore enough
  rw [c.binding.setup]
  have call := done extra
  simp only [Frame.save, Continuation.resume, caller, restored] at call
  exact call

def cleaned (t : Table) (k : UInt64) := ((resume t k true).set! 6 none).set! 5 none

private theorem haveRefs (t : Table) (k : UInt64) :
    liveAt (resume t k true) 6 = .ok (.reference (.word k)) ∧
      liveAt ((resume t k true).set! 6 none) 5 = .ok (.word k) := by
  simp [liveAt,resume,moveArgs,restoreArgs,slots,ready,providerResult,query,Array.set!_eq_setIfInBounds]

theorem snapshots (t : Table) (k : UInt64) :
    (cleaned t k)[1]! = word k ∧ (cleaned t k)[5]? = some none ∧ (cleaned t k)[6]? = some none := by
  simp [cleaned,resume,moveArgs,restoreArgs,slots,ready,providerResult,query,Array.set!_eq_setIfInBounds]

private theorem dropPair (d : Certificate p q true) (t : Table) (k : UInt64) (ok : Bool) :
    run p policy q m (fuel+2) (returned true ok) (resume t k true) =
      run p policy q m fuel (returned true ok+2) (cleaned t k) := by
  let start := resume t k true
  let mid := start.set! 6 none
  have loan : runOp policy start m (.drop 6) = .ok ⟨true,mid,m⟩ := by
    rw [runOp,show liveAt start 6 = .ok (.reference (.word k)) from (haveRefs t k).1]
    simp only [release,bind,Except.bind,pure,Except.pure]; rfl
  have copy : runOp policy mid m (.drop 5) = .ok ⟨true,cleaned t k,m⟩ := by
    rw [runOp,show liveAt mid 5 = .ok (.word k) from (haveRefs t k).2]
    simp only [release,bind,Except.bind,pure,Except.pure]; rfl
  obtain ⟨a,b⟩ := d.drops ok
  exact (step a loan).trans (step b copy)

theorem releaseTemps (c : Transport p q true) {t : Table} (v : t.Valid) (k : UInt64) :
    let n := c.provider.cost.bound t.width
    ∃ unused < n, ∀ extra,
      exec p policy (n+6+extra) (frame q (input t k)) [] m =
        run p policy q m (unused+extra) (returned true (t.get k).isSome+2) (cleaned t k) := by
  obtain ⟨n,lt,done⟩ := invocation (policy := policy) (m := m) c v k
  refine ⟨n,lt,fun extra => ?_⟩
  have eq := done (extra+2)
  simp only [pc,↓reduceIte] at eq
  rw [show c.provider.cost.bound t.width+1+(extra+2)+3 = c.provider.cost.bound t.width+6+extra by omega,
    show n+(extra+2) = (n+extra)+2 by omega] at eq
  exact eq.trans (dropPair c.binding t k _)

end Binding

end Remove

end Vive.Core.Reference.Library.WordMap
