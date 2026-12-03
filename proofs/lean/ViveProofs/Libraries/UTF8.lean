-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Module
import ViveProofs.Libraries.Contract
import Vive.Core.Reference.Library.UTF8.Reader

/-! The borrowed UTF-8 validator returns the length of the longest
    prefix of canonical Unicode scalars and the exact first error. -/
namespace ViveProofs.Libraries.UTF8
open Vive.Core Reference Library.UTF8
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}

def declaration (e : Entry s root) (q : Operation) : Bool :=
  let cases_ := (e.source.types.alternatives e.source.fn.result).toList.map fun (tag,xs) =>
    (tag,xs.toList.map e.interval)
  let count := some (0,2^64-1)
  (e.arguments == [.bytes]) && (e.modes == [.view]) &&
    match q with
    | .valid => e.result == .boolean
    | .validate => cases_ == [("Ok",[count]),("Err",[count,some (0,3)])]

structure Certificate (s : Supplied.Snapshot o) (root : String) (q : Operation) where
  entry : Entry s root
  matches_ : declaration entry q
  worker : Library.UTF8.Certificate entry.graph entry.proc q

def inspect (t : Supplied.Translation s root) (q : Operation) : Result (Certificate s root q) := do
  let e ← Entry.ofSelection t
  if h : declaration e q then
    let some c := Library.UTF8.certify? e.graph e.proc q | throw s!"'{root}' does not implement std.utf8.{q.name}"
    return ⟨e,h,c⟩
  else throw s!"'{root}' has a different declaration from std.utf8.{q.name}"

def certify (s : Supplied.Snapshot o) (root : String) (q : Operation) : Result (Certificate s root q) :=
  Supplied.certify s root >>= fun t => inspect t q

theorem Certificate.scans (c : Certificate s root q) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.len) (q.args r) r.mem true (q.output r r.answer) r.mem ∧
    Exact r.data r.len r.answer :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),r.exact⟩

/-- Success returns the complete length, including zero on an empty view. -/
theorem Certificate.success (c : Certificate s root .validate) (r : Request) (h : Clean r.data r.len) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.len) (Operation.args r .validate) r.mem true
      #[Library.Bytes.view r.view,Library.word 0,Library.word r.len.toUInt64,Library.word 0] r.mem := by
  have run := (c.scans r).1
  rw [Request.answer,h.valid] at run
  exact run

/-- Error step 0 denotes an incomplete encoding at the view end.
    Steps 1 through 3 identify the first malformed header or continuation. -/
theorem Certificate.failure (c : Certificate s root .validate) (r : Request) (h : ¬ Clean r.data r.len) :
    ∃ i k : Nat, i < r.len ∧ k ≤ 3 ∧ Clean r.data i ∧ (∀ j ≤ r.len, Clean r.data j → j ≤ i) ∧
      bad (next r.data i) (r.len-i) k ∧
      ResultAt c.entry r.policy (c.worker.worker.cost.bound r.len) (Operation.args r .validate) r.mem true
        #[Library.Bytes.view r.view,Library.word 1,Library.word i.toUInt64,Library.word k.toUInt64] r.mem := by
  have run := (c.scans r).1
  cases e : r.answer.error with
  | none => exact False.elim (h (r.valid.mp e))
  | some k =>
    obtain ⟨lt,why,bound⟩ := cause r.exact e
    refine ⟨r.answer.used,k,lt,bound,r.exact.1,?_,why,?_⟩
    · intro j le clean
      rw [Request.answer,clean.resume le]
      exact Nat.le_add_right ..
    · simp only [Operation.output,validated,e] at run
      exact run

theorem Certificate.valid (c : Certificate s root .valid) (r : Request) :
    ∃ b : Bool, (b=true ↔ Clean r.data r.len) ∧
      ResultAt c.entry r.policy (c.worker.worker.cost.bound r.len) (Operation.args r .valid) r.mem true
        #[Library.Bytes.view r.view,Library.word (if b then 1 else 0)] r.mem :=
  ⟨validated r.answer,Option.isNone_iff_eq_none.trans r.valid,(c.scans r).1⟩

def spec (o : Supplied.Origin) (forwarding : Bool) : Interface Operation o where
  name := "std.utf8"
  forwarding := forwarding
  operations := Operation.all
  covers := by intro q; cases q <;> decide
  root := Operation.name
  Claim s q := Certificate s q.name q
  select q t := inspect t q

def certifyModule (s : Supplied.Snapshot o) (forwarding := false) := (spec o forwarding).certify s
end ViveProofs.Libraries.UTF8
