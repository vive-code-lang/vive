-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Module
import ViveProofs.Libraries.Contract
import Vive.Core.Reference.Library.WordSpan.Reader

/-! Unsorted borrowed words have a mathematical sum, exact multiplicity
    and first-match index relative to the start of the view. -/
namespace ViveProofs.Libraries.WordSpan
open Vive.Core Reference Library.WordSpan
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}

def declaration (e : Entry s root) (q : Operation) :=
  (e.arguments == if q = .total then [.span] else [.span,.word]) &&
  (e.modes == if q = .total then [.view] else [.view,.value]) &&
  (if q = .find then e.cases == [("Missing",[]),("Found",[.word])] else e.result == .word)

structure Certificate (s : Supplied.Snapshot o) (root : String) (q : Operation) where
  entry : Entry s root
  matches_ : declaration entry q
  worker : Library.WordSpan.Certificate entry.graph entry.proc q

def inspect (t : Supplied.Translation s root) (q : Operation) : Result (Certificate s root q) := do
  let e ← Entry.ofSelection t
  if h : declaration e q then
    let some c := Library.WordSpan.certify? e.graph e.proc q | throw s!"'{root}' does not implement std.words.{q.name}"
    return ⟨e,h,c⟩
  else throw s!"'{root}' has a different declaration from std.words.{q.name}"

def certify (s : Supplied.Snapshot o) (root : String) (q : Operation) : Result (Certificate s root q) :=
  Supplied.certify s root >>= fun t => inspect t q

theorem Certificate.scans (c : Certificate s root q) (r : Request) :
    let v := answer q r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.xs.size) (args q r) r.mem (ok q v) (out q r v) r.mem :=
  c.entry.resultAt (c.worker.worker.executes r)

theorem Certificate.sum (c : Certificate s root .total) (r : Request) (h : Library.WordSpan.sum (items r.xs) < 2^64) :
    let v := Library.WordSpan.sum (items r.xs)
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.xs.size) (args .total r) r.mem true
      #[Library.words r.xs,Library.word v.toUInt64] r.mem := by
  have run := c.scans r
  rw [answer,checked,if_pos h] at run
  exact run

theorem Certificate.overflow (c : Certificate s root .total) (r : Request) (h : 2^64 ≤ Library.WordSpan.sum (items r.xs)) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.xs.size) (args .total r) r.mem false (args .total r) r.mem := by
  have run := c.scans r
  rw [answer,checked,if_neg (Nat.not_lt.mpr h)] at run
  exact run

theorem Certificate.count (c : Certificate s root .count) (r : Request) :
    let v := (items r.xs).count r.key
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.xs.size) (args .count r) r.mem true
      #[Library.words r.xs,Library.word r.key,Library.word v.toUInt64] r.mem ∧ v < 2^64 :=
  ⟨c.scans r,bounded (r := r) (q := .count) rfl⟩

theorem Certificate.first (c : Certificate s root .find) (r : Request) :
    let v := (items r.xs).idxOf? r.key
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.xs.size) (args .find r) r.mem true
      #[Library.words r.xs,Library.word r.key,Library.word (tag v),Library.word (v.getD 0).toUInt64] r.mem ∧
    (∀ i, v = some i → i < r.xs.size) :=
  ⟨c.scans r,fun _ h => by simpa using idxFit (items r.xs) h⟩

def spec (o : Supplied.Origin) (forwarding : Bool) : Interface Operation o where
  name := "std.words"
  forwarding := forwarding
  operations := Operation.all
  covers := by intro q; cases q <;> decide
  root := Operation.name
  Claim s q := Certificate s q.name q
  select q t := inspect t q

def certifyModule (s : Supplied.Snapshot o) (forwarding := false) := (spec o forwarding).certify s
end ViveProofs.Libraries.WordSpan
