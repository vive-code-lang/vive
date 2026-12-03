-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Module
import Std.Data.HashMap.Lemmas

/-! Entry publication appends exactly the specified declarations. The
    retained body at a site is its most recent body-bearing entry. -/
namespace ViveProofs.Parser.Frames.Entries
open Vive.Surface.Frame (Pending Entry Body)

theorem add_append (p : Pending) (xs ys : List Entry) :
    p.addEntries (xs ++ ys) = (p.addEntries xs).addEntries ys := by
  simp [Pending.addEntries]

theorem added (p : Pending) (xs : List Entry) :
    (p.addEntries xs).unit.declarations.toList = p.unit.declarations.toList ++ xs.map Entry.declaration := by
  induction xs generalizing p with
  | nil => simp [Pending.addEntries]
  | cons x xs ih =>
    change ((p.add x.declaration x.body).addEntries xs).unit.declarations.toList = _
    rw [ih]
    simp [Pending.add]

theorem files (p : Pending) (xs : List Entry) :
    (p.addEntries xs).unit.file = p.unit.file ∧ (p.addEntries xs).ordinary = p.ordinary ∧
      (p.addEntries xs).sourceModule = p.sourceModule := by
  induction xs generalizing p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih => exact ih (p.add x.declaration x.body)

def site (x : Entry) := (x.declaration.header.number,x.declaration.header.column)

def bodyAt (k : Nat × Nat) (x : Entry) := if site x = k then x.body else none

private theorem inserted (p : Pending) (x : Entry) (k : Nat × Nat) :
    (p.add x.declaration x.body).bodies[k]? = (bodyAt k x <|> p.bodies[k]?) := by
  unfold Pending.add bodyAt site
  cases x.body <;> simp [Std.HashMap.getElem?_insert]
  split <;> simp_all

theorem retained_body (p : Pending) (xs : List Entry) (k : Nat × Nat) :
    (p.addEntries xs).bodies[k]? = (xs.reverse.findSome? (bodyAt k) <|> p.bodies[k]?) := by
  induction xs generalizing p with
  | nil => simp [Pending.addEntries]
  | cons x xs ih =>
    change ((p.add x.declaration x.body).addEntries xs).bodies[k]? = _
    rw [ih,inserted,List.reverse_cons,List.findSome?_append]
    cases xs.reverse.findSome? (bodyAt k) <;> cases h : bodyAt k x <;> simp [List.findSome?,h]

end ViveProofs.Parser.Frames.Entries
