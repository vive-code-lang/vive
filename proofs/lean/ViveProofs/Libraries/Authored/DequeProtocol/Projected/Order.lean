-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Projected.Model
import Vive.Core.Reference.Library.WordDeque.Transfer.Restore
import ViveProofs.Libraries.Slices.Keys

/-! Check both calls in the projection helper. The callback supplies an
    ordered key. The declared structural comparator determines the reply. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol.Projected.Order
open Vive.Core Reference Library IndexedSort
open scoped WordDeque.Transfer.Loop

private def code (project : String) (fallible : Bool) (compare : String) : List Instr :=
  [.step (.call project [] [0,1,3] []) 1 (if fallible then 6 else 1),
   .step (.borrow 5 3 ⟨false,[]⟩) 2 2,
   .step (.set 4 (.lit 1)) 3 3,
   .step (.call compare [] [5,2,4] []) 4 4,
   .step (.drop 5) 5 5,.ret true,.ret false]

structure Kernel (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  project : Target p
  fallible : Bool
  compare : Slices.Keyed .order (code project.name fallible) 1 rs p q ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Kernel rs p q ty) := do
  let project ← target p q 0
  let some (.step _ _ no) := (q.code[0]? : Option Instr) | none
  let fallible := no == 6
  let compare ← Slices.Keyed.inspect .order (code project.name fallible) 1 3 rs p q ty
  return ⟨project,fallible,compare⟩

def fields (policy item needle : Value) (key : Option Value) (order : Option UInt64) : Slots :=
  #[some policy,ref item,ref needle,key,order.map Value.word]

variable (g : Kernel rs p q ty) (pol : RunPolicy) (item needle : Value) (s t : State)

def delivered (key : Option Value) :=
  ∃ n, Returns p pol n (Machine.frame g.project.proc #[some s.policy,ref item,none])
    s.mem key.isSome #[some t.policy,ref item,key] t.mem

private def frame (key : Option Value) (order : Option UInt64) (loan : Option Value) :=
  fields t.policy item needle key order ++ #[loan]
local notation "start" => frame item needle s none none none

theorem refused (bad : g.fallible) (run_ : delivered g pol item s t none) :
    ∃ n, Returns p pol n (Machine.frame q (fields s.policy item needle none none))
      s.mem false (fields t.policy item needle none none) t.mem := by
  obtain ⟨n,h⟩ := run_
  let b := g.compare.body
  let f := frame item needle t none none none
  have stop : Returns p pol 1 ⟨q,if g.fallible then 6 else 1,f⟩ t.mem false (fields t.policy item needle none none) t.mem := by
    rw [if_pos bad]; exact ⟨f,ret (b.site 6),rfl⟩
  rw [Machine.frame,entry_vacant_locals b.vacant]
  exact ⟨_,g.project.call (s:=start) (b.site 0) rfl h (Nat.le_refl _) (by restoreDeque) stop⟩

theorem ranked (k : Key g.compare.key needle) (ready : g.compare.key.Ready needle)
    (run_ : delivered g pol item s t (some k.value)) :
    ∃ n, Returns p pol n (Machine.frame q (fields s.policy item needle none none))
      s.mem true (fields t.policy item needle k.value k.order) t.mem := by
  obtain ⟨_,received⟩ := run_
  obtain ⟨_,rank,compared,answer⟩ := g.compare.relates pol t.mem _ _ k.ready ready
  obtain rfl := k.unique answer
  let b := g.compare.body
  let f := frame item needle t (some k.value)
  let loan := ref k.value
  let out := fields t.policy item needle k.value k.order
  have borrow : runOp pol (f none none) t.mem (.borrow 5 3 ⟨false,[]⟩) =
      .ok ⟨true,f none loan,t.mem⟩ := rfl
  have set_ : runOp pol (f none loan) t.mem (.set 4 (.lit 1)) =
      .ok ⟨true,f (some 1) loan,t.mem⟩ := rfl
  have drop : runOp pol (f k.order loan) t.mem (.drop 5) =
      .ok ⟨true,f k.order none,t.mem⟩ := by
    change Except.ok (Effect.mk true _ (Reference.release (.reference _) _)) = _
    rw [Reference.release]; rfl
  have finish : Returns p pol 2 ⟨q,4,f k.order loan⟩ t.mem true out t.mem :=
    ⟨_,(step (b.site 4) drop).trans (ret (b.site 5)),rfl⟩
  have compare := g.compare.helper.call (s:=f (some 1) loan) (b.site 3)
    rfl compared (Nat.le_refl _) (by restoreDeque) finish
  have after := compare.before ((step (b.site 1) borrow).trans (step (b.site 2) set_))
  rw [Machine.frame,entry_vacant_locals b.vacant]
  exact ⟨_,g.project.call (s:=start) (b.site 0) rfl received (Nat.le_refl _) (by restoreDeque) after⟩

end ViveProofs.Libraries.Authored.DequeProtocol.Projected.Order
