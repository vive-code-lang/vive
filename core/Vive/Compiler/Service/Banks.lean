-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Banks
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.CallSlots

/-!
# Private identities across the service ABI

The reference owns unbounded identities. The C service stores their low
64 bits. Issuance, the shared reservation of a fork, and moves commute
with this representation. Below the word limit each issued identity
and the next counter agree exactly as natural numbers.
-/
namespace Vive.Compiler.Service.Banks

open Core Reference Scheduler
open Vive.C.Service (Row)
open Vive.C.Service.Banks (Table)

def encode (row : System.Row) : Row where
  bank := row.bank.toUInt64
  next := row.next.toUInt64
  word := match row.val with | .word v => some v | .vacant => some 0 | .owner .. => none
  saved := row.saved
  receipts := row.receipts.map UInt64.ofNat

def table (rows : Array System.Row) : Table := rows.toList.map encode

theorem entering (w : World) (args : Array System.Row) (n : Nat) :
    let (rows,w') := privateBanks w args n
    C.Service.Banks.enter (table args) n w.nextBank.toUInt64 = (table rows,w'.nextBank.toUInt64) := by
  simp [C.Service.Banks.enter,C.Service.Banks.initial,privateBanks,table,encode,System.Row.empty,UInt64.ofNat_add]

theorem launching (w : World) (left right : Array System.Row) (l r : Nat) :
    let (ls,mid) := privateBanks w left l
    let (rs,last) := privateBanks mid right r
    C.Service.Banks.fork (table left) (table right) l r w.nextBank.toUInt64 =
      (table ls,table rs,last.nextBank.toUInt64) := by
  rw [C.Service.Banks.fork_entries,entering]
  exact congrArg (fun pair => (table (privateBanks w left l).1, pair)) (entering _ _ _)

theorem exact_number (w : World) (l r i : Nat) (fit : w.nextBank+l+r ≤ 2^64)
    (slot : i < r) :
    (w.nextBank.toUInt64+l.toUInt64+i.toUInt64).toNat = w.nextBank+l+i := by
  rw [←UInt64.ofNat_add,←UInt64.ofNat_add,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

theorem exchange (rows : Array System.Row) (src dst : Nat) (hs : src < rows.size) (hd : dst < rows.size) :
    C.Service.Banks.swap (table rows) src dst = .ok (table ((rows.set! src rows[dst]!).set! dst rows[src]!)) := by
  simp [C.Service.Banks.swap,table,hs,hd,Array.set!_eq_setIfInBounds,getElem!_pos,pure,Except.pure]

theorem passing (rows : Array System.Row) (ids : List Nat) (valid : ∀ i ∈ ids, i < rows.size) :
    C.Service.Banks.gather (table rows) ids = .ok (table (CallSlots.gather rows ids)) := by
  rw [←CallSlots.gather_eq]
  unfold C.Service.Banks.gather table
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    have seen := valid i (by simp)
    have more := ih (fun j h => valid j (by simp [h]))
    simp only [List.mapM_cons,more]
    simp [seen,getElem!_pos,pure,Except.pure,bind,Except.bind]

theorem returning (rows : Array System.Row) (ids : List Nat) (child : Array System.Row)
    (arity : ids.length ≤ child.size) :
    C.Service.Banks.publish (table rows) ids (table child) = table (CallSlots.restore rows ids child) := by
  have walk (ids : List Nat) (rows : Array System.Row) (j : Nat) (room : j + ids.length ≤ child.size) :
      C.Service.Banks.publish (table rows) ids ((table child).drop j) = table (CallSlots.restore.go child ids j rows) := by
    induction ids generalizing j rows with
    | nil => simp [C.Service.Banks.publish,CallSlots.restore.go]
    | cons i rest ih =>
      have pos : j < (table child).length := by simp [table,List.length_cons] at *; omega
      rw [List.drop_eq_getElem_cons pos]
      simp only [C.Service.Banks.publish,List.zip_cons_cons,List.foldl_cons,CallSlots.restore.go]
      have more := ih (rows.set! i child[j]!) (j+1) (by simp only [List.length_cons] at room; omega)
      have bound : j < child.size := by simpa [table] using pos
      simpa [C.Service.Banks.publish,table,Array.set!_eq_setIfInBounds,getElem!_pos,bound] using more
  simpa [CallSlots.restore] using walk ids rows 0 (by simpa using arity)

end Vive.Compiler.Service.Banks
