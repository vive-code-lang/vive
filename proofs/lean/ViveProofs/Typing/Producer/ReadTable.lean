-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Resident

/-! Reuse the syntax of each edge and visit the graph once per
    queried slot. The tables are lazy because many bodies already
    retain the original home of every operand. -/
namespace ViveProofs.Typing.Producer.Residence
open Vive.Core Vive.Core.Typing

private structure Memo (α : Type) where
  fallback : Nat → α
  rows : Thunk (Array (Thunk α))

private def cache (n : Nat) (f : Nat → α) : Memo α :=
  ⟨f,Thunk.mk fun _ => Array.ofFn fun i : Fin n => Thunk.mk fun _ => f i⟩

private def Memo.get (t : Memo α) (i : Nat) := if h : i < t.rows.get.size then t.rows.get[i].get else t.fallback i

private theorem cached (n : Nat) (f : Nat → α) : (cache n f).get = f := by
  funext i
  unfold Memo.get
  split <;> try rfl
  simp [cache,Thunk.get]

private abbrev Sites := Memo (Option (Std.HashSet Key))

private def paths (n : Nat) (init : Thunk Frame) (plan : Memo Destinations) (prop : SlotState → Bool) : Sites :=
  cache n fun i => visited [(0,prop init.get[i]!)] (exits prop plan.get i)

private def accepts (n : Nat) (claims : Sites) (pc i : Nat) := i < n && (claims.get i).any fun qs => !qs.contains (pc,false)

private theorem test_eq (g : Env) (code : Array Instr) (prop : SlotState → Bool) :
    accepts g.slots.size (paths g.slots.size (.mk fun _ => entry g) (cache code.size (destinations g code)) prop) =
      every prop g code := by
  funext pc i
  simp only [accepts,paths,cached]
  rfl

structure Table where
  defined : Nat → Nat → Bool
  free : Nat → Nat → Bool
  available : Nat → Nat → Bool

def predicates (g : Env) (code : Array Instr) : Table := ⟨live g code,unlocked g code,unclaimed g code⟩

private def exclusive (g : Env) := (List.range g.slots.size).filter fun i => (g.ty i).isExclusiveView

private def borrowers (g : Env) := (List.range g.slots.size).filter fun i => !(g.slot i).canForget

private def unborrowed (n : Nat) (views : List Nat) (loans : Memo Sites) (pc root : Nat) :=
  root < n && views.all (accepts n (loans.get root) pc)

def prepare (g : Env) (code : Array Instr) : Table :=
  let n := g.slots.size
  let init := Thunk.mk fun _ => entry g
  let plan := cache code.size (destinations g code)
  let presence := paths n init plan (· == .live)
  let loans := cache n fun root => paths n init plan (fun s => !s.retains root)
  ⟨accepts n presence,unborrowed n (exclusive g) loans,unborrowed n (borrowers g) loans⟩

private theorem filtered (xs : List Nat) (a b : Nat → Bool) :
    (xs.filter a).all b = xs.all fun x => !a x || b x := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : a x <;> simp [h,ih]

theorem prepare_eq (g : Env) (code : Array Instr) : prepare g code = predicates g code := by
  simp only [prepare,predicates,test_eq,live,Table.mk.injEq,true_and]
  constructor <;> funext pc root
  all_goals simp only [unborrowed,exclusive,borrowers,cached,test_eq,filtered,unlocked,unclaimed,clear,Bool.not_not]

end ViveProofs.Typing.Producer.Residence
