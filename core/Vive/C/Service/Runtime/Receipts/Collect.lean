-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Receipts.Elements
import Vive.C.Service.Runtime.Receipts.Parser
import Vive.C.Service.Runtime.Journal

/-!
# Collection after all emitting workers return

Collection consumes the head node, credits the first matching row,
and frees the node. Its final state has a null head and a cursor
back at the head itself. Successful collection retires exactly the
allocated journal nodes and leaves all other payloads intact.
-/
namespace Vive.C.Service.Runtime.Receipts

def matchRow (code : Kernel) (rows : List Row) (tag : Tag) :=
  rows.any fun r => r.bank == code.findBank.read tag

def Available (code : Kernel) (alloc : Nat → Bool) (rows : List Row) : List (Node Tag) → Prop
  | [] => True
  | x::xs =>
    (matchRow code rows x.payload → alloc x.address) ∧ Available code alloc (code.row rows x.payload) xs

theorem available (xs : List (Node Tag)) : Available code (fun _ => true) rows xs := by
  induction xs generalizing rows with
  | nil => trivial
  | cons _ _ ih => exact ⟨fun _ => rfl,ih⟩

def drain (code : Kernel) (alloc : Nat → Bool) (rows : List Row) (p : Pool Tag) (fuel : Nat) :
    Result (List Row × Store Tag) :=
  match p.link .head,fuel with
  | none,_ => .ok (rows,⟨p,.head⟩)
  | some _,0 => .error .undefined
  | some i,n+1 => match p.value i with
    | none => .error .undefined
    | some tag =>
      if matchRow code rows tag && !alloc i then .error (.exit code.pushFailure)
      else drain code alloc (code.row rows tag) (p.remove i) n

def Freed (p : Pool Tag) (out : Store Tag) (items : List (Node Tag)) :=
  Rep out [] ∧ ∀ i, out.pool.value i = if i ∈ items.map Node.address then none else p.value i

private theorem drain_eq (cert : Certificate src) (xs : List (Node Tag)) (links : Items p (p.link .head) xs)
    (unique : (xs.map Node.address).Nodup) (ready : Available cert.code alloc rows xs) (room : xs.length ≤ fuel) :
    ∃ out, drain cert.code alloc rows p fuel = .ok (Service.collect rows (xs.map Node.payload),out) ∧ Freed p out xs := by
  induction xs generalizing p rows fuel with
  | nil =>
    have empty : p.link .head = none := by generalize h : p.link .head = v at links; cases links; rfl
    refine ⟨⟨p,.head⟩,by simp [drain,empty,Service.collect],⟨.nil trivial empty,by simp⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp unique
    obtain ⟨head,val,more⟩ := links.pop fresh
    cases fuel with
    | zero => simp at room
    | succ n =>
      obtain ⟨out,run,reset,values⟩ := ih more nodup ready.2 (Nat.le_of_succ_le_succ room)
      have ok : (matchRow cert.code rows x.payload && !alloc x.address) = false := by
        cases pick : matchRow cert.code rows x.payload
        · rfl
        · simp [ready.1 pick]
      refine ⟨out,?_,reset,fun i => ?_⟩
      · rw [drain.eq_def,head]
        simp only [val]
        simp only [ok,Bool.false_eq_true,if_false,run,List.map_cons]
        rw [cert.credit]
        rfl
      · rw [values,Pool.removed_value]
        simp only [List.map_cons,List.mem_cons]
        by_cases seen : i ∈ xs.map Node.address <;> simp [seen]

theorem Certificate.collected (cert : Certificate src) (linked : Rep s items)
    (ready : Available cert.code alloc rows items) (enough : items.length ≤ fuel) :
    ∃ out, drain cert.code alloc rows s.pool fuel = .ok (Service.collect rows (items.map Node.payload),out) ∧
      Freed s.pool out items :=
  drain_eq cert items linked.chain.items linked.unique ready enough

theorem Certificate.projected (cert : Certificate src) (recorded : Records s values) (rows : List Row) :
    ∃ out, drain cert.code (fun _ => true) rows s.pool values.length = .ok (Service.collect rows values,out) ∧ Rep out [] := by
  obtain ⟨items,linked,rfl⟩ := recorded
  obtain ⟨out,ran,free⟩ := cert.collected linked (available items) (Nat.le_refl _)
  exact ⟨out,by simpa using ran,free.1⟩

end Vive.C.Service.Runtime.Receipts
