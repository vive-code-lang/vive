-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Admission
import Vive.Core.Check.SlotEffects

/-! Formal origins in a callable frame denote arguments. Removing
    implementation locals and argument source coordinates preserves
    named-parent lookup and every call-site borrow check. -/
namespace ViveProofs.Cost.Cache.Reads

open Vive.Core Admission Check

def formal (s : Slot) := {s with location := none}

def named (d : Proc) := d.args.all fun s => s.roots.all (d.args.map (·.name)).contains

theorem parent (valid : named d) (arg : s ∈ d.args) (origin : s.origins = some ns)
    (want : n ∈ ns.roots) : n ∈ d.args.map (·.name) := by
  have all := List.all_eq_true.mp valid s arg
  have hit := List.all_eq_true.mp all n (by simpa [Slot.roots,origin] using want)
  simpa using hit

private theorem first (root : n ∈ d.args.map (·.name)) :
    slotIndex d n = .ok ((d.args.map (·.name)).idxOf n) := by
  apply (slotIndex_iff d _ _).mpr
  simp [Proc.slots,List.idxOf_append,root]

theorem parent_eq (root : n ∈ d.args.map (·.name)) :
    slotIndex (header d) n = slotIndex d n := by
  have names : (header d).args.map (·.name) = d.args.map (·.name) := by
    simp only [header,List.map_map]; rfl
  rw [first (d := header d) (names.symm ▸ root),names,first root]

private theorem map_same {xs : List α} {f g : α → Result β} (eq : ∀ x ∈ xs, f x = g x) :
    xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons,List.mapM_cons,eq x List.mem_cons_self,ih (fun a m => eq a (List.mem_cons_of_mem _ m))]

private theorem origin_eq {o : LoanOrigin α β} {f g : α → Result γ} (proj : β → δ)
    (eq : ∀ x ∈ o.roots, f x = g x) : o.mapM f proj = o.mapM g proj := by
  cases o <;> simp only [LoanOrigin.mapM]
  case exact x _ => rw [eq x (by simp [LoanOrigin.roots])]
  case product x y => rw [eq x (by simp [LoanOrigin.roots]),eq y (by simp [LoanOrigin.roots])]
  case alternatives x y rest =>
    rw [eq x (by simp [LoanOrigin.roots]),eq y (by simp [LoanOrigin.roots]),
      map_same (xs := rest) (fun a m => eq a (by simp [LoanOrigin.roots,m]))]

theorem actual_eq (valid : named d) (arg : v ∈ d.args) (hit : v.origins = some ns) :
    actualRoots (header d) args ns = actualRoots d args ns := by
  apply origin_eq
  intro n m
  rw [parent_eq (parent valid arg hit m)]

theorem loan_eq (valid : named d) (arg : v ∈ d.args) (hit : v.origins = some ns) :
    callLoan scope s available (header d) args i (formal v) ns = callLoan scope s available d args i v ns := by
  simp only [callLoan,actual_eq valid arg hit,formal]

theorem mutable_eq :
    mutableLoans scope pc held s (bs.map (Prod.map id formal)) i (formal v) = mutableLoans scope pc held s bs i v := by
  simp only [mutableLoans,List.filterMap_map]; rfl

theorem leading : ((header d).args.head?.any (·.name == (formal v).name)) = d.args.head?.any (·.name == v.name) := by
  simp only [header]; cases d.args <;> rfl

theorem args_eq (d : Proc) : (header d).args = d.args.map formal := rfl

theorem live_eq (d : Proc) : (header d).liveOnExit ok (formal v) = d.liveOnExit ok v := rfl

theorem windows_eq (d : Proc) :
    ChildLoans.callWindows? p (header d) args = ChildLoans.callWindows? p d args := rfl

theorem each {xs : List α} {f g : α → σ → Result (ForInStep σ)}
    (eq : ∀ x ∈ xs, ∀ z, f x z = g x z) : forIn xs z f = forIn xs z g :=
  List.forIn'_congr rfl rfl eq

end ViveProofs.Cost.Cache.Reads
