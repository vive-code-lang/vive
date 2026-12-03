-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Collect
import ViveProofs.Signatures.Projection

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

def checkCore (m : Interface) (e : Option String) : Except String Unit :=
  match e with
  | none => .ok ()
  | some n => m.core.toList.foldlM (fun _ x => checkPhysical m n x.1) ()

def LogicalSelection (m : Interface) (entry : Option String) : Prop :=
  ∀ k symbol, m.core[k]? = some symbol → entry = some (qualified m k) → ¬ Physical m k

private theorem checks (f : α → Except String Unit) (xs : List α) :
    xs.foldlM (fun _ a => f a) () = .ok () ↔ ∀ a ∈ xs, f a = .ok () := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons a xs ih =>
    rw [List.foldlM_cons]
    cases h : f a with
    | ok u => cases u; simpa [bind, Except.bind, h] using ih
    | error e => simp [bind, Except.bind, h]

private theorem check_iff : checkCore m e = .ok () ↔ LogicalSelection m e := by
  cases e with
  | none => simp [checkCore,LogicalSelection]
  | some name =>
    simp [checkCore, LogicalSelection, checks, checkPhysical_iff, Std.HashMap.mem_toList_iff_getElem?_eq_some]

def member (m : Interface) (entry : Option String) (p : String × Member) :=
  memberInfo? m entry p.1 p.2

def numeric (m : Interface) (p : String × SourceScheme) :=
  some <$> schemeInfo m p.2

private theorem collect_member (m : Interface) (e : Option String) :
    collect (member m e) = (fun prior p => do
      match ← memberInfo? m e p.1 p.2 with
      | some info => return prior.push info
      | none => return prior) := by
  funext a p
  unfold collect member
  cases memberInfo? m e p.1 p.2 with
  | error => rfl
  | ok v => cases v <;> rfl

private theorem collect_numeric (m : Interface) :
    collect (numeric m) = (fun prior p => do return prior.push (← schemeInfo m p.2)) := by
  funext a p
  unfold collect numeric
  cases schemeInfo m p.2 <;> rfl

theorem append_eq (same : m.package = identity) :
    appendSignatures identity e prior m = (do
      checkCore m e
      let members ← m.members.toList.foldlM (collect (member m e)) prior
      m.schemes.toList.foldlM (collect (numeric m)) members) := by
  rw [collect_member, collect_numeric]
  cases e <;> simp only [appendSignatures, same, beq_self_eq_true, ↓reduceIte, pure_bind,
    Std.HashMap.foldM_eq_foldlM_toList, checkCore, member, collect] <;> rfl

def Inventory (m : Interface) (entry : Option String) (rows : List SignatureInfo) : Prop :=
  LogicalSelection m entry ∧ ∃ ordinary schemes,
    Gathers (member m entry) m.members.toList ordinary ∧ Gathers (numeric m) m.schemes.toList schemes ∧
    rows = ordinary ++ schemes

theorem append_iff (same : m.package = identity) :
    appendSignatures identity e prior m = .ok out ↔
      ∃ rows, Inventory m e rows ∧ out.toList = prior.toList ++ rows := by
  rw [append_eq same]
  constructor
  · intro h
    obtain ⟨_,check,ok⟩ := Vive.Core.Result.bind_ok h
    obtain ⟨stage,left,right⟩ := Vive.Core.Result.bind_ok ok
    obtain ⟨a,mem,ha⟩ := (collect_iff ..).mp left
    obtain ⟨b,num,hb⟩ := (collect_iff ..).mp right
    exact ⟨_,⟨check_iff.mp check, a,b,mem,num,rfl⟩,by simp [hb,ha]⟩
  · rintro ⟨_,⟨legal,a,b,mem,num,rfl⟩,eq⟩
    let stage := (prior.toList ++ a).toArray
    have left := (collect_iff (member m e) m.members.toList prior stage).mpr ⟨a,mem,rfl⟩
    have right := (collect_iff (numeric m) m.schemes.toList stage out).mpr ⟨b,num,by simpa [stage] using eq⟩
    rw [check_iff.mpr legal, left]
    exact right

theorem outside (different : m.package ≠ identity) : appendSignatures identity e prior m = .ok prior := by
  simp [appendSignatures, different, pure, Except.pure]

private theorem numeric_iff : numeric m (key,s) = .ok (some row) ↔ scheme m s row := by
  rw [← scheme_iff]
  unfold numeric
  cases schemeInfo m s <;> simp [Functor.map, Except.map]

theorem Inventory.mem (h : Inventory m e rows) : row ∈ rows ↔ Published m row := by
  obtain ⟨_,xs,ys,members,schemes,rfl⟩ := h
  rw [List.mem_append, members.mem, schemes.mem]
  constructor
  · rintro (⟨⟨name,f⟩,member,read⟩ | ⟨⟨name,s⟩,member,read⟩)
    · obtain ⟨pub,eq⟩ := member_iff.mp read
      exact .member (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member) pub eq
    · exact .numeric (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member) (numeric_iff.mp read)
  · intro v
    cases v with
    | member hit pub eq => exact .inl ⟨_, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit, member_iff.mpr ⟨pub,eq⟩⟩
    | numeric hit desc => exact .inr ⟨_, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit, numeric_iff.mpr desc⟩

end ViveProofs.Signatures
