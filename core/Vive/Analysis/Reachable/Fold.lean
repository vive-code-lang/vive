-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic

/-! Reachability with a failing transfer. A successful traversal is the least closed set. -/
namespace Vive.Analysis.Reachable

/-- A successful worklist traversal, including discovery order. -/
inductive Scan {α : Type} [BEq α] (callees : α → Except String (List α)) :
    List α → List α → List α → Prop where
  | finish : Scan callees [] seen seen.reverse
  | skip (known : seen.contains current = true) (rest : Scan callees pending seen found) :
      Scan callees (current :: pending) seen found
  | visit (fresh : seen.contains current = false) (called : callees current = .ok children)
      (rest : Scan callees (children ++ pending) (current :: seen) found) :
      Scan callees (current :: pending) seen found

/-- A failed traversal records distinct inspection order through the first
    refused transfer. Repeated contexts are skipped by the same membership
    test as a successful scan. -/
inductive Refusal {α : Type} [BEq α] (next : α → Except String (List α)) :
    List α → List α → List α → α → String → Prop
  | stop (fresh : seen.contains x = false) (why : next x = .error message) :
      Refusal next (x::pending) seen (x::seen).reverse x message
  | skip (known : seen.contains x = true) (tail : Refusal next pending seen tried culprit message) :
      Refusal next (x::pending) seen tried culprit message
  | visit (fresh : seen.contains x = false) (called : next x = .ok children)
      (tail : Refusal next (children ++ pending) (x :: seen) tried culprit message) :
      Refusal next (x::pending) seen tried culprit message

/-- A finite path from a root along the actual selected calls. It may revisit a procedure. -/
inductive Reach {α : Type} (roots : List α) (callees : α → Except String (List α)) :
    α → Prop where
  | root (member : current ∈ roots) : Reach roots callees current
  | step (before : Reach roots callees current) (called : callees current = .ok children)
      (member : child ∈ children) : Reach roots callees child

variable {α β σ : Type} [BEq α] [Hashable α]

/-- The visited facts and the value assembled in discovery order. -/
structure Collected (α σ : Type) [BEq α] [Hashable α] where
  members : Std.HashSet α
  value : σ

namespace Fold

@[specialize inspect add] def walk (inspect : α → β) (callees : β → Except String (List α))
    (add : σ → β → σ) (pending : List α) (seen : Std.HashSet α) (value : σ) :
    Option (Except String (Collected α σ)) :=
  match pending with
  | [] => some (.ok ⟨seen,value⟩)
  | current :: pending =>
    if seen.contains current then walk inspect callees add pending seen value
    else
      let row := inspect current
      match callees row with
      | .error message => some (.error message)
      | .ok children => walk inspect callees add (children ++ pending) (seen.insert current) (add value row)
partial_fixpoint

end Fold

/-- Inspect a fact once, using that row both to schedule children and to extend the result. -/
@[inline] def foldFromRoots (roots : List α) (inspect : α → β) (callees : β → Except String (List α))
    (add : σ → β → σ) (start : σ) : Except String (Collected α σ) :=
  (Fold.walk inspect callees add roots {} start).getD (.error "")

/-- Follow each distinct fact in source order, returning the first refused transfer. -/
def reachableFromRoots [LawfulBEq α] (roots : List α) (callees : α → Except String (List α)) : Except String (List α) := do
  let found ← foldFromRoots roots id callees (fun l a => a :: l) []
  return found.value.reverse

/-- Check additional roots when all successors of earlier facts are already known. -/
@[inline] def extendFromRoots (roots : List α) (callees : α → Except String (List α))
    (seen : Std.HashSet α) : Except String (Std.HashSet α) := do
  let out ← (Fold.walk id callees (fun _ _ => ()) roots seen ()).getD (.error "")
  return out.members

/-- Stop at the first refused transfer or rejected node. Keep only the
    membership index needed to break cycles. -/
def allFromRoots (roots : List α) (callees : α → Except String (List α)) (accepts : α → Bool) : Bool :=
  (foldFromRoots roots id (fun x => if accepts x then callees x else .error "")
    (fun _ _ => ()) ()).isOk

/-- Append zero or more observations per node in discovery order. The
    outgoing edges and observations use the same inspected row. -/
@[inline] def collectFromRoots (roots : List α) (inspect : α → β) (next : β → Except String (List α))
    (emit : β → List γ) : Except String (List γ) := do
  let out ← foldFromRoots roots inspect next (fun xs row => (emit row).reverseAux xs) []
  return out.value.reverse

end Vive.Analysis.Reachable
