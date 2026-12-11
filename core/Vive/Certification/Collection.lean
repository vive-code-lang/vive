-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Certification

/-- Read rows in order. Projecting their source keys recovers the entire
    input list, including repeated keys. Each returned row satisfies P. -/
@[inline] def collect [Monad m] {origin : β → α} {P : β → Prop}
    (read : (x : α) → m {y // origin y = x ∧ P y}) (xs : List α) :
    m {ys : List β // ys.map origin = xs ∧ ∀ y ∈ ys, P y} :=
  go xs [] rfl (by simp)
where
  @[specialize] go (rest : List α) (acc : List β) (order : acc.reverse.map origin ++ rest = xs)
      (valid : ∀ y ∈ acc, P y) : m {ys : List β // ys.map origin = xs ∧ ∀ y ∈ ys, P y} :=
    match rest with
    | [] => pure ⟨acc.reverse,by simpa using order,by simpa using valid⟩
    | x :: tail => do
      let ⟨y,key,held⟩ ← read x
      go tail (y :: acc) (by simpa [key] using order) (List.forall_mem_cons.mpr ⟨held,valid⟩)

/-- Inventory rows whose evidence is part of the row itself. -/
@[inline] def inventory [Monad m] {origin : β → α}
    (read : (x : α) → m {y // origin y = x}) (xs : List α) :
    m {ys : List β // ys.map origin = xs} := do
  let rows ← collect (origin := origin) (P := fun _ => True) (fun x => do
    let y ← read x
    return ⟨y.val,y.property,True.intro⟩) xs
  return ⟨rows.val,rows.property.1⟩

end Vive.Certification
