-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis.Indexed

section
variable {β : Type u} {m : Type u → Type v} [Monad m]

/-- Indexed traversal has the same order and effects as reading index pairs. -/
theorem mapIdxM_list [LawfulMonad m] (xs : List γ) (f : Nat → γ → m β) :
    xs.mapIdxM f = xs.zipIdx.mapM fun (x,i) => f i x := by
  let visit := fun (p : γ × Nat) => f p.2 p.1
  have step (ys : List γ) (acc : Array β) :
      List.mapIdxM.go f ys acc = (do
        let tail ← (ys.zipIdx acc.size).mapM visit
        return acc.toList ++ tail) := by
    induction ys generalizing acc with
    | nil => simp [List.mapIdxM.go]
    | cons x ys ih => simp [List.mapIdxM.go,ih,List.zipIdx_cons,List.mapM_cons,bind_assoc,visit]
  simp [List.mapIdxM,step,visit]

theorem mapIdxM_array [LawfulMonad m] (xs : Array γ) (f : Nat → γ → m β) :
    xs.mapIdxM f = xs.zipIdx.mapM fun (x,i) => f i x := by
  rcases xs with ⟨xs⟩
  rw [List.mapIdxM_toArray,Array.zipIdx_toArray,List.mapM_toArray,mapIdxM_list]

end

variable {α : Type a} {β : Type b} {σ : Type u} {m : Type u → Type v} [Monad m]

/-- Visit paired inputs and formals in order, stopping at the shorter list. -/
abbrev foldPairsM [LawfulMonad m] (xs : List α) (ys : List β) (init : σ)
    (f : σ → Nat → α → β → m σ) : m σ :=
  forIn (xs.zip ys).zipIdx init fun ((x,y),i) st => do return .yield (← f st i x y)

theorem foldPairsM_unindexed [LawfulMonad m] (xs : List α) (ys : List β) (start : σ) (f : σ → α → β → m σ) :
    foldPairsM xs ys start (fun st _ => f st) =
      forIn (xs.zip ys) start (fun (x,y) st => do return .yield (← f st x y)) := by
  let step (p : α × β) (st : σ) : m (ForInStep σ) := do return .yield (← f st p.1 p.2)
  change forIn (xs.zip ys).zipIdx start (fun p st => step p.1 st) = forIn (xs.zip ys) start step
  rw [←List.forIn_map,List.zipIdx_map_fst]

@[specialize] private def pairs (f : σ → Nat → α → β → m σ) :
    List α → List β → Nat → σ → m σ
  | x :: xs, y :: ys, i, acc => do pairs f xs ys (i+1) (← f acc i x y)
  | _,_,_,acc => pure acc

private theorem pairs_eq [LawfulMonad m] (f : σ → Nat → α → β → m σ) (xs : List α) (ys : List β) (i : Nat) (a : σ) :
    pairs f xs ys i a = forIn ((xs.zip ys).zipIdx i) a (fun ((x,y),j) st => do return .yield (← f st j x y)) := by
  induction xs generalizing ys i a with
  | nil => simp [pairs]
  | cons x xs ih =>
    cases ys <;> simp [pairs,ih]

@[inline] private def pairsDirect [LawfulMonad m] (xs : List α) (ys : List β) (init : σ) (f : σ → Nat → α → β → m σ) :=
  pairs f xs ys 0 init

@[csimp] private theorem foldPairsM_eq : @foldPairsM = @pairsDirect := by
  funext α β σ m _ _ xs ys init f
  exact (pairs_eq f xs ys 0 init).symm

/-- Collect a result for each paired input and formal. -/
abbrev mapPairsM [LawfulMonad m] (xs : List α) (ys : List β) (f : Nat → α → β → m σ) : m (List σ) :=
  (xs.zip ys).zipIdx.mapM fun ((x,y),pos) => f pos x y

theorem mapPairsM_unindexed [LawfulMonad m] (xs : List α) (ys : List β) (f : α → β → m σ) :
    mapPairsM xs ys (fun _ => f) = (xs.zip ys).mapM fun (x,y) => f x y := by
  have fold := foldPairsM_unindexed xs ys [] (fun acc x y => do return (← f x y) :: acc)
  simpa [foldPairsM,mapPairsM,List.mapM_eq_reverse_foldlM_cons] using congrArg (Functor.map List.reverse) fold

@[inline] private def mapPairsDirect [LawfulMonad m] (xs : List α) (ys : List β)
    (f : Nat → α → β → m σ) : m (List σ) := do
  return (← pairs (fun out i x y => do return (← f i x y) :: out) xs ys 0 []).reverse

@[csimp] private theorem mapPairsM_eq : @mapPairsM = @mapPairsDirect := by
  funext α β σ m _ _ xs ys f
  simp [mapPairsM,mapPairsDirect,pairs_eq,List.mapM_eq_reverse_foldlM_cons]

/- Lean 4.19 compiles List.zip before its stack-safe zipWith.
   Share the same ordered traversal for all paired frames. -/
private def paired {α : Type u} {β : Type v} (xs : List α) (ys : List β) : List (α × β) :=
  mapPairsM (m := Id) xs ys fun _ x y => pure (x,y)

@[csimp] private theorem zip_eq : @List.zip = @paired := by
  funext α β xs ys
  rw [paired,mapPairsM_unindexed]
  simp

end Vive.Analysis.Indexed
