-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis.Indexed

variable {α β σ : Type u} {m : Type u → Type v} [Monad m]

/-- Read array elements in order. A failed read returns before visiting the rest. -/
abbrev mapArrayM [LawfulMonad m] (items : Array α) (f : Nat → α → m β) : m (List β) :=
  items.toList.zipIdx.mapM fun (x,i) => f i x

@[inline] private def collect (f : Nat → α → m β) (acc : Array β) (x : α) : m (Array β) := do
  return acc.push (← f acc.size x)

private theorem collect_eq [LawfulMonad m] (xs : List α) (f : Nat → α → m β) (acc : Array β) :
    (do return (← xs.foldlM (collect f) acc).toList) =
      (do return acc.toList ++ (← (xs.zipIdx acc.size).mapM fun (x,i) => f i x)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons,collect,List.zipIdx_cons,List.mapM_cons,bind_assoc,pure_bind]
    congr 1
    funext y
    rw [ih]
    simp [List.append_assoc]

@[inline] private def mapDirect [LawfulMonad m] (items : Array α) (f : Nat → α → m β) : m (List β) := do
  return (← items.foldlM (collect f) #[]).toList

@[csimp] private theorem mapArrayM_eq : @mapArrayM.{u,v} = @mapDirect.{u,v} := by
  funext α β m _ _ xs f
  unfold mapDirect
  rw [←Array.foldlM_toList,collect_eq]
  simp [mapArrayM]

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

@[csimp] private theorem foldPairsM_eq : @foldPairsM.{u,v} = @pairsDirect.{u,v} := by
  funext α β σ m _ _ xs ys init f
  exact (pairs_eq f xs ys 0 init).symm

/-- Collect a result for each paired input and formal. -/
abbrev mapPairsM [LawfulMonad m] (xs : List α) (ys : List β) (f : Nat → α → β → m σ) : m (List σ) :=
  (xs.zip ys).zipIdx.mapM fun ((x,y),pos) => f pos x y

@[inline] private def mapPairsDirect [LawfulMonad m] (xs : List α) (ys : List β)
    (f : Nat → α → β → m σ) : m (List σ) := do
  return (← pairs (fun out i x y => do return (← f i x y) :: out) xs ys 0 []).reverse

@[csimp] private theorem mapPairsM_eq : @mapPairsM.{u,v} = @mapPairsDirect.{u,v} := by
  funext α β σ m _ _ xs ys f
  have loop (xs : List α) (ys : List β) (i : Nat) (out : List σ) :
      (do return (← pairs (fun acc j x y => do return (← f j x y) :: acc) xs ys i out).reverse) =
        (do return out.reverse ++ (← ((xs.zip ys).zipIdx i).mapM fun ((x,y),j) => f j x y)) := by
    induction xs generalizing ys i out with
    | nil => simp [pairs]
    | cons x xs ih =>
      cases ys with
      | nil => simp [pairs]
      | cons y ys =>
        simp only [pairs,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,bind_assoc,pure_bind]
        congr 1
        funext v
        rw [ih]
        simp [List.append_assoc]
  rw [mapPairsDirect,loop]
  simp [mapPairsM]

end Vive.Analysis.Indexed
