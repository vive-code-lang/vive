-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! The elaborator reads argument and formal arrays in parallel. Their
    stream traversal visits the pairs of the lexical zip in order. -/

namespace ViveProofs.Inference.Traversal

variable {m : Type → Type} [Monad m]

def sequence (action : α → m Unit) : List α → m Unit
  | [] => pure ()
  | a :: rest => action a >>= fun _ => sequence action rest

theorem list_sequence [LawfulMonad m] (action : α → m Unit) (items : List α) :
    forIn items () (fun a _ => action a >>= fun _ => pure (ForInStep.yield ())) = sequence action items := by
  induction items with
  | nil => rfl
  | cons x xs ih => simp only [List.forIn_cons, bind_assoc, pure_bind, sequence, ih]

theorem forIn_sequence [LawfulMonad m] (action : α → m Unit) (xs : Array α) :
    (do for x in xs do action x) = sequence action xs.toList := by
  change (forIn xs () (fun a _ => action a >>= fun _ => pure (ForInStep.yield ())) >>= fun _ => pure ()) = _
  rw [← Array.forIn_toList, list_sequence]
  simp

private def remaining (s : Subarray α) := (s.array.toList.take s.stop).drop s.start

private theorem remaining_all (ys : Array α) : remaining (toStream ys) = ys.toList := by
  simp [remaining, toStream, Array.toSubarray]

private theorem remaining_end (s : Subarray α) (end_ : Stream.next? s = none) :
    remaining s = [] := by
  have equal : s.start = s.stop := by
    have := s.start_le_stop
    simp [Stream.next?] at end_
    omega
  unfold remaining
  exact List.drop_eq_nil_of_le (by simp [equal, Nat.min_eq_left s.stop_le_array_size])

private theorem remaining_next (s : Subarray α) (next : Stream.next? s = some (y, ys)) :
    remaining s = y :: remaining ys := by
  simp only [Stream.next?] at next
  split at next
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj next)
    unfold remaining
    rw [List.drop_eq_getElem_cons (l := s.array.toList.take s.stop) (by
      have := s.stop_le_array_size
      simp [h, Nat.min_eq_left this])]
    simp
  · cases next

private def step (act : α → β → m Unit) (x : α) (s : Subarray β) : m (ForInStep (Subarray β)) :=
  match Stream.next? s with
  | none => pure (.done s)
  | some (y, rest) => act x y >>= fun _ => pure (.yield rest)

def pairs (act : α → β → m Unit) (xs : Array α) (ys : Array β) : m Unit := do
  for x in xs, y in ys do act x y

theorem pairs_sequence [LawfulMonad m] (act : α → β → m Unit) (xs : Array α) (ys : Array β) :
    pairs act xs ys = sequence (fun p => act p.1 p.2) (xs.toList.zip ys.toList) := by
  have each (items : List α) (s : Subarray β) :
      (forIn items s (step act) >>= fun _ => pure ()) =
        sequence (fun p => act p.1 p.2) (items.zip (remaining s)) := by
    induction items generalizing s with
    | nil => simp [sequence]
    | cons x xs ih =>
      rw [List.forIn_cons]
      cases found : Stream.next? s with
      | none => simp [step, found, remaining_end s found, sequence]
      | some p =>
        obtain ⟨y, rest⟩ := p
        rw [remaining_next s found]
        simp only [step, found, List.zip_cons_cons, sequence, bind_assoc, pure_bind, ih]
  change (forIn xs (toStream ys) (step act) >>= fun _ => pure ()) = _
  rw [← Array.forIn_toList, each, remaining_all]

variable {M : Type u → Type v} [Monad M]

def foldPairsM (act : δ → α → β → M δ) (init : δ) (xs : Array α) (ys : Array β) : M δ := do
  let mut out := init
  for a in xs, b in ys do out ← act out a b
  return out

private def pairStep (act : δ → α → β → M δ) (x : α) (z : MProd (Subarray β) δ) :
    M (ForInStep (MProd (Subarray β) δ)) :=
  match Stream.next? z.1 with
  | none => pure (.done z)
  | some (y, rest) => act z.2 x y >>= fun v => pure PUnit.unit >>= fun _ => pure (.yield ⟨rest, v⟩)

theorem foldPairsM_eq [LawfulMonad M] (act : δ → α → β → M δ) (init : δ) (xs : Array α) (ys : Array β) :
    foldPairsM act init xs ys = (xs.toList.zip ys.toList).foldlM (fun z p => act z p.1 p.2) init := by
  have each (items : List α) (s : Subarray β) (v : δ) :
      (forIn items (MProd.mk s v) (pairStep act) >>= fun p => pure p.2) =
        (items.zip (remaining s)).foldlM (fun z p => act z p.1 p.2) v := by
    induction items generalizing s v with
    | nil => simp
    | cons x xs ih =>
      rw [List.forIn_cons]
      cases found : Stream.next? s with
      | none => simp [pairStep, found, remaining_end s found]
      | some p =>
        obtain ⟨y, rest⟩ := p
        rw [remaining_next s found]
        simp only [pairStep, found, List.zip_cons_cons, List.foldlM_cons, bind_assoc, pure_bind, ih]
  change (forIn xs (MProd.mk (toStream ys) init) (pairStep act) >>= fun p => pure p.2) = _
  rw [← Array.forIn_toList, each, remaining_all]

def foldPairs (act : δ → α → β → δ) (init : δ) (xs : Array α) (ys : Array β) : δ := Id.run do
  let mut out := init
  for a in xs, b in ys do out := act out a b
  return out

theorem foldPairs_eq (act : δ → α → β → δ) (init : δ) (xs : Array α) (ys : Array β) :
    foldPairs act init xs ys = (xs.toList.zip ys.toList).foldl (fun z p => act z p.1 p.2) init := by
  change (foldPairsM (M := Id) act init xs ys).run = _
  rw [foldPairsM_eq]
  simp

end ViveProofs.Inference.Traversal
