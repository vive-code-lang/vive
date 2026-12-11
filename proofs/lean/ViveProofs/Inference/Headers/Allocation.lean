-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Layouts
import ViveProofs.Effects.Generation.Relations

/-! Every successful authored or imported header requests exactly the
    slots of its logical plan, in parameter order followed by the
    return slot. This is a trace of the production allocator. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Sequence)

def StoreOnly (q z : Problem) := z = {q with store := z.store}

theorem StoreOnly.then (h : StoreOnly q z) (k : StoreOnly z u) : StoreOnly q u :=
  k.trans (congrArg (fun y : Problem => {y with store := u.store}) h)

theorem StoreOnly.env (h : StoreOnly q z) : z.env = q.env := by
  have eq := congrArg Problem.env h
  exact eq
theorem StoreOnly.signatures (h : StoreOnly q z) : z.signatures = q.signatures := by
  have eq := congrArg Problem.signatures h
  exact eq

private theorem fresh_ok (h : Reads (fresh ty) q i z) : q.store.fresh ty = (i, z.store) ∧ StoreOnly q z := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem lift_ok {step : Except String α} (h : Reads (liftM step : Solve α) q a z) :
    step = .ok a ∧ z = q := by
  cases step <;> cases h
  exact ⟨rfl, rfl⟩

theorem checkedResult_ok {w : Work} (h : w.checkedResult env path = .ok out) :
    out = sourceResult env w := by
  unfold Work.checkedResult Work.checkResultName at h
  unfold sourceResult
  cases e : w.function.result <;> simp only [e] at h ⊢
  · cases f : env.signatures[w.decl.name.text]? <;> simp only [f, Option.map_some, Option.map_none] at h ⊢
    · repeat' first | (cases h <;> rfl) | split at h
    · cases h; rfl
  · repeat' first | (cases h <;> rfl) | split at h

theorem addParameter_ok {w : Work} (h : Reads (w.addParameter env native acc p) q next z) :
    ∃ i, q.store.fresh (sourceParameter env p).2.1 = (i, z.store) ∧
      next.1 = acc.1.push (p.name, i, p.mode) ∧ next.2 = acc.2.insert p.name.text ∧ StoreOnly q z := by
  unfold Work.addParameter at h
  obtain ⟨params, seen⟩ := acc
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, _, ok, h⟩ := (reads_bind ..).mp h
    cases ok
    obtain ⟨_, _, get, run⟩ := (reads_bind ..).mp h
    cases get
    obtain ⟨_, _, check, step⟩ := (reads_bind ..).mp run
    cases (lift_ok check).2
    obtain ⟨i, _, slot, result⟩ := (reads_bind ..).mp step
    cases result
    exact ⟨i, (fresh_ok slot).1, rfl, rfl, (fresh_ok slot).2⟩

private theorem fold_params {w : Work} {xs : List ParamDecl} (h : Reads (xs.foldlM (w.addParameter env native) acc) q end_ z) :
    ∃ slots, end_.1.toList = acc.1.toList ++ slots ∧
      Chosen q.store (xs.map (sourceParameter env)) slots z.store ∧ StoreOnly q z := by
  induction xs generalizing acc q with
  | nil => cases h; exact ⟨[], by simp, .nil, rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons, reads_bind] at h
    obtain ⟨next, u, head, tail⟩ := h
    obtain ⟨i, slot, args, _, state⟩ := addParameter_ok head
    obtain ⟨more, appended, alloc, kept⟩ := ih tail
    refine ⟨(x.name, i, x.mode) :: more, by simp [appended, args, List.append_assoc], ?_, state.then kept⟩
    exact .cons slot alloc

theorem formals_ok (h : Reads (Elaboration.formals w) q sig z) :
    Assigned q.store (source q.env w) sig z.store ∧ StoreOnly q z := by
  unfold Elaboration.formals at h
  obtain ⟨_, _, get, h⟩ := (reads_bind ..).mp h
  cases get
  obtain ⟨⟨params, _⟩, state, body, h⟩ := (reads_bind ..).mp h
  rw [← Array.foldlM_toList] at body
  obtain ⟨slots, eq, picked, grows⟩ := fold_params body
  have same : params.toList = slots := eq
  rw [← same] at picked
  obtain ⟨_, _, res, rest⟩ := (reads_bind ..).mp h
  obtain ⟨yes, rfl⟩ := lift_ok res
  cases checkedResult_ok yes
  obtain ⟨v, _, fresh_, done_⟩ := (reads_bind ..).mp rest
  cases done_
  exact ⟨⟨_, picked, (fresh_ok fresh_).1⟩, grows.then (fresh_ok fresh_).2⟩

private def load (f : FunctionType) (p : (String × Ty) × Nat) : Solve Formal := do
  let ((name, ty), i) := p
  return ((Site.atPosition 1 1).token name, ← fresh (some ty), f.modes[i]?.getD .value)

private theorem imported_params (h : Sequence (load f) xs q ps z) :
    Chosen q.store (xs.map (importedParameter f)) ps z.store ∧ StoreOnly q z := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons head _ ih =>
    unfold load at head
    dsimp only at head
    obtain ⟨i, _, ok, done_⟩ := (reads_bind ..).mp head
    cases done_
    exact ⟨.cons (fresh_ok ok).1 ih.1, (fresh_ok ok).2.then ih.2⟩

theorem importedFormals_ok (h : Reads (importedFormals f) q sig z) :
    Assigned q.store (imported f) sig z.store ∧ StoreOnly q z := by
  unfold importedFormals at h
  obtain ⟨params, state, args, tail⟩ := (reads_bind ..).mp h
  obtain ⟨slots, same⟩ := imported_params (Sequence.array args)
  obtain ⟨i, _, result, done_⟩ := (reads_bind ..).mp tail
  cases done_
  exact ⟨⟨_, slots, (fresh_ok result).1⟩, same.then (fresh_ok result).2⟩

end ViveProofs.Inference.Headers
