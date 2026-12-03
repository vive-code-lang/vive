-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Instances
import ViveProofs.Inference.Headers.Principal

/-! Finalization records the known type of every formal in source order.
    The result sits after the parameters in the source address space.
    Later successful finalizations preserve these observations. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Sequence finish_row)

abbrev Formal := Token × Var × ParamMode
abbrev Typed := String × Ty

inductive Parameters (s : Store) : List Formal → List Typed → Prop where
  | nil : Parameters s [] []
  | cons (value : (s.typeOf v).1 = some ty) (others : Parameters s ps ts) :
      Parameters s ((token, v, mode) :: ps) ((token.text, ty) :: ts)

theorem Parameters.grow (h : Parameters s ps ts) (later : Retains s t) : Parameters t ps ts := by
  induction h with
  | nil => exact .nil
  | cons known _ ih => exact .cons (later.known known) ih

def query (s : Store) (i : Var) := (s.typeOf i).1

theorem Parameters.values (h : Parameters s ps ts) :
    (Headers.vars ps).map (query s) = ts.map (fun p => some p.2) := by
  induction h with
  | nil => rfl
  | cons known _ ih =>
    simp only [Headers.vars, List.map_cons, query, known]
    exact congrArg (List.cons _) ih

theorem Parameters.names (h : Parameters s ps ts) : ps.map (·.1.text) = ts.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem Parameters.size {xs : Array Formal} {ys : Array Typed} (h : Parameters s xs.toList ys.toList) :
    xs.size = ys.size := by
  simpa using congrArg List.length h.names

theorem Parameters.slot {xs : Array Formal} {ys : Array Typed} (h : Parameters s xs.toList ys.toList)
    (i : Nat) (b : i < xs.size) : (s.typeOf xs[i].2.1).1 = ys[i]?.map Prod.snd := by
  have shape := h.size
  have e := congrArg (fun ts : List (Option Ty) => ts[i]?) h.values
  simpa [Headers.vars, query, b, ← shape] using e

private def takeParam (item : Formal) : Solve Typed := do
  let (token, v, _) := item
  let ty ← known token.toSite v "unresolved private parameter contract; add an annotation"
  return (token.text, ty)

private theorem params_end (reads : Sequence takeParam ps q ts z) : Progress q z ∧ Parameters z.store ps ts := by
  induction reads with
  | nil => exact ⟨.refl _, .nil⟩
  | cons head _ ih =>
    unfold takeParam at head
    dsimp only at head
    obtain ⟨_, _, known_, done_⟩ := (reads_bind ..).mp head
    cases done_
    have full := ((known_keeps ..).success known_).then ih.1
    exact ⟨full, .cons (full.known (known_value known_)) ih.2⟩

private theorem finish_params (ok : Reads (Elaboration.finish row) q f z) :
    Parameters z.store (signature q row.work).params.toList f.params.toList := by
  unfold Elaboration.finish at ok
  obtain ⟨_, _, path, tail⟩ := (reads_bind ..).mp ok
  cases path
  obtain ⟨_, _, get, rest⟩ := (reads_bind ..).mp tail
  cases get
  obtain ⟨_, _, _, rest⟩ := (reads_bind ..).mp rest
  obtain ⟨_, _, _, rest⟩ := (reads_bind ..).mp rest
  obtain ⟨ps, u, params, rest⟩ := (reads_bind ..).mp rest
  have values := (params_end (Sequence.array params)).2
  have k := (Preserving.success (by retains_types) rest).store
  have result := values.grow k
  suffices f.params = ps by rw [this]; exact result
  repeat' first
    | (rw [ViveProofs.Parser.reads_pure] at rest; rw [← rest.1])
    | (rw [reads_bind] at rest; obtain ⟨_, _, _, rest⟩ := rest)
    | split at rest

def header (q : Problem) (f : CheckedFunction) := q.signatures.get! f.decl.name.text

structure Recorded (q : Problem) (f : CheckedFunction) : Prop where
  params : Parameters q.store (header q f).params.toList f.params.toList
  result : (q.store.typeOf (header q f).result).1 = some f.result

theorem Recorded.grow (h : Recorded q f) (later : Progress q z) : Recorded z f := by
  have sig : header z f = header q f := by unfold header; rw [later.signatures]
  exact ⟨by rw [sig]; exact h.params.grow later.store, by rw [sig]; exact later.known h.result⟩

theorem finish_recorded (ok : Reads (Elaboration.finish row) q f z) : Recorded z f := by
  have decl := (finish_row ok).decl
  have sig : header z f = signature q row.work := by
    unfold header signature
    rw [decl, ((finish_keeps _).success ok).signatures]
  exact ⟨by rw [sig]; exact finish_params ok, by rw [sig]; exact finish_slot ok⟩

theorem emit_recorded (ok : Reads (Instances.emit plan ts row) q f z) : Recorded z f := by
  unfold Instances.emit at ok
  obtain ⟨_, _, emit, ret⟩ := (reads_bind ..).mp ok
  cases ret
  have h := finish_recorded emit
  exact ⟨h.params, h.result⟩

def positions (f : CheckedFunction) := f.params.toList.map Prod.snd ++ [f.result]

theorem Recorded.positions (h : Recorded q f) :
    (Headers.refs (header q f)).map (query q.store) = (Persistence.positions f).map some := by
  simp only [Headers.refs, Persistence.positions, List.map_append, h.params.values, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, query, h.result]

private theorem header_name (hit : q.signatures[f.decl.name.text]? = some sig) : header q f = sig := by
  unfold header
  rw [Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_getD_default,
    Std.HashMap.getD_eq_getD_getElem?, hit]
  rfl

theorem Recorded.atPosition (h : Recorded q f) (i : Nat) (typed : Headers.readPosition q (f.decl.name.text, i) = some ty) :
    (Persistence.positions f)[i]? = some ty := by
  obtain ⟨v, ref, value⟩ := Option.bind_eq_some.mp typed
  obtain ⟨sig, hit, var⟩ := Option.bind_eq_some.mp ref
  have eq := h.positions
  rw [header_name hit] at eq
  have found := congrArg (fun xs : List (Option Ty) => xs[i]?) eq
  simp only [List.getElem?_map, var, Option.map_some, query, value] at found
  cases t : (Persistence.positions f)[i]? <;> simp_all [query]

theorem Across.position (h : Across q z) (source : Original pos.1)
    (known : Headers.readPosition q pos = some ty) : Headers.readPosition z pos = some ty := by
  obtain ⟨i, hit, read⟩ := Option.bind_eq_some.mp known
  have eq : Headers.reference z pos = Headers.reference q pos := by
    unfold Headers.reference
    rw [h.source _ source]
  exact Option.bind_eq_some.mpr ⟨i, eq.trans hit, h.store.known read⟩

end ViveProofs.Inference.Persistence
