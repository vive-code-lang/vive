-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Shape
import Std.Data.HashSet.Lemmas

/-! Reconstruct a word layout from the checked Surface declarations.
Public parameter and record field order, alternative numbering and
primitive domains come from the source environment. The reader descends
through a nominal declaration only once on each path. -/

namespace Vive.Compiler.ValueABI

open Vive.Surface (Ty TypeEnv CheckedFunction)
abbrev Alternatives := List (String × Array Ty)

mutual
  inductive Describes (env : TypeEnv) : Ty → Shape → Prop
    | bool : Describes env (.named "Bool") (.scalar boolean)
    | integer (member : env.domain (.named n) = some d) (ok : representable d) :
        Describes env (.named n) (.scalar d)
    | product (member : env.records[n]? = some fields)
        (pieces : Fields env (fields.toList.map Prod.snd) form) :
        Describes env (.named n) form
    | variant (member : env.sums[n]? = some cases_)
        (pieces : Choices env cases_.toList arms) (tags : arms.count ≤ 2^64) :
        Describes env (.named n) (.variant arms)
    | result (ok : Describes env t a) (err : Describes env u b) :
        Describes env (.result t u) (.variant (.more a (.last b)))

  inductive Fields (env : TypeEnv) : List Ty → Shape → Prop
    | nil : Fields env [] .empty
    | cons (head : Describes env t a) (tail : Fields env ts rest) :
        Fields env (t::ts) (.product a rest)

  inductive Choices (env : TypeEnv) : Alternatives → Arms → Prop
    | last (payload : Fields env ts.toList a) : Choices env [(n,ts)] (.last a)
    | more (payload : Fields env ts.toList a) (next : Choices env rest arms) :
        Choices env ((n,ts)::rest) (.more a arms)
end

theorem Describes.valid (h : Describes env t s) : s.valid := by
  refine Describes.rec (motive_1 := fun _ form _ => form.valid)
    (motive_2 := fun _ form _ => form.valid) (motive_3 := fun _ options _ => options.valid)
    (show representable boolean from by decide) (fun _ ok => ok) (fun _ _ row => row)
    (fun _ _ tags choices => ⟨tags, choices⟩)
    (fun _ _ yes no => ⟨by simp [Arms.count], yes, no⟩) True.intro
    (fun _ _ head tail => ⟨head, tail⟩) (fun _ payload => payload)
    (fun _ _ head tail => ⟨head, tail⟩) h

theorem Fields.valid (h : Fields env ts s) : s.valid := by
  induction ts generalizing s with
  | nil => cases h; trivial
  | cons t ts ih =>
    cases h with | cons h tail => exact ⟨h.valid, ih tail⟩

private abbrev Result := Except String
abbrev Reader (env : TypeEnv) := (t : Ty) → Result {s // Describes env t s}

private def row (read : Reader env) : (ts : List Ty) → Result {s // Fields env ts s}
  | [] => .ok ⟨_, .nil⟩
  | t::ts => do
    let ⟨_, head⟩ ← read t
    let ⟨_, tail⟩ ← row read ts
    return ⟨_, .cons head tail⟩

private def arms (read : Reader env) : (cs : Alternatives) → Result {as // Choices env cs as}
  | [] => .error "no alternatives"
  | [(_,ts)] => do
    let ⟨_, payload⟩ ← row read ts.toList
    return ⟨_, .last payload⟩
  | (_,ts)::rest => do
    let ⟨_, payload⟩ ← row read ts.toList
    let ⟨_, more⟩ ← arms read rest
    return ⟨_, .more payload more⟩

private abbrev Named (env : TypeEnv) := (name : String) → Result {s // Describes env (.named name) s}

private def resolve (named : Named env) : Reader env
  | .result t u => do
    let ⟨_, a⟩ ← resolve named t
    let ⟨_, b⟩ ← resolve named u
    return ⟨_, .result a b⟩
  | .named n => named n
  | t => .error s!"{t.spelling} uses a host or borrowed descriptor"

private def named (env : TypeEnv) (names : Std.HashSet String) (n : String) :
    Result {s // Describes env (.named n) s} := do
  if h : n = "Bool" then
    return ⟨.scalar boolean, by rw [h]; exact .bool⟩
  match h : env.domain (.named n) with
  | some d =>
    if valid : representable d then return ⟨_, .integer h valid⟩
    throw s!"{n} exceeds its word representation"
  | none =>
    if next : n ∈ names then
      let reader := resolve (named env (names.erase n))
      match entry : env.records[n]? with
      | some fields =>
        let ⟨_, pieces⟩ ← row reader (fields.toList.map Prod.snd)
        return ⟨_, .product entry pieces⟩
      | none =>
        match found : env.sums[n]? with
        | some choices =>
          let ⟨ls, pieces⟩ ← arms reader choices.toList
          if tags : ls.count ≤ 2^64 then return ⟨_, .variant found pieces tags⟩
          throw s!"{n}: tag cannot fit in one word"
        | none => throw s!"unknown word layout {n}"
    else throw s!"{n} requires a non-word or recursive layout"
termination_by names.size
decreasing_by
  rw [Std.HashSet.size_erase, if_pos next]
  have used := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, next⟩
  rw [Std.HashSet.isEmpty_eq_size_eq_zero] at used
  simp at used
  omega

def reader (env : TypeEnv) : Reader env :=
  resolve (named env (Std.HashSet.ofList (env.records.keys ++ env.sums.keys)))

def parameterShape (env : TypeEnv) (ps : Array (String × Ty)) :=
  row (reader env) (ps.toList.map Prod.snd)

structure Signature (env : TypeEnv) (fn : CheckedFunction) where
  inputs : Shape
  output : Shape
  parameters : Fields env (fn.params.toList.map Prod.snd) inputs
  result : Describes env fn.result output

def signature (env : TypeEnv) (fn : CheckedFunction) : Result (Signature env fn) := do
  let read := reader env
  let ⟨_, args⟩ ← row read (fn.params.toList.map Prod.snd)
  let ⟨_, out⟩ ← read fn.result
  return ⟨_, _, args, out⟩

end Vive.Compiler.ValueABI
