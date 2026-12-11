-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Annotation

/-! A typed result references an existing formal. Its type resolves to
    the formal type. An explicit loan origin must equal the formal's
    origin, including its shape and names. An omitted origin inherits
    that declaration (VC-003/005). -/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.Source (Exit)
open Vive.Frontend.Header (Resolve liveOnExit exitSlot annotation)
open CoreSyntax.Header (bind_iff)

def ResultToken (token name : String) (kind : Option String) : Prop :=
  Text.Delimited ':' token.toList (name :: kind.toList)

theorem exitSlot_iff : exitSlot token = .ok (name,kind) ↔ ResultToken token name kind := by
  unfold exitSlot ResultToken Vive.Source.splitFields
  rw [← Text.splitOn_iff]
  change _ ↔ token.splitOn ":" = _
  generalize token.splitOn ":" = parts
  cases kind <;> split <;> simp_all [pure, Except.pure, throw, Option.toList]

def Declared (resolve : Resolve) (params : List String) (exit : Exit) (token text : String) (arg : Slot) : Prop :=
  ¬ (token ∈ exit.fields ∧ arg.ty.isHostBorrow = true) ∧
  ∃ spelling origins, Annotation text spelling origins ∧ resolve params spelling = .ok arg.ty ∧
    (origins = none ∨ arg.origins = origins)

def Occupied (resolve : Resolve) (params : List String) (exit : Exit) (token : String)
    (kind : Option String) (arg : Slot) (live : Bool) : Prop :=
  match kind with
  | none => live = true
  | some type => if type = "vacant" then live = false
                 else live = true ∧ Declared resolve params exit token type arg

theorem liveOnExit_iff : liveOnExit resolve params exit token name kind arg = .ok live ↔
    Occupied resolve params exit token kind arg live := by
  cases kind with
  | none => simp [liveOnExit, Occupied, pure, Except.pure, bind, Except.bind, eq_comm]
  | some type =>
    by_cases vacant : type = "vacant"
    · simp [liveOnExit, Occupied, vacant, pure, Except.pure, eq_comm]
    simp only [Occupied, if_neg vacant, Declared, ← annotation_iff (name := name)]
    rw [and_comm (a := token ∈ exit.fields)]
    cases ann : annotation name type with
    | error e => simp [liveOnExit, vacant, ann, bind, Except.bind, pure, Except.pure]
    | ok pair =>
      obtain ⟨raw,origin⟩ := pair
      cases resolved : resolve params raw with
      | error e => simp [liveOnExit, vacant, ann, resolved, bind, Except.bind, pure, Except.pure]
      | ok ty =>
        by_cases same : ty = arg.ty
        · subst ty
          by_cases external : arg.ty.isHostBorrow = true ∧ token ∈ exit.fields
          · simp [liveOnExit, vacant, ann, resolved, external, bind, Except.bind, pure, Except.pure, throw]
          · cases origin with
            | none =>
              simp [liveOnExit, vacant, ann, resolved, external, bind, Except.bind, pure, Except.pure, and_assoc]
            | some o =>
              by_cases valid : arg.origins = some o <;>
                simp [liveOnExit, vacant, ann, resolved, external, valid, bind, Except.bind, pure, Except.pure, throw, and_assoc]
        · by_cases external : ty.isHostBorrow = true ∧ token ∈ exit.fields <;>
            simp [liveOnExit, vacant, ann, resolved, external, same, bind, Except.bind, pure, Except.pure, throw]

end ViveProofs.CoreSyntax.Resolved
