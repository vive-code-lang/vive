-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Json.Decode
import Lean.Elab.Tactic

namespace ViveProofs.Packages.Codec
open Lean (Json ToJson FromJson toJson fromJson?)

/-- Reversibility of structured transport. Optional payloads need
    a distinct representation from the absence marker. -/
class Roundtrip (α : Type) [ToJson α] [FromJson α] : Prop where
  restored (x : α) : fromJson? (toJson x) = .ok x

class Payload (α : Type) [ToJson α] : Prop where
  present (x : α) : toJson x ≠ Json.null

instance : Roundtrip String := ⟨fun _ => rfl⟩
instance : Roundtrip Nat := ⟨fun _ => rfl⟩
instance : Roundtrip Bool := ⟨fun _ => rfl⟩
instance : Roundtrip Int := ⟨fun _ => rfl⟩
instance : Payload String := ⟨fun _ h => by cases h⟩
instance : Payload Nat := ⟨fun _ h => by cases h⟩
instance : Payload Bool := ⟨fun _ h => by cases h⟩
instance : Payload Int := ⟨fun _ h => by cases h⟩

variable {α β : Type} [ToJson α] [ToJson β]

instance : Payload (Array α) := ⟨fun _ h => by cases h⟩
instance : Payload (List α) := ⟨fun _ h => by cases h⟩
instance : Payload (α × β) := ⟨fun _ h => by cases h⟩

variable [FromJson α] [FromJson β]

instance [Roundtrip α] : Roundtrip (Array α) := ⟨ViveProofs.Json.array toJson fromJson? Roundtrip.restored⟩

instance [Roundtrip α] : Roundtrip (List α) where
  restored xs := by
    change (fromJson? (toJson xs.toArray)).map Array.toList = .ok xs
    rw [Roundtrip.restored]; rfl

instance [Roundtrip α] [Roundtrip β] : Roundtrip (α × β) where
  restored x := by
    obtain ⟨a,b⟩ := x
    change (do
      let ⟨x⟩ : ULift.{0} α := ← (fromJson? (toJson a)).map ULift.up
      let ⟨y⟩ : ULift.{0} β := ← (fromJson? (toJson b)).map ULift.up
      return (x,y)) = .ok (a,b)
    rw [Roundtrip.restored,Roundtrip.restored]; rfl

instance [Roundtrip α] [Payload α] : Roundtrip (Option α) where
  restored x := by
    cases x
    · rfl
    rename_i a
    have get (j : Json) (real_ : j ≠ .null) : fromJson? (α := Option α) j = (fromJson? j).map some := by
      cases j <;> first | contradiction | rfl
    change fromJson? (α := Option α) (toJson a) = _
    rw [get _ (Payload.present a),Roundtrip.restored]; rfl

theorem read_optional [Roundtrip α] [Payload α] (x : α) :
    fromJson? (α := Option α) (toJson x) = .ok (some x) := by
  have restored := Roundtrip.restored (some x)
  exact restored

omit [ToJson α] in
theorem field (xs : List (String×Json)) (key : String) :
    (Json.mkObj xs).getObjValAs? α key = fromJson? ((xs.reverse.lookup key).getD Json.null) := by
  unfold Json.getObjValAs? Json.getObjValD
  rw [show ((Json.mkObj xs).getObjVal? key).toOption = xs.reverse.lookup key from ViveProofs.Json.get xs key]

/- Expose a derived writer and reader together so field lookup can
    simplify before reducing the individual payload codecs. -/
open Lean Meta Elab Tactic Conv in
elab "unpack_fields" : conv => withMainContext do
  let .app reader (.app writer value) ← getLhs | throwError "expected reading a serialized value"
  let input := (mkApp (← whnf writer) value).headBeta
  changeLhs ((mkApp (← whnf reader) input).headBeta)

macro "restore_fields" : tactic =>
  `(tactic| ((conv => lhs; unpack_fields); simp [field,Roundtrip.restored,read_optional,List.lookup_cons,Except.mapError,Except.bind,bind,pure,Except.pure]))

open Lean Meta Elab Tactic Conv in
elab "unpack_reader" : conv => withMainContext do
  let .app reader input ← getLhs | throwError "expected an archive reader"
  changeLhs ((mkApp (← whnf reader) input).headBeta)

/- For a large record, compute the literal key in each generated lookup
   before simplifying the field's own reader. `field` justifies the
   reduction directly from the writer without expanding its whole
   object at every continuation. -/
open Lean Meta in
simproc_decl project (Json.getObjValAs? (toJson _) _ _) := fun e => withTransparency .default do
  let_expr Json.getObjValAs? input ty reader key := e | return .continue
  let writer := (mkApp (← whnf input.appFn!) input.appArg!).headBeta
  let_expr Json.mkObj fields := writer | return .continue
  let proof := mkAppN (mkConst ``field) #[ty,reader,fields,key]
  let some (_,_,post) := (← inferType proof).eq? | return .continue
  let_expr Option.getD _ lookup _ := post.appArg! | return .continue
  let_expr some _ item := (← whnf lookup) | return .continue
  return .visit { expr := mkApp post.appFn! item, proof? := some proof }

end ViveProofs.Packages.Codec
