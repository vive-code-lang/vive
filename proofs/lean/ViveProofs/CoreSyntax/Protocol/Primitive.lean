-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.Primitives
import ViveProofs.CoreSyntax.Argument
import ViveProofs.CoreSyntax.Protocol.State

/-! The physical operations of the channel, publication and
    transaction libraries. Channel names select a physical slot;
    publication payloads use nonnegative decimal literals. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library Operation)
open Vive.Std.Primitives (channelPrimitive libraryPrimitive)
open Header (bind_iff)

inductive Channel (slots : List String) : List String → Operation → Prop where
  | send (item : Index slots name i) : Channel slots ["send",name] (.sendWord true i)
  | recv (item : Index slots name i) : Channel slots ["recv",name] (.recvWord true i)
  | trySend (item : Index slots name i) : Channel slots ["try-send",name] (.sendWord false i)
  | tryRecv (item : Index slots name i) : Channel slots ["try-recv",name] (.recvWord false i)
  | closeTx : Channel slots ["close-tx"] (.channel (.close .tx))
  | closeRx : Channel slots ["close-rx"] (.channel (.close .rx))
  | peerClosed : Channel slots ["peer-closed"] (.channel .wasClosed)

theorem channel_iff : channelPrimitive slots words = .ok op ↔ Channel slots words op := by
  constructor
  · intro h
    unfold channelPrimitive at h
    dsimp only at h
    split at h
    case h_1 | h_2 | h_3 | h_4 =>
      obtain ⟨i,slot,done⟩ := bind_iff.mp h
      cases done
      constructor
      exact nameIndex_iff.mp slot
    all_goals cases h <;> constructor
  · intro h
    cases h with
    | send ix | recv ix | trySend ix | tryRecv ix =>
      simp [channelPrimitive,nameIndex_iff.mpr ix,bind,Except.bind,pure,Except.pure]
    | _ => rfl

inductive Primitive (slots : List String) : Library → List String → Operation → Prop where
  | channel (h : Channel slots words op) : Primitive slots .channel words op
  | publish (literal : Text.Natural raw value) : Primitive slots .publication ["publish",raw] (.publication (.publish value))
  | acquire : Primitive slots .publication ["acquire"] (.publication .poll)
  | read : Primitive slots .publication ["read"] (.publication .read)
  | cancel : Primitive slots .transaction ["poll-cancel"] (.transaction .poll)
  | submit : Primitive slots .transaction ["submit"] (.transaction (.invoke .submit))
  | reconcile : Primitive slots .transaction ["reconcile"] (.transaction (.invoke .reconcile))
  | abandon : Primitive slots .transaction ["abandon"] (.transaction (.invoke .abandon))
  | applied : Primitive slots .transaction ["finish-applied"] (.transaction (.finish .applied))
  | unapplied : Primitive slots .transaction ["finish-unapplied"] (.transaction (.finish .unapplied))

theorem primitive_iff : libraryPrimitive lib slots words = .ok op ↔ Primitive slots lib words op := by
  constructor
  · intro ok
    unfold libraryPrimitive at ok
    split at ok
    case h_1 => exact .channel (channel_iff.mp (by simpa using ok))
    case h_2 =>
      split at ok
      · rename_i value numeral
        cases ok
        exact .publish ((Text.toNat_iff _).mp numeral)
      · cases ok
    all_goals cases ok <;> constructor
  · intro h
    cases h with
    | channel op => simpa [libraryPrimitive] using channel_iff.mpr op
    | publish n => simp [libraryPrimitive,(Text.toNat_iff _).mpr n,pure,Except.pure]
    | _ => rfl

theorem Primitive.library (h : Primitive slots lib words op) : op.library = lib := by
  cases h
  case channel one => cases one <;> rfl
  all_goals rfl

theorem library_iff : Library.resolve w = .ok lib ↔ w = lib.name := by
  constructor
  · intro ok
    unfold Library.resolve at ok
    cases search : Library.all.find? (·.name == w) with
    | none => simp [search] at ok
    | some x =>
      simp [search] at ok
      subst lib
      exact (eq_of_beq (List.find?_some (p := fun lib : Library => lib.name == w) search)).symm
  · rintro rfl
    cases lib <;> rfl

end ViveProofs.CoreSyntax.Protocol

