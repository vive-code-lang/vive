-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Declaration
import ViveProofs.Packages.Codec.Widths
import ViveProofs.Packages.Codec.Variants
import ViveProofs.Packages.Codec.Normalize

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson Json)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

record_codec ByteLiteral
variant_codec ByteSource
payload_codec ByteSource
variant_codec FormalBinding
payload_codec FormalBinding
record_codec IR.FieldIdentity
payload_codec IR.FieldIdentity

theorem slot_roundtrip (x : Slot) : fromJson? (toJson x) = .ok x := by
  conv =>
    lhs
    unpack_fields
    arg 1
    unpack_fields
  simp [field, Roundtrip.restored, read_optional, List.lookup_cons, List.lookup_append,
    lookup_optional, optional_default, Except.mapError, Except.bind, bind, pure, Except.pure]
  obtain ⟨slot,binding,brand,live,origins,source,duties,home⟩ := x
  cases origins
  · rfl
  · rename_i root; cases root <;> rfl

instance : Roundtrip Slot := ⟨slot_roundtrip⟩

record_codec IR.InterfaceMember
payload_codec IR.InterfaceMember

record_codec Vive.Channel.Rights
variant_codec Vive.Protocol.Kind
variant_codec Vive.Protocol.Value
variant_codec Vive.AtomicLibrary.Ty
payload_codec Vive.AtomicLibrary.Ty
variant_codec Vive.Interface.Settlement.Phase
variant_codec Vive.ProtocolLibrary.Ty
payload_codec Vive.ProtocolLibrary.Ty

record_codec IR.Grants
variant_codec IR.GrantSide
record_codec IR.GrantCut
payload_codec IR.GrantCut
instance : Roundtrip IR.CapabilityFrame where
  restored x := by
    cases use_ : x.used
    · rw [IR.CapabilityFrame.empty_of_unused use_]; rfl
    · conv => lhs; unpack_fields
      simp only [use_,↓reduceIte]
      let j := Json.mkObj [("entry",toJson x.entry),("yes",toJson x.yes),("no",toJson x.no)]
      change (do
        return IR.CapabilityFrame.mk (← j.getObjValAs? _ "entry")
          (← j.getObjValAs? _ "yes") (← j.getObjValAs? _ "no")) = Except.ok x
      simp [j,field,Roundtrip.restored,List.lookup_cons,Except.bind,bind,pure,Except.pure]

variant_codec IR.WordWidth
payload_codec IR.WordWidth

record_codec Effects.Permit
variant_codec Effects.Policy
variant_codec Effects.Wait
record_codec Effects.Provider
payload_codec Effects.Provider
variant_codec Effects.Identity
record_codec Effects.Event
variant_codec Effects.Node
record_codec Effects.Flow
payload_codec Effects.Flow

record_codec WordTable
payload_codec WordTable
record_codec TableSpec
payload_codec TableSpec
variant_codec ByteLayout
payload_codec ByteLayout
variant_codec MapCapture
payload_codec MapCapture
attribute [local simp] lookup_optional optional_default List.lookup_append in
record_codec MapSpec
payload_codec MapSpec
variant_codec ForeignMode
record_codec ChildWindow
variant_codec Vive.Std.Library
record_codec OwnerRead
variant_codec ReadTrigger
record_codec ConditionalRead
attribute [local simp] lookup_optional optional_default List.lookup_append in
record_codec LinkedWorker
payload_codec LinkedWorker
attribute [local simp] lookup_optional optional_default List.lookup_append in
record_codec LinkedCall

variant_codec Assembly.Arch
variant_codec Assembly.InputMode
variant_codec Assembly.Register
record_codec Assembly.CpuBit
payload_codec Assembly.CpuBit
instance : Roundtrip Assembly.Feature where
  restored f := by
    cases f with
    | cpu | hwcap => rfl
    | compiler name probe =>
      change (do let p ← fromJson? (toJson probe); return Assembly.Feature.compiler name p) = _
      rw [Roundtrip.restored]; rfl
private theorem register_memory_names (modes : List (String × Assembly.InputMode))
    (all : modes.all (·.2 == .rm) = true) :
    (modes.map Prod.fst).map (·,Assembly.InputMode.rm) = modes := by
  induction modes with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨name,mode⟩ := entry
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at all
    simp only [List.map_cons,all.1,ih all.2]

instance : Roundtrip Assembly.Variant where
  restored x := by
    obtain ⟨a,fs,modes,regs,text⟩ := x
    let restore (body : Json) : Except String Assembly.Variant :=
      fromJson? (Json.mkObj [("arch",toJson a),("features",toJson fs),("clobbers",toJson regs),("instructions",body)])
    have fields {α : Type} (values : Except String α) (convert : α → List (String × Assembly.InputMode))
        (value : α) (hs : values = .ok value) (ok : convert value = modes) : (do
      let names ← values
      let instructions ← fromJson? (toJson text)
      let arch ← fromJson? (toJson a)
      let features ← fromJson? (toJson fs)
      let clobbers ← fromJson? (toJson regs)
      pure ({arch,features,inputModes := convert names,clobbers,instructions} : Assembly.Variant)) =
        Except.ok ⟨a,fs,modes,regs,text⟩ := by
      simp [hs,ok,Roundtrip.restored,bind,Except.bind,pure,Except.pure]
    change restore (if modes.isEmpty then toJson text
      else if modes.all (·.2 == .rm) then Json.mkObj [("rm",toJson (modes.map Prod.fst)),("text",toJson text)]
      else Json.mkObj [("inputs",toJson modes),("text",toJson text)]) = _
    split
    · rename_i empty
      cases modes with
      | nil => exact fields (.ok []) id [] rfl rfl
      | cons a b => cases empty
    · split
      · rename_i all
        exact fields _ (List.map (·,Assembly.InputMode.rm)) (modes.map Prod.fst) (Roundtrip.restored _) (register_memory_names modes all)
      · exact fields _ id modes (Roundtrip.restored modes) rfl

end ViveProofs.Packages.Codec
