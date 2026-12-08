-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Resolver.ElementLoan
import ViveProofs.CoreSyntax.StorageOp.Guards
import ViveProofs.CoreSyntax.Types.Expression

/-! Six operations introduced by elaboration have a space
    inside the opcode. They cannot arise as one physical word. -/
namespace ViveProofs.CoreSyntax.StorageOp.Generated
open Vive.Core
open Check (OperandScope)

def Tag (key : String) := key ∈ ["lend octets","return octets","end loans","lend elements","return elements","parallel dispatch"]

instance : Decidable (Tag k) := by unfold Tag; infer_instance

theorem Tag.facts (h : Tag k) : Direct k ∧ ¬Deferred k ∧ ' ' ∈ k.toList := by
  simp only [Tag,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

inductive Lends : Ty → Ty → Prop where
  | shared : Lends (.buf .octet) .bytes
  | mutable : Lends (.buf .octet) .mutbytes
  | borrowed : Lends (.ref (.buf .octet)) .bytes
  | slice : Lends (.slice .octet) .bytes

theorem lends_iff : Ty.lendsOctets t u ↔ Lends t u := by
  constructor
  · unfold Ty.lendsOctets; split <;> first | intro _; constructor | simp
  · intro h; cases h <;> rfl

def Octets (s : OperandScope) (lend : Bool) (view src : String) (op : Op) :=
  ∃ j i, SystemOp.Place s src j ∧ SystemOp.Place s view i ∧ Lends (s.slot j).ty (s.slot i).ty ∧
    (if lend then grant j i (s.slot j).ty (s.slot i).ty (.lendOctets i j) else Operation.returnOctets i j ((s.slot i).ty == .mutbytes)) = op

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  match ws with
  | ["lend octets",view,src] => Octets s true view src op
  | ["return octets",view,src] => Octets s false view src op
  | "end loans"::loans => ∃ ids, Types.Each (SystemOp.Place s) loans ids ∧ Operation.endLoans ids = op
  | ["lend elements",view,src] => Transfer rs s true view src op
  | ["return elements",view,src] => Transfer rs s false view src op
  | ["parallel dispatch"] => Operation.joinStart = op
  | _ => False

theorem tagged (h : Meaning rs s ws op) : ∃ key args, ws = key::args ∧ Tag key := by
  prove_tagged Meaning via Meaning.match_1 with h on ws

end ViveProofs.CoreSyntax.StorageOp.Generated
