-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Data.Host
import ViveProofs.CoreSyntax.StorageOp.Data.Product
import ViveProofs.CoreSyntax.StorageOp.Data.Variant
import ViveProofs.CoreSyntax.StorageOp.Data.Movement

/-! The physical data commands include scalar conversions,
    host observations and ordered aggregate transfers. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open Args (one two three)

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  let bool := fun n => Typed s n .boolean
  let word := fun n => Typed s n .word
  let text := fun n => Typed s n (.host .text)
  match ws with
  | ["clear",x] => SystemOp.Meaning s (.clear x) op
  | ["dup",a,b] => Duplicate rs s a b op
  | ["field",a,b,path] => one Operation.host (HostField rs s a b path) op
  | ["len",a,b] => ∃ j elem, Typed s b (.host (.slice elem)) j ∧ one (Operation.len · j) (word a) op
  | ["get",a,b,n] => ∃ j elem, Typed s b (.host (.slice elem)) j ∧
    two (fun i idx => Op.host (.get i j idx)) (Typed s a (.host elem.type)) (SystemOp.Word s n) op
  | ["str-eq",a,b] => two (fun i j => Op.host (.textEq i j)) (text a) (text b) op
  | ["bool-eq",a,b] => two Operation.boolEq (bool a) (bool b) op
  | ["bool-xor",a,b,c] => three (fun i j k => Op.scalar i (.boolXor j k)) (bool a) (bool b) (bool c) op
  | ["bool-word",a,b] => two (fun i j => Op.scalar i (.wordOfBool j)) (word a) (bool b) op
  | ["bool-set",a,b] => Role.truth.valid b ∧ one (fun i => Op.scalar i (.boolSet (b == "true"))) (bool a) op
  | ["move",a,b] => SystemOp.Meaning s (.move a b) op
  | ["release",a] => SystemOp.Meaning s (.release a) op
  | ["drop",a] => Drop s a op
  | "inject"::x::k::args => Variant rs s false x (Vive.SourceSlots.operandLabel k) args op
  | "case"::x::k::args => Variant rs s true x (Vive.SourceSlots.operandLabel k) args op
  | "pack"::x::args => Transfer rs s false x args op
  | "unpack"::x::args => Transfer rs s true x args op
  | ["u8.from_word",a,b] => two (fun i x => Op.scalar i (.octetOfWord x)) (Typed s a .octet) (SystemOp.Word s b) op
  | ["u8.to_word",a,b] => two (fun i j => Op.scalar i (.wordOfOctet j)) (word a) (Typed s b .octet) op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.Data
