-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Hoisted.Model
import Vive.C.Views.Packed.Memory

/-! In a byte transfer a true flag satisfies the positive bounds
    test. In a packed transfer it disables the negative bounds
    test. Both forms retain the independent store-value test. -/
namespace Vive.C.Views.Hoisted
open Scalar (Expr)

structure Condition where
  slot : Nat
  bounds : Expr
  extra : Option Expr
  deriving DecidableEq

namespace Condition

def with_ (reject : Bool) (base : Expr) (rest : Option Expr) :=
  match rest with
  | none => base
  | some x => if reject then .orElse base x else .andAlso base x

def decision (c : Condition) (reject : Bool) : Expr :=
  let f := flag c.slot
  let test := if reject then Expr.andAlso (.unary .logicalNot f) c.bounds else Expr.orElse f c.bounds
  with_ reject test c.extra

def enabled (c : Condition) (reject on : Bool) :=
  if on then c.extra else some (with_ reject c.bounds c.extra)

def packed (c : Condition) (on : Bool) (target : String) (t : Packed) :=
  {t with refusal := (c.enabled true on).map (·,target)}

def read? : Bool → Expr → Option Condition
  | false,.orElse (.load (.temp (k+2))) b => some ⟨k,b,none⟩
  | false,.andAlso (.orElse (.load (.temp (k+2))) b) e => some ⟨k,b,some e⟩
  | true,.andAlso (.unary .logicalNot (.load (.temp (k+2)))) b => some ⟨k,b,none⟩
  | true,.orElse (.andAlso (.unary .logicalNot (.load (.temp (k+2)))) b) e => some ⟨k,b,some e⟩
  | _,_ => none

end Condition

end Vive.C.Views.Hoisted
