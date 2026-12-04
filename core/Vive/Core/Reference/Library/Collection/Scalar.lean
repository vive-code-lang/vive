-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Storage
import Vive.Core.Reference.Library.Collection.Octets.Field
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! Numeric expressions over named inputs and original contents. -/
namespace Vive.Core.Reference.Library.Collection

open Adapter (Formula)

inductive Metric where
  | arg (name : String)
  | length (s : Source)
  | capacity (s : Source)
  deriving DecidableEq
def Metric.value (r : Input) : Metric → UInt64
  | .arg n => r.scalar n
  | .length s => (s.len r).toUInt64
  | .capacity s => (s.cap r).toUInt64
inductive Operator where
  | quotient | remainder | lowByte
  | word (s : Source)
  | byte (s : Source) (layout : ByteLayout)
  | octets (s : Source) (layout : ByteLayout)
  deriving DecidableEq
def Operator.execute (r : Input) (op : Operator) (a b : UInt64) := match op with
  | .quotient => a / b | .remainder => a % b
  | .lowByte => a.toUInt8.toUInt64
  | .word s => ((Store.words (r.store s))[a.toNat]?).getD 0
  | .octets s layout => Octets.field (s.view r) (a.toNat+b.toNat) layout
  | .byte s layout => (Store.bytes (r.store s)).wordAt r.mem a.toNat layout
abbrev Scalar := Formula Metric Operator
def evaluate (r : Input) (x : Scalar) := x.evalWith (Metric.value r) (Operator.execute r)
def compute (op : Operator) (a b : Scalar) := Formula.invoke op a b
def index (r : Input) (x : Scalar) := (evaluate r x).toNat
def length (s : Source) : Scalar := .var (.length s)
def capacity (s : Source) : Scalar := .var (.capacity s)
def arg (n : String) : Scalar := .var (.arg n)

end Vive.Core.Reference.Library.Collection
