-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Span.Parser
import Vive.C.Scalar.Ordered.Runtime

/-! The accepted syntax of the range test for a strided byte access.
    The coefficient and offset are independently signed. -/
namespace Vive.C.Scalar.Ordered.Span
open Runtime.Expected (variable_ maxWord first one failed)
namespace Expected

def count := variable_ "count"
def extent := variable_ "extent"
def width := variable_ "width"
def base := variable_ "base"
def scale := variable_ "scale"
def offset := variable_ "offset"
def sign := variable_ "subtract_offset"
def down := variable_ "down"
def step := variable_ "step"
def mul := Expr.binary .mul base scale

def excessive (limit : Expr) := Expr.andAlso scale (.binary .gt base (.binary .div limit scale))

def tail := Expr.binary .sub extent first
def outside := Expr.binary .gt first extent
def incomplete := Expr.binary .gt width tail
def consecutive := Expr.andAlso (.binary .eq width step) step
def full (bytes : Expr) := Expr.binary .le count (.binary .div bytes step)
def stop := Expr.binary .add first step
def backward := Expr.andAlso (.binary .le stop extent) (full stop)
def room := Expr.cond down first (.binary .sub tail width)
def far := Expr.binary .le (.binary .sub count one) (.binary .div room step)
def within := Expr.orElse (.unary .logicalNot step) far

def function_ : Function :=
  ⟨.unary .logicalNot count,variable_ "subtract_base",.orElse sign (excessive offset),
   .binary .sub offset mul,excessive maxWord,mul,sign,offset,
    .branch consecutive (.branch down (.ret backward) (.branch outside failed (.ret (full tail))))
      (.branch (.orElse outside incomplete) failed (.ret within))⟩
end Expected

structure Checked (header : String) where
  lib : Runtime.Checked header
  fn : Function
  parsed : Parser.read header = some fn
  same : fn = Expected.function_

def inspect? (header : String) : Option (Checked header) := do
  let lib ← Runtime.inspect? header
  match parsed : Parser.read header with
  | none => none
  | some f => if h : f = Expected.function_ then some ⟨lib,f,parsed,h⟩ else none

def Checked.run (c : Checked header) := c.fn.call c.lib.library.offset

end Vive.C.Scalar.Ordered.Span
