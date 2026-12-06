-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header

/-! The finite set of selection helper bodies for which we prove
    the call contracts. Validation reads the actual declarations. -/
namespace Vive.C.Scalar.Header.Selection

abbrev u16 : CType := .fixed ⟨false,.u16⟩

def load (name : String) := Expr.load (.outer (.name name))
def x := load "x"
def y := load "y"

def choose (annotated : Bool) : Function :=
  let flag := load "test"
  let cond := if annotated then Expr.unpredictable flag else flag
  ⟨[("test",.flag),("yes",.word),("no",.word)],.done (.cond cond (load "yes") (load "no"))⟩

def choose32 (annotated : Bool) : Function .u32 :=
  ⟨[("test",.flag),("yes",.u32),("no",.u32)],(choose annotated).body⟩

def fallback (greater : Bool) : Body :=
  .done (.wordSelect (.binary .lt x y) (if greater then y else x) (if greater then x else y))

def limit := Expr.literal .int 65535

def lane (a : Expr) := Expr.cast u16 a
def clip (a : Expr) := Expr.cond (.binary .lt a limit) (lane a) limit

def guardLane (a : Expr) :=
  let test := Expr.binary .le a limit
  Expr.andAlso (.compileTime test) test

def clipRight : Body :=
  .bind "right" u16 (clip y) (.done (.elementwise false (lane x) (load "right")))

def clipLeft : Body :=
  .bind "left" u16 (clip x) (.done (.elementwise false (load "left") (lane y)))

def minBody := Body.branch (guardLane x) clipRight (.branch (guardLane y) clipLeft (fallback false))

def maxBody := Body.branch (guardLane (.binary .bor x y))
  (.done (.elementwise true (lane x) (lane y))) (fallback true)

def extrema (greater builtin : Bool) : Function :=
  let body := if builtin then (if greater then maxBody else minBody) else fallback greater
  ⟨[("x",.word),("y",.word)],body⟩

abbrev Either (fn : Bool → Function ty) (actual : Function ty) := actual = fn false ∨ actual = fn true

abbrev Accepted (lib : Library) :=
  Either choose lib.choose ∧ Either choose32 lib.choose32 ∧
  Either (extrema false) lib.min ∧ Either (extrema true) lib.max

structure Checked (p : Profile) (source : String) where
  library : Library
  parsed : readLibrary p source = some library
  accepted : Accepted library

def inspect (p : Profile) (source : String) : Option (Checked p source) :=
  match h : readLibrary p source with
  | some lib => if found : Accepted lib then some ⟨lib,h,found⟩ else none
  | none => none

end Vive.C.Scalar.Header.Selection
