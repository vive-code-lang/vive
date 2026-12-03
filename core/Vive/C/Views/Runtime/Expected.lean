-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Runtime.Parser

/-! The expression trees for the interpreted runtime helper bodies.
    The reader compares these with the parsed active definitions. -/
namespace Vive.C.Views.Runtime
namespace Expected
open Scalar (Expr Place)

def get (p : Place) := Expr.load (.outer p)
def var (name : String) := get (.name name)
def ptr (name : String) := Expr.cast .u64 (var name)
def one := Expr.literal .int 1
def zero := Expr.literal .int 0
def limit := Expr.literal .u64 (2^64-1)
def dec (e : Expr) := Expr.binary .sub e one
def isZero (e : Expr) := Expr.unary .logicalNot e

def valid : Body := .ret (.orElse (isZero (var "len")) (.andAlso (var "data")
  (.binary .le (dec (var "len")) (.binary .sub limit (ptr "data")))))

def offsetTest := Expr.orElse (.binary .lt (var "width") (var "n"))
  (.binary .lt (.binary .sub (.binary .add (var "y") (var "tail")) (var "x")) (var "width"))

def offset : Body :=
  .bind (.name "tail") .word (dec (var "m")) <|
  .bind (.name "width") .word (.binary .add (var "n") (var "tail")) <|
  .ret offsetTest

def peers := Expr.andAlso (.andAlso (.binary .eq (var "n") (var "m"))
  (isZero (.binary .band (var "n") (dec (var "n")))))
  (isZero (.binary .band (.binary .bor (var "x") (var "y")) (dec (var "n"))))

def peersTest := Expr.andAlso (.compileTime (var "aligned_peers")) (var "aligned_peers")

def shortcut : Body :=
  .bind (.name "aligned_peers") .flag peers (.branch peersTest (.ret (.binary .eq (var "a") (var "b"))) offset)

def overlap (clang : Bool) : Body :=
  .branch (.orElse (isZero (var "n")) (isZero (var "m"))) (.ret zero) <|
  .bind (.name "x") .word (ptr "a") <| .bind (.name "y") .word (ptr "b") (if clang then shortcut else offset)

def first := endpoint "first"
def last := endpoint "last"

def vacant : Body := .bind first .word limit (.bind last .word zero (.ret one))

def open_ : Body :=
  .branch (isZero (var "len")) vacant <|
  .bind first .word (ptr "data") <| .bind last .word (.binary .add (get first) (dec (var "len"))) <|
  .ret (.andAlso (get first) (.binary .le (get first) (get last)))

def field (id name : String) := get (.field (.name id) name)

def cached : Body := .ret (.andAlso (.binary .le (field "a" "first") (field "b" "last"))
  (.binary .le (field "b" "first") (field "a" "last")))

def library (clang : Bool) : Library := ⟨valid,overlap clang,open_,cached⟩

end Expected

structure Checked (clang : Bool) (text : String) where
  library : Library
  parsed : Parser.library clang text = some library
  shape : library = Expected.library clang

def inspect? (clang : Bool) (text : String) : Option (Checked clang text) :=
  match read : Parser.library clang text with
  | none => none
  | some lib => if h : lib = Expected.library clang then some ⟨lib,read,h⟩ else none

end Vive.C.Views.Runtime
