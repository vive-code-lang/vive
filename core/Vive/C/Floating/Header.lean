-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Header.Cast
import Vive.C.Floating.Header.Scope
import Vive.C.Floating.Primitives

/-!
# Linking the IEEE helpers to an emitted C worker

`inspect?` follows the profile's active directive branches, parses
the four bitcast definitions, and resolves each square-root alias
to its precision-specific libm function or the elementwise builtin.
The certificate identifies the helper library in the supplied text.

`Library.link` composes the parsed loads and stores with the host's
arithmetic primitives. The invocation sent to the host identifies
which square-root implementation actually handles the request.
-/

namespace Vive.C.Floating.Header

open IEEE (Precision Raw)

inductive Method where
  | libm
  | elementwise
  deriving Repr, DecidableEq

private def resolve (src : Source) (p : Precision) : Nat → String → Option Method
  | 0, _ => none
  | fuel+1, name => do
    if let some target := src.macros.lookup name then return ← resolve src p fuel target.trim
    match p, name with
    | .binary32, "sqrtf" | .binary64, "sqrt" => return .libm
    | _, "__builtin_elementwise_sqrt" => return .elementwise
    | _, _ => none

structure Group where
  load : Cast
  store : Cast
  ordinary : Method
  domain : Method
  deriving Repr, DecidableEq

abbrev Group.Valid (g : Group) (p : Precision) :=
  g.load.Valid (.unsigned p) (.floating p) ∧ g.store.Valid (.floating p) (.unsigned p)

def Group.method (g : Group) (inDomain : Bool) : Method := if inDomain then g.domain else g.ordinary

private def readGroup (src : Source) (p : Precision) : Option Group := do
  let width := toString p.width
  let method := resolve src p (src.macros.length + 1)
  return ⟨← src.cast ("vv_ieee_" ++ p.spelling), ← src.cast ("vv_ieee_bits" ++ width),
    ← method ("VV_IEEE_SQRT" ++ width), ← method ("VV_IEEE_DOMAIN_SQRT" ++ width)⟩

structure Library where
  single : Group
  double : Group
  pragmas : Pragmas
  deriving Repr, DecidableEq

def Library.group (lib : Library) : Precision → Group
  | .binary32 => lib.single
  | .binary64 => lib.double

abbrev Library.Valid (lib : Library) := lib.single.Valid .binary32 ∧ lib.double.Valid .binary64

def read (profile : Profile) (header : String) : Option Library := do
  let src ← select profile header
  guard (!(["_Pragma", "fma", "fmaf"].any src.names.contains))
  return ⟨← readGroup src .binary32, ← readGroup src .binary64, ← src.pragmas⟩

structure Certificate (profile : Profile) (text : String) where
  library : Library
  parsed : read profile text = some library
  valid : library.Valid
  scope : library.pragmas = profile.controls

def inspect? (profile : Profile) (text : String) : Option (Certificate profile text) :=
  match h : read profile text with
  | none => none
  | some lib => if ok : lib.Valid ∧ lib.pragmas = profile.controls then some ⟨lib, h, ok.1, ok.2⟩ else none

abbrev Host := (p : Precision) → Invocation p Method → Raw p

def Library.load (lib : Library) (bigEndian : Bool) (p : Precision) := (lib.group p).load.apply bigEndian p

/-- Resolve the root selector and load the floating operands with the
    bitcast implementation selected by the profile. -/
def Library.request (lib : Library) (bigEndian : Bool) (p : Precision) (call : Invocation p) : Invocation p Method :=
  let load := lib.load bigEndian
  match call with
  | .ofInt n => .ofInt n
  | .convert src x => .convert src (load src x)
  | .sqrt flag x => .sqrt ((lib.group p).method flag) (load p x)
  | .binary op x y => .binary op (load p x) (load p y)
  | .fma x y z => .fma (load p x) (load p y) (load p z)

/-- Read operands, execute the selected target primitive and transport
    the resulting representation back to the unsigned C carrier. -/
def Library.link (lib : Library) (bigEndian : Bool) (host : Host) : Platform := fun p call =>
  (lib.group p).store.apply bigEndian p (host p (lib.request bigEndian p call))

/-- Identify the concrete implementation needed by a source primitive. -/
def Library.method (lib : Library) : Primitive Bool → Primitive Method
  | .ofInt p => .ofInt p
  | .convert src p => .convert src p
  | .sqrt p flag => .sqrt p ((lib.group p).method flag)
  | .binary p op => .binary p op
  | .fma p => .fma p

def Library.required (lib : Library) (w : Worker) := w.primitives.map lib.method

/-- A definition using arithmetic helpers lies in the strict scope
    following the IEEE include. A bit-only definition is independent
    of the helper library. -/
abbrev Placed (unit : TranslationUnit) (text : String) (w : Worker) :=
  w.primitives = [] ∨ Scoped unit text

structure Binding (unit : TranslationUnit) (text : String) (w : Worker) (profile : Profile) (source : String) where
  header : Certificate profile source
  placed : Placed unit text w

def bind? (unit : TranslationUnit) (text : String) (w : Worker) (header : Certificate profile source) :
    Option (Binding unit text w profile source) :=
  if raw : w.primitives.isEmpty then some ⟨header, .inl (by simpa using raw)⟩
  else if inside : Scoped unit text then some ⟨header, .inr inside⟩ else none

end Vive.C.Floating.Header
