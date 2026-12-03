-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor
import Vive.C.ByteIO

/-! Select byte-order and argument macros from the active C header.
    The caller supplies the target's predefined constants and builtin
    query. The physical byte order is the one used for ABI publication. -/
namespace Vive.C.Views.Runtime
open Preprocessor (Source Defines)

structure Environment where
  defines : Defines
  builtin : String → Bool

def Environment.clang (env : Environment) := (env.defines.lookup "__clang__").isSome

def Environment.settings (env : Environment) : Preprocessor.Settings where
  builtin name := (env.defines.lookup "__has_builtin").map fun _ => env.builtin name

def Environment.select (env : Environment) (header : String) : Option Source :=
  Preprocessor.selectFrom env.settings env.defines header

inductive Expansion where
  | absent | identity | swapped
  deriving Repr, DecidableEq

def word (env : Environment) (src : Source) (big : Bool) : Option Expansion :=
  match src.macros.lookup (if big then "VV_BIG_WORD" else "VV_LITTLE_WORD") with
  | none => some .absent
  | some "(bits, value) (value)" => some .identity
  | some " VV_SWAP_WORD" => do
    guard (src.macros.lookup "VV_SWAP_WORD" == some "(bits, value) __builtin_bswap##bits(value)")
    guard (["__builtin_bswap16","__builtin_bswap32","__builtin_bswap64"].all env.builtin)
    return .swapped
  | _ => none

def copies (env : Environment) (src : Source) (big : Bool) : Option ByteIO.Host :=
  match word env src big,word env src (!big) with
  | some .absent,some .absent => some ⟨none,false⟩
  | some .identity,some .absent => some ⟨some big,false⟩
  | some .identity,some .swapped => some ⟨some big,true⟩
  | _,_ => none

/-- The branch and conversion read from the supplied definitions. -/
def dispatch (env : Environment) (src : Source) (big : Bool) : Option ByteIO.Word → Option (Option ByteIO.Copy)
  | none => some none
  | some alt => (word env src alt.big).map fun
    | .absent => none
    | .identity => some ⟨alt.width,big,false⟩
    | .swapped => some ⟨alt.width,big,true⟩

structure Active (env : Environment) (big : Bool) (header : String) where
  source : Source
  selected : env.select header = some source
  literal : source.macros.lookup "VV_LITERAL" = some "(T) (T)"
  address : source.macros.lookup "vv_arg_address" = some "(...) (&(__VA_ARGS__))"
  host : ByteIO.Host
  parsed : copies env source big = some host

def active? (env : Environment) (big : Bool) (header : String) : Option (Active env big header) :=
  match selected : env.select header with
  | none => none
  | some src =>
    if lit : src.macros.lookup "VV_LITERAL" = some "(T) (T)" then
      if arg : src.macros.lookup "vv_arg_address" = some "(...) (&(__VA_ARGS__))" then
        match parsed : copies env src big with
        | some host => some ⟨src,selected,lit,arg,host,parsed⟩
        | none => none
      else none
    else none

end Vive.C.Views.Runtime
