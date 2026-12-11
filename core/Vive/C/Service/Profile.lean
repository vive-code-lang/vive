-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor

/-!
# Preprocessor profiles of a native service

The worker bodies test VIVE_OBSERVE, the speed/size optimization
macros and the word helpers supplied by the little-endian header.
A known byte order enables native word reads. The opposite-order
helper additionally requires compiler byte-swap builtins.
-/
namespace Vive.C.Service

inductive Optimization where
  | off | size | speed
  deriving DecidableEq, Repr

inductive WordOrder where
  | portable | little | swap
  deriving DecidableEq, Repr

structure Profile where
  observe : Bool := true
  optimization : Optimization := .off
  words : WordOrder := .portable
  deriving DecidableEq, Repr

namespace Profile

private def optimized : Optimization → Preprocessor.Defines
  | .off => []
  | .size => [("__OPTIMIZE__","1"),("__OPTIMIZE_SIZE__","1")]
  | .speed => [("__OPTIMIZE__","1")]

private def little := ("VV_LITTLE_WORD","(bits, value) (value)")
private def swapped := ("VV_BIG_WORD"," VV_SWAP_WORD")

private def order : WordOrder → Preprocessor.Defines
  | .portable => []
  | .little => [little]
  | .swap => [little,swapped]

def macros (p : Profile) : Preprocessor.Defines :=
  ("VIVE_OBSERVE",if p.observe then "1" else "0") :: optimized p.optimization ++ order p.words

def preprocessLines (p : Profile) (lines : List String) : Option (List String) := do
  let env := p.macros
  let result ← Preprocessor.selectLines {builtin := fun _ => none} env lines
  guard (result.names == env.map Prod.fst && result.macros == env && result.includes.isEmpty)
  return result.lines

def preprocess (p : Profile) (text : String) : Option (List String) :=
  (Preprocessor.sourceLines text).bind p.preprocessLines

def all : List Profile :=
  [true,false].flatMap fun mode =>
    [Optimization.off,.size,.speed].flatMap fun opt =>
      [WordOrder.portable,.little,.swap].map (Profile.mk mode opt)

theorem listed (p : Profile) : p ∈ all := by
  cases p with
  | mk observe opt word => cases observe <;> cases opt <;> cases word <;> decide

def name (p : Profile) :=
  let mode := if p.observe then "observed" else "ordinary"
  let opt := match p.optimization with | .off => "off" | .size => "size" | .speed => "speed"
  let endian := match p.words with | .portable => "portable" | .little => "little" | .swap => "swap"
  mode ++ "/" ++ opt ++ "/" ++ endian

end Profile
end Vive.C.Service
