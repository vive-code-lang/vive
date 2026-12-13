-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType
import Vive.Surface.Types.Basic

/-! Borrowed field types and the Core slot spellings used by both Surface frontends. -/
namespace Vive.Surface.Host

def sourceType? : Core.Ty → Option Ty
  | .word => some .rawWord
  | .boolean => some (.named "Bool")
  | .host (.record n) => some (.host n)
  | .host .text => some .text
  | .host (.slice .text) => some (.hostSlice .text)
  | .host (.slice (.record n)) => some (.hostSlice (.host n))
  | _ => none

def storage : Ty → Option String
  | .host n => some n
  | .hostSlice (.host n) => some (HostView.Kind.slice (.record n)).spelling
  | .hostSlice .text => some (HostView.Kind.slice .text).spelling
  | .text => some "str"
  | .rawWord => some "word"
  | .named "Bool" => some "bool"
  | _ => none

end Vive.Surface.Host
