-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Types

/-! Object names in worker declarations and layout labels. -/
namespace Vive.C.Scalar.Lexer

def reserved : List String := [
  "auto","break","case","char","const","continue","default","do","double","else","enum","extern",
  "float","for","goto","if","inline","int","long","register","restrict","return","short","signed",
  "sizeof","static","struct","switch","typedef","union","unsigned","void","volatile","while",
  "_Alignas","_Alignof","_Atomic","_Bool","_Complex","_Generic","_Imaginary","_Noreturn",
  "_Static_assert","_Thread_local","bool","true","false","NULL","INT64_C","UINT64_C","UINT32_C","UINT8_MAX","UINT16_MAX","VV_RESTRICT",
  "CHAR_BIT","vv_select","vv_select32","vv_word_min","vv_word_max","vv_clz64","vv_ctz64","vv_clz64_from32","vv_ctz64_from32"]

/-- Name tokens include C keywords. Only unreserved names name objects. -/
def identifier (s : String) : Bool :=
  (CType.parse? s).isNone && !reserved.contains s && !s.startsWith "__"

end Vive.C.Scalar.Lexer
