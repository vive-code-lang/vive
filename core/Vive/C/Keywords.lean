-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership.Decide

namespace Vive.C

/-- C11 keyword spellings shared by foreign declarations and generated worker names. -/
def keywords : List String := [
  "auto","break","case","char","const","continue","default","do","double","else","enum","extern",
  "float","for","goto","if","inline","int","long","register","restrict","return","short","signed",
  "sizeof","static","struct","switch","typedef","union","unsigned","void","volatile","while",
  "_Alignas","_Alignof","_Atomic","_Bool","_Complex","_Generic","_Imaginary","_Noreturn",
  "_Static_assert","_Thread_local"]

/-- Keep each table lazy and shared across lookups. Inlining this constructor
    can make Lean rebuild the set on each call. -/
@[noinline] def keywordTable (words : List String) :=
  Thunk.mk fun _ => Analysis.indexedMembers words.length words

def c11Keywords := keywordTable keywords

end Vive.C
