-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.Syntax.Variants

/-- Only a standalone bar separates arms. Keep empty arms for the reader to diagnose. -/
def alternatives (words : List String) : List (List String) :=
  words.foldr (fun token groups => match token,groups with
    | "|", rest => [] :: rest
    | s, arm :: rest => (s :: arm) :: rest
    | s, [] => [[s]]) [[]]

/-- A variant declaration may start its alternatives with an equals sign. -/
def declaredArms (words : List String) : List (List String) :=
  alternatives (if words.head? == some "=" then words.drop 1 else words)

end Vive.Core.Syntax.Variants
