-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups

namespace Vive.Core.Syntax.Variants

/-- Only a standalone bar separates arms. Keep empty arms for the reader to diagnose. -/
def alternatives (words : List String) : List (List String) :=
  words.foldr (fun token groups => match token,groups with
    | "|", rest => [] :: rest
    | s, arm :: rest => (s :: arm) :: rest
    | s, [] => [[s]]) [[]]

/-- The next type applies to preceding payload names in the same arm. -/
def typedArm : List String → List String
  | tag :: fields => Source.memberName tag :: Source.sharedTypes fields
  | [] => []

def declaredArms (words : List String) : List (List String) :=
  (alternatives (if words.head? == some "=" then words.drop 1 else words)).map typedArm

end Vive.Core.Syntax.Variants
