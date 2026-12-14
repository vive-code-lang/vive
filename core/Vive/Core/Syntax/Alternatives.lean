-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups

namespace Vive.Core.Syntax.Variants

/-- Only a standalone bar separates arms. Keep empty arms for the reader to diagnose. -/
def alternatives (words : List String) : List (List String) :=
  words.foldr (fun token groups => match token,groups with
    | "|", rest => [] :: rest
    | s, arm :: rest => (s :: arm) :: rest
    | s, [] => [[s]]) [[]]

/-- A bare `call` after `match` introduces an invocation. -/
def matchArgs (subject : String) (arms : List (List String)) : List String :=
  (if subject == "call" then "`call`" else subject) :: List.intercalate ["|"] arms

def payloadTypes (row : List String) : List String :=
  if row.all (·.contains ':') then row else
  Source.groupTypes id (fun word suffix =>
    if word.contains ':' then word else Source.memberName word ++ suffix) row ""

/-- The next type applies to preceding payload names in the same arm. -/
def typedArm : List String → List String
  | tag :: fields => Source.memberName tag :: payloadTypes fields
  | [] => []

def declaredArms (words : List String) : List (List String) :=
  (alternatives (if words.head? == some "=" then words.drop 1 else words)).map typedArm

end Vive.Core.Syntax.Variants
