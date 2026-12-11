-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Standalone delimiters and the dash for an empty physical clause. -/
namespace Vive.Source

def splitClause (marker : String) (words : List String) : Except String (List String × List String) := do
  let (before, after) := words.span (· != marker)
  let _ :: rest := after | throw s!"expected '{marker}'"
  return (before, rest)

namespace Signature

def items : List String → Except String (List String)
  | ["-"] => pure []
  | [] => throw "expected slot names or '-'"
  | words => pure words

def words (entry ok err : List String) (typed := false) : List String :=
  let clause := fun (xs : List String) => if xs.isEmpty then ["-"] else xs
  let args := if typed then "(" :: entry ++ [")"] else ["in"] ++ clause entry
  args ++ ["ok"] ++ clause ok ++ ["err"] ++ clause err

end Signature
end Vive.Source
