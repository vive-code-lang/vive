-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement

namespace Vive.Core.Native

/-- Ordinary success and refusal continuations of a checked step. -/
structure Edges where
  yes : Nat
  no : Nat

namespace Edges

def branch (edges : Edges) (test : String) := C.branch test edges.yes edges.no

def success (edges : Edges) (stmt : String) : C.Statement :=
  stmt ++ " " ++ C.go edges.yes

def assign (edges : Edges) (place value : String) : C.Statement :=
  edges.success (place ++ " = " ++ value ++ ";")

/-- Refuse before any writes in the success path. -/
def guarded (edges : Edges) (test stmt : String) : C.Statement :=
  "if (!(" ++ test ++ ")) " ++ C.go edges.no ++ " " ++ edges.success stmt

end Edges
end Vive.Core.Native
