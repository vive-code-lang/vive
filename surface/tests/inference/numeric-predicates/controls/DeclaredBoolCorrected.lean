-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- Proposed raw collector controls; uncompiled/unrun by the author.
import Vive.Surface.Declarations
import Vive.Surface.Elaboration.Templates

open Vive.Surface Vive.Surface.Elaboration

private def require (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def main : IO Unit := do
  let unit <- IO.ofExcept (parseModule "predicate.vive"
    "module predicate; pub same[T](a:T,b:T)->Bool { return a==b; }")
  let publicNames : Std.HashSet String := .ofList ["same"]
  let ordinary <- IO.ofExcept (Templates.collect #[("predicate.vive",unit)] {} publicNames)
  require (ordinary["same"]!.resultType == some (.named "Bool")) "intrinsic Bool result was not fixed"
  let domains : Std.HashMap String NumericDomain := Std.HashMap.ofList [("Bool",({lower := 0,upper := 1} : NumericDomain))]
  let shadow : TypeEnv := {domains}
  require (shadow.declared "Bool") "raw fixture did not declare the intended shadow"
  require ((Templates.collect #[("predicate.vive",unit)] shadow publicNames).toOption.isNone)
    "a declared same-spelled Bool domain became the intrinsic fixed result"
  let lexical <- IO.ofExcept (parseModule "lexical.vive"
    "module lexical; pub numeric_identity[Bool](value:Bool)->Bool { return value; }")
  let numeric <- IO.ofExcept (Templates.collect #[("lexical.vive",lexical)] shadow (.ofList ["numeric_identity"]))
  require numeric["numeric_identity"]!.resultType.isNone "lexical numeric binder lost precedence"
  IO.println "numeric predicate fixed/lexical result controls: passed"
