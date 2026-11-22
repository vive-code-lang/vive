-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration
import Vive.Surface.Declarations
import Vive.Surface.Ownership.Check

open Vive.Surface

private def source := "module local_record; domain N=0..1; record Pair { left:N; right:N; } " ++
  "probe(n:N)->Result[N,N] { return Ok(n); } " ++
  "f(n:N)->N { selected:Pair := match probe(n) { Ok(x) => Pair(x,1); Err(y) => Pair(0,y); }; return selected.left; }"

def main : IO Unit := do
  let parsed ← IO.ofExcept (parseModule "source" source)
  let names := ({} : Std.HashMap String String).insert "Unrelated" "Physical"
  let _ ← IO.ofExcept (Elaboration.checkProgram #[("source",parsed)]
    {ownerTypes := names, privateCarriers := names})
  let raw ← IO.ofExcept (parseModule "raw" (source ++ " resource R;"))
  let .error why := Ownership.analyze "raw" raw | throw (IO.userError "missing ownership metadata admitted")
  if (why.splitOn "checked ownership metadata").length == 1 then throw (IO.userError why)
