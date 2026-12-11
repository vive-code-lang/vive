-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Encoding
import Vive.Frontend

/-! File and snapshot queries for checked Core declarations. -/
namespace Vive.Core.Declarations

open JsonOutput (Value encode object)

/-- Project the host-visible declarations of the linked source. -/
def ofFiles (input : Vive.Source.Files) (callerOrigin : Option String := none) : Result Interface := do
  let parsed ← Vive.Frontend.fromFiles input
  return { (← ofProgram parsed.program callerOrigin) with byteLayouts := parsed.byteLayouts }

/-- Project supplied module texts without reading the filesystem. -/
def ofSource (sources : Vive.Source.Texts) (callerOrigin : Option String := none) : Result Interface :=
  ofFiles {texts := sources} callerOrigin

private def queryFile (path : System.FilePath) (within : Bool) : IO (Result Interface) := do
  let origin ← if within then some <$> IO.FS.realPath path else pure none
  let input ← Vive.Source.load (origin.getD path)
  return ofFiles input (origin.map (·.toString))

/-- The public interface of a library and its imports, as seen from outside. -/
def fromFile (path : System.FilePath) : IO Interface := do
  IO.ofExcept (← queryFile path false)

/-- Include declarations accessible to code inside the entry file. -/
def withinFile (path : System.FilePath) : IO Interface := do
  IO.ofExcept (← queryFile path true)

/-- Return the texts loaded by Core. A checked snapshot derives its public
    interface from precisely those texts. -/
def sourceEnvelope (path : System.FilePath) (withInterface : Bool) : IO (Result Value) := do
  let origin ← IO.FS.realPath path
  let input ← Vive.Source.load origin
  let fields := [("version", encode (1 : Nat)), ("entry", encode origin.toString), ("sources", encode input.sourceTexts)]
  return do
    let fields ← if withInterface then do
      let interface ← ofFiles input
      pure (("interface", encode interface) :: fields)
    else pure fields
    return object fields

/-- The native tool and the interpreted script share the refresh-independent query and diagnostics. -/
def command (render : Interface → String) (args : List String) : IO UInt32 := do
  let checked := fun path within => do return (← queryFile path within).map render
  let sources := fun path withInterface => do return (← sourceEnvelope path withInterface).map (·.compress)
  let query : IO (Result String) ← match args with
    | [path] => pure (checked path false)
    | ["--within", path] => pure (checked path true)
    | ["--snapshot", path] => pure (sources path true)
    | ["--sources", path] => pure (sources path false)
    | _ => IO.eprintln "usage: declarations [--within | --snapshot | --sources] FILE"; return 2
  try
    match ← query with
    | .ok output => IO.println output; return (0 : UInt32)
    | .error diagnostic => IO.eprintln diagnostic; return 65
  catch e =>
    IO.eprintln e.toString
    return 1

end Vive.Core.Declarations
