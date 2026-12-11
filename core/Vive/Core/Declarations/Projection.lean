-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Snapshot
import Vive.Core.Declarations.Encoding
import Vive.Source.Module

/-! File and snapshot queries for checked Core declarations. -/
namespace Vive.Core.Declarations

open JsonOutput (Value encode object)

/-- Distinguish a checked source refusal from failure to read its files. -/
def queryFile (path : System.FilePath) (within : Bool) : IO (Result Interface) := do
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
def sourceEnvelope (path : System.FilePath) (withInterface : Bool)
    (additional : List System.FilePath := []) (staging := false) : IO (Result Value) := do
  let origin ← IO.FS.realPath path
  let roots := origin :: (← additional.mapM IO.FS.realPath)
  let input ← Vive.Source.loadRoots roots
  let (sources,aliases) := input.sourceSnapshot
  let fields := [("version", encode (1 : Nat)), ("entry", encode origin.toString), ("sources", encode sources)]
  let fields := if additional.isEmpty then fields else ("roots", encode (roots.map (·.toString))) :: fields
  let fields := if aliases.isEmpty then fields else ("aliases", encode aliases) :: fields
  -- A private copy of sibling files needs no installation path override.
  let fields := if staging then
    ("siblingImports", encode (input.localImports && input.lexicalTexts.isEmpty)) :: fields else fields
  return do
    let fields ← if withInterface then do
      let interface ← ofFiles input
      pure (("interface", encode interface) :: fields)
    else pure fields
    return object fields

/-- The native tool and the interpreted script share the refresh-independent query and diagnostics. -/
def command (render : Interface → String) (args : List String) : IO UInt32 := do
  let checked := fun path within => do return (← queryFile path within).map render
  let sources := fun path (rest : List String) withInterface => do
    return (← sourceEnvelope path withInterface (rest.map System.FilePath.mk)).map (·.compress)
  let query : IO (Result String) ← match args with
    | [path] => pure (checked path false)
    | ["--within", path] => pure (checked path true)
    | "--snapshot" :: path :: rest => pure (sources path rest true)
    | "--sources" :: path :: rest => pure (sources path rest false)
    | _ => IO.eprintln "usage: declarations [--within] FILE | declarations (--snapshot | --sources) FILE..."; return 2
  try
    match ← query with
    | .ok output => IO.println output; return (0 : UInt32)
    | .error diagnostic => IO.eprintln diagnostic; return 65
  catch e =>
    IO.eprintln e.toString
    return 1

end Vive.Core.Declarations
