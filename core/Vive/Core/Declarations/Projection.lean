-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Snapshot
import Vive.Core.Declarations.Encoding
import Vive.Source.Module
import Vive.JsonOutput

/-! File and snapshot queries for checked Core declarations. -/
namespace Vive.Core.Declarations

open JsonOutput (Value encode object)

private structure Input where
  roots : List System.FilePath
  sources : Source.Texts
  redirects : Array (String × String)
  imports : List (String × List String)
  deriving BEq

/-- One server can reuse the public projection of its last source capture.
    The deferred check also serves requests that need only source texts. -/
structure Session where
  private mk ::
  private previous : IO.Ref (Option (Input × Thunk (Result Interface)))

def Session.create : IO Session := do
  return ⟨← IO.mkRef none⟩

private def project (files : Source.Files) (roots : List System.FilePath) : IO (Thunk (Result Interface)) := do
  let names ← if roots.length < 2 then pure (files.texts.head?.toList.map Prod.fst) else do
    let dir ← IO.currentDir
    let redirects := Std.HashMap.ofList files.aliases.toList
    pure <| roots.map fun path =>
      let key := (dir / path).toString
      redirects.getD key key
  return Thunk.mk fun _ => do
    ofFiles (← files.bindEntry false) none names

/-- Resolve every import and read the current files on every request. Identical
    texts can still select different bodies after an import is redirected. -/
def readPublic (roots : List System.FilePath) (session? : Option Session) (supplied : Source.Texts := []) :
    IO (Source.Files × Thunk (Result Interface)) := do
  let files ← Source.captureRoots roots supplied {}
  let some session := session? | return (files, ← project files roots)
  let (sources,redirects) := files.sourceSnapshot
  let input : Input := {roots, sources, redirects, imports := files.dependencies.toList}
  if let some (old,public) ← session.previous.get then
    if old == input then return (files,public)
  let public ← project files roots
  session.previous.set (some (input,public))
  return (files,public)

/-- Check the public interface of one or more linked roots. -/
def queryRoots (roots : List System.FilePath) (session? : Option Session := none) :
    IO (Result Interface) := do
  let (_,public) ← readPublic roots session?
  return public.get

/-- Compute a file's internal view independently of the public session. -/
def queryFile (path : System.FilePath) (within : Bool) (session? : Option Session := none) :
    IO (Result Interface) := do
  if !within then return ← queryRoots [path] session?
  let origin ← IO.FS.realPath path
  let input ← Source.load origin
  return ofFiles input (some origin.toString)

/-- The library's published declarations, including explicit re-exports. -/
def fromFile (path : System.FilePath) : IO Interface := do
  IO.ofExcept (← queryFile path false)

/-- Include declarations accessible to code inside the entry file. -/
def withinFile (path : System.FilePath) : IO Interface := do
  IO.ofExcept (← queryFile path true)

/-- Return the texts loaded by Core. A checked snapshot derives its public
    interface from precisely those texts. -/
def sourceEnvelope (path : System.FilePath) (withInterface : Bool)
    (additional : List System.FilePath := []) (session? : Option Session := none) : IO (Result Value) := do
  let origin ← IO.FS.realPath path
  let roots := origin :: (← additional.mapM IO.FS.realPath)
  let (input,public) ← readPublic roots session?
  let (sources,aliases) := input.sourceSnapshot
  let fields := [("version", encode (1 : Nat)), ("entry", encode origin.toString), ("sources", encode sources)]
  let fields := if additional.isEmpty then fields else ("roots", encode (roots.map (·.toString))) :: fields
  let fields := if aliases.isEmpty then fields else ("aliases", encode aliases) :: fields
  let dirs := input.moduleRoots
  let fields := if dirs.isEmpty then fields else ("moduleRoots", encode dirs) :: fields
  return do
    let fields ← if withInterface then do
      let interface ← public.get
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
