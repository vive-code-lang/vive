-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.StoredTypes
import Vive.Identifier

namespace Vive.Core

inductive StorageProvider where
  | pool (ops : StorageAllocator)
  | dispose (symbol : String)

namespace StorageProvider

/-- C identifiers cannot contain the separator in a disposal binding. -/
def clobbersFP (disposer : String) := disposer.startsWith "fp:"

def target (disposer : String) :=
  if clobbersFP disposer then disposer.drop 3 else disposer

def worker? (disposer : String) : Option String :=
  let ref := target disposer
  if ref.startsWith "via:" then some (ref.drop 4) else none

def cleanupPrefix := "vive__cleanup_"
def effectPrefix := cleanupPrefix ++ "effect_"

def symbol (disposer : String) :=
  match worker? disposer with
  | none => target disposer
  | some worker => (if clobbersFP disposer then effectPrefix else cleanupPrefix) ++ Identifier.component worker

def callee? : StorageProvider → Option String
  | .dispose s => worker? s
  | .pool _ => none

def host (r : Record) := r.allocator.isSome || r.disposer.any (fun d => (worker? d).isNone)

def hostOrigins (providers : List (Record × StorageProvider)) :=
  providers.filterMap fun (r,a) => if a.callee?.isNone then some r.origin else none

def description : StorageProvider → String
  | .pool a => s!"allocator '{a.allocate}'"
  | .dispose symbol => s!"disposer '{symbol}'"

def has (r : Record) := r.allocator.isSome || r.disposer.isSome

def ofRecord (r : Record) : List StorageProvider :=
  (r.allocator.map pool).toList ++ (r.disposer.map dispose).toList

/-- A pool follows the direct resident of a backing allocation. A value
    disposer follows every instance, including an inline field. -/
def key (name : String) (provider : StorageProvider) : String × Bool :=
  (name, provider matches .pool _)

def site : Ty → Option (String × Bool)
  | .destinations (.named n _) | .cell (.named n _) | .buf (.named n _)
  | .slots (.named n _) | .compact (.named n _) => some (n, true)
  | .named n _ => some (n, false)
  | _ => none

def select (records : List Record) (types : List Ty) : List (Record × StorageProvider) :=
  if !records.any has then [] else
  let used := Std.HashSet.ofList (types.filterMap site)
  records.flatMap fun r =>
    ((ofRecord r).filter (fun a => used.contains (key r.name a))).map (r, ·)

/-- Follow instantiated fields, including hidden and recursive storage.
    A phantom argument contributes no storage of its own. -/
def required? (records : List Record) : Option (List Ty → Result (List (Record × StorageProvider))) := do
  let providers := records.filter has
  guard (!providers.isEmpty)
  let byName := Std.HashMap.ofList (records.map fun r => (r.name, r))
  return fun roots => return select providers (← Ty.storedTypes byName roots)

end StorageProvider
end Vive.Core

