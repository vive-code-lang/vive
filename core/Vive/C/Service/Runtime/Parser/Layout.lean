-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Parser.Source

/-!
# The active declarations of the two service headers

Read the mutex and condition initializers, ordinary and diagnostic
queue fields, thread-local observation, and publication payload
types from the supplied preprocessed source.
-/
namespace Vive.C.Service.Runtime

structure Files where
  channel : String
  publication : String

namespace Parser
open Read (skip)

private def guardName : Monitor → String
  | .channel => "VIVE_NATIVE_CHANNEL_H"
  | .publication => "VIVE_NATIVE_PUBLICATION_H"

private def includes (monitor : Monitor) (mode : Bool) : List String :=
  ["\"runtime.h\"","<pthread.h>"] ++ (if !mode then [] else match monitor with
    | .channel => ["<inttypes.h>","<stdio.h>","<stdlib.h>"]
    | .publication => ["<stdio.h>"])

private def channel (mode : Bool) : Read Unit := do
  skip "static pthread_mutex_t vive_channel_lock = PTHREAD_MUTEX_INITIALIZER;"
  skip "static pthread_cond_t vive_channel_changed = PTHREAD_COND_INITIALIZER;"
  skip "static struct { bool tx, rx, full; uint64_t pending;"
  if mode then skip "uint64_t *sent; size_t count, capacity, received;"
  skip "} vive_queue;"
  skip "struct vive_channel_observation { bool peer_closed, has_last; uint64_t last; };"
  skip "static _Thread_local struct vive_channel_observation vive_channel_local;"

private def publication : Read Unit := do
  skip "static struct { pthread_mutex_t mutex; pthread_cond_t ready;"
  skip "unsigned count; const char *first; const char *observed; } vive_publication = {"
  skip ".mutex = PTHREAD_MUTEX_INITIALIZER, .ready = PTHREAD_COND_INITIALIZER };"

private def layout (mon : Monitor) (mode : Bool) (ls : List String) : Option Unit := do
  let decls := ls.takeWhile (fun l => !l.startsWith "static bool " && !l.startsWith "static void ")
  let tokens ← Scalar.Lexer.tokenize (String.intercalate " " decls)
  Read.complete (if mon == .channel then channel mode else publication) tokens

def select (files : Files) (mode : Bool) (monitor : Monitor) : Option (List String) := do
  let text := if monitor == .channel then files.channel else files.publication
  let src ← active text mode (some (guardName monitor))
  guard (src.includes.map Prod.fst == includes monitor mode)
  layout monitor mode src.lines
  return src.lines

end Parser

end Vive.C.Service.Runtime
