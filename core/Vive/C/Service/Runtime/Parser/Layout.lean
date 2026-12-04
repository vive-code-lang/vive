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

private def guardName : Monitor → String
  | .channel => "VIVE_NATIVE_CHANNEL_H"
  | .publication => "VIVE_NATIVE_PUBLICATION_H"

private def includes (monitor : Monitor) (mode : Bool) : List String :=
  ["\"runtime.h\"","<pthread.h>"] ++ (if !mode then [] else match monitor with
    | .channel => ["<inttypes.h>","<stdio.h>","<stdlib.h>"]
    | .publication => ["<stdio.h>"])

private def preprocess (mon : Monitor) (mode : Bool) (text : String) : Option (List String) := do
  let defines := [("VIVE_OBSERVE",if mode then "1" else "0")]
  let src ← C.Preprocessor.selectFrom {builtin := fun _ => none} defines text
  let names := (guardName mon,"")::defines
  guard (src.macros == names && src.names == names.map Prod.fst)
  guard (src.includes.map Prod.fst == includes mon mode)
  return src.lines

private def channel (mode : Bool) (ts : Scalar.Tokens) : Option Unit := do
  let ts ← Scalar.Header.consume "static pthread_mutex_t vive_channel_lock = PTHREAD_MUTEX_INITIALIZER;" ts
  let ts ← Scalar.Header.consume "static pthread_cond_t vive_channel_changed = PTHREAD_COND_INITIALIZER;" ts
  let ts ← Scalar.Header.consume "static struct { bool tx, rx, full; uint64_t pending;" ts
  let ts ← if mode then Scalar.Header.consume "uint64_t *sent; size_t count, capacity, received;" ts else some ts
  let ts ← Scalar.Header.consume "} vive_queue;" ts
  let ts ← Scalar.Header.consume "struct vive_channel_observation { bool peer_closed, has_last; uint64_t last; };" ts
  Scalar.Header.complete "static _Thread_local struct vive_channel_observation vive_channel_local;" ts

private def publication (ts : Scalar.Tokens) : Option Unit := do
  let ts ← Scalar.Header.consume "static struct { pthread_mutex_t mutex; pthread_cond_t ready;" ts
  let ts ← Scalar.Header.consume "unsigned count; const char *first; const char *observed; } vive_publication = {" ts
  Scalar.Header.complete ".mutex = PTHREAD_MUTEX_INITIALIZER, .ready = PTHREAD_COND_INITIALIZER };" ts

private def layout (mon : Monitor) (mode : Bool) (ls : List String) : Option Unit := do
  let decls := ls.takeWhile (fun l => !l.startsWith "static bool " && !l.startsWith "static void ")
  let tokens ← Scalar.Lexer.tokenize (String.intercalate " " decls)
  match mon with
  | .channel => channel mode tokens
  | .publication => publication tokens

def select (files : Files) (mode : Bool) (monitor : Monitor) : Option (List String) := do
  let text := if monitor == .channel then files.channel else files.publication
  let ls ← preprocess monitor mode text
  layout monitor mode ls
  return ls

end Parser

end Vive.C.Service.Runtime
