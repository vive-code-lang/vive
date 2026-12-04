-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Format.Spans
import Vive.C.Service.Runtime.Parser.Literals
import Vive.C.Service.Runtime.Parser.Layout

/-!
# Parsing the FIFO and publication output routines

Read the interval operands of the three array prints, including
the conditional end of the discarded suffix. Check the bracket
loop, format, output keys and final free. Record the publication
pointer used for the null check and the emitted literal.
-/
namespace Vive.C.Service.Runtime.Format

open Scalar (Tokens)
open Scalar.Header
open Runtime.Parser (definition literal literals)

private def words (ls : List String) : Option Unit := do
  let ts ← definition ls "static void vive_channel_words" "size_t start, size_t end" literals
  let ts ← consume "putchar(91); for (size_t i = start; i < end; ++i) { if (i != start) putchar(44); printf(" ts
  let (prefix_,ts) ← literal ts
  guard (prefix_ == "%")
  complete "PRIu64, vive_queue.sent[i]); } putchar(93); }" ts

private def index : Tokens → Option (Bound × Tokens)
  | .number 0 :: ts => some (.zero,ts)
  | .name "vive_queue" :: .symbol "." :: .name "count" :: ts => some (.count,ts)
  | .name "vive_queue" :: .symbol "." :: .name "received" :: ts => some (.received,ts)
  | _ => none

private def interval (ts : Tokens) : Option (Range × Tokens) := do
  let (start,ts) ← index (← consume "vive_channel_words(" ts)
  let ts ← consume "," ts
  if let some rest := consume "vive_queue.rx ?" ts then
    let (live,rest) ← index rest
    let (closed,rest) ← index (← consume ":" rest)
    return (⟨start,live,closed⟩,← consume ");" rest)
  let (end_,ts) ← index ts
  return (⟨start,end_,end_⟩,← consume ");" ts)

private def field (key : String) (ts : Tokens) : Option (Range × Tokens) := do
  let (value,ts) ← literal (← consume "fputs(" ts)
  guard (value == key)
  interval (← consume ", stdout);" ts)

def spans (ls : List String) : Option Spans := do
  words ls
  let ts ← definition ls "static void vive_channel_report" "void" literals
  let (sent,ts) ← field ",\"channel\":{\"sent\":" ts
  let (received,ts) ← field ",\"received\":" ts
  let (discarded,ts) ← field ",\"discarded\":" ts
  complete "putchar(125); free(vive_queue.sent); }" ts
  return ⟨sent,received,discarded⟩

private def pointer (ts : Tokens) : Option (Payload × Tokens) := do
  match ← consume "vive_publication." ts with
  | .name "first" :: rest => return (.first,rest)
  | .name "observed" :: rest => return (.observed,rest)
  | _ => none

def display (ls : List String) : Option Display := do
  let ts ← definition ls "static void vive_publication_report" "void" literals
  let (prefix_,ts) ← literal (← consume "printf(" ts)
  guard (prefix_ == ",\"publication\":%s")
  let (guard_,ts) ← pointer (← consume "," ts)
  let (content,ts) ← pointer (← consume "?" ts)
  let (null,ts) ← literal (← consume ":" ts)
  guard (null == "null")
  complete "); }" ts
  return ⟨guard_,content⟩

def layouts (ch pub : List String) := spans ch = some .standard ∧ display pub = some .standard
instance : Decidable (layouts ch pub) := by unfold layouts; infer_instance

def channel (files : Files) (q : Queue) : Option ChannelReport := do
  (← spans (← Runtime.Parser.select files true .channel)).read q

def publication (files : Files) (p : Publication) : Option (Option Nat) := do
  (← display (← Runtime.Parser.select files true .publication)).read p

end Vive.C.Service.Runtime.Format
