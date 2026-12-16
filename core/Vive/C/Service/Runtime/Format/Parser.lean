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

open Read (skip after)
open Runtime.Parser (functionBody literal literals)

private def words (ls : List String) : Option Unit :=
  functionBody ls "static void vv_rt_channel_words" "size_t start, size_t end" (tokenize := literals) do
    skip "putchar(91); for (size_t i = start; i < end; ++i) { if (i != start) putchar(44); printf("
    let prefix_ ← literal
    guard (prefix_ == "%")
    skip "PRIu64, vive_queue.sent[i]); } putchar(93);"

private def index : Read Bound
  | .number 0 :: ts => some (.zero,ts)
  | .name "vive_queue" :: .symbol "." :: .name "count" :: ts => some (.count,ts)
  | .name "vive_queue" :: .symbol "." :: .name "received" :: ts => some (.received,ts)
  | _ => none

private def field (key : String) : Read Range := do
  guard ((← after "fputs(" literal) == key)
  let start ← after ", stdout); vv_rt_channel_words(" index
  skip ","
  let conditional ← Read.accept "vive_queue.rx ?"
  let live ← index
  let closed ← if conditional then after ":" index else pure live
  skip ");"
  return ⟨start,live,closed⟩

def spans (ls : List String) : Option Spans := do
  words ls
  functionBody ls "static void vv_rt_channel_report" "void" (tokenize := literals) do
    let sent ← field ",\"channel\":{\"sent\":"
    let received ← field ",\"received\":"
    let discarded ← field ",\"discarded\":"
    skip "putchar(125); free(vive_queue.sent);"
    return ⟨sent,received,discarded⟩

private def pointer : Read Payload := do
  match ← after "vive_publication." Read.named with
  | "first" => return .first
  | "observed" => return .observed
  | _ => failure

def display (ls : List String) : Option Display :=
  functionBody ls "static void vv_rt_publication_report" "void" (tokenize := literals) do
    let prefix_ ← after "printf(" literal
    guard (prefix_ == ",\"publication\":%s")
    let guard_ ← after "," pointer
    let content ← after "?" pointer
    let null ← after ":" literal
    guard (null == "null")
    skip ");"
    return ⟨guard_,content⟩

def layouts (ch pub : List String) := spans ch = some .standard ∧ display pub = some .standard
instance : Decidable (layouts ch pub) := by unfold layouts; infer_instance

def channel (files : Files) (q : Queue) : Option ChannelReport := do
  (← spans (← Runtime.Parser.select files true .channel)).read q

def publication (files : Files) (p : Publication) : Option (Option Nat) := do
  (← display (← Runtime.Parser.select files true .publication)).read p

end Vive.C.Service.Runtime.Format
