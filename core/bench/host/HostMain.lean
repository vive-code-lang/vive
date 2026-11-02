import Vive.Host
import Vive.HostPartition
import Vive.HostWorker

/-! A Linux LP64 backend for the checked batch host. Ordinary scalar operations
    lower inside each primitive. The source plan chooses acquisition, use,
    worker fences, explicit release and the stack of owners on every error edge.
    The C renderer and POSIX representation contracts are trusted. -/
namespace Vive.Bench.Host

open Vive.Host

private abbrev Code := List String

private def block (head : String) (body : Code) : Code :=
  [head ++ " {"] ++ body.map ("    " ++ ·) ++ ["}"]

private def name : Resource → String
  | .inputFd => "input_fd"
  | .outputFd => "output_fd"
  | .image => "image"
  | .jobs => "jobs"
  | .slots => "slots"
  | .team => "team"
  | .encoded => "encoded"

private def label (live : List Resource) : String :=
  "finish" ++ String.join (live.map fun r => "_" ++ name r)

private def failIf (test : String) (code : Nat) (live : List Resource) : Code :=
  block ("if (" ++ test ++ ")") [s!"rc = {code};", s!"goto {label live};"]

private def cancelled (live : List Resource) := failIf "host_cancelled()" 3 live

/-- Read and write perform one POSIX operation per iteration. A positive short
    transfer advances only its own cursor. EINTR repeats that operation. -/
private def transfer (writing : Bool) : Code :=
  let prim := if writing then "write" else "read"
  let qualifier := if writing then "const " else ""
  block ("static int " ++ prim ++ "_all(int fd, " ++ qualifier ++ "uint8_t *p, size_t n)")
    (block "while (n != 0)"
      ["if (host_cancelled()) return 3;",
       "size_t chunk = n < (size_t)SSIZE_MAX ? n : (size_t)SSIZE_MAX;",
       s!"ssize_t moved = {prim}(fd, p, chunk);",
       "if (moved < 0 && errno == EINTR) continue;",
       "if (moved <= 0) return 1;",
       "n -= (size_t)moved;", "p += moved;"] ++ ["return 0;"])

private def worker : Code :=
  block "static void *index_lane(void *arg)"
    (["struct lane *w = arg;", "if (w->id >= w->count) return NULL;"] ++
    block "for (size_t pass = 0; pass < w->passes; ++pass)"
      (block HostPartition.strided.header
        ["if (host_cancelled()) return NULL;",
         "struct job *j = &w->jobs[i];",
         "size_t *out = j->capacity ? w->slots + j->first : NULL;",
         "j->status = vive_index(j->data, j->length, out, j->capacity, &j->written, &j->offset);"]) ++
    ["return NULL;"])

private def stage : HostWorker.Stage → Code
  | .startChildren =>
    block "for (size_t w = 1; w < worker_count; ++w)"
      (["if (host_cancelled()) { rc = 3; break; }"] ++
       block "if (pthread_create(&team[w].thread, NULL, index_lane, &team[w]) != 0)"
         ["rc = 1;", "host_cancel();", "break;"] ++ ["++started;"])
  | .foreground => ["if (rc == 0) index_lane(&team[0]);"]
  | .joinStarted =>
    block "for (size_t w = 1; w <= started; ++w)"
      ["if (pthread_join(team[w].thread, NULL) != 0) _Exit(4);"]

private def workers (live : List Resource) : Code :=
  failIf "host_clock(&started_at) < 0" 1 live ++
  ["size_t started = 0;"] ++ HostWorker.control.flatMap stage ++
  [s!"if (rc != 0) goto {label live};"] ++ cancelled live ++
  failIf "host_clock(&ended_at) < 0" 1 live

private def openFd (fd path flags : String) (live : List Resource) : Code :=
  block "for (;;)"
    (cancelled live ++ [s!"{fd} = open({path}, {flags});", s!"if ({fd} >= 0 || errno != EINTR) break;"]) ++
  block ("if (" ++ fd ++ " < 0)") ["rc = host_cancelled() ? 3 : 1;", s!"goto {label live};"]

private def acquire (r : Resource) (live : List Resource) : Code :=
  let alloc (count width : String) := [s!"{name r} = host_array({count}, {width});"] ++
    failIf (name r ++ " == NULL") 1 live
  match r with
  | .inputFd => openFd (name r) "argv[1]" "O_RDONLY | O_NONBLOCK" live
  | .outputFd => openFd (name r) "argv[2]" "O_WRONLY | O_NONBLOCK | O_CREAT | O_TRUNC, 0666" live
  | .image => alloc "length" "sizeof(*image)"
  | .jobs => alloc "count" "sizeof(*jobs)"
  | .slots => alloc "slot_count" "sizeof(*slots)"
  | .team => alloc "worker_count" "sizeof(*team)"
  | .encoded => alloc "word_count" "sizeof(*encoded)"

private def primitive (op : Primitive) (live : List Resource) : Code :=
  let fail (test : String) := failIf test 1 live
  let io (call : String) := ["rc = " ++ call ++ ";", s!"if (rc != 0) goto {label live};"]
  match op with
  | .arguments =>
    failIf "argc != 5 || host_positive(argv[3], &worker_count) < 0 || host_positive(argv[4], &passes) < 0" 2 live ++
    fail "host_setup_signals() < 0"
  | .statInput =>
    block "for (;;)" (cancelled live ++ ["int result = host_file_size(input_fd, &length);",
      "if (result == 0) break;"] ++ fail "errno != EINTR")
  | .readImage => io "read_all(input_fd, image, length)"
  | .readCount =>
    fail "length < 4" ++
    ["count = little_word(image);", "cursor = image + 4;", "remaining = length - 4;"] ++
    fail "count > remaining / 8 || (count != 0 && passes > SIZE_MAX / count)"
  | .fillJobs =>
    block "for (size_t i = 0; i < count; ++i)"
      (fail "remaining < 8" ++
       ["struct job *j = &jobs[i];", "j->length = little_word(cursor);",
        "j->capacity = little_word(cursor + 4);", "cursor += 8;", "remaining -= 8;"] ++
       fail "j->length > remaining || j->capacity > SIZE_MAX - slot_count" ++
       ["j->data = cursor;", "cursor += j->length;", "remaining -= j->length;",
        s!"j->first = {HostPartition.packed.first.c};",
        s!"slot_count += {HostPartition.packed.advance.c};"]) ++
    fail "remaining != 0"
  | .fillTeam =>
    block "for (size_t w = 0; w < worker_count; ++w)"
      ["team[w] = (struct lane){.jobs = jobs, .slots = slots, .count = count,",
       "    .id = w, .stride = worker_count, .passes = passes};"]
  | .measureOutput =>
    ["word_count = 1 + 3 * count;", "entries = 0;"] ++
    block "for (size_t i = 0; i < count; ++i)" (fail "jobs[i].written > SIZE_MAX - word_count" ++
      ["word_count += jobs[i].written;", "entries += jobs[i].written;"])
  | .encodeOutput =>
    ["uint32_t *dst = encoded;", "*dst++ = (uint32_t)count;"] ++
    block "for (size_t i = 0; i < count; ++i)"
      (["const struct job *j = &jobs[i];", "*dst++ = j->status;",
        "*dst++ = (uint32_t)j->written;", "*dst++ = (uint32_t)j->offset;"] ++
       block "for (size_t k = 0; k < j->written; ++k)"
         ["*dst++ = (uint32_t)slots[j->first + k];"])
  | .writeOutput => io "write_all(output_fd, (const uint8_t *)encoded, word_count * sizeof(*encoded))"
  | .report =>
    ["char metrics[96];", "int n = snprintf(metrics, sizeof(metrics), \"%\" PRIu64 \" %zu %zu\\n\",",
     "    ended_at - started_at, count * passes, entries);"] ++
    fail "n < 0 || (size_t)n >= sizeof(metrics)" ++
    io "write_all(STDOUT_FILENO, (const uint8_t *)metrics, (size_t)n)"

private def isFd : Resource → Bool
  | .inputFd | .outputFd => true
  | _ => false

private def release (r : Resource) (next : List Resource) : Code :=
  if isFd r then failIf ("close(" ++ name r ++ ") < 0") 1 next
  else [s!"free({name r});"]

private def body (live : List Resource) : Program → Code
  | [] => [s!"goto {label live};"]
  | op :: rest =>
    let next := Host.liveAfter live op
    let commands := match op with
      | .acquire r => acquire r live
      | .release r => release r next
      | .call f => primitive f live
      | .workers => workers live
    cancelled live ++ commands ++ body next rest

private def suffixes : List Resource → List (List Resource)
  | [] => [[]]
  | r :: tail => (r :: tail) :: suffixes tail

private def stacks (live : List Resource) : Program → List (List Resource)
  | [] => suffixes live
  | op :: rest => suffixes live ++ stacks (Host.liveAfter live op) rest

/-- All incoming paths with the same owners share a cleanup block. An attempted
    close consumes the descriptor on Linux, including on EINTR. -/
private def epilogue : List Resource → Code
  | [] => ["finish:", "return rc;"]
  | r :: tail =>
    [label (r :: tail) ++ ":"] ++
    (if isFd r then [s!"if (close({name r}) < 0 && rc == 0) rc = 1;"] else [s!"free({name r});"]) ++
    [s!"goto {label tail};"]

private def declarations : Code :=
  ["int rc = 0, input_fd = -1, output_fd = -1;",
   "size_t worker_count = 0, passes = 0, length = 0, remaining = 0, count = 0;",
   "size_t slot_count = 0, word_count = 0, entries = 0;",
   "uint64_t started_at = 0, ended_at = 0;",
   "uint8_t *image = NULL; const uint8_t *cursor = NULL;",
   "struct job *jobs = NULL; struct lane *team = NULL;",
   "size_t *slots = NULL; uint32_t *encoded = NULL;"]

private def prelude : Code :=
  ["#define _POSIX_C_SOURCE 200809L", "#include \"adapter.h\"",
   "#include <errno.h>", "#include <fcntl.h>", "#include <inttypes.h>", "#include <limits.h>",
   "#include <pthread.h>", "#include <stdio.h>", "#include <stdlib.h>", "#include <unistd.h>",
   "#include <string.h>",
   "_Static_assert(sizeof(size_t) == 8 && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, \"LP64 little endian ABI\");",
   "uint32_t vive_index(const uint8_t *, size_t, size_t *, size_t, size_t *, size_t *);"] ++
  ["struct job {", "    const uint8_t *data; uint32_t length, capacity, status;",
   "    size_t first, written, offset;", "};",
   "struct lane {", "    struct job *jobs; size_t *slots;",
   "    size_t count, id, stride, passes; pthread_t thread;", "};"] ++
  block "static uint32_t little_word(const uint8_t *p)" ["uint32_t value;", "memcpy(&value, p, 4);", "return value;"]

def emit (program : Program) (_ : Host.check program = true) : String :=
  String.intercalate "\n" <| prelude ++ transfer false ++ transfer true ++ worker ++
    block "int main(int argc, char **argv)" (declarations ++ body [] program ++
      ((stacks [] program).eraseDups.flatMap epilogue)) ++ [""]

def translationUnit : String := emit Host.batch Host.batch_checked

end Vive.Bench.Host

def main : IO Unit := IO.print Vive.Bench.Host.translationUnit
