# Private view query-result inference

One paired runtime actor exercises private helpers with explicit Count, Bool and
flat named Search results. The control writes :vector.Vector on each explicit
view parameter; the candidate removes exactly those three annotations. Modes,
result contracts, other parameters and bodies remain identical. Public run stays
a four-word-input/four-word-output scalar caller.

These are exactly eight reused vector-find histories from the frozen
abcf16edc1f704f9db7aaec280b190b77964fd9d packet. All case objects, inputs, expected
values, allocation/free tuples and actual raw-output expectations are unchanged.
There are zero new independent histories. REUSE.json records the original path,
revision and hash; the receiver verifies exact original Git bytes and row equality.

The caller uses size before/after lookup and checks is_empty against size==0.
It retains the original search readback and complete expected pop checks, so
helper results cannot be ignored. Empty, duplicate, missing, first/last, full-word
key/stored-element and later-mutation contexts retain their original meanings.
The scalar size helper's user-authored len Err fallback0 is unexecuted with the
actual always-successful len provider. Original find ReadRefused is also unrun.

INPUTS.json pins both Source/vendor pairs, production library, real provider,
Core helper, header, Reference and unchanged c759 observer. No record/nested/
owning result, public contract/mode/edit/take inference or new physical ABI is
supplied. Focused checked-load tests establish private nominal/mode facts; finite
runtime output alone does not prove nominal identity or general inference safety.

```sh
python3 check.py --root /absolute/vive --output /tmp/fresh-private-query-run \
  --revision FULL_SOURCE --tools-source FULL_COMPILER --packet-revision FULL_PACKET \
  --lake /absolute/lake --cc /usr/sbin/cc --execute
```

Preparation is the default. Forecast: 36 commands, 32 Reference observations,
64 native observations, four maps and eight owned ELFs retired after success.
Eight reused histories repeat across explicit/inferred, inline/shared and O0/O2.
No full, sanitizer, size/speed/token or theorem claim is added. The helper ran
static AST/JSON/arithmetic and frozen Git byte checks only; Root owns targets.
