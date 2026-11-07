# Ordinary captured-origin reader

`reader.py` checks complete saved replies against the independent manual packet
at `245e7c635`, the path/corpus selection at `b6b5c860d` and the
[calibration transport addendum](calibration-transport.json) at `46cff39dc` and
[source-defined diagnostic correction](calibration-diagnostic.json) at `1042c47d8`. It does not launch
workers, import the compiler or query Core. The packet remains an unrun fault
selection until the separate controller records actual target observations.

The reader preserves the intentional request `11.0`, Boolean values and extra
keys. It never repairs an input before the worker sees it. Replies use the strict
integer JSON profile. Every successful observation must match the entire runtime,
loaded-module set, facts and dependency record. Refusals expose no focused facts;
the outer-budget case accepts only its exact 52-byte frame.

`assemble_manual.py` independently substitutes the frozen envelope equations,
facts, request data and calibration literals. It never calls the reader. Keep its
262,850-byte output outside Git; `check_reader.py` requires its exact Git blob
`b5a4d41f4ce17f28466e250a03b608b57c50afc2`. The original 262,649-byte
`8cefd3d0` manual remains historical. Only the two calibration argv0 fields
change: they select a fresh, byte-identical mode0700 image instead of executing
the archived mode0644 pathname. The archive stays untouched. All forty worker
records remain unchanged. The first real attempt completed two calibrations and
no workers: the good snapshot matched and the bad provider returned65, but the
manual had used the loader's `PATH: line N:` prefix. Historical Frontend source
explicitly constructs `PATH:number:` for this declaration error. The diagnostic
addendum changes only that bad-calibration literal and its manual-data mirror;
all other calibration fields remain unchanged. Preserve the failed attempt.

```sh
python3 -B surface/tests/context/scope-origins/captured/ordinary/assemble_manual.py \
  --root "$PWD" --output /tmp/vive-ordinary-manual.json
python3 -B surface/tests/context/scope-origins/captured/ordinary/check_reader.py \
  --root "$PWD" --fixtures /tmp/vive-ordinary-manual.json \
  --output /tmp/vive-ordinary-reader.json
```

Root's normal and optimized Python checks each pass 40 manual envelopes, two
calibration fixtures, 40 alternate-root envelopes, two alternate-root
calibrations and 191 precise corruptions. The old loader-style prefix and a bare
message suffix are refused. Old archived and arbitrary alternate
calibration paths are refused; the fixed `/tmp` path never gets a Root prefix.
Process, encoder, language-import and worker-execution guards remain zero.
These are saved-data tests, not real fault, Core65 or oversized-frame observations.

`old_corpus_spec()` returns data references only. The original N05/N13 corpus and
reader retain their original paths and runtime association; executing those saved
comparisons belongs to the controller. The remaining causal groups, public/editor
integration and complete agent-cost gate remain open.
