# Ordinary captured-origin reader

`reader.py` checks complete saved replies against the independent manual packet
at `245e7c635` and the path/corpus selection at `b6b5c860d`. It does not launch
workers, import the compiler or query Core. The packet remains an unrun fault
selection until the separate controller records actual target observations.

The reader preserves the intentional request `11.0`, Boolean values and extra
keys. It never repairs an input before the worker sees it. Replies use the strict
integer JSON profile. Every successful observation must match the entire runtime,
loaded-module set, facts and dependency record. Refusals expose no focused facts;
the outer-budget case accepts only its exact 52-byte frame.

`assemble_manual.py` independently substitutes the frozen envelope equations,
facts, request data and calibration literals. It never calls the reader. Keep its
262,649-byte output outside Git; `check_reader.py` requires its exact Git blob
`8cefd3d0ac1d9aa634aedcd1f2465e3f8237a87e`.

```sh
python3 -B surface/tests/context/scope-origins/captured/ordinary/assemble_manual.py \
  --root "$PWD" --output /tmp/vive-ordinary-manual.json
python3 -B surface/tests/context/scope-origins/captured/ordinary/check_reader.py \
  --root "$PWD" --fixtures /tmp/vive-ordinary-manual.json \
  --output /tmp/vive-ordinary-reader.json
```

Root's normal and optimized Python checks each pass 40 manual envelopes, two
calibration fixtures, 40 alternate-root envelopes and 187 precise corruptions.
Process, encoder, language-import and worker-execution guards remain zero.
These are saved-data tests, not real fault, Core65 or oversized-frame observations.

`old_corpus_spec()` returns data references only. The original N05/N13 corpus and
reader retain their original paths and runtime association; executing those saved
comparisons belongs to the controller. The remaining causal groups, public/editor
integration and complete agent-cost gate remain open.
