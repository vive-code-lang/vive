# Close-payload test profile

`cost-close-payload-v1` is separate test machinery, not a language feature.
The original physical observer and scripted helper always return0 when close
succeeds. Their existing receipts do not qualify a malformed success payload.
The [36 informed boundaries](boundaries/README.md) therefore require this
explicit new profile. Adapter qualification is still unrun.

`observer.c` includes the unchanged legacy physical observer in one translation
unit. A renamed base close checks the exact live FILE and token, consumes it,
and records its original events and finalization. Only then does the REPORT-only
wrapper select `controls[CLOSE_CODE]` as the success payload. Refusal stays
unchanged. The13 argument words and JSON schema stay unchanged; `close:ok` has
no payload field, so lifecycle JSON alone cannot prove success1 was injected.
The legacy `vexit_close` alias still calls the renamed base. This profile is
qualified only for the REPORT callable using `vloop_*`, not M1 or preheaders.

`adapters.py` delegates strict control validation and all raw-leaf generation
to the unchanged legacy Reference helper. For an acquired, successfully closed
state with nonzero `close_code`, it changes only the unique terminal raw-close
success assignment. Zero, open refusal and close refusal return exactly the
legacy transformation. Unexpected generated structure refuses the substitution.
The scripted state token is not the native FILE identity or native token1.

The independent literals in `adapter-cases.json` test direct raw leaves, not
either owner-loop implementation. The tiny C probe exposes raw close status and
payload after a real open/close; the tiny Core probe does the same inside the
scripted provider. Neither applies Source numeric guards. Thus success1 must
produce `[0,1,0]` under the new profile and `[0,0,0]` under the old one. Close
refusal64 gives `[2,64,0]`; open refusal64 gives `[4,64,0]`. A separate scripted
invalid-state close must produce a genuine Core Fault, not ordinary refusal.

Run the qualifier after committing its complete inputs:

```sh
python3 surface/authoring/count-resource/qualify_adapters.py \
  --lake /path/to/core-compatible/lake --out /fresh/ignored/output
```

It records source/tool provenance and every attempted command before launch,
compares complete literal JSON at O0/O2/fatal ASan+UBSan and Reference, and
retires only its own completed native outputs. Keep first failures. This profile
must pass independently before any new Surface/Core boundary case is scored.
It establishes neither a language theorem nor general OS-adapter correctness.
Both language specifications and the reviewed Core interface remain compatible:
no source grammar, custody rule, callable ABI or admission rule changes here.
