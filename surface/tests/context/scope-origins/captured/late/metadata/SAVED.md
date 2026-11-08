# Inspect the late-recipe metadata records

The [summary](summary.json) records plain metadata qualification at `6662d48e1`.
Both Python modes pass the original four positive projections/fifteen refusals,
one additive equal-length refusal, the omitted-hash reader fault, sixteen extra
strict and five static controls. Each run makes 36 positive calls and 3,824 fake
Git reads; all eight guarded effect counters are zero.

Separate actual intake makes 368 read-only Git calls per mode: sixteen approval
document reads and 352 source/bootstrap object-ID resolutions. It does not read
those source payloads. Independent source-map review checked their bytes; a later
capture must reread them before encoding. Jeff independently reproduced the pure
checker on macOS; his replay did not run the real-Git intake.

Restore and inspect saved bytes without a producer or query:

```sh
python3 scripts/artifacts.py restore late-recipe-metadata --from release
cache="$PWD/.research-cache/evidence/pattern-in-scope/late-recipe-metadata-20261108"
python3 -I -S -B surface/tests/context/scope-origins/captured/late/metadata/check_saved.py \
  --payload "$cache" --manifest "$cache/manifest.json" \
  --manifest-blob 1232c086c4378e0e023225e56ff70ce263a1e4b1
```

Add `-O` for optimized Python. The inspector validates all61 retained members,
33 fixed critical inputs and complete typed reports, with independently derived
count equations. Original and standard-restored inspection pass in both modes.
It imports no recipe, checker, worker or query helper and makes no Git call.

Pure runs retain complete stdout/stderr and invocation records. Real-intake raw
streams were not redirected and remain absent; the separately labeled Root note
attests to exact argv/cwd/PATH and observed tool exit0 after the run. Per-case
refusal reasons and Git transcripts are enforced by the reviewed source rather
than retained as individual raw streams. Saved consistency does not authenticate
historical execution or recreate original filesystem identities.

The [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
preserves selected source-review histories and original candidate proposals. No
credentials, machine configuration, chat history, bundle or executable is included.
All originals remain retained. The subsequent profile-identity data is separate;
the original metadata receipts correctly retain `identities_frozen:false`.

This completes a metadata gate. Worker encoding, full-reply/runtime qualification,
public custody authority, broader N09 cases and whole-agent cost remain open.
