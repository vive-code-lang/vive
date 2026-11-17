# Auxiliary source recovery checkpoint

A private recovery copy preserves the exact local main commit
`12d00d418a4a1253a4cab271a8c842bc29c68baf` while paired draft275 publication is
pending. This is a Git checkpoint, not a production release or a new test run.
It holds13 unpublished Conventional Commits plus their tracked objects.
Machine-local configuration, credentials, build outputs and private chat are excluded.

[Private recovery asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/source-checkpoint-auxiliary-12d00d418.tar.gz),
70898 compressed bytes, SHA-256
`83d845d2afe0e570be849f57408c7020c1c314beaa8ae46d1c2425d7eb471bbd`.
The five members include LICENSE, NOTICE, instructions, provenance and a65154-byte
incremental Git bundle. Required base commits76bc924e2 and decc157f4 are already
on canonical main. The asset was uploaded, freshly downloaded, compared byte for
byte with its complete inventory and imported into a fresh upstream-backed bare
Git repository. FETCH_HEAD matched12d00d418; three inference paths and HANDOVER.md
matched their exact Git blob IDs. No compiler or test was rerun for this check.

```sh
python3 scripts/artifacts.py restore source-checkpoint-auxiliary-12d00d418 --from release
git bundle verify .research-cache/evidence/pattern-in-scope/source-checkpoint-auxiliary-12d00d418/source-checkpoint-auxiliary-12d00d418.bundle
git fetch .research-cache/evidence/pattern-in-scope/source-checkpoint-auxiliary-12d00d418/source-checkpoint-auxiliary-12d00d418.bundle HEAD
git show FETCH_HEAD:HANDOVER.md
```

Review and merge FETCH_HEAD into main with ordinary Git integration. Preserve
newer work and resolve later spec edits deliberately; never reset or force-push
shared main. Configure machine-local connectors separately if needed. Once main
contains the checkpoint, this asset remains historical recovery evidence.
