# An already-stale inspection token

Jeff / Mogball independently reproduced this inspection defect on public
`fb8a6548` and supplied the exact adjacent `peer.py` receiver. Retain its body,
same-mtime and transitive symlink controls. It performs actual Core queries and
reference execution; it does not infer stale behavior from metadata alone.

After Surface graph checking, retarget an imported provider symlink to an
equal-byte second leaf. The first canonical leaf still exists unchanged.
`check_bytes()` therefore misses the changed import resolution, and the old
inspector returns its previous token. A fresh inspection has a new token;
applying the old token already rejects, so this is not a stale-publication bug.

The required fix reloads the provider closure before inspection returns, using
the same `require_current` check already present in publication. The staged
inspection must then raise `E_STALE`. A noncooperating writer can still race the
last reload; no atomic multi-file snapshot is claimed. Charge the extra query
to complete edit cost.

The receiver writes evidence beside itself. Copy it to a fresh ignored directory,
set `VIVE_TREE` to the intended checkout and `LAKE` to Core's pinned tool, then
run `replay.py stock` for all six controls. The `repair` subset reruns the fresh
edit and staged inspection and additionally requires the latter to refuse.
Record the actual local source/tool pins separately; newer local replay must not
be mislabeled as execution at the peer's original revision.

The [local replay](../../../../../docs/research/results/provider-bound-edits/inspection-retarget.json)
reproduces the stale inspection on `576485cb` and verifies all six controls after
the `ceda598c` repair, using Core tools built at `2247987d`. A focused unit test
also failed before the repair and passes after it. All 749 Surface unit tests
pass at that repaired checkpoint; the original writer's four stale-update
refusals and fresh-edit behavior remain unchanged.
