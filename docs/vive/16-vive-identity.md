# Vive: naming and identity

The language is **Vive**. Use `Vive` in prose, lowercase `vive` for the wordmark, `./vive` for the command, `.vive` for source files and `docs/vive/` for language documentation.

## Design identity

**Golden Swing** is the approved primary identity. Jive Club and Soft Shuffle are approved supporting art, all in the Yuzu palette. The [design identity and GitHub asset guide](../design-identity.md) contains the file map, colors, logo rules, animation details and regeneration commands.

Open `http://localhost:8787/brand/` for the complete asset kit or `http://localhost:8787/brand/mascots/yuzu.html` for the three approved styles and both color configurations. Earlier mascot/palette studies have been removed from the active tree.

## Canonical records

Stored language labels, source extensions and command names use Vive. Machine-specific repository prefixes in retained research records are normalized to `$VIVE_ROOT`. The [record normalization log](data/record-label-normalization.json) and [record hashes](data/vive-rename.json) make this explicit. Numeric measurements were not changed by label normalization.

The existing `bl_fn_` internal C ABI preserves interoperability with the independent arithmetic fixtures. This implementation detail does not change the language name.

## Verification

The current [brand manifest](data/vive-brand-manifest.json) records production assets. Browser and Chrome DevTools Protocol reviews are retained under `results/`. Safari remains unverified on this host; selected checks are not a complete accessibility audit.
