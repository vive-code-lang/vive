# Vive: naming and identity

The language is **Vive**. Use `Vive` in prose, the lowercase `vive` wordmark, `./vive` for the command, `.vive` for source files, and `docs/vive/` for documentation. These are the sole supported names and paths.

## Choose the mascot

The owner requested a cute animal or fruit character wearing dark glasses, a more beautiful palette, and a connection to jive, from which Vive is derived. Fourteen original concepts are available in the local [mascot catalogue](../../assets/mascots/round-01/concepts.json). Open `http://localhost:8787/brand/mascots/` to see the artwork, try palettes, compare directions and save a shortlist. The final mascot and colors are awaiting the owner's choice.

Once chosen, lock the approved assets and palette, update every application consistently, remove rejected/superseded artwork, and finish the GitHub README in the final identity.

The owner's current favorites are Clover and Yuzu colors, with Nori, Yuzu and the dancing cherries on the mascot shortlist. Four new variations are presented at `http://localhost:8787/brand/mascots/themes.html`, alongside both light/dark configurations and moving assets. [Theme role configuration](../../assets/mascots/themes.json) and [asset verification](results/mascot-theme-assets.json) remain inspectable. These preferences do not constitute a final identity lock.

## Current assets

The current geometric identity remains available while the mascot is selected. [Download its asset ZIP](../../assets/brand/vive-brand-kit.zip), read the [usage guide](../../assets/brand/README.md), or inspect the [manifest](data/vive-brand-manifest.json). It includes outlined SVG logos, transparent PNG exports, theme variants, social imagery, icons and motion assets. Source fonts retain their bundled OFL licenses.

## Canonical records

Stored language labels, source extensions and command names use Vive. Machine-specific repository prefixes in retained research records are normalized to `$VIVE_ROOT`. The [record normalization log](data/record-label-normalization.json) and [current record hashes](data/vive-rename.json) make this explicit. Numeric byte counts, timings, source hashes and result values were not changed by name normalization. This is not a new performance run.

The existing `bl_fn_` internal C ABI is retained to preserve interoperability with the independent arithmetic fixtures. Future fixture filenames and static libraries use Vive naming.

## Regeneration and validation

`./vive docs` builds and hosts the local atlas and galleries. `make brand` regenerates the current vector/raster kit using `requirements-brand.txt` and a local Playwright browser. `scripts/package_downloads.py` creates download ZIPs from committed sources without a browser.

The [identity browser report](results/vive-identity-chromium.json) and [Firefox report](results/vive-identity-firefox.json) cover themes, five viewport sizes, local downloads, search, Wasm, reduced motion and error pages. Safari remains unverified on this host. These checks are not a complete accessibility audit.
