# Vive: naming and identity

The language is **Vive**. Use `Vive` in prose, the lowercase `vive` wordmark, `./vive` for the command, `.vive` for source files, and `docs/vive/` for documentation. These are the sole supported names and paths.

## Current direction: linked dancing Yuzus

The owner chose **Yuzu for now**, asked to replace the linked cherries with linked Yuzus, and requested different jive-dancing styles to help choose the final illustration. The main atlas now uses warm cream/forest Yuzu colors and the linked duo. Open [the new Yuzu studio](http://localhost:8787/brand/mascots/yuzu.html) to compare three distinct styles in both modes:

- **Jive Club:** retro swing illustration, angular glasses and opposite kicks. Our recommendation and working site/README preview.
- **Golden Swing:** rounded cartoon illustration with glossy shades and jade hands.
- **Soft Shuffle:** tactile sculptural clay-style render with chunky glasses and rounded feet.

[Transparent source art, exact generation prompts and checksums](../../assets/mascots/round-03/concepts.json) are retained. These are raster illustrations, not vector masters. A separate simplified vector linked-fruit icon serves small browser/app surfaces.

The final illustration style remains open. Once the owner finalizes it, record the approved art/palette lock, develop final logo and monochrome/small-size treatments, complete every brand export, remove superseded artwork, and finish the GitHub README. The current preview is not an irrevocable lock.

The studio shows the full nine-role light and dark [Yuzu configurations](../../assets/mascots/themes.json), with PNG, self-contained animated SVG and optional GIF/WebM downloads. Motion starts paused, respects reduced motion on the page/SVG, and sways the complete illustration; it does not separately animate the limbs. GIF/WebM files play independently when downloaded. Earlier Clover/Nori/Yuzu/cherries studies remain at `http://localhost:8787/brand/mascots/themes.html` and the [original catalogue](../../assets/mascots/round-01/concepts.json) until the final cleanup.

## Current assets

The working Yuzu art and browser-composed README/share covers are in `assets/mascots/round-03/`; simplified vector/PNG/ICO/app icons are in `assets/mascots/yuzu-icons/`. The [asset verification report](results/yuzu-assets.json) and [Chromium](results/yuzu-studio-chromium.json) / [Firefox](results/yuzu-studio-firefox.json) review records describe this iteration.

The earlier geometric kit remains explicitly labeled as earlier work: [ZIP](../../assets/brand/vive-brand-kit.zip), [usage guide](../../assets/brand/README.md) and [manifest](data/vive-brand-manifest.json). It will be replaced and removed after the final illustration selection. Source fonts retain their bundled OFL licenses.

## Canonical records

Stored language labels, source extensions and command names use Vive. Machine-specific repository prefixes in retained research records are normalized to `$VIVE_ROOT`. The [record normalization log](data/record-label-normalization.json) and [current record hashes](data/vive-rename.json) make this explicit. Numeric byte counts, timings, source hashes and result values were not changed by name normalization. This is not a new performance run.

The existing `bl_fn_` internal C ABI is retained to preserve interoperability with the independent arithmetic fixtures. Future fixture filenames and static libraries use Vive naming.

## Regeneration and validation

`./vive docs` builds and hosts the local atlas and galleries, regenerating transparent animated SVGs and theme configurations. `make yuzu-assets` exports the new icons, README/OG covers and optional round-03 GIF/WebM/posters using Playwright Chromium and FFmpeg. Supply `PLAYWRIGHT_MODULE` and `CHROMIUM_PATH` when needed. `scripts/package_downloads.py` creates ZIPs from committed sources without a browser. `make brand` regenerates the earlier geometric kit, not the pending final mascot system.

The [identity browser report](results/vive-identity-chromium.json) and [Firefox report](results/vive-identity-firefox.json) cover themes, five viewport sizes, local downloads, search, Wasm, reduced motion and error pages. Safari remains unverified on this host. These checks are not a complete accessibility audit.
