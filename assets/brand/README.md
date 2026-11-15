# Vive brand assets

Butter & Ink is the approved light/dark palette. Golden Swing is the primary identity: linked dancing Yuzus in dark glasses with white mobility canes. Jive Club and Soft Shuffle are supporting art.

Use [the design identity and GitHub asset guide](../../docs/design-identity.md) to choose an export and check its usage, colors and motion.

- `social/github/`: ready-to-upload avatars and 1280 x 640 repository previews.
- `readme/`: light/dark animated GIF covers, static posters and WebM versions.
- `logo/`: standalone mark, wordmark and horizontal/stacked lockups; portable SVG and PNG at three scales.
- `icons/`: simplified vector favicon, 16/32/48 ICO and app icons.
- `supporting/jive-club/` and `supporting/soft-shuffle/`: alternate GitHub art and stickers.
- `mascot/`: approved source art, exact prompts and the eight-pose dance source.
- `voice.json`: agent-first headlines, taglines and dance captions.
- `identity-lock.json`: approved roles, palette and source hashes.
- `brand-manifest.json`: production file inventory, dimensions and checksums.

The illustrated SVGs embed a compact raster mascot with outlined vector lettering. Full-resolution art drives the GitHub covers. Small favicons use authored vector shapes. Fonts retain their bundled OFL licenses.

Run `make brand` to regenerate production exports and this guide. Edit the guide text in `scripts/finalize_brand_assets.py` so regeneration preserves it. `make mascot-motion` creates optional supporting loops. `./vive docs` generates ZIP downloads outside Git.
