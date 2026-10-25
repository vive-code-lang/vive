# Vive identity kit

Vive is the language name. Set the wordmark in lowercase `vive`; use `Vive` in prose and `.vive` for source files.

The split V combines three source strokes with one continuous artifact path. Keep its geometry and proportions intact. Minimum icon size: 24px for the split mark; use the simplified favicon below that. Clearspace: at least one arm width on every side. Do not stretch, rotate, recolor outside the supplied palette, or add shadows/gradients.

## Contents

- `logo/`: mark, wordmark, horizontal and stacked lockups, five color variants; outlined SVG plus transparent PNG @1x/@2x/@3x.
- `icons/`: adaptive SVG favicon, true multi-size ICO (16/32/48), Apple touch, PWA 192/512, maskable 512, Safari mask and Windows tile/config. The manifest supplies install metadata; it does not claim a service worker or offline application cache.
- `social/`: GitHub, X, Facebook, LinkedIn, Discord, YouTube and Instagram square/circular avatars; light/dark banners at platform dimensions. Facebook and YouTube essential content stays within the stated safe areas.
- `readme/` and `share/`: 1600x600 README covers and 1200x630 Open Graph images in both themes.
- `animations/`: SVG/GIF mark motion and a GIF walkthrough made from actual `./vive` command output. Playback timing is edited; it is not a compiler-speed benchmark. SVG respects reduced motion. A static CLI poster is included.
- `patterns/` and `illustrations/`: source weave, compiler path and missing-route art.
- `vive-brand-board.svg/png`: identity overview, generated from the same master geometry and outlined lettering.
- `licenses/`: the bundled font licenses. SVG lettering is outlined and needs no font installation.

## Palette and type

Paper #F2F6FA; ink #172B40; vermilion #B83B29; night #111E2B; night paper #E8EFF6; coral #FF9D88. Use the theme-specific files rather than automatic color inversion.

Bricolage Grotesque: wordmark/display. Source Sans 3: reading text. Source Code Pro: code. Font files and OFL licenses live in the repository's `assets/fonts` directory.

## Regenerate

Install `requirements-brand.txt`, then run `.venv/bin/python scripts/build_brand_assets.py`, `node scripts/render_assets.cjs`, and `.venv/bin/python scripts/finalize_brand_assets.py`. The browser exporter accepts `PLAYWRIGHT_MODULE` and `CHROMIUM_PATH` for the locally installed Playwright/browser. Exact renderer information is in `render-environment.json`.

`brand-manifest.json` inventories each exported file, dimensions, bytes and SHA-256. The ZIP includes the masters, exports, guidelines, licenses and manifest. Vive is the sole canonical name. Recorded labels and repository paths have been normalized without changing measured values. Mascot directions are under review; the approved direction will replace superseded assets.
