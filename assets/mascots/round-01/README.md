# Vive mascot exploration / round 01

Fourteen original cute mascot concepts, all wearing opaque dark glasses, with a distinct palette and personality. The owner explained that Vive comes from jive; the cherry duo and dancing lemur explore that rhythm directly. No final mascot or palette has been selected.

Open the local studio at `http://localhost:8787/brand/mascots/`. Preview any direction, switch light/dark, compare two mascots, and save a shortlist locally in your browser.

- `originals/`: fourteen original transparent 1280px PNG illustrations, copied without modification from the built-in image generator.
- `concepts.json`: names, palette values, design rationale, strengths and tradeoffs.
- `prompts.json`: the exact individual generation prompts; built-in image generation was used, not the fallback API CLI.
- `manifest.json`: original-image dimensions, file sizes and SHA-256 values.

These are raster art-direction concepts. They are not fully vectorized logo masters. After the owner approves a direction, develop an intentional small-size icon and final lockups, lock the palette, replace superseded artwork, remove rejected variants, and finish the GitHub README in the chosen identity.

To rebuild local download bundles, run `.venv/bin/python scripts/package_downloads.py` or `./vive docs --build-only`. ZIPs are generated locally and excluded from Git; the source art and metadata are committed.
