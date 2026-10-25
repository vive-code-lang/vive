# Vive / favorites developed further

The owner's preferred palettes are Clover and Yuzu. Their mascot shortlist includes Nori, Yuzu and the dancing cherries. This round explores four combinations without locking the final identity:

- 15 / Nori Orchard: pear/sage bat, creamy ears and coral details.
- 16 / Nori Citrus: golden bat with jade wings.
- 17 / Yuzu Swing: round glasses and a lifted-foot pose.
- 18 / Jive Orchard: coral cherry duo, forest outlines and an orchard leaf.

`originals/` contains unmodified transparent PNG outputs from built-in image editing, using the corresponding round-01 character as the identity reference. `prompts.json` records the exact instructions. `concepts.json` records the art-direction notes.

Open `http://localhost:8787/brand/mascots/themes.html` for side-by-side light/dark roles, copyable configuration and moving previews. Canonical theme roles are in `../themes.json`. They are preferred configurations, not a final brand lock.

`scripts/build_mascot_motion.py` generates self-contained transparent animated SVG compositions for all 18 concepts and emits theme JSON/CSS downloads. `make mascot-motion` additionally uses a local Playwright Chromium and FFmpeg to render 30-frame, two-second light/dark GIF/WebM exports plus static posters for these four variants. Use `PLAYWRIGHT_MODULE` and `CHROMIUM_PATH` for local browser configuration. The animation moves the whole illustrated character; it is not articulated limb rigging.

Generated motion, posters and ZIPs stay out of Git because they can be rebuilt from the committed art and scripts. The local documentation builder always regenerates SVG/config downloads using the Python standard library; GIF/WebM links appear when those optional exports have been rendered. Reduced-motion preferences stop SVG/UI animation, and playback can be paused. GIF/WebM are opt-in downloads.

Once the owner explicitly finalizes the identity, keep the chosen source/production assets, remove rejected variants, and finish the GitHub README consistently. A shortlist is not approval to discard concepts.
