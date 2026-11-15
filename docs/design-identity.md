# Vive design identity

**Golden Swing is Vive's approved primary identity.** Two linked golden Yuzus, opaque dark glasses and white mobility canes, jade stems and a shared dance. The name comes from jive.

Jive Club and Soft Shuffle are approved supporting styles. Use Golden Swing for the project logo, default avatar, README and official social previews. Use the others for community artwork, stickers and alternate covers. All three share the Yuzu palette.

For interface composition, typography, interaction and the complete semantic color roles, see the [design direction](design/DESIGN.md). This guide covers approved source art, exports and their generation.

## GitHub files

| Purpose | File |
| --- | --- |
| Default GitHub avatar | [avatar-square-dark.png](../assets/brand/social/github/avatar-square-dark.png) |
| Light avatar | [avatar-square-light.png](../assets/brand/social/github/avatar-square-light.png) |
| Circular avatars | [Dark](../assets/brand/social/github/avatar-circle-dark.png) / [Light](../assets/brand/social/github/avatar-circle-light.png) |
| Repository social preview, 1280 x 640 | [Dark](../assets/brand/social/github/repository-preview-dark.png) / [Light](../assets/brand/social/github/repository-preview-light.png) |
| Animated README cover | [Dark GIF](../assets/brand/readme/vive-readme-dark.gif) / [Light GIF](../assets/brand/readme/vive-readme-light.gif) |
| Static README cover | [Dark](../assets/brand/readme/vive-readme-dark.png) / [Light](../assets/brand/readme/vive-readme-light.png) |
| Logo lockup | [Dark SVG](../assets/brand/logo/horizontal-dark.svg) / [Light SVG](../assets/brand/logo/horizontal-light.svg) |
| Standalone logo | [Dark SVG](../assets/brand/logo/mark-dark.svg) / [Light SVG](../assets/brand/logo/mark-light.svg) |
| Source illustration | [Golden Swing PNG](../assets/brand/mascot/golden-swing.png) |
| Supporting packs | [Jive Club cover](../assets/brand/supporting/jive-club/repository-preview-dark.png) / [Soft Shuffle cover](../assets/brand/supporting/soft-shuffle/repository-preview-dark.png) |

Upload the preview or avatar through GitHub settings when requested; committing an asset does not change those settings.

## Logo use

Use the supplied light/dark lockup. Keep at least 12% of the mark width clear on every side. Use the simplified linked-fruit favicon below 32px. Do not distort the pair, change its glasses, swap colors or add effects. Monochrome lockups are supplied for single-ink uses.

The mascot is generated raster illustration. Portable SVG lockups embed a compact PNG mascot with outlined vector lettering; they are not vector tracings of the illustration. Small favicons use separate authored vector geometry. Full-resolution PNGs drive the main GitHub artwork.

## Butter & Ink colors

The owner selected **Butter & Carbon light** and **Citrus Ink dark**, together called Butter & Ink. Golden Swing, Jive Club and Soft Shuffle all use these presentation surfaces.

The light canvas is Butter `#FFF9DD`; the dark canvas is Ink `#171719`. Actions use Yuzu gold `#F6C84A` in light mode and citrus gold `#F8CE46` in dark mode. The [design direction](design/DESIGN.md#3-color) lists the complete role table.

[theme.json](../assets/brand/theme.json) supplies every UI and export color; `scripts/build_theme.py` generates the shared CSS. Natural leaves remain green in the approved mascot illustrations. Forest-colored UI panels and old cream backgrounds are retired. The README uses deeper ink `#101114` in dark mode, recorded as `readme_canvas`; the selected page background remains `#171719`. Gold decorates butter surfaces; ochre carries readable light-mode links. Self-hosted Bricolage Grotesque, Source Sans 3 and Source Code Pro retain their OFL licenses.

## Motion

The documentation adds a quiet authored citrus trail at the page margins and a gentle step for the small spec mascot. Use **Pause background** in the footer to stop it; the setting persists. Reduced-motion and forced-colors preferences disable the decoration. Navigation, focus indicators and scrollbars share the canonical palette.

The README uses eight generated Golden Swing dance poses across three copy beats: vision, credit and dance. Captions stay fully readable for 4.75 seconds, followed by a 250ms text crossfade. The Yuzus keep dancing at a steady 8fps pose cadence (120/130ms GIF frames) throughout all three beats and the loop seam. The 1280 x 480 loop lasts about 15 seconds, with no long resting frames. Reduced motion selects a static poster with the owner's chosen headline and supporting line. Downloaded GIFs play independently.

A native vector [warning placard](../assets/brand/readme/humans-sign.svg) adds a small joke between the introduction and quick start: "Humans: step away from the code. Big ideas welcome. No semicolon experience required." Its lettering is outlined, and the citrus-gold design works in both themes.

The supporting-style SVG/GIF/WebM exports use a whole-composition sway. They are not articulated rigs. The [generation record](../assets/brand/mascot/dance-source.json) and [export record](../assets/brand/github-export.json) retain the animation source and method.

## Regenerate

Run `make brand` to rebuild the committed production exports. The target installs `requirements/brand.txt`, checks the generated theme, prepares the approved art, renders the exports and refreshes the manifest. It also rewrites `assets/brand/README.md` from `scripts/finalize_brand_assets.py`. Install Playwright Chromium and FFmpeg locally. Set `PLAYWRIGHT_MODULE` and `CHROMIUM_PATH` when needed. `./vive docs` builds the local asset gallery and ZIP downloads. Generated ZIPs and optional supporting motion exports stay out of Git; the essential README GIFs, production images, source masters and identity lock are committed.

[identity-lock.json](../assets/brand/identity-lock.json) records the approved primary/supporting roles and source hashes. The [brand manifest](../assets/brand/brand-manifest.json) records the current production exports. Earlier mascot/palette experiments and superseded README/GitHub SVG covers have been removed from the active asset tree; their history remains in Git. Browser-composed PNG/GIF/WebM files are the authoritative covers. The unused compiler-path illustration and old source-weave pattern are retired; jive-trail.svg supplies the current subtle background.

## Voice and current sources

The owner selected **"Keep the vision. Skip the syntax."** with **"Your ideas didn't ask you to learn another programming language."** as the lead. Vive is a programming language for AI agents; humans direct what gets built. The owner also approved alternating copy in the README GIF and requested a quirky warning sign for human readers.

[voice.json](../assets/brand/voice.json) defines the lead, three-beat cover sequence and warning copy. The credit and dance jokes support the lead; they are not additional slogans repeated through the body. The cover moves from vision to credit to a tiny dance party; the README closes with "Made for agents. Rooting for you." Instructions, capability bullets and experimental status stay plain. Marketing must not turn token or deployment goals into measured wins. Internal database benchmarks stay out of promotional art and the README.

Keep the approved white mobility canes and opaque dark glasses. Both partners hold a cane in their outer hand; their inner hands stay linked. Golden Swing remains primary, with Jive Club and Soft Shuffle as supporting styles. Humor comes from code and choreography, not blindness.

Production assets live only under `assets/brand/`. Unused root-level image aliases and the retired blue/red geometric animation have been removed. Current assets replace their previous versions in place; Git retains history. Fonts and licenses remain intact.

Validate regenerated art with `python3 scripts/check_theme_assets.py` (brand dependencies installed). `scripts/theme_browser_check.cjs` checks complete page styles, scrollbars and motion controls in Chromium or Firefox. These checks do not claim full WCAG coverage.

Optional build-time GIF compression: install [Gifsicle 1.98](https://www.lcdf.org/gifsicle/) and set `GIFSICLE` to its executable when running `make brand`. Published README loops use `-O3 --lossy=30`; the exporter records whether that compression was applied. No viewer-side dependency is added.
