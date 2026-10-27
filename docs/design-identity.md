# Vive design identity

**Golden Swing is Vive's approved primary identity.** Two linked golden Yuzus, opaque dark glasses and white mobility canes, jade stems and a shared dance. The name comes from jive.

Jive Club and Soft Shuffle are approved supporting styles. Use Golden Swing for the project logo, default avatar, README and official social previews. Use the others for community artwork, stickers and alternate covers. All three share the Yuzu palette.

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

The repository preview and avatars are ready to upload to GitHub. Committing these files does not change the organization's avatar or repository social-preview setting.

## Logo use

Use the supplied light/dark lockup. Keep at least 12% of the mark width clear on every side. Use the simplified linked-fruit favicon below 32px. Do not distort the pair, change its glasses, swap colors or add effects. Monochrome lockups are supplied for single-ink uses.

The mascot is generated raster illustration. Portable SVG lockups embed a compact PNG mascot with outlined vector lettering; they are not vector tracings of the illustration. Small favicons use separate authored vector geometry. Full-resolution PNGs drive the main GitHub artwork.

## Yuzu colors

| Role | Light | Dark |
| --- | --- | --- |
| Canvas | `#FFF5DD` | `#142B26` |
| Surface | `#FFFBEE` | `#1B3C34` |
| Text | `#193733` | `#FFF5DD` |
| Secondary text | `#47665B` | `#B4CFBE` |
| Links and controls | `#216452` | `#F4BE59` |
| Citrus gold | `#F6AD39` | `#F6AD39` |
| Jade | `#79BA9E` | `#79BA9E` |

The full semantic configuration is in [theme.json](../assets/brand/theme.json). Gold decorates cream surfaces; forest and leaf colors carry readable light-mode text. Type: Bricolage Grotesque, Source Sans 3 and Source Code Pro, self-hosted with their OFL licenses.

## Motion

The README repeats eight generated Golden Swing dance poses at eight frames per second across a four-second loop. Arms, canes and feet change between poses; two short captions alternate every two seconds. The light/dark picture element selects a static poster when reduced motion is requested. Browser GitHub support determines which picture source is used; downloaded GIFs play independently.

The supporting-style SVG/GIF/WebM exports use a whole-composition sway. They are not articulated rigs. The [generation record](../assets/brand/mascot/dance-source.json) and [export record](../assets/brand/github-export.json) retain the animation source and method.

## Regenerate

Run `make brand` with a local Playwright Chromium installation and FFmpeg. Set `PLAYWRIGHT_MODULE` and `CHROMIUM_PATH` when needed. `./vive docs` builds the local asset gallery and ZIP downloads. Generated ZIPs and optional supporting motion exports stay out of Git; the essential README GIFs, production images, source masters and identity lock are committed.

[identity-lock.json](../assets/brand/identity-lock.json) records the approved primary/supporting roles and source hashes. The [brand manifest](../assets/brand/brand-manifest.json) records the current production exports. Earlier mascot and palette experiments have been removed from the active asset tree; their history remains in Git.

## Voice and current sources

Vive is a programming language for agents. "Humans welcome. Tokens aren't free." is the public tagline; "Less boilerplate. More boogie." is a supporting line. [voice.json](../assets/brand/voice.json) keeps the exporter copy consistent. Human readability is not the primary language-design constraint. Marketing must not present token or deployment goals as measured wins. Internal database benchmarks stay out of the README and promotional art.

The owner requested white mobility canes for the linked, dark-glasses-wearing Yuzus on 2026-10-26. Both partners hold a cane in their outer hand; their inner hands stay linked. Golden Swing remains primary, with Jive Club and Soft Shuffle as supporting styles. Humor comes from code and choreography, not blindness.

Production assets live only under `assets/brand/`. Unused root-level image aliases and the retired blue/red geometric animation have been removed. Current assets replace their previous versions in place; Git retains history. Fonts and licenses remain intact.
