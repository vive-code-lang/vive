# Vive design identity

**Golden Swing** is Vive’s primary identity. Use it for the logo, default avatar, README and official social previews. **Jive Club** and **Soft Shuffle** are supporting styles for community covers and stickers. All three use the Butter & Ink presentation palette. [Approved roles](../assets/brand/identity-lock.json) · [Source illustrations, prompts and alt text](../assets/brand/mascot/styles.json)

## GitHub files

The [asset kit index](../assets/brand/README.md) links directly to the default square avatar, 1280 × 640 repository previews, logos, animated covers and matching posters. For a transparent circular crop, use the [dark avatar](../assets/brand/social/github/avatar-circle-dark.png) or [light avatar](../assets/brand/social/github/avatar-circle-light.png). Upload an avatar through the profile settings or a social preview through the repository settings when publishing it on GitHub.

To browse the exports and download the kit, run these commands from the repository root. The gallery uses the artwork already in the checkout.

```sh
make setup
./vive docs
```

Open the [asset gallery](http://localhost:8787/brand/) for previews and the complete ZIP, or the [Yuzu studio](http://localhost:8787/brand/mascots/yuzu.html) to compare styles. Stop the server with Ctrl+C when you finish.

## Logo use

Keep the partners’ inner hands linked and a white mobility cane in each outer hand. Preserve the opaque dark glasses, jade stems, original colors and proportions. Allow clear space of at least 12% of the mark’s width on every side. Use the supplied light or dark lockup for the surrounding surface and the monochrome lockup for single-ink printing.

The [Golden Swing master](../assets/brand/mascot/golden-swing.png) is a raster illustration. Portable SVG logos embed a compact PNG beside outlined vector lettering. At sizes below 32 px, use the [simplified vector favicon](../assets/brand/icons/favicon.svg). High-resolution GitHub covers use the full-size illustration.

## Butter & Ink colors

The page canvas is Butter & Carbon light (`#FFF9DD`) or Citrus Ink dark (`#171719`). The dark README cover uses the deeper `readme_canvas` (`#101114`). Keep the natural greens in the illustrations. Interface surfaces use the semantic palette. [Palette source](../assets/brand/theme.json) · [Applying color to the interface](design/DESIGN.md#3-color)

## Voice and current sources

Use **“Keep the vision. Skip the syntax.”** and **“Your ideas didn't ask you to learn another programming language.”** for the lead and reduced-motion poster. Close the README with **“Made for agents. Rooting for you.”** The small placard reads “Humans: step away from the code. Big ideas welcome. No semicolon experience required.” Keep the jokes about code and choreography and treat the dancers’ blindness respectfully. [Approved copy and caption sequence](../assets/brand/voice.json) · [Placard with outlined lettering](../assets/brand/readme/humans-sign.svg)

Keep the [project README](../README.md) focused on a quick start, implemented capabilities, experimental status and essential links. A short link to this guide covers the identity. Put syntax history, measurements and the DefraDB acceptance work in the relevant technical guides. Describe token savings and deployment targets as research goals until a measurement supports a specific claim. Keep retired taglines, theme galleries and geometric logos in Git history.

## Motion

The README’s 1280 × 480 cover cycles through vision, credit and dance in 15 seconds. Eight poses repeat at 8 fps while each caption holds for 4.75 seconds, then crossfades for 250 ms. The dancers keep moving across both caption changes and the loop boundary. The README’s `<picture>` selects the light or dark PNG when the reader requests reduced motion. A downloaded GIF loops independently. [Dance sheet](../assets/brand/mascot/golden-swing-dance-sheet.png) · [Pose geometry](../assets/brand/mascot/dance-source.json) · [Cover renderer](../scripts/render_readme.cjs) · [Export settings](../assets/brand/github-export.json)

The studio’s optional two-second loops move each illustration as a whole. Animated SVGs honor reduced motion, and the GIF and WebM versions have static posters. See the [interface motion rules](design/DESIGN.md#6-motion) for the page controls.

## Regenerate

Edit the owning source for the change. Keep the approved masters, prompts, licenses and essential production artwork under `assets/brand/`. Update the kit index directly when file choices change. Both the gallery and the ZIP distribute that Markdown file, so its file links must resolve from the extracted kit. [Kit index](../assets/brand/README.md) · [Production asset inventory](../assets/brand/brand-manifest.json) · [Licensing](licensing.md)

For artwork changes, start at the repository root with Python, Node, Clang and FFmpeg with the `libvpx-vp9` encoder. `make brand` uses Playwright Chromium to render the images and the numeric CLI to capture the terminal walkthrough. If Playwright is already available, set `PLAYWRIGHT_MODULE` to its module directory and optionally `CHROMIUM_PATH` to your browser executable. To install build tools outside the checkout for this shell, use the following commands.

```sh
brand_tools=$(mktemp -d)
npm install --prefix "$brand_tools" playwright
export PLAYWRIGHT_MODULE="$brand_tools/node_modules/playwright"
"$brand_tools/node_modules/.bin/playwright" install chromium
```

For an approved palette edit, regenerate the CSS first with `python3 scripts/build_theme.py`. To reproduce the published GIF compression, set `GIFSICLE` to the [Gifsicle 1.98 executable](https://www.lcdf.org/gifsicle/) before rendering. The exporter records whether it used `-O3 --lossy=30`.

```sh
make setup
make brand
.venv/bin/python scripts/check_theme_assets.py
```

`make brand` installs the pinned Python dependencies, checks the CSS, rebuilds the production artwork and updates its inventory. The check inspects canvas colors, frame timing and movement across the GIF loop. Its report is `docs/vive/results/theme-assets.json`. For studio downloads, run `make mascot-motion` to populate `assets/brand/generated/motion/`. `make yuzu-assets` runs both export targets. [Build targets](../Makefile)

Review the [rendered README and gallery](design/DESIGN.md#8-assets-and-verification) before publishing. Include the intended production exports with the source change. ZIPs, frame captures and optional motion outputs are local build products. Remove temporary tools after the browser checks. [Material placement and cleanup](artifacts/README.md#build-and-scratch-cleanup)
