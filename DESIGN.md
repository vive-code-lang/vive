# Vive research identity

DESIGN_VARIANCE: 7 / MOTION_INTENSITY: 4 / VISUAL_DENSITY: 4

## 1. Purpose and direction

Design Read: Vive is a language research atlas and compiler workbench for people directing coding agents and engineers inspecting semantics, evidence, and deployment. The owner selected Yuzu as the current theme and linked dancing Yuzus as the mascot family. The three illustration styles are at /brand/mascots/yuzu.html. The language specification remains provisional; the final mascot illustration is still in review.

## 2. Voice and brand

Precise, curious, warm and playful. Evidence before marketing. Vive comes from jive: two linked citrus partners, opposite kicks, opaque dark glasses and a jade leaf. Jive Club is our recommended working preview; Golden Swing and Soft Shuffle offer distinct alternatives. Use `Vive` in prose, the lowercase `vive` wordmark, `./vive` for the CLI and `.vive` for source. The full final logo/export matrix follows the owner's illustration choice. Current source art is raster; the simplified linked-fruit favicon is authored vector.

## 3. Color

- Warm Cream #FFF5DD: light canvas; #FFFBEE: light surface.
- Forest #193733: light text; #47665B: light secondary text.
- Leaf #216452: accessible light links and controls.
- Citrus Gold #F6AD39 and Jade #79BA9E: mascot and supporting color.
- Orchard Night #142B26: dark canvas; #1B3C34: dark surface.
- Warm Cream #FFF5DD: dark text; #B4CFBE: dark secondary text.
- Soft Gold #F4BE59: dark links and controls.

The complete semantic configurations live in assets/mascots/themes.json under palettes.yuzu. Gold is decorative on cream; use forest/leaf for readable text. The studio shows both modes side by side. Earlier Clover previews retain their own intentional palette.

Use CSS variables with explicit light/dark roles and perceptual color mixing. No pure black/white, neon glow, gradients or decorative glass panels. Distinguish evidence states with text as well as color.

## 4. Typography

Bricolage Grotesque display, Source Sans 3 body, Source Code Pro code. Self-host selected Latin fonts under assets/fonts with their OFL licenses. Body measure 68-76ch, line-height 1.65. Fluid display 42-76px; prose 18-20px. Strong headings, restrained captions. No monospace body copy. Tables retain readable size and scroll inside their own wrappers.

## 5. Composition

Asymmetric hero, clean reading column, fixed-width navigation rail, optional article contents. Generous 64-120px section rhythm with tighter 16-24px content groups. Flat rules and type establish hierarchy. At 900px the nav becomes an accessible disclosure; long data remains available. At 600px reduce display scale and stack the workbench. No nested card systems. Minimum interactive target 44px.

The overview is an evidence-led research journal. Lead with an actual artifact comparison, followed by a flat experiment ledger, an interactive code-growth figure, the searchable 100-dossier collection, design decisions, the Defra acceptance path and the live kernel. Put the evidence before the executable demo so a reader can understand what was achieved before trying it. The hero summary fits a small laptop; deeper content stays accessible below. Charts use recorded file bytes, visible controls, text values, raw-data links and an expandable table. Keep approximate visual readings separate from exact byte labels. The Defra section uses a deliberate ink panel; its future gates never appear as completed progress.

## 6. Motion

The Yuzu studio starts paused and offers an explicit two-second step/sway. These are whole-composition transforms around generated dance poses, not articulated limb animation. SVG respects reduced motion; GIF/WebM are opt-in downloads and static posters are available. Use 180ms feedback, 450-720ms entrances and cubic-bezier(0.22,1,0.36,1). Only transform and opacity animate. The live workbench runs a real precompiled Wasm kernel. The terminal GIF captures real command output and labels its edited playback timing.

## 7. Components and interaction

Search searches full local article text and returns navigable results with clear empty state. Theme choice persists when storage is available and otherwise follows OS. Mobile menu uses aria-expanded. Focus rings are visible. The kernel input validates bounds before execution, reports loading/failure/output and labels its arithmetic-only scope. Copy actions show success or failure. Navigation uses ordinary links and works without JavaScript. Print hides navigation and preserves content.

## 8. Assets and verification

Current Yuzu source art, exact prompts and checksums live under assets/mascots/round-03/. README/share covers are browser-composed; vector mini-icons, real ICO and app icons live under assets/mascots/yuzu-icons/. `make yuzu-assets` regenerates those exports plus optional GIF/WebM/posters using Playwright Chromium and FFmpeg. The earlier complete geometric kit in assets/brand/ remains labeled as earlier work until the final mascot choice. Browser automation supplies real light/dark mobile/tablet/desktop evidence. Chrome DevTools MCP is unavailable; use installed Playwright engines and record the limitation. Never inline a full accessibility snapshot.

## 9. NEVER DO

- Advertise full compiler, SSH, parallel type-checker or Defra parity from a small prototype.
- Hide unrun experiments or weak source evidence behind confident status badges.
- Add a required remote service, analytics, CDN font or heavyweight web framework.
- Use generic equal-size feature cards, decorative metrics, gradient text or a centered marketing template.
- Make motion or color the only carrier of meaning.
- Remove source content or functionality on narrow screens.
- Treat the confirmed name or polished identity as evidence of a production compiler or full Defra parity.

## Current direction and pending style selection

The owner said to use Yuzu for now, replace linked cherries with linked Yuzus, and generate different jiving styles to help decide. Palette and mascot family are the current direction; the recommended Jive Club illustration is a working preview. Do not record it as the owner's final illustration choice. Keep the alternatives reviewable. Once finalized, lock the chosen source art and palette, complete small-size/monochrome/vector lockups and the whole export matrix, remove superseded options, and finish the GitHub README.
