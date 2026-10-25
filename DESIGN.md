# Vive research identity

DESIGN_VARIANCE: 7 / MOTION_INTENSITY: 4 / VISUAL_DENSITY: 4

## 1. Purpose and direction

Design Read: Vive is a language research atlas and compiler workbench for people directing coding agents and engineers inspecting semantics, evidence, and deployment. Direction: Field Notes, developed into a precise Vive identity. The owner confirmed the name Vive on 2026-10-25 and authorized selecting design recommendations. The language specification remains provisional. The owner has requested a mascot-led redesign; fourteen concepts are under review at /brand/mascots/.

## 2. Voice and brand

Precise, curious, composed. Evidence before marketing. The split V joins three source strokes with a continuous artifact path. Use `Vive` in prose, the lowercase `vive` wordmark, `./vive` for the CLI and `.vive` for source. The fixed identity includes mark/wordmark, horizontal/stacked lockups, light/dark/monochrome variants, icons, social assets, README covers and motion. Asset generation is local; external publication is a separate action.

## 3. Color

- Paper Blue #F2F6FA / oklch(0.97 0.008 245): light canvas.
- Ink Navy #172B40 / oklch(0.28 0.04 250): primary light text, dark canvas family.
- Annotation Red #B83B29 / oklch(0.52 0.16 32): light accent and links.
- Slate Blue #52677B / oklch(0.50 0.04 250): light secondary text.
- Rule Blue #CBD8E3 / oklch(0.87 0.02 245): light separators.
- Night Ink #111E2B / oklch(0.23 0.03 250): dark canvas.
- Night Paper #E8EFF6 / oklch(0.95 0.012 245): dark primary text.
- Night Slate #A7B8C8 / oklch(0.77 0.03 245): dark secondary text.
- Night Coral #FF9D88 / oklch(0.80 0.13 35): dark accent.

Use CSS variables with explicit light/dark roles and perceptual color mixing. No pure black/white, neon glow, gradients or decorative glass panels. Distinguish evidence states with text as well as color.

## 4. Typography

Bricolage Grotesque display, Source Sans 3 body, Source Code Pro code. Self-host selected Latin fonts under assets/fonts with their OFL licenses. Body measure 68-76ch, line-height 1.65. Fluid display 42-76px; prose 18-20px. Strong headings, restrained captions. No monospace body copy. Tables retain readable size and scroll inside their own wrappers.

## 5. Composition

Asymmetric hero, clean reading column, fixed-width navigation rail, optional article contents. Generous 64-120px section rhythm with tighter 16-24px content groups. Flat rules and type establish hierarchy. At 900px the nav becomes an accessible disclosure; long data remains available. At 600px reduce display scale and stack the workbench. No nested card systems. Minimum interactive target 44px.

The overview is an evidence-led research journal. Lead with an actual artifact comparison, followed by a flat experiment ledger, an interactive code-growth figure, the searchable 100-dossier collection, design decisions, the Defra acceptance path and the live kernel. Put the evidence before the executable demo so a reader can understand what was achieved before trying it. The hero summary fits a small laptop; deeper content stays accessible below. Charts use recorded file bytes, visible controls, text values, raw-data links and an expandable table. Keep approximate visual readings separate from exact byte labels. The Defra section uses a deliberate ink panel; its future gates never appear as completed progress.

## 6. Motion

One signature moment: the three left strokes settle into the V while its continuous arm appears. The header uses a one-shot entrance, with SVG/GIF exports in the kit. Use 180ms feedback, 450-720ms entrances and cubic-bezier(0.22,1,0.36,1). Only transform and opacity animate. The live workbench runs a real precompiled Wasm kernel. The terminal GIF captures real command output and labels its edited playback timing. Reduced motion disables SVG/UI choreography and smooth scrolling; static posters are available.

## 7. Components and interaction

Search searches full local article text and returns navigable results with clear empty state. Theme choice persists when storage is available and otherwise follows OS. Mobile menu uses aria-expanded. Focus rings are visible. The kernel input validates bounds before execution, reports loading/failure/output and labels its arithmetic-only scope. Copy actions show success or failure. Navigation uses ordinary links and works without JavaScript. Print hides navigation and preserves content.

## 8. Assets and verification

Canonical identity files live under assets/brand/. Vector masters have outlined lettering and require no font installation. The kit contains PNG @1x/@2x/@3x, transparent circular avatars, social-safe covers, a true 16/32/48 ICO, PWA/maskable/Apple/Windows/Safari assets, and animated SVG/GIF. `brand-manifest.json` records dimensions and SHA-256; the downloadable ZIP includes the masters, exports, usage guide and font licenses. The visual gallery is at /brand/. Measured values are retained; stored labels and paths use canonical naming. Browser automation supplies real light/dark mobile/tablet/desktop evidence. Chrome DevTools MCP is unavailable; use the installed Playwright engines and record the limitation. Never inline a full accessibility snapshot.

## 9. NEVER DO

- Advertise full compiler, SSH, parallel type-checker or Defra parity from a small prototype.
- Hide unrun experiments or weak source evidence behind confident status badges.
- Add a required remote service, analytics, CDN font or heavyweight web framework.
- Use generic equal-size feature cards, decorative metrics, gradient text or a centered marketing template.
- Make motion or color the only carrier of meaning.
- Remove source content or functionality on narrow screens.
- Treat the confirmed name or polished identity as evidence of a production compiler or full Defra parity.

## Pending mascot selection

The owner wants a cute animal or fruit mascot wearing dark glasses, more expressive color, and a connection to jive, the origin of the Vive name. Fourteen candidates are presented in the local mascot studio. The owner will choose the final direction. Once approved, lock the assets and palette, remove superseded options, and finish the GitHub README in the chosen identity.
