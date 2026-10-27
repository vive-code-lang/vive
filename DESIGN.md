# Vive research identity

DESIGN_VARIANCE: 7 / MOTION_INTENSITY: 4 / VISUAL_DENSITY: 4

## 1. Purpose and direction

Design Read: Vive is a language research atlas and compiler workbench for people directing coding agents and engineers inspecting semantics, evidence, and deployment. The owner selected Yuzu as the current theme and linked dancing Yuzus as the mascot family. The owner finalized Golden Swing as the primary illustration and approved Jive Club and Soft Shuffle as supporting art. The language specification remains provisional.

## 2. Voice and brand

Agent-first, precise, warm and playfully irreverent. Lead with "Keep the vision. Skip the syntax." and "Your ideas didn't ask you to learn another programming language." Keep compiler and choreography jokes concise; blindness is part of the mascot identity, not the punchline. Evidence before performance claims. Vive comes from jive: two linked citrus partners, opposite kicks, opaque dark glasses, white mobility canes and a jade leaf. Golden Swing is the primary identity; Jive Club and Soft Shuffle are supporting art. Use `Vive` in prose, the lowercase `vive` wordmark, `./vive` for the CLI and `.vive` for source. The logo/export matrix is generated from the approved source art. The mascot is raster; portable SVG lockups embed it alongside outlined lettering. The small linked-fruit favicon is authored vector.

## 3. Color

- Warm Cream #FFF5DD: light canvas; #FFFBEE: light surface.
- Forest #193733: light text; #47665B: light secondary text.
- Leaf #216452: accessible light links and controls.
- Citrus Gold #F6AD39 and Jade #79BA9E: mascot and supporting color.
- Orchard Night #142B26: dark canvas; #1B3C34: dark surface.
- Warm Cream #FFF5DD: dark text; #B4CFBE: dark secondary text.
- Soft Gold #F4BE59: dark links and controls.

The complete semantic configurations live in assets/brand/theme.json. Gold is decorative on cream; use forest/leaf for readable text. The studio shows both modes side by side.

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

Approved art, prompts and the dance sheet live in assets/brand/mascot/. The identity lock records the primary/supporting roles and source hashes. Production logos, icons, GitHub/social assets, animated README covers and posters live under assets/brand/. `make brand` regenerates production exports; `make mascot-motion` generates optional supporting loops. Earlier studies have been removed from the active tree. docs/design-identity.md is the public asset/usage guide.

The README is intentionally concise: a Golden Swing dance GIF, quick start, current capabilities and essential links. Keep identity detail, design-history prose, syntax comparisons, benchmark narratives and database acceptance discussion in their dedicated documents. Audit the rendered README through Chrome DevTools Protocol, with a clear distinction between local GitHub-style preview and GitHub's actual live renderer. Browser automation covers both themes and responsive layouts. Safari remains unverified on this host.

## 9. NEVER DO

- Advertise full compiler, SSH, parallel type-checker or Defra parity from a small prototype.
- Hide unrun experiments or weak source evidence behind confident status badges.
- Add a required remote service, analytics, CDN font or heavyweight web framework.
- Use generic equal-size feature cards, decorative metrics, gradient text or a centered marketing template.
- Make motion or color the only carrier of meaning.
- Remove source content or functionality on narrow screens.
- Treat the confirmed name or polished identity as evidence of a production compiler or full Defra parity.

## Approved direction

Golden Swing and Yuzu are the final primary identity. Retain Jive Club and Soft Shuffle only as approved supporting styles. Never re-open the choice silently or restore removed concept galleries. The README GIF uses eight generated cane-dance poses across three editorial beats: vision, credit and dance. Each line holds for five seconds with short text crossfades; supporting SVG/GIF/WebM loops sway a complete illustration. Describe these methods accurately and preserve reduced-motion alternatives.
