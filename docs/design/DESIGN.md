# Vive research identity

DESIGN_VARIANCE: 7 / MOTION_INTENSITY: 4 / VISUAL_DENSITY: 4

## 1. Purpose and direction

Vive is a language research atlas and compiler workbench for people directing coding agents and engineers inspecting semantics, evidence, and deployment. Use Butter & Ink for the interface, Golden Swing for primary artwork, and Jive Club or Soft Shuffle for supporting artwork. The language specification remains provisional.

Readers need to distinguish implemented behavior from proposals and recorded experiments, then find the source or command behind each claim. Reading and finding a section are the primary interactions. Keep content available locally without a hosted service, use motion to explain actions or compiler phases, and respect reduced motion. Design polish does not establish compiler or database readiness.

This guide defines interface direction. The [identity and asset guide](../design-identity.md) explains which approved exports to use and how to regenerate them.

## 2. Voice and brand

Agent-first, precise, warm and playfully irreverent. Lead with "Keep the vision. Skip the syntax." and "Your ideas didn't ask you to learn another programming language." Keep compiler and choreography jokes concise; blindness is part of the mascot identity, not the punchline. Evidence before performance claims. Vive comes from jive: two linked citrus partners, opposite kicks, opaque dark glasses, white mobility canes and a jade leaf. Golden Swing is the primary identity; Jive Club and Soft Shuffle are supporting art. Use `Vive` in prose, the lowercase `vive` wordmark, `./vive` for the CLI and `.vive` for source. The logo/export matrix is generated from the approved source art. The mascot is raster; portable SVG lockups embed it alongside outlined lettering. The small linked-fruit favicon is authored vector.

## 3. Color

The owner selected **Butter & Ink**: Butter & Carbon's light canvas paired with Citrus Ink's neutral dark canvas. This replaces every previous forest UI role. Golden Swing remains the mascot identity. Natural leaves stay green within the approved illustrations; green is not a page, code, panel or control color.

| Role | Butter light | Ink dark |
|---|---|---|
| Canvas | Butter #FFF9DD | Ink #171719 |
| Raised surface | Soft butter #FFFCED | Warm charcoal #232222 |
| Text | Brown ink #27231F | Pale cream #F9F4EA |
| Secondary text | Stone #6D695D | Warm gray #ACA9A3 |
| Links / focus | Ochre #806000 | Citrus gold #F8CE46 |
| Primary action | Yuzu gold #F6C84A | Citrus gold #F8CE46 |
| Action text | Dark ink #181819 | Dark ink #181819 |
| Divider | Pale stone #CFCAB3 | Charcoal rule #494847 |
| Wash | Butter paper #F3EDD3 | Quiet charcoal #232324 |
| Code | Butter code #F5EFD4 | Code ink #212122 |

`assets/brand/theme.json` is the canonical semantic palette; `scripts/build_theme.py` generates `assets/theme.css`. Python and browser asset exporters read the same JSON. Muted light text is slightly deeper than the preview to stay readable on code/wash surfaces. Use perceptual `color-mix` for restrained states; keep exact selected base colors. Gold on butter is decoration or a button background, never small reading text. Success uses an explicit check/label with the accent; failures use a muted red plus a message, not a new page theme. Data series use gold, stone, ink, and labels/patterns.

Perceptual equivalents for interpolation (the JSON hex values remain the exact export colors):
- Light canvas: `oklch(97.950% 0.03704 97.07)`.
- Light primary: `oklch(85.137% 0.14810 88.34)`.
- Dark canvas: `oklch(20.548% 0.00392 286.05)`.
- Dark primary: `oklch(86.477% 0.15420 91.21)`.

No independently hardcoded panel palettes, inverse forest sections, neon glow, gradients or decorative glass. GitHub's surrounding page chrome belongs to GitHub; our embedded artwork follows this palette. The dark README uses the deeper `readme_canvas` ink #101114 at the owner's request; the page canvas remains the chosen #171719. Light README art retains #FFF9DD. Print uses neutral paper. Demo tiles may explicitly show the opposite approved mode and must be labeled.

## 4. Typography

Bricolage Grotesque display, Source Sans 3 body, Source Code Pro code. Self-host selected Latin fonts under assets/fonts with their OFL licenses. Body measure 68-76ch, line-height 1.65. Fluid display 42-76px; prose 18-20px. Strong headings, restrained captions. No monospace body copy. Tables retain readable size and scroll inside their own wrappers.

## 5. Composition

Asymmetric hero, clean reading column, fixed-width navigation rail, optional article contents. Generous 64-120px section rhythm with tighter 16-24px content groups. Flat rules and type establish hierarchy. At 900px the nav becomes an accessible disclosure; long data remains available. At 600px reduce display scale and stack the workbench. No nested card systems. Minimum interactive target 44px.

The overview is an evidence-led research journal. Present artifact comparisons, the experiment ledger, the code-growth figure, the dossier collection, design decisions, the Defra acceptance path and the live kernel as research evidence. Put the evidence before the executable demo so a reader can understand what was achieved before trying it. The hero summary fits a small laptop; deeper content stays accessible below. Charts use recorded file bytes, visible controls, text values, raw-data links and an expandable table. Keep approximate visual readings separate from exact byte labels. The Defra section uses the current theme's raised neutral surface; its future gates never appear as completed progress.

## 6. Motion

A sparse authored citrus trail drifts slowly at the page margins; the small spec mascot steps gently. A footer control pauses background motion and persists the choice. Reduced-motion preferences disable it. Keep movement outside reading text, animate only transform/opacity, and retain complete content without JavaScript.

The Yuzu studio starts paused and offers an explicit two-second step/sway. These are whole-composition transforms around generated dance poses, not articulated limb animation. SVG respects reduced motion; GIF/WebM are opt-in downloads and static posters are available. Use 180ms feedback, 450-720ms entrances and cubic-bezier(0.22,1,0.36,1). Only transform and opacity animate. The live workbench runs a real precompiled Wasm kernel. The terminal GIF captures real command output and labels its edited playback timing.

## 7. Components and interaction

Search searches full local article text and returns navigable results with clear empty state. Theme choice persists when storage is available and otherwise follows OS. Mobile menu uses aria-expanded. Focus rings are visible. The kernel input validates bounds before execution, reports loading/failure/output and labels its arithmetic-only scope. Copy actions show success or failure. Navigation uses ordinary links, restrained rounded active areas, gold underlines and 44px targets; it works without JavaScript. Scrollbars use a narrow stone/gold thumb over the current canvas in Chromium and Firefox, with a forced-colors fallback. Print hides navigation and preserves content.

## 8. Assets and verification

Approved art, prompts and the dance sheet live in assets/brand/mascot/. The identity lock records the primary/supporting roles and source hashes. Production logos, icons, GitHub/social assets, animated README covers and posters live under assets/brand/. `make brand` regenerates production exports; `make mascot-motion` generates optional supporting loops. Earlier studies have been removed from the active tree. The [identity and asset guide](../design-identity.md) is the public export and regeneration reference.

The README is intentionally concise: a Golden Swing dance GIF, quick start, current capabilities and essential links. Keep identity detail, design-history prose, syntax comparisons, benchmark narratives and database acceptance discussion in their dedicated documents. Inspect the rendered README in a real browser. Distinguish a local GitHub-style preview from GitHub's live renderer. Browser automation covers both themes and responsive layouts. Report which browsers were actually checked.

## 9. NEVER DO

- Advertise full compiler, SSH, parallel type-checker or Defra parity from a small prototype.
- Hide unrun experiments or weak source evidence behind confident status badges.
- Add a required remote service, analytics, CDN font or heavyweight web framework.
- Restore old forest/leaf UI colors or bake independent palette values into generated assets.
- Use generic equal-size feature cards, decorative metrics, gradient text or a centered marketing template.
- Make motion or color the only carrier of meaning.
- Remove source content or functionality on narrow screens.
- Treat the confirmed name or polished identity as evidence of a production compiler or full Defra parity.

## Approved direction

Golden Swing is the final primary identity; Butter & Ink is the approved interface palette. Retain Jive Club and Soft Shuffle only as approved supporting styles. Never re-open the choice silently or restore removed concept galleries. The README GIF uses eight generated cane-dance poses across three editorial beats: vision, credit and dance. Captions hold for 4.75 seconds with 250ms text crossfades while the dancers continue at a steady 8fps pose cadence (120/130ms GIF frames); supporting SVG/GIF/WebM loops sway a complete illustration. Describe these methods accurately and preserve reduced-motion alternatives.
