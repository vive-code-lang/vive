# Designing Vive documentation

## 1. Purpose and direction

Someone opening a manual needs to find the command or rule that applies to their program. Someone opening a study needs to see what the authors ran and how to inspect the result. Make the page title, opening paragraph and links answer those questions. Keep reading, navigation and source inspection available locally. [Documentation map](../README.md) · [Writing and maintenance standards](../documentation.md)

Use the **Butter & Ink** palette and **Golden Swing** artwork. Jive Club and Soft Shuffle are supporting styles. For design work, follow the Claude `/makeover` workflow and use the relevant design skills during authoring. The published site is self-contained, including its fonts, search index and examples. [Identity and exports](../design-identity.md)

## 2. Voice and brand

Use **Vive** in prose and the lowercase **vive** wordmark in artwork. Write the actual invocation for the task, such as `./surface/vive check` for standalone Surface source. Use `.vive` for source files. Instructions, errors and capability descriptions should be plain and specific. Save the playful voice for the illustrated cover and placard. [Approved README copy](../design-identity.md#voice-and-current-sources)

A claim about compiler behavior should link to the relevant profile and its example. A measurement should identify the workload, units and source record. Describe proposals in the future tense and retain limitations alongside the result. The research overview and technical manuals have room for this detail. Keep the project README short.

## 3. Color

Use the CSS properties generated from the semantic palette. The light canvas is Butter (`#FFF9DD`) and the dark canvas is Ink (`#171719`). The dark README artwork has its own `readme_canvas` role. The approved illustrations retain green leaves, while interface backgrounds, code blocks and controls use Butter & Ink. [Role values](../../assets/brand/theme.json) · [CSS generator](../../scripts/build_theme.py) · [Generated stylesheet](../../assets/theme.css)

| Element | CSS roles |
| --- | --- |
| Page and raised areas | `--canvas`, `--surface`, `--wash` |
| Prose, secondary text and code background | `--text`, `--muted`, `--code` |
| Links and keyboard focus | `--link`, `--focus` (both use `--accent`) |
| Primary action | `--button` with `--button-text` |
| Dividers, controls and scrollbar | `--line`, `--control`, `--scrollbar` |
| Status | `--success` or `--error` with a readable message |

Use ochre for small links on butter and citrus gold for links on ink. Reserve bright gold on butter for decoration or a button with dark text. For hover states, mix the existing roles with `color-mix(in oklch, …)`. Label a sample when it deliberately shows the opposite theme. Give chart series text labels or distinct patterns, and use neutral paper for print. After an approved palette edit, regenerate the stylesheet and affected exports. [Regeneration workflow](../design-identity.md#regenerate)

## 4. Typography

Use Bricolage Grotesque for display headings, Source Sans 3 for prose and Source Code Pro for code. The local Latin fonts ship with their OFL notices. For a reading column, aim for 68–76 characters per line, 18–20 px body text and a line height of 1.65. Display headings can scale from 42 to 76 px. Let long code and tables scroll within their own containers so the body text stays readable. [Bundled fonts and licenses](../../assets/fonts/manifest.json)

## 5. Composition

Give articles a reading column, a stable navigation rail and, when useful, a list of sections. Use type and flat rules for hierarchy. Allow 64–120 px between major sections and 16–24 px within a group. Around 900 px, turn the rail into a keyboard-accessible disclosure. Around 600 px, reduce the heading size and stack the workbench. Aim for 44 px interaction targets and keep all content and controls reachable at narrow widths.

In the historical atlas, use the overview to connect each artifact comparison, dossier or design choice to its evidence. Put the experiment and its conditions before the executable demo. A chart of file sizes should show exact byte labels, a raw-data link and a table for readers who need the numbers. Label the DefraDB acceptance goals as goals until the corresponding workload has run.

## 6. Motion

The page margins carry a quiet citrus trail and the spec mascot takes a small step. Keep movement clear of the reading column. The footer’s **Pause background** control should work by keyboard and remember its setting. Reduced motion stops the decoration, and forced colors hide it. Use transform and opacity for transitions, with roughly 180 ms for feedback and 450–720 ms for entrances. Use the stylesheet’s `--ease` curve. [Trail artwork](../../assets/brand/patterns/jive-trail.svg)

The Yuzu studio starts paused and offers the two-second sway on request. The README uses its own continuous dance and a poster selected by the reader’s motion preference. Keep the CLI animation’s recorded command output and label the edited playback timing. [Cover and studio motion](../design-identity.md#motion) · [CLI transcript](../../assets/brand/animations/cli-transcript.json)

## 7. Components and interaction

- Use ordinary links for navigation so the articles work with JavaScript disabled. Give the active page a visible marker, provide a focus ring and expose the mobile menu state with `aria-expanded`.
- Search across the local article text. Link each result directly to its page and explain when the query finds nothing.
- Follow the system theme until a reader makes a choice. Persist the choice when storage is available. Use the scrollbar roles in Chromium and Firefox and defer to system colors in forced-color mode.
- Label the arithmetic workbench as a precompiled Wasm example. Show the input bounds, loading state, result or failure. For copy actions, tell the reader whether the clipboard write succeeded.
- In print, hide navigation and keep the article, tables and source references readable. Preserve the full content on mobile.

## 8. Assets and verification

When a change affects a rendered page, inspect that page in a real browser. For the gallery, verify that the chosen files download and that the ZIP opens. For the README, check both animated covers, both reduced-motion posters, the placard and the quick start. [Asset guide and Playwright setup](../design-identity.md#regenerate) · [Verification and reporting](../agent-coordination.md#verification-and-reporting)

Serve the site with `./vive docs` from the repository root. In another shell with Playwright available, run the check for the affected page. Set `VIVE_DOCS_URL` if the server is on a different origin from `http://127.0.0.1:8787`. Keep the site running and the build directory intact until the checks finish.

| Change | Command from the repository root | Coverage |
| --- | --- | --- |
| Page palette, layout or motion | `node scripts/theme_browser_check.cjs` | Chromium by default. Checks both themes at 320, 768 and 1440 px, image loading, overflow, scrollbars, keyboard pause, reduced motion and forced colors. |
| Same pages in Firefox | `BROWSER_ENGINE=firefox node scripts/theme_browser_check.cjs` | Runs the same checks with Playwright Firefox installed. `BROWSER_PATH` selects an executable for this check. |
| README artwork or layout | `node scripts/readme_devtools_audit.cjs` | Chromium DevTools inspects the local rendering of the actual README at three widths in both themes and motion modes. `CHROMIUM_PATH` selects an executable. |

The theme check writes its report and screenshots under `playwright-report/`. The README check writes `docs/vive/results/readme-devtools.json` and local screenshots. Check each process exit status and inspect the report for the actual engine, version and cases. State whether the review covered the local preview or GitHub’s live renderer. Report accessibility findings for the interactions exercised and name the browsers used. Keep screenshots and temporary build products out of Git.

## Approved direction

Retain the approved artwork, simple reading layout and locally hosted resources. Keep retired palettes, galleries and logos in Git history. Use spacing and typography to establish hierarchy, with decoration confined to the supplied art. The identity decision and source prompts live with the masters. [Identity lock](../../assets/brand/identity-lock.json) · [Approved illustrations](../../assets/brand/mascot/styles.json)
