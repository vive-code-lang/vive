"""Render the original feasibility atlas from its recorded experiments."""
import html
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs/vive'
ARROW = '<svg viewBox="0 0 24 24" width="20" height="20" fill="none" aria-hidden="true"><path d="M5 12h14m-6-6 6 6-6 6" stroke="currentColor" stroke-width="1.5"/></svg>'


def load(name):
    return json.loads((DOCS / name).read_text())


def kernel_controls(available):
    if not available:
        return '''<p class="workbench-note">The browser demo needs a WebAssembly build of this kernel.
        Install Clang with the wasm32 target and wasm-ld, then run <code>./vive docs</code> again.
        The build log contains the compiler diagnostic.</p>'''
    return f'''<div class="kernel-controls">
      <label for="kernel-input">Sum squares below <input id="kernel-input" type="number" min="0" max="10000" value="10" step="1"></label>
      <button class="run-button" id="run-kernel" type="button">Run kernel {ARROW}</button>
    </div>
    <div class="kernel-result" aria-live="polite">
      <span id="kernel-label">Precompiled WebAssembly. Runs locally.</span>
      <output id="kernel-output" for="kernel-input">Ready</output>
    </div>'''


def render_atlas(*, kernel_available):
    arithmetic = load('results/size-optimization.json')
    sharing = load('results/generic-sharing.json')
    coverage = load('data/coverage.json')
    progress = load('PROGRESS.json')
    resources = load('results/resources.json')
    parallel = load('results/parallel.json')
    prototype = (ROOT / 'examples/prototype/kernel.vive').read_text().rstrip()
    a = {row['name']: row for row in arithmetic['artifacts']}
    g = {(row['implementation'], row['layouts']): row for row in sharing['artifacts']}
    current, earlier, rust = a['candidate-Os'], a['legacy-c'], a['rust-direct-O3']
    reduction = 100 * (1 - current['bytes'] / earlier['bytes'])
    gaps = sum(row['review_status'] != 'reviewed' for row in coverage)
    baseline_label='Source inspected'
    baseline_heading='Pinned Go &amp; Rust baselines'
    baseline_copy='Commit identities, feature bundles, independent integration tests and FFI contracts.'
    primitive_label='Original proposal'
    primitive_heading='Replace a kernel'
    primitive_copy='The proposal called for measuring retained dependencies and testing a replacement for the code that merges stored values.'
    primitive_class=''
    rust_file=DOCS/'results/defra-baseline-rust.json'
    go_file=DOCS/'results/defra-baseline-go.json'
    if rust_file.exists() and go_file.exists():
        rb=json.loads(rust_file.read_text());gb=json.loads(go_file.read_text())
        if rb['artifacts'] and gb['artifacts']:
            baseline_label='Default CLI builds verified'
            baseline_heading='Pinned application baselines'
            go_stripped=next((row for row in gb['artifacts'] if 'stripped control' in row['name']),gb['artifacts'][0])
            baseline_copy=f"The Rust default CLI occupied {rb['artifacts'][0]['elf']['file_bytes']/1e6:.2f} MB and the stripped Go CLI {go_stripped['elf']['file_bytes']/1e6:.2f} MB. Each included a different set of features."
    ffi_file=DOCS/'results/defra-counter-ffi.json'
    if ffi_file.exists() and json.loads(ffi_file.read_text())['status']=='passed':
        primitive_label='First counter fixture'
        primitive_heading='A native counter primitive'
        primitive_copy='The fixture compared a native wrapping addition with the corresponding operation in a pinned Rust build of DefraDB.'
        primitive_class=' inspected'
    order = [18, 1, 10, 100, 43, 4, 40, 94, 11, 3, 54, 59]
    rank = {number: index for index, number in enumerate(order)}
    language_rows = []
    for row in sorted(coverage, key=lambda row: rank.get(row['number'], 100 + row['number'])):
        gap = row['review_status'] != 'reviewed'
        language_rows.append(f'''<a class="language-entry" href="docs/{html.escape(row['dossier'].replace('.md', '.html'))}" data-name="{html.escape(row['name'].lower(), quote=True)}" data-gap="{str(gap).lower()}"><span class="language-index">{row['number']:02d}</span><span>{html.escape(row['name'])}</span><span class="language-state">{'Evidence gap' if gap else 'Read dossier'}</span>{ARROW}</a>''')
    data = {
        'profiles': {name: {
            'bytes': a[key]['bytes'],
            'hash': a[key]['attribution']['sha256'][:12],
            'ns': round(a[key]['timing']['median_ns']),
            'rustBytes': rust['bytes'],
            'rustNs': round(rust['timing']['median_ns']),
            'baselineBytes': earlier['bytes'],
        } for name, key in [('size', 'candidate-Os'), ('speed', 'candidate-O3')]},
        'layouts': [{
            'count': count,
            'shared': g['candidate-shared', count]['bytes'],
            'hybrid': g['candidate-hybrid', count]['bytes'],
            'specialized': g['rust-monomorphized-proven', count]['bytes'],
            'rustShared': g['rust-shared-proven', count]['bytes'],
        } for count in [1, 8, 32, 64]],
    }
    plot_lines = []
    largest = data['layouts'][-1]
    x = lambda count: 64 + (count - 1) / 63 * 592
    y = lambda value: 292 - value / 10240 * 240
    for key, name in [('specialized', 'specialized'), ('hybrid', 'hybrid'), ('shared', 'shared')]:
        points = ' '.join(f"{x(row['count']):.1f},{y(row[key]):.1f}" for row in data['layouts'])
        plot_lines.append(f'<polyline class="plot-line plot-{name}" points="{points}"/>')
    grid = ''.join(f'<line x1="64" y1="{y(value):.1f}" x2="656" y2="{y(value):.1f}"/><text x="48" y="{y(value)+4:.1f}" text-anchor="end">{value//1024} KiB</text>' for value in [0, 2048, 4096, 6144, 8192, 10240])
    xlabels = ''.join(f'<text x="{x(count):.1f}" y="321" text-anchor="middle">{count}</text>' for count in [1, 8, 32, 64])
    layout_rows = ''.join(f"<tr><th scope=\"row\">{row['count']}</th><td>{row['shared']:,}</td><td>{row['hybrid']:,}</td><td>{row['specialized']:,}</td><td>{row['rustShared']:,}</td></tr>" for row in data['layouts'])
    artifact_rows = ''.join(f'''<div class="binary-row {kind}"><div><span>{label}</span><strong id="{kind}-bytes">{item['bytes']:,} B</strong></div><div class="binary-track"><span id="{kind}-bar" style="--bar-scale:{item['bytes']/earlier['bytes']:.5f}"></span></div></div>''' for kind, label, item in [('legacy', 'Earlier C bridge', earlier), ('rust', 'Tuned Rust control', rust), ('candidate', 'Vive subset', current)])
    scalar_cases = sum(row['correctness_cases'] for row in arithmetic['artifacts'])
    trap_cases = sum(row['overflow_trap_cases'] for row in arithmetic['artifacts'])
    layout_cases = sum(row['correctness_cases'] for row in sharing['artifacts'])
    snapshot = json.dumps(data, separators=(',', ':')).replace('<', '\\u003c')
    return f'''
<section class="overview-hero" aria-labelledby="overview-title">
  <div class="overview-intro">
    <p class="lab-note">Research archive / October 2026</p>
    <h1 id="overview-title">Feasibility <em>atlas</em></h1>
    <p class="overview-lead">Vive’s first design study surveyed {len(coverage)} languages and tested how small a checked arithmetic kernel could be. The charts show the original measurements.</p>
    <div class="overview-actions"><a class="button" href="#research">Browse the survey {ARROW}</a><a class="text-link" href="#try-it">Explore the prototype {ARROW}</a></div>
    <p class="overview-scope"><a href="index.html">Open the current Vive documentation</a> for Surface, Core and project builds.</p>
  </div>
  <figure class="artifact-sheet" aria-labelledby="artifact-heading">
    <div class="sheet-heading"><figcaption id="artifact-heading">Native kernel size</figcaption><span class="evidence-label">{arithmetic['recorded_at'][:10]}</span></div>
    <div class="artifact-reading"><div><span class="artifact-value" id="artifact-value">{current['bytes']:,}</span><span class="artifact-unit">bytes</span></div><div class="artifact-delta"><strong id="artifact-reduction">{reduction:.1f}%</strong><span>smaller than<br>our earlier kernel</span></div></div>
    <div class="artifact-profile"><span>Build profile</span><div class="segmented" role="group" aria-label="Native build profile"><button type="button" data-profile="size" aria-pressed="true">Size</button><button type="button" data-profile="speed" aria-pressed="false">Speed</button></div></div>
    <div class="binary-comparison" aria-label="Native shared library file size">{artifact_rows}</div>
    <div class="warm-reading"><span>Warm median / input 10,000</span><strong id="warm-timing">{round(current['timing']['median_ns']):,} ns/call</strong></div>
    <div class="artifact-footnote"><span>Each shared library included two exports, overflow checks and unwind tables. Timing varied across runs.</span><a href="docs/14-size-optimization.html">Inspect the experiment {ARROW}</a></div>
    <div class="artifact-fingerprint"><span>Linux x86-64 / SHA-256</span><code id="artifact-hash">{current['attribution']['sha256'][:12]}</code></div>
    <p class="sr-only" id="profile-announcement" role="status" aria-live="polite"></p>
  </figure>
</section>

<nav class="research-ribbon" aria-label="Research collection">
  <a href="docs/02-language-audit.html"><strong>{len(coverage)}</strong><span>language dossiers</span>{ARROW}</a>
  <a href="docs/MASTER_PROS.html"><strong>{progress['catalogues']['pros']}</strong><span>advantages examined</span>{ARROW}</a>
  <a href="docs/MASTER_CONS.html"><strong>{progress['catalogues']['cons']}</strong><span>costs &amp; limitations</span>{ARROW}</a>
  <a href="docs/05-requirements.html"><strong>{progress['requirements']}</strong><span>design requirements</span>{ARROW}</a>
</nav>

<section class="overview-section achievements" id="achievements" aria-labelledby="achievements-title">
  <div class="section-opening"><div><h2 id="achievements-title">Four prototype experiments</h2><p>The study tested arithmetic, resource cleanup, query scheduling and code sharing independently.</p><a class="text-link" href="docs/12-results.html">Measurements and methods {ARROW}</a></div></div>
  <div class="experiment-ledger">
    <a href="docs/14-size-optimization.html"><span class="experiment-icon" aria-hidden="true">{{ }}</span><div><h3>Arithmetic compilation</h3><p>The compiler checked 64-bit arithmetic for overflow. Each generated library ran the same fixtures.</p></div><span class="experiment-proof"><strong>{scalar_cases:,}</strong> fixture checks + {trap_cases} overflow traps</span>{ARROW}</a>
    <a href="docs/07-resources-and-ssh.html"><span class="experiment-icon" aria-hidden="true">&lt;/&gt;</span><div><h3>Resource cleanup</h3><p>A checker tracked ownership through a graph without loops. A mock SSH driver tested cleanup after errors.</p></div><span class="experiment-proof"><strong>{len(resources['fixtures'])} + {len(resources['runtime_faults'])}</strong> resource fixtures and simulated faults</span>{ARROW}</a>
    <a href="docs/08-parallelism.html"><span class="experiment-icon" aria-hidden="true">&#8942;</span><div><h3>Query scheduling</h3><p>A synthetic dependency graph measured which results a compiler could reuse after an edit.</p></div><span class="experiment-proof"><strong>{parallel['runs'][0]['checked_queries']}</strong> synthetic queries</span>{ARROW}</a>
    <a href="docs/14-size-optimization.html#prove-redundant-checks-unnecessary"><span class="experiment-icon" aria-hidden="true">&forall;</span><div><h3>Sharing a loop across layouts</h3><p>The solver proved bounds for the loop indices assuming valid caller allocations. The loop still checked sums for overflow.</p></div><span class="experiment-proof"><strong>{sharing['index_proofs']['proved_obligations']}</strong> index lemmas / {layout_cases:,} fixtures</span>{ARROW}</a>
  </div>
</section>

<section class="overview-section sharing-story" id="binary-size" aria-labelledby="sharing-title">
  <div class="sharing-copy">
    <h2 id="sharing-title">Code size across record layouts</h2>
    <p>The prototype shared a loop body across records whose field offsets differed. The hybrid build specialized two layouts and shared a loop for the rest.</p>
    <div class="sharing-selection"><span>Number of record layouts</span><div class="segmented" role="group" aria-label="Record layout count">{''.join(f'<button type="button" data-layout="{count}" aria-pressed="{str(count==64).lower()}">{count}</button>' for count in [1,8,32,64])}</div></div>
    <p class="quiet-note">The experiment generated native libraries directly. Recorded {sharing['recorded_at'][:10]}.</p>
    <a class="text-link" href="docs/14-size-optimization.html#avoid-duplication-across-many-types">Read the lowering strategy {ARROW}</a>
  </div>
  <div class="sharing-visual">
    <div class="chart-heading"><span>Native library size</span><span>O3 with unwind tables</span></div>
    <figure class="growth-figure">
      <svg id="growth-chart" viewBox="0 0 700 345" role="img" aria-labelledby="growth-title growth-description">
        <title id="growth-title">Library size across 1, 8, 32 and 64 record layouts</title>
        <desc id="growth-description">At {largest['count']} layouts, the shared library occupied {largest['shared']:,} bytes and the hybrid occupied {largest['hybrid']:,} bytes. The specialized Rust library occupied {largest['specialized']:,} bytes and the shared Rust library occupied {largest['rustShared']:,} bytes.</desc>
        <g class="plot-grid">{grid}{xlabels}</g><g class="plot-paths">{''.join(plot_lines)}</g>
        <line class="plot-cursor" id="plot-cursor" x1="656" y1="44" x2="656" y2="292"/>
        {''.join(f'<circle class="plot-dot plot-{name}" data-dot="{name}" cx="656" cy="{y(largest[name]):.1f}" r="5"/>' for name in ('shared', 'hybrid', 'specialized'))}
        <text class="plot-axis-label" x="360" y="343" text-anchor="middle">Number of record layouts</text>
      </svg>
      <figcaption class="sr-only">The complete values are available in the expandable data table below.</figcaption>
    </figure>
    <div class="chart-readings" aria-live="polite">
      <div class="reading-shared"><span>Shared body</span><strong id="shared-bytes">{largest['shared']:,}<small> B</small></strong></div>
      <div class="reading-hybrid"><span>Hybrid</span><strong id="hybrid-bytes">{largest['hybrid']:,}<small> B</small></strong></div>
      <div class="reading-specialized"><span>Fully specialized Rust</span><strong id="specialized-bytes">{largest['specialized']:,}<small> B</small></strong></div>
    </div>
    <p class="comparison-context">The Rust build with a shared loop body occupied <strong id="rust-shared-bytes">{largest['rustShared']:,} B</strong>. Throughput varied by layout.</p>
    <details class="data-disclosure"><summary>Inspect the complete byte counts</summary><div class="overview-table" tabindex="0" role="region" aria-label="Complete byte counts"><table><caption>File bytes, with identical layout contracts and metadata policy</caption><thead><tr><th scope="col">Layouts</th><th scope="col">Shared</th><th scope="col">Hybrid</th><th scope="col">Specialized Rust</th><th scope="col">Shared Rust</th></tr></thead><tbody>{layout_rows}</tbody></table></div><a href="docs/results/generic-sharing.json">Raw fixtures, commands, solver queries &amp; timings {ARROW}</a></details>
  </div>
</section>

<section class="overview-section research-explorer" id="research" aria-labelledby="research-title">
  <div class="research-opening"><h2 id="research-title">Language survey</h2><div><p>Each dossier describes a language feature, its costs and how an agent might use it. The survey identified gaps in the sources for {gaps} entries.</p><a class="text-link" href="docs/02-language-audit.html">Read the survey method {ARROW}</a></div></div>
  <div class="explorer-toolbar"><label for="language-search"><svg viewBox="0 0 24 24" width="20" height="20" fill="none" aria-hidden="true"><circle cx="10" cy="10" r="6" stroke="currentColor" stroke-width="1.5"/><path d="m15 15 5 5" stroke="currentColor" stroke-width="1.5"/></svg><span class="sr-only">Filter language dossiers</span><input id="language-search" type="search" placeholder="Find a language, from Ada to Zig" autocomplete="off"></label><label class="review-filter" for="language-status"><span class="sr-only">Filter by review status</span><select id="language-status"><option value="all">All evidence</option><option value="reviewed">Reviewed</option><option value="gaps">Evidence gaps</option></select></label></div>
  <div class="language-grid" id="language-grid">{''.join(language_rows)}</div>
  <div class="explorer-bottom"><p id="language-count" role="status">{len(coverage)} dossiers available</p><button id="show-languages" type="button" hidden>Show all {len(coverage)} dossiers {ARROW}</button><a href="docs/bibliography.html">Sources &amp; provenance {ARROW}</a></div><p id="language-empty" class="language-empty" hidden>No language matches this filter. Try a shorter name or choose All evidence.</p>
  <div class="catalogue-pair"><a href="docs/MASTER_PROS.html"><span class="catalogue-number">{progress['catalogues']['pros']}</span><div><h3>Features considered</h3><p>How each feature could help and which languages used it.</p></div>{ARROW}</a><a href="docs/MASTER_CONS.html"><span class="catalogue-number">{progress['catalogues']['cons']}</span><div><h3>Tradeoffs</h3><p>Where the survey identified complexity or a risk of errors.</p></div>{ARROW}</a></div>
</section>

<section class="overview-section design-decisions" id="language" aria-labelledby="decisions-title">
  <div><h2 id="decisions-title">The first language proposal</h2><p>The study proposed a statically checked systems language and a comparison with a restricted subset of Rust using equivalent tools.</p><div class="decision-links"><a class="text-link" href="docs/06-language-specification.html">Revision 0.1 grammar {ARROW}</a><a class="text-link" href="docs/04-architecture.html">Architecture alternatives {ARROW}</a><a class="text-link" href="docs/design-coverage.html">Trace the design decisions {ARROW}</a></div></div>
  <dl class="decision-list">
    <div><dt>Type checking</dt><dd>Declare types at module boundaries, infer them locally and check arithmetic in every build profile.</dd></div>
    <div><dt>Resource ownership</dt><dd>Track who owns each resource and who must release it when a scope ends.</dd></div>
    <div><dt>Code generation</dt><dd>Share code across compatible layouts and specialize a loop when the speedup justifies the extra bytes.</dd></div>
    <div><dt>Runtime dependencies</dt><dd>Link only the services a program uses and count those libraries in its deployment size.</dd></div>
  </dl>
</section>

<section class="defra-lab" id="defradb" aria-labelledby="defra-title">
  <div class="defra-intro"><h2 id="defra-title">DefraDB baselines</h2><p>The study chose DefraDB to test whether Vive could reduce installed size while preserving database behavior. It measured upstream builds and exercised one counter operation.</p><a class="button" href="docs/10-defradb-parity.html">Read the acceptance plan {ARROW}</a></div>
  <div class="defra-road"><div class="defra-stop inspected"><span class="road-node" aria-hidden="true"></span><span>{baseline_label}</span><h3>{baseline_heading}</h3><p>{baseline_copy}</p></div><div class="defra-stop{primitive_class}"><span class="road-node" aria-hidden="true"></span><span>{primitive_label}</span><h3>{primitive_heading}</h3><p>{primitive_copy}</p></div></div>
  <div class="lens-insight"><span>Port status</span><p>The port guide lists the operations implemented since the original study and the fixtures that exercise them.</p><a href="https://github.com/vive-code-lang/defradb">Open the DefraDB port guide {ARROW}</a></div>
</section>

<section class="overview-section compiler-demo" id="try-it" aria-labelledby="demo-title">
  <div><h2 id="demo-title">Sum of squares</h2><p>The numeric prototype squares each integer from zero up to the input, excluding the input itself. For an input of 10, the loop ends after adding 9².</p><div class="demo-equation" aria-label="Sum of squares from zero through nine equals 285"><span>0&sup2; + 1&sup2; + &hellip; + 9&sup2;</span><strong>= 285</strong></div><a class="text-link" href="docs/18-domain-frontend.html">Read about the numeric frontend {ARROW}</a></div>
  <div class="workbench">
    <div class="workbench-top"><span>kernel.vive</span><span class="scope-label">Numeric prototype</span></div>
    <pre aria-label="Source code sample"><code>{html.escape(prototype)}</code></pre>
    {kernel_controls(kernel_available)}
    <p class="workbench-note"><a href="source/prototype-kernel.vive" download="kernel.vive">Download the source</a></p>
  </div>
</section>

<section class="overview-section evidence-library" aria-labelledby="library-title">
  <div><h2 id="library-title">Sources and methods</h2></div>
  <div class="library-links">
    <a href="docs/15-defra-baselines.html"><span>DefraDB</span><strong>Builds and counter fixture</strong>{ARROW}</a>
    <a href="docs/11-evaluation.html"><span>Methods</span><strong>Evaluation and reproducibility</strong>{ARROW}</a>
    <a href="docs/bibliography.html"><span>Sources</span><strong>Bibliography</strong>{ARROW}</a>
  </div>
  <div class="local-command"><div><span>Serve the docs locally</span><div class="command"><code>./vive docs</code><button type="button" data-copy="./vive docs" aria-label="Copy docs command">Copy</button></div></div><a href="docs/PROGRESS.json">Archived research checkpoint {ARROW}</a></div>
</section>
<script type="application/json" id="overview-data">{snapshot}</script>
'''
