"""Evidence-led local overview. All figures come from the recorded experiments."""
import html
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs/vive'
ARROW = '<svg viewBox="0 0 24 24" width="20" height="20" fill="none" aria-hidden="true"><path d="M5 12h14m-6-6 6 6-6 6" stroke="currentColor" stroke-width="1.5"/></svg>'


def load(name):
    return json.loads((DOCS / name).read_text())


def render_homepage():
    arithmetic = load('results/size-optimization.json')
    sharing = load('results/generic-sharing.json')
    coverage = load('data/coverage.json')
    progress = load('PROGRESS.json')
    a = {row['name']: row for row in arithmetic['artifacts']}
    g = {(row['implementation'], row['layouts']): row for row in sharing['artifacts']}
    current, earlier, rust = a['candidate-Os'], a['legacy-c'], a['rust-direct-O3']
    reduction = 100 * (1 - current['bytes'] / earlier['bytes'])
    gaps = sum(row['review_status'] != 'reviewed' for row in coverage)
    baseline_label='Source inspected'
    baseline_heading='Pinned Go &amp; Rust baselines'
    baseline_copy='Commit identities, feature bundles, independent integration tests and FFI contracts.'
    primitive_label='Next experiments'
    primitive_heading='Attribute, then replace a kernel'
    primitive_copy='Measure retained dependencies. Extract canonical-value/CRDT code behind the existing harness.'
    primitive_class=''
    rust_file=DOCS/'results/defra-baseline-rust.json'
    go_file=DOCS/'results/defra-baseline-go.json'
    if rust_file.exists() and go_file.exists():
        rb=json.loads(rust_file.read_text());gb=json.loads(go_file.read_text())
        if rb['artifacts'] and gb['artifacts']:
            baseline_label='Default CLI builds verified'
            baseline_heading='Pinned application baselines'
            go_stripped=next((row for row in gb['artifacts'] if 'stripped control' in row['name']),gb['artifacts'][0])
            baseline_copy=f"Rust default CLI: {rb['artifacts'][0]['elf']['file_bytes']/1e6:.2f} MB. Stripped Go CLI: {go_stripped['elf']['file_bytes']/1e6:.2f} MB. Features differ; a paired parity comparison is still ahead."
    ffi_file=DOCS/'results/defra-counter-ffi.json'
    if ffi_file.exists() and json.loads(ffi_file.read_text())['status']=='passed':
        primitive_label='First operand boundary checked'
        primitive_heading='A native counter primitive'
        primitive_copy='Explicit wrapping arithmetic passes scalar controls and an FFI comparison with pinned stored-document code. Shipping-path replacement remains next.'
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
    <p class="lab-note"><span class="research-dot"></span> Vive / research journal 0.1</p>
    <h1 id="overview-title">Think deeply.<br><em>Ship smaller.</em></h1>
    <p class="overview-lead">A language for agent-assisted systems. Explore the research, the working experiments, and the path to a smaller DefraDB.</p>
    <div class="overview-actions"><a class="button" href="#research">Explore the research {ARROW}</a><a class="text-link" href="#try-it">Try the compiler {ARROW}</a></div>
    <p class="overview-scope">A language proposal with executable experiments.<br>Every result below has evidence and a stated boundary.<br><a href="brand/mascots/yuzu.html">Meet the linked Yuzus: three ways to jive.</a></p>
  </div>
  <figure class="artifact-sheet" aria-labelledby="artifact-heading">
    <div class="sheet-heading"><figcaption id="artifact-heading">The native kernel footprint</figcaption><span class="evidence-label">Measured</span></div>
    <div class="artifact-reading"><div><span class="artifact-value" id="artifact-value">{current['bytes']:,}</span><span class="artifact-unit">bytes</span></div><div class="artifact-delta"><strong id="artifact-reduction">{reduction:.1f}%</strong><span>smaller than<br>our earlier kernel</span></div></div>
    <div class="artifact-profile"><span>Build profile</span><div class="segmented" role="group" aria-label="Native build profile"><button type="button" data-profile="size" aria-pressed="true">Size</button><button type="button" data-profile="speed" aria-pressed="false">Speed</button></div></div>
    <div class="binary-comparison" aria-label="Native shared library file size">{artifact_rows}</div>
    <div class="warm-reading"><span>Warm median / input 10,000</span><strong id="warm-timing">{round(current['timing']['median_ns']):,} ns/call</strong></div>
    <div class="artifact-footnote"><span>Same 2 exports, overflow checks &amp; unwind tables.<br>Shared-library file; loader/caller excluded. Timings are noisy.</span><a href="docs/14-size-optimization.html">Inspect the experiment {ARROW}</a></div>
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
  <div class="section-opening"><div><h2 id="achievements-title">What holds up<br>when we run it.</h2><p>Small, reproducible experiments turn design ideas into evidence. Here is what we have actually executed.</p><a class="text-link" href="docs/12-results.html">All measurements &amp; methods {ARROW}</a></div><div class="evidence-key"><span class="key-measured">Measured</span><span class="key-proposed">Proposed</span><p>The full language and database port are still ahead.</p></div></div>
  <div class="experiment-ledger">
    <a href="docs/14-size-optimization.html"><span class="experiment-icon" aria-hidden="true">{{ }}</span><div><h3>A working arithmetic compiler</h3><p>Typed i64/bool source, native &amp; Wasm artifacts, checked overflow in every profile.</p></div><span class="experiment-proof"><strong>{scalar_cases:,}</strong> fixture checks + {trap_cases} overflow traps</span>{ARROW}</a>
    <a href="docs/07-resources-and-ssh.html"><span class="experiment-icon" aria-hidden="true">&lt;/&gt;</span><div><h3>Explicit resource obligations</h3><p>A separate acyclic resource IR catches selected misuse; controlled cleanup releases local handles.</p></div><span class="experiment-proof"><strong>20 + 9</strong> resource fixtures &amp; mock fault scenarios</span>{ARROW}</a>
    <a href="docs/08-parallelism.html"><span class="experiment-icon" aria-hidden="true">&#8942;</span><div><h3>A concurrent query/cache model</h3><p>Deterministic synthetic results, reusable checks, and measured small-edit overhead.</p></div><span class="experiment-proof"><strong>96</strong> synthetic dependency queries</span>{ARROW}</a>
    <a href="docs/14-size-optimization.html#prove-redundant-checks-unnecessary"><span class="experiment-icon" aria-hidden="true">&forall;</span><div><h3>Sharing with checked index facts</h3><p>Shared, specialized and hybrid layouts, with matched Rust controls and retained sum checks.</p></div><span class="experiment-proof"><strong>{sharing['index_proofs']['proved_obligations']}</strong> index lemmas / {layout_cases:,} fixtures</span>{ARROW}</a>
  </div>
  <p class="quiet-note">Arithmetic checks are repeated across controlled artifacts. Resource faults use a fake driver; query scheduling is synthetic. Solver lemmas assume valid FFI allocations and are not a full compiler proof.</p>
</section>

<section class="overview-section sharing-story" id="binary-size" aria-labelledby="sharing-title">
  <div class="sharing-copy"><h2 id="sharing-title">Small can<br><em>stay small.</em></h2><p>Generating a new function for every type makes code grow. Sharing a compatible body keeps this layout family compact.</p><p>Specialize just the hot paths when the speed gain earns its bytes. That is the policy we are testing.</p><div class="sharing-selection"><span>Explore a layout count</span><div class="segmented" role="group" aria-label="Record layout count">{''.join(f'<button type="button" data-layout="{count}" aria-pressed="{str(count==64).lower()}">{count}</button>' for count in [1,8,32,64])}</div></div><p class="quiet-note">This is a controlled backend experiment. Source-language generics and automatic specialization remain proposed.</p><a class="text-link" href="docs/14-size-optimization.html#avoid-duplication-across-many-types">Read the lowering strategy {ARROW}</a></div>
  <div class="sharing-visual"><div class="chart-heading"><span>Retained native file size</span><span>O3 / unwind tables kept</span></div><figure class="growth-figure"><svg id="growth-chart" viewBox="0 0 700 345" role="img" aria-labelledby="growth-title growth-description"><title id="growth-title">Code size across 1, 8, 32 and 64 record layouts</title><desc id="growth-description">At 64 layouts, shared code is 1,896 bytes, the two-hot-path hybrid is 2,064 bytes, and fully specialized proven Rust is 9,104 bytes. Shared Rust is 1,920 bytes.</desc><g class="plot-grid">{grid}{xlabels}</g><g class="plot-paths">{''.join(plot_lines)}</g><line class="plot-cursor" id="plot-cursor" x1="656" y1="44" x2="656" y2="292"/>{''.join(f'<circle class="plot-dot plot-{name}" data-dot="{name}" cx="656" cy="{y(data["layouts"][-1][key]):.1f}" r="5"/>' for key,name in [('shared','shared'),('hybrid','hybrid'),('specialized','specialized')])}<text class="plot-axis-label" x="360" y="343" text-anchor="middle">Number of record layouts</text></svg><figcaption class="sr-only">The complete values are available in the expandable data table below.</figcaption></figure>
    <div class="chart-readings" aria-live="polite"><div class="reading-shared"><span>Shared body</span><strong id="shared-bytes">{g['candidate-shared',64]['bytes']:,}<small> B</small></strong></div><div class="reading-hybrid"><span>Two hot paths + shared</span><strong id="hybrid-bytes">{g['candidate-hybrid',64]['bytes']:,}<small> B</small></strong></div><div class="reading-specialized"><span>Fully specialized Rust</span><strong id="specialized-bytes">{g['rust-monomorphized-proven',64]['bytes']:,}<small> B</small></strong></div></div>
    <p class="comparison-context">Shared, proven-index Rust is <strong id="rust-shared-bytes">{g['rust-shared-proven',64]['bytes']:,} B</strong>. The main gain comes from sharing policy, which Rust can use too. Throughput varies by layout.</p>
    <details class="data-disclosure"><summary>Inspect the complete byte counts</summary><div class="overview-table" tabindex="0" role="region" aria-label="Complete byte counts"><table><caption>File bytes, with identical layout contracts and metadata policy</caption><thead><tr><th scope="col">Layouts</th><th scope="col">Shared</th><th scope="col">Hybrid</th><th scope="col">Specialized Rust</th><th scope="col">Shared Rust</th></tr></thead><tbody>{layout_rows}</tbody></table></div><a href="docs/results/generic-sharing.json">Raw fixtures, commands, solver queries &amp; timings {ARROW}</a></details>
  </div>
</section>

<section class="overview-section research-explorer" id="research" aria-labelledby="research-title">
  <div class="research-opening"><h2 id="research-title">100 perspectives.<br>One considered direction.</h2><div><p>From C and Rust to logic, functional and specialist languages: a complete numbered audit, with mechanisms, costs, sources and lessons for coding agents.</p><p class="quiet-note">All 100 entries have dossiers. {gaps} retain a retrieval limitation or deeper evidence gap. The source inventory preserves aliases and specialist entries.</p><a class="text-link" href="docs/02-language-audit.html">Read the audit method {ARROW}</a></div></div>
  <div class="explorer-toolbar"><label for="language-search"><svg viewBox="0 0 24 24" width="20" height="20" fill="none" aria-hidden="true"><circle cx="10" cy="10" r="6" stroke="currentColor" stroke-width="1.5"/><path d="m15 15 5 5" stroke="currentColor" stroke-width="1.5"/></svg><span class="sr-only">Filter language dossiers</span><input id="language-search" type="search" placeholder="Find a language, from Ada to Zig" autocomplete="off"></label><label class="review-filter" for="language-status"><span class="sr-only">Filter by review status</span><select id="language-status"><option value="all">All evidence</option><option value="reviewed">Reviewed</option><option value="gaps">Evidence gaps</option></select></label></div>
  <div class="language-grid" id="language-grid">{''.join(language_rows)}</div>
  <div class="explorer-bottom"><p id="language-count" role="status">100 dossiers available</p><button id="show-languages" type="button" hidden>Show all 100 dossiers {ARROW}</button><a href="docs/bibliography.html">Sources &amp; provenance {ARROW}</a></div><p id="language-empty" class="language-empty" hidden>No language matches this filter. Try a shorter name or choose All evidence.</p>
  <div class="catalogue-pair"><a href="docs/MASTER_PROS.html"><span class="catalogue-number">47</span><div><h3>Mechanisms worth borrowing</h3><p>The consolidated advantages, with conditions, evidence and contributing languages.</p></div>{ARROW}</a><a href="docs/MASTER_CONS.html"><span class="catalogue-number">44</span><div><h3>Costs worth understanding</h3><p>Complexity, failure modes and tradeoffs. Each has a place in the design matrix.</p></div>{ARROW}</a></div>
</section>

<section class="overview-section design-decisions" id="language" aria-labelledby="decisions-title">
  <div><h2 id="decisions-title">A small core.<br>Deliberate choices.</h2><p>The research favors a statically checked systems core. Restricted Rust with equivalent tooling remains its required competitor.</p><div class="decision-links"><a class="text-link" href="docs/06-language-specification.html">Full language specification {ARROW}</a><a class="text-link" href="docs/04-architecture.html">Alternatives &amp; decision records {ARROW}</a><a class="text-link" href="docs/design-coverage.html">Trace all 91 findings {ARROW}</a></div></div>
  <dl class="decision-list"><div><dt>Predictable semantics</dt><dd>Explicit types at module boundaries, local inference, strict evaluation order, and checked arithmetic across profiles.<span>Arithmetic subset implemented</span></dd></div><div><dt>Resources with obligations</dt><dd>Ownership and must-finalize scopes, bounded tasks, and explicit error/effect contracts.<span>Proposed / separate resource-IR feasibility</span></dd></div><div><dt>Share first, specialize selectively</dt><dd>Compatible bodies stay shared. Validated range facts remove redundant checks; hot paths earn a byte budget.<span>Backend experiments executed</span></dd></div><div><dt>Optional runtime boundaries</dt><dd>A pure kernel imports no mandatory scheduler, collector or network stack. Full applications count the libraries they need.<span>Kernel feasibility / full runtime proposed</span></dd></div></dl>
</section>

<section class="defra-lab" id="defradb" aria-labelledby="defra-title">
  <div class="defra-intro"><p class="lab-note">The acceptance workload</p><h2 id="defra-title">The destination<br>is DefraDB.</h2><p>A smaller binary matters when the same real database still works: canonical IDs, CRDTs, queries, storage, encryption and networking.</p><a class="button" href="docs/10-defradb-parity.html">Explore the parity gate {ARROW}</a><p class="defra-boundary">Full database parity and complete deployment size remain unmeasured.</p></div>
  <div class="defra-road"><div class="defra-stop inspected"><span class="road-node" aria-hidden="true"></span><span>{baseline_label}</span><h3>{baseline_heading}</h3><p>{baseline_copy}</p></div><div class="defra-stop{primitive_class}"><span class="road-node" aria-hidden="true"></span><span>{primitive_label}</span><h3>{primitive_heading}</h3><p>{primitive_copy}</p></div><div class="defra-stop"><span class="road-node" aria-hidden="true"></span><span>Future acceptance gate</span><h3>Same behavior. Smaller deployment.</h3><p>Run the full contractual suite and compare installed bytes, throughput, startup and memory.</p></div></div>
  <div class="lens-insight"><span>Where to look next</span><p>The application inventory points to repeated generic bodies, ordinary destruction and sorting. Family totals are investigation targets; compatibility and useful-work performance decide the policy.</p><a href="docs/15-defra-baselines.html">Read the application investigation {ARROW}</a></div>
</section>

<section class="overview-section compiler-demo" id="try-it" aria-labelledby="demo-title">
  <div><h2 id="demo-title">Try the part<br>that runs.</h2><p>This is the actual checked arithmetic kernel, compiled to WebAssembly and executed in your browser.</p><p>Choose an input and sum the squares below it. Input 10 returns 285. No remote service is involved.</p><div class="demo-equation" aria-label="Sum of squares from zero through nine equals 285"><span>0&sup2; + 1&sup2; + &hellip; + 9&sup2;</span><strong>= 285</strong></div><p class="quiet-note">The browser runs a precompiled artifact. The source compiler is available locally; modules, generics, resources and async rules remain outside its executable subset.</p><a class="text-link" href="docs/examples.html">More proposed language examples {ARROW}</a></div>
  <div class="workbench"><div class="workbench-top"><span>kernel.vive</span><span class="scope-label">Executable subset</span></div><pre aria-label="Source code sample"><code><span class="kw">pub fn</span> kernel(n: <span class="ty">i64</span>) -&gt; <span class="ty">i64</span> {{
    <span class="kw">var</span> i = 0;
    <span class="kw">var</span> total = 0;
    <span class="kw">while</span> i &lt; n {{
        total = total + square(i);
        i = i + 1;
    }}
    <span class="kw">return</span> total;
}}</code></pre><div class="kernel-controls"><label for="kernel-input">Sum squares below <input id="kernel-input" type="number" min="0" max="10000" value="10" step="1"></label><button class="run-button" id="run-kernel" type="button">Run kernel {ARROW}</button></div><div class="kernel-result" aria-live="polite"><span id="kernel-label">Precompiled WebAssembly. Runs locally.</span><output id="kernel-output" for="kernel-input">Ready</output></div><div class="pipeline" aria-label="Artifact build path"><span>Source</span><i></i><span>Checked subset</span><i></i><span>Wasm</span></div><p class="workbench-note">The loop calls square in the <a href="source/prototype-kernel.vive">complete source</a>. Checked i64 arithmetic stays enabled.</p></div>
</section>

<section class="overview-section evidence-library" aria-labelledby="library-title"><div><h2 id="library-title">Every claim has<br>a paper trail.</h2><p>Read the complete research, reproduce an experiment, or inspect the data behind a chart.</p></div><div class="library-links"><a href="docs/15-defra-baselines.html"><span>Feasibility study</span><strong>Defra builds &amp; the first source primitive</strong>{ARROW}</a><a href="docs/11-evaluation.html"><span>Methods</span><strong>Evaluation &amp; reproducibility</strong>{ARROW}</a><a href="docs/README.html"><span>Working on Vive</span><strong>Current guides, plans &amp; tests</strong>{ARROW}</a><a href="docs/bibliography.html"><span>Primary evidence</span><strong>Bibliography &amp; source provenance</strong>{ARROW}</a></div><div class="local-command"><div><span>Keep exploring on your machine</span><div class="command"><code>./vive docs</code><button type="button" data-copy="./vive docs" aria-label="Copy docs command">Copy</button></div></div><a href="docs/PROGRESS.json">Resumable research checkpoint {ARROW}</a></div></section>
<script type="application/json" id="overview-data">{snapshot}</script>
'''
