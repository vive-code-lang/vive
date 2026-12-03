#!/usr/bin/env python3
import json
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs/vive'


def main():
    size = json.loads((DOCS / 'results/size.json').read_text())
    resources = json.loads((DOCS / 'results/resources.json').read_text())
    parallel = json.loads((DOCS / 'results/parallel.json').read_text())
    lines = ['# Measured feasibility results', '',
             'The feasibility study measured arithmetic kernel size, cleanup after simulated SSH failures and the cost of checking a synthetic query graph. The linked reports record each experiment’s inputs and environment. To repeat a run, follow the [experiment guide](../../experiments/README.md) in a disposable checkout. The runner writes into the same paths as the retained reports.', '',
             '## Environment', '', f"Recorded: {size['recorded_at']}. Platform: {size['environment']['platform']}. CPU: {size['environment']['cpu_model']}. Logical CPUs: {size['environment']['logical_cpus']}; affinity CPUs: {size['environment']['affinity_cpus']}.", '']
    for name, version in size['environment']['versions'].items(): lines.append(f'- {name}: `{version}`')
    lines += ['', '## Checked arithmetic artifacts', '',
              '| Implementation | Target / profile | File bytes | Gzip transfer bytes | Independent fixtures |', '| --- | --- | ---: | ---: | --- |']
    for a in size['artifacts']:
        lines.append(f"| {a['language']} | {a['target']} / {a['profile']} | {a['bytes']:,} | {a['gzip_transfer_bytes']:,} | {a.get('independent_fixtures_passed', 'Same source, metadata variant')} |")
    candidate = next(a for a in size['artifacts'] if a['target'] == 'native' and a['profile'] == 'size' and a['language'].startswith('Vive'))
    reference = next(a for a in size['artifacts'] if a['language'].startswith('Rust'))
    lines += ['', f"In this run the native kernel compiled through C occupied {candidate['bytes']:,} bytes. The Rust control using checked arithmetic and `unwrap` occupied {reference['bytes']:,} bytes. Both builds tried three optimization levels with the same linker and kept unwind tables. The [original round](results/size-round1.json) records the earlier builds. The [size follow-up](14-size-optimization.md) compared a Rust control using direct traps and measured throughput.", '',
              'The Wasm artifacts are bare arithmetic modules. The native artifacts are shared libraries. A complete deployment would also include the host that loads and calls the kernel.', '',
              'Each Vive target and profile had three build samples timed from the frontend through Clang. Each native size build tried three optimization levels. The development and speed builds used one level. The Rust report timed a single sweep over optimization levels. [Build samples](results/size.json)', '',
              '## Resource paths and controlled faults', '',
              f"The resource checker matched expectations for {len(resources['fixtures'])} accepted and rejected programs. In {len(resources['runtime_faults'])} scenarios the simulated driver attempted to close each acquired handle once and finished with zero live local handles. The [SSH study](07-resources-and-ssh.md) explains which outcomes require an observation from the remote service.", '',
              '| Scenario | Outcome | Local live handles |', '| --- | --- | ---: |']
    for row in resources['runtime_faults']:
        lines.append(f"| {row['scenario']} | {row['outcome']} | {row['local_live_handles']} |")
    lines += ['', '## Synthetic query scheduling', '',
              '| Workers | Clean median seconds | Warm | Private edit | Public edit |', '| ---: | ---: | ---: | ---: | ---: |']
    for workers in sorted({r['workers'] for r in parallel['runs']}):
        values = [median(r['wall_seconds'] for r in parallel['runs'] if r['workers'] == workers and r['revision'] == revision) for revision in ('clean','warm','private','public')]
        lines.append(f'| {workers} | ' + ' | '.join(f'{v:.4f}' for v in values) + ' |')
    lines += ['', 'The synthetic checker ran queries in a process pool. Clean runs produced the same result at every worker count. A warm run checked zero bodies, a private edit one and a public contract edit twelve. Each value is the median of three wall times in seconds. More workers shortened the clean runs and lengthened some edits. [Workload and samples](results/parallel.json)', '',
              '## Unrun validations', '',
              'At this stage the team still needed to test source checking for borrows, effects, resource loops and concurrent tasks, including real SSH connections and repeated cancellation. It also needed a Rust Wasm baseline and tests for WASI, components, other operating systems, mobile and embedded targets. The application questions covered agent task cost, database parity, throughput, startup, peak memory and installed size. The [DefraDB follow-up](15-defra-baselines.md) measured pinned baseline builds and a single arithmetic operation.', '',
              'The primary reports cover [size](results/size.json), [resources](results/resources.json) and [scheduling](results/parallel.json). The follow-up reports cover [size attribution and arithmetic timings](results/size-optimization.json), [layout sharing and solver obligations](results/generic-sharing.json) and [multiplication and exports across profiles](results/size-verification.json).']
    browser_file = DOCS / 'results/browser.json'
    if browser_file.exists():
        browser = json.loads(browser_file.read_text())
        lines += ['', '## Documentation browser verification', '',
                  f"The [original Chromium run](https://github.com/vive-code-lang/vive/blob/dab5e9b968d55ea0c5eabfc642de5db5e191b610/docs/vive/results/browser.json) visited 122 pages. The report in this checkout records {browser['pagesOpened']} opened pages, {len(browser['matrix'])} combinations of page, theme and viewport, and {len(browser['errors'])} errors. [Browser report](results/browser.json)", '',
                  'The mobile Firefox run covered the Wasm workbench, search, navigation and horizontal overflow in dark mode. WebKit failed to launch because its host lacked `libicudata.so.74`. [Cross-browser report](results/cross-browser.json)', '',
                  'The static check covered local links, anchors and selected text contrast ratios on its build. [Site report](results/site-integrity.json)']
    if (DOCS / 'results/overview-chromium.json').exists():
        lines += ['', 'The overview checks compared displayed measurements with the raw reports. They exercised profile selection, filtering the 100 dossiers, keyboard controls, Wasm boundary inputs and the page with JavaScript disabled. The Chromium and Firefox reports include the tested viewports and themes. [Chromium](results/overview-chromium.json) · [Firefox](results/overview-firefox.json)']
    (DOCS / '12-results.md').write_text('\n'.join(lines) + '\n')
    inventory = json.loads((DOCS / 'data/inventory.json').read_text())
    sources = json.loads((DOCS / 'data/sources.json').read_text())
    coverage = json.loads((DOCS / 'data/coverage.json').read_text())
    lines = ['# Bibliography and provenance', '',
             'Access date for the primary audit: 2026-10-24. The article is an inventory only. Semantic evidence uses official manuals, compiler/runtime source, vendor documents and original papers. A source title or search extract is weaker than a complete normative reference; individual dossiers state gaps. No copied article prose is required to reproduce the heading checklist.', '',
             f"Inventory: [{inventory['title']}]({inventory['url']}); stated update {inventory['stated_update']}. Machine-readable provenance: [inventory](data/inventory.json), [source retrievals](data/sources.json), [web fallbacks](data/web-evidence.json), [Defra pins](data/defra-snapshots.json).", '',
             '## Numbered audit references', '', '| Entry | Primary reference | Retrieval |', '| --- | --- | --- |']
    for row, source in zip(coverage, sources):
        lines.append(f"| {row['number']}. {row['name']} | [Reference]({row['source']}) | {source['status']}; {row['evidence_confidence']} |")
    lines += ['', '## Supplemental references', '']
    refs = [
        ('Austral specification','https://austral-lang.org/spec/spec.html'),
        ('rustc incremental queries','https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation.html'),
        ('rustc parallel compilation, self-labeled partly outdated','https://rustc-dev-guide.rust-lang.org/parallel-rustc.html'),
        ('LLVM code generator','https://llvm.org/docs/CodeGenerator.html'),
        ('MLIR rationale','https://mlir.llvm.org/docs/Rationale/Rationale/'),
        ('Cranelift backend','https://cranelift.dev/'),
        ('WIT component contracts','https://component-model.bytecodealliance.org/design/wit.html'),
        ('Wasm security model','https://webassembly.org/docs/security/'),
        ('WASI roadmap, version status at access date','https://wasi.dev/roadmap'),
        ('MDN shared-memory security requirements','https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/SharedArrayBuffer'),
        ('TypeChat source','https://github.com/microsoft/TypeChat'),
        ('PICARD original paper','https://arxiv.org/abs/2109.05093'),
        ('SWE-bench evaluation project','https://www.swebench.com/'),
        ('Clang checked arithmetic builtins','https://clang.llvm.org/docs/LanguageExtensions.html#checked-arithmetic-builtins'),
        ('LLD linker','https://lld.llvm.org/'),
        ('rustc code generation controls','https://doc.rust-lang.org/rustc/codegen-options/index.html'),
        ('LLVM function merging','https://llvm.org/docs/MergeFunctions.html'),
        ('Z3 integer arithmetic theory','https://microsoft.github.io/z3guide/docs/theories/Arithmetic/'),
        ('Wasmtime minimal embedding','https://docs.wasmtime.dev/examples-minimal.html'),
        ('Wasmtime precompiled modules','https://docs.wasmtime.dev/examples-pre-compiling-wasm.html'),
        ('Wasmi interpreter and supported features','https://github.com/wasmi-labs/wasmi'),
    ]
    refs += [('Rust numeric inference fallback rationale', 'https://rust-lang.github.io/rfcs/0212-restore-int-fallback.html'), ('SynCode grammar-guided generation', 'https://arxiv.org/abs/2403.01632'), ('XGrammar structured generation', 'https://arxiv.org/abs/2411.15100'), ('Perceus reference counting and reuse', 'https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/'), ('Koka effect inference', 'https://www.microsoft.com/en-us/research/publication/koka-programming-with-row-polymorphic-effect-types/'), ('MLIR bufferization', 'https://mlir.llvm.org/docs/Bufferization/'), ('Salsa incremental queries', 'https://salsa-rs.github.io/salsa/overview.html')]
    for title, url in refs: lines.append(f'- [{title}]({url}): inspected as qualitative design/evaluation evidence; no Vive benefit inferred as measured.')
    lines += ['', 'Follow-up source retrievals, content hashes and pinned Defra paths: [size research provenance](data/size-sources.json). The native byte and timing claims come from executed local experiments, not performance numbers in these references.', '', '## Reproduction', '',
              '`scripts/fetch_sources.py` retrieves primary references, records redirects/content hashes, and keeps full downloaded material in an ignored local cache. [Supporting references](data/supporting-sources.json) deepen the original-reference-language audit without adding inventory entries. `scripts/build_research.py` reconstructs dossiers and the two canonical catalogues from curated audit records. `scripts/build_matrices.py` attaches requirements. `scripts/check_inventory.py` checks a fresh numbered-heading extraction against the preserved snapshot. Failed network fetches never become successful evidence merely because a URL exists.', '',
              'For project terms, font licenses and notices required in a distribution, consult the [licensing guide](../licensing.md). The [identity guide](../design-identity.md) identifies approved artwork.']
    (DOCS / 'bibliography.md').write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
