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
             'These are executed narrow experiments, not a full compiler or database evaluation. Exact timestamps, inputs, hashes, commands, failures and unrun validations are in the JSON artifacts. Re-run with `./vive experiment all`; results can vary by host.', '',
             '## Environment', '', f"Recorded: {size['recorded_at']}. Platform: {size['environment']['platform']}. CPU: {size['environment']['cpu_model']}. Logical CPUs: {size['environment']['logical_cpus']}; affinity CPUs: {size['environment']['affinity_cpus']}.", '']
    for name, version in size['environment']['versions'].items(): lines.append(f'- {name}: `{version}`')
    lines += ['', '## Checked arithmetic artifacts', '',
              '| Implementation | Target / profile | File bytes | Gzip transfer bytes | Independent fixtures |', '| --- | --- | ---: | ---: | --- |']
    for a in size['artifacts']:
        lines.append(f"| {a['language']} | {a['target']} / {a['profile']} | {a['bytes']:,} | {a['gzip_transfer_bytes']:,} | {a.get('independent_fixtures_passed', 'Same source, metadata variant')} |")
    candidate = next(a for a in size['artifacts'] if a['target'] == 'native' and a['profile'] == 'size' and a['language'].startswith('Vive'))
    reference = next(a for a in size['artifacts'] if a['language'].startswith('Rust'))
    lines += ['', f"The current native size-profile C-bridge kernel is {candidate['bytes']:,} bytes; this ordinary checked-unwrap Rust control is {reference['bytes']:,} bytes. Both search three optimization levels with the same linker and preserve unwind tables. The stronger direct-trap Rust control and throughput tradeoffs are in [the size follow-up](14-size-optimization.md); use that comparison when assessing the language claim. The [original round](results/size-round1.json) did not show a native win. These new kernel results do not establish a smaller complete application.", '',
              'The Wasm kernel proves a bare arithmetic path works; a Rust-Wasm comparison and complete application footprint are unrun. Native files are shared libraries requiring a loader/caller, not standalone applications. No inspected native artifact has a DT_NEEDED dependency, but its host still counts in complete deployment.', '',
              'Three build samples per candidate target/profile include frontend and Clang together; this is not check-only latency. Native size now includes three backend attempts per build; development and speed use one. Rust reports one optimization sweep and should not be compared statistically with that distribution. The follow-up measures warm kernel timings; application startup and peak memory remain unmeasured.', '',
              '## Resource paths and controlled faults', '',
              f"{len(resources['fixtures'])} expected accept/reject fixtures passed. {len(resources['runtime_faults'])} controlled runtime scenarios ended with zero local live handles and one close attempt per acquired handle. This is local mock accounting, not proof of remote SSH close.", '',
              '| Scenario | Outcome | Local live handles |', '| --- | --- | ---: |']
    for row in resources['runtime_faults']:
        lines.append(f"| {row['scenario']} | {row['outcome']} | {row['local_live_handles']} |")
    lines += ['', '## Synthetic query scheduling', '',
              '| Workers | Clean median seconds | Warm | Private edit | Public edit |', '| ---: | ---: | ---: | ---: | ---: |']
    for workers in sorted({r['workers'] for r in parallel['runs']}):
        values = [median(r['wall_seconds'] for r in parallel['runs'] if r['workers'] == workers and r['revision'] == revision) for revision in ('clean','warm','private','public')]
        lines.append(f'| {workers} | ' + ' | '.join(f'{v:.4f}' for v in values) + ' |')
    lines += ['', 'All clean worker counts produced the same canonical result hash. Warm runs checked zero bodies, private edits one, public contract edits twelve. More workers improved clean synthetic work but increased some small-edit costs. These are process-pool/hash-query measurements, not a real parallel language checker. Three repeats are too few for a broad performance conclusion.', '',
              '## Unrun validations', '',
              'Agent/model/token/billing studies; full borrow/effect/resource source checking; resource loops; real SSH; repeated cancellation; production async lowering; real parallel type checking; representative application throughput/startup/peak memory; Rust-Wasm baseline; WASI/components; cross-OS/mobile/embedded targets; candidate full DefraDB port, full integration parity and complete installed footprint. Pinned baseline builds and a scalar operand primitive are tracked separately in [the Defra follow-up](15-defra-baselines.md). These remain required gates, not implied passes.', '',
              'Raw evidence: [size](results/size.json), [resources](results/resources.json), [parallel](results/parallel.json). Follow-up: [attribution and arithmetic timings](results/size-optimization.json), [layout sharing and solver obligations](results/generic-sharing.json), [cross-profile multiplication/export regressions](results/size-verification.json).']
    browser_file = DOCS / 'results/browser.json'
    if browser_file.exists():
        browser = json.loads(browser_file.read_text())
        lines += ['', '## Documentation browser verification', '',
                  f"Chromium opened all {browser['pagesOpened']} documentation pages and checked {len(browser['matrix'])} representative page/theme/viewport combinations, including a 1280x720 laptop. Live Wasm execution, validation, search, menu, theme and reduced-motion behavior passed. [Browser report](results/browser.json).", '',
                  'Firefox passed the mobile dark-mode workbench/search/navigation checks. WebKit could not launch because the host lacks libicudata.so.74; Safari rendering remains unverified. Chrome DevTools MCP was unavailable, so verification used real Playwright-driven browsers. [Cross-browser report](results/cross-browser.json).', '',
                  'The static check validates local file/anchor links and selected text-token contrast, not complete WCAG conformance. Keyboard and geometry checks do not replace assistive-technology testing. [Site integrity](results/site-integrity.json).']
    if (DOCS / 'results/overview-chromium.json').exists():
        lines += ['', 'The visual overview additionally passed result-value comparisons against the raw JSON, profile/layout controls, 100-dossier filtering and empty states, keyboard activation, real Wasm boundary inputs, and no-JavaScript content checks. Chromium and Firefox each checked ten light/dark viewport combinations down to 320px; all observed requests remained on the local origin. [Overview Chromium report](results/overview-chromium.json), [overview Firefox report](results/overview-firefox.json). These checks do not constitute a complete accessibility or real-device audit.']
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
              'Font licenses are under assets/fonts. Authored project visuals are provisional. No repository-wide license was invented for the owner; choose a project license before external distribution.']
    (DOCS / 'bibliography.md').write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
