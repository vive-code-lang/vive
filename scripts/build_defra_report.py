#!/usr/bin/env python3
"""Report application build evidence separately from the candidate leaf kernel."""
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
DOCS=ROOT/'docs/vive'


def main():
    baselines={}
    for language in ['go','rust']:
        p=DOCS/f'results/defra-baseline-{language}.json'
        if p.exists():baselines[language]=json.loads(p.read_text())
    counter=json.loads((DOCS/'results/defra-counter.json').read_text())
    # Render the historical record against its retained tested source snapshot.
    # Do not replace docs/vive/data/defra-counter.vive with current working source.
    lines=['# From tiny kernels to pinned DefraDB baselines','',
           'The baseline study built the Go and Rust applications at the revisions below, inspected the code in the resulting binaries and tested a single arithmetic operation from the database. The CLI builds enabled different features, so their sizes cannot establish a saving at equivalent functionality. For components with runnable Vive implementations, see the [DefraDB port](https://github.com/vive-code-lang/defradb).','',
           '## Fixed sources and toolchains','',
           'The isolated checkouts are under `.research-cache/defradb-{go,rust}-baseline`. The original adjacent repositories are untouched. Pins remain the identities established in the initial parity plan; they are not a rolling comparison of current remote heads. Rust 1.98.0 and Go 1.26.10 were installed/selected for these builds. The default Rust toolchain remains unchanged. Prior arithmetic research used rustc 1.87.0 and is retained as a separate historical experiment.','',
           '| Baseline | Commit | Build state |','| --- | --- | --- |']
    for language,record in baselines.items():
        lines.append(f"| {language} | `{record['commit']}` | {record['status']} |")
    lines += ['', 'The Rust release profile already uses optimization level 3, fat LTO, one codegen unit, symbol stripping and overflow checks, with size optimization for Wasmtime/Cranelift packages. The Go baseline uses upstream `make build` with `-trimpath` and its version linker values. Its stripped control changes debug/symbol metadata only. Build concurrency is bounded to two; wall time includes network, caches and host contention and is not a language compile-speed comparison.','',
              '## Actual application artifacts','',
              '| Artifact | File bytes | Executable section bytes | Direct dynamic dependencies |','| --- | ---: | ---: | --- |']
    for language,record in baselines.items():
        for artifact in record['artifacts']:
            elf=artifact['elf']
            lines.append(f"| {artifact['name']} | {elf['file_bytes']:,} | {elf['executable_section_bytes']:,} | {', '.join(elf['needed']) or 'None inspected'} |")
    lines += ['', 'These are file sizes, not complete installed footprints or RSS. Runtime libraries, required assets and external services still count in a deployment study. A static archive size is also not the size of code retained by a final executable. `--help` smoke tests establish that the CLI can launch, not database correctness.','',
              'Capability bundles are deliberately named: the Rust default CLI carries libp2p and Lens; its optional `release-full` adds Postgres, Vera and Orbis. Default full FFI carries native, Wasmtime, Vera and libp2p. The Go default is not automatically equivalent to either Rust CLI bundle. Runtime versions and implementation capabilities also differ. No size ratio between those rows is claimed as a parity result.','',
              '## Retained code and metadata','',
              'Attribution uses the union of executable symbol ranges, avoiding double-counting aliases. Owners are demangled symbol prefixes; Go binaries can contain native Rust/C++ code. Generic wrappers, inlining and LTO prevent a prefix total from being an exact causal dependency cost. Removing a dependency cannot be assumed to save the sum of all its apparent symbols. Raw nm output is reproducible and its hash is recorded.','']
    if not any('FFI' in a['name'] for r in baselines.values() for a in r['artifacts']):
        at=lines.index('## Retained code and metadata')
        lines[at:at]=['This round builds the default CLIs. Rust release-full CLI and full FFI application builds remain unrun; the optional `--full` driver mode is available for the next bundle study. The experimental counter archive is not the existing database FFI library.','']
    for language,record in baselines.items():
        for artifact in record['artifacts']:
            attribution=artifact.get('symbol_attribution')
            if not attribution:continue
            lines += [f"### {artifact['name']}",'']
            if 'executable_sections_identical_to_shipping' in attribution:
                same=attribution['executable_sections_identical_to_shipping']
                lines += [f"The symbol-bearing diagnostic build has {'identical' if same else 'different'} executable-section hashes compared with the shipping build. Its strip policy is recorded separately. {'Attribution describes the identical code bytes.' if same else 'Use the diagnostic attribution as an approximate representation, not exact shipping ownership.'}",'']
            lines += ['| Symbol prefix | Unique executable bytes | Symbols |','| --- | ---: | ---: |']
            for group in attribution['groups'][:15]:
                lines.append(f"| `{group['owner']}` | {group['unique_text_bytes']:,} | {group['symbols']:,} |")
            lines += ['', 'Largest file-backed sections:', '', '| Section | File bytes |','| --- | ---: |']
            for section in sorted(artifact['elf']['sections'],key=lambda row:-row['bytes'])[:6]:
                lines.append(f"| `{section['name']}` | {section['bytes']:,} |")
            lines += ['']
    lines += ['The Go dependency lock includes `wasmtime-go/v35`; native `wasmtime` and `cranelift_codegen` symbol prefixes are present in the final Go executable. The Rust Lens manifest requests Wasmtime ^49.0.2; the pinned Cargo.lock and actual default CLI dependency graph resolve **49.0.4**, with Cranelift 0.136.4. Distinguish a manifest constraint from a locked build version. This makes the execution/compiler boundary a concrete retained-code investigation across both implementations. It does not prove that either engine can be removed or exchanged while retaining all behavior.','']
    family_file=DOCS/'results/defra-retained-families.json'
    if family_file.exists():
        families=json.loads(family_file.read_text())
        lines += ['### Where the Rust result changes the priority','',
                  f"The actual default CLI attributes the largest named prefixes to database, core generic support, P2P and query code. Wasmtime/Cranelift/Pulley/regalloc-prefixed code totals {families['runtime_family_bytes']:,} bytes. This is not exact engine removal cost: generic or inlined engine work can be charged elsewhere. It does show why assuming a dominant JIT cost before attribution was premature.",'',
                  f"Normalizing only explicit generic type arguments finds {families['repeated_families']:,} repeated function families containing {families['repeated_family_code_bytes']:,} unique executable bytes. Receiver/trait identities stay distinct and overlapping aliases count once. These are real code-growth families, not a count of dead or removable bytes.",'',
                  '| Generic function family | Physical bodies | Retained executable bytes |','| --- | ---: | ---: |']
        for row in families['largest_families'][:10]:
            label=row['family']
            if len(label)>150:label=label[:100]+' ... '+label[-40:]
            lines.append(f"| `{label}` | {row['physical_bodies']:,} | {row['unique_executable_bytes']:,} |")
        lines += ['', 'Long display labels are abbreviated; full normalized families and example symbols are in the raw data. Ordinary drop glue and stable sorting are concrete next sharing experiments. A descriptor must preserve field layout, destruction order, initialized-state flags, variant selection, comparator semantics and unwind behavior. Fallible/async must-finalize resources remain a separate language obligation; ordinary destructor sharing is not a proof of protocol completion. Dictionary bytes, indirection, build time and useful-work performance must be measured. Rust can implement comparable sharing policies. [Raw family inventory](results/defra-retained-families.json).','']
    icf_file=DOCS/'results/defra-linker-control.json'
    if icf_file.exists():
        icf=json.loads(icf_file.read_text())
        lines += ['### Conservative linker control','',f"Status: **{icf['status']}**. The only added linker option is `--icf=safe`, with the same pinned default CLI capabilities, source, locks and release profile. This is a Rust control, not a language rewrite.",'']
        if 'elf' in icf:
            lines += [f"Original file: {icf['baseline_bytes']:,} bytes. Safe-ICF control: {icf['elf']['file_bytes']:,} bytes. Difference: {icf['bytes_saved']:,} file bytes and {icf['executable_bytes_saved']:,} executable-section bytes. Direct dynamic dependencies and exports match; RELRO/NX checks and the launch smoke pass. Full integration/FFI, workload throughput, startup and RSS remain unrun for this control.",'']
            if icf['bytes_saved']==0:
                lines += ['Conservative post-link identical-code folding produced no reduction in this tested build. Layout-aware sharing before monomorphization is the next experiment; the family inventory alone cannot establish its benefit.','']
        lines += ['[Exact linker-control command and result](results/defra-linker-control.json).','']
    lines += ['## Upstream checks that actually ran','', '| Language | Check | Result |','| --- | --- | --- |']
    for language,record in baselines.items():
        for step in record['steps']:
            if 'smoke' in step['name'] or 'test' in step['name']:
                lines.append(f"| {language} | `{step['name']}` | {step['status']} |")
    lines += ['', 'The Go core/crdt package has three top-level tests at this pin; they cover base keys and delta document-ID encoding. A preliminary `-run Counter` command selected no tests and is not counted as validation. The Rust crdt library target passes ten tests, primarily priority/context checks. These baseline checks do not exercise a replacement implementation. The separately added operand FFI fixture below does compare candidate output with the pinned merge. Full integration/FFI, mixed-node, migration, recovery and capability-parity suites remain unrun against Vive.','',
              '## First Defra-specific source primitive','',
              'Pinned Rust stored-document and storage merge code explicitly uses wrapping Int64 addition. Pinned Go counter merge adds signed integers with Go overflow behavior. Treating that operation as ordinary checked addition would change valid database behavior at the integer boundary. The full counter also validates documents, decodes values, persists state and relies on upstream delivery deduplication.','',
              'The arithmetic frontend now implements the explicit intrinsic `wrapping_add(a: i64, b: i64) -> i64`. It uses defined unsigned modulo arithmetic and copies the resulting bits into i64 on the tested 64-bit two\'s-complement targets. Ordinary `+` still traps on overflow in every profile. No global safety switch is weakened. The intrinsic name is reserved and argument types/arity are checked.','',
              '```text','pub fn merge_int64_operand(current: i64, increment: i64) -> i64 {','    return wrapping_add(current, increment);','}','```','',
              f"The [tested source snapshot](data/defra-counter.vive) passed **{counter['go_oracle']['cases']:,} input pairs** against an independent Go signed-addition oracle, a Rust 1.98 wrapping-addition control and a Python modulo model. Native and Wasm execute the same pairs in development, size and speed profiles. Decimal strings preserve i64 boundary values across JavaScript JSON. Each native profile additionally checks 512 random associativity triples, commutativity and identity. Sampling is not a formal proof.",'',
              '| Profile | Candidate native shared file | Bare Wasm file | Pair cases per target |','| --- | ---: | ---: | ---: |']
    for row in counter['artifacts']:
        lines.append(f"| {row['profile']} | {row['native']['bytes']:,} | {row['wasm']['bytes']:,} | {row['pairs_per_target']:,} |")
    lines += ['',f"The native Rust scalar reference is {counter['rust_reference']['elf']['file_bytes']:,} bytes with the matched linker and unwind policy. This leaf operation is tiny in both implementations; file metadata can dominate such differences. It is not evidence of a material database reduction or superior throughput. No wrapping counter performance claim is made.",'',
              'Three invalid intrinsic uses are rejected: wrong type, wrong arity, and redefining the reserved intrinsic. Existing ordinary-arithmetic overflow, short-circuit, evaluation-order and resource regressions still pass.','',
              '**Boundary:** this is an operand arithmetic function, not a complete CRDT or an integrated replacement. It does not implement delivery deduplication, delta decoding, CBOR/document encoding, storage, validation or Float32/Float64 semantics. In particular, applying the same increment twice still adds it twice; idempotency remains an upstream obligation. The primitive has not been wired into the pinned database FFI or its integration suite.','',
              '## Next experiments','',
              '1. Freeze capability-specific acceptance manifests and run the complete existing suites against each baseline bundle. Baseline compilation and smoke checks are insufficient. Include an O3/Os/Oz release-profile frontier on representative correctness and useful-work workloads before attributing gains to a new language.','2. Use retained-symbol evidence to isolate Lens compiler/runtime bytes. Test new-module compilation, accepted Wasm features, host calls, fuel, cancellation/epoch behavior, memory caps and concurrency limits before substituting an engine. Count any external compiler or native cache.','3. Introduce an audited byte-span/FFI adapter and validate canonical encodings and content IDs, then wire a kernel into the existing independent harness. The current scalar interface does not cover those representations.','4. Compare shared/hybrid code generation and workload-selected specialization on real query/storage kernels, retaining tuned Rust as the control.','',
              '## Reproduction','',
              'Start in a disposable copy of the Vive repository with a Python environment in `.venv`. The commands fetch both database sources and toolchains, write reports under `docs/vive/results/` and regenerate this page. For the counter probe alone, see the [experiment guide](../../experiments/README.md).','', '```bash',
              '# Create isolated checkouts; do not replace an existing working directory.',
              'git clone --filter=blob:none --no-checkout https://github.com/sourcenetwork/defradb.rs.git .research-cache/defradb-rust-baseline',
              'git -C .research-cache/defradb-rust-baseline checkout --detach 53981f6b4b1b73bdcb5acfa793e49c1aeca01b14',
              'git clone --filter=blob:none --no-checkout https://github.com/sourcenetwork/defradb.git .research-cache/defradb-go-baseline',
              'git -C .research-cache/defradb-go-baseline checkout --detach a19570c8200a4e4d98fb572183157e828379cb98',
              'rustup toolchain install 1.98.0 --profile minimal --no-self-update',
              'GOTOOLCHAIN=go1.26.10 go version',
              '.venv/bin/python experiments/defra_baseline.py go --build',
              '.venv/bin/python experiments/defra_baseline.py rust --build --full',
              './vive experiment defra-counter',
              './vive verify',
              '.venv/bin/python scripts/build_defra_report.py',
              '```','',
              'Use `--resume` to reuse passed steps and retain failed attempts in the result. The source pin and tracked cleanliness are checked. Build outputs, logs, symbol listings and diagnostic files stay under ignored `experiments/out/defra-baseline`. Toolchain downloads may require network retries; this host used rustup\'s documented curl backend after the default download path failed. No TLS checks, manifest requirements or source locks were disabled.','',
              'Raw records: [Go baseline](results/defra-baseline-go.json), [Rust baseline](results/defra-baseline-rust.json), [counter primitive](results/defra-counter.json). Exact commands, scoped environment overrides, artifact hashes, dependency identities, source hashes, checks and failures are retained.','',
              'Source references: [Go counter](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/core/crdt/counter.go), [Rust stored-value merge](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/crates/document/src/stored.rs), [Rust storage merge](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/crates/storage/src/backends/regolith/merge/mod.rs), [Rust release profile](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/Cargo.toml), [rustup download backend](https://rust-lang.github.io/rustup/network-proxies.html).']
    ffi_file=DOCS/'results/defra-counter-ffi.json'
    if ffi_file.exists():
        ffi=json.loads(ffi_file.read_text())
        at=lines.index('## Next experiments')
        extra=['## Native FFI comparison with the pinned implementation','',
               f"Status: **{ffi['status']}**. The added harness links the compiled Vive primitive as a native static archive into a Rust test of the unchanged pinned `document` crate. It compares 2,169 scalar pairs against `StoredDocument::apply`, checks complete stored-document encodings, rejects malformed operand lengths before the FFI call, and confirms that repeated delivery still requires upstream deduplication.",'',
               'All three fixtures pass. The unchanged upstream encoder serializes both expected and candidate records; this validates operand bits in the actual stored format, not a new encoder. The harness is separately hashed and added as an untracked test in the owned isolated checkout; tracked implementation files and Cargo.lock remain unchanged. The unsafe boundary carries only i64 arguments/results. Byte slices are validated and decoded by the Rust harness before entering it; the language frontend does not yet implement safe spans. This is an executed FFI/reference comparison, not a replacement of a shipping database path or its public FFI API.','',
               'Reproduce with `.venv/bin/python experiments/defra_counter_ffi.py`. [Fixture/build/test evidence](results/defra-counter-ffi.json).','']
        if ffi['status']!='passed':extra[4]='The fixture build/check is incomplete; no pass is implied.'
        lines[at:at]=extra
    # Current evidence favors generic-family attribution before an engine switch.
    for i,line in enumerate(lines):
        if line.startswith('2. Use retained-symbol evidence'):
            lines[i]='2. Prioritize descriptor-shared ordinary destruction and representation-compatible sort/comparator bodies using the observed family inventory. Preserve semantics and measure dictionaries, throughput and build cost against equally tuned Rust. Keep Lens engine substitution as a separate capability/sandbox-parity experiment.'
    (DOCS/'15-defra-baselines.md').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':main()
