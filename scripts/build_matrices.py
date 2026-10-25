#!/usr/bin/env python3
"""Attach requirement-level traceability and publish the full design/conflict matrix."""
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs/vive'
DATA = DOCS / 'data'

# ID, title, priority, acceptance, dependencies, findings, mechanism status
ROWS = [
('001', 'Independent correctness', 'P0', 'All declared behavior fixtures pass without modifying the independent oracle or hiding skipped tests.', [], ['PRO-007','CON-008'], 'confirmed goal'),
('002', 'Whole-task agent cost', 'P0', 'Measure full input/output/context/repair tokens; target median <=80% of strongest baseline, with confidence intervals and no correctness regression.', ['001','019'], ['PRO-023','PRO-043','PRO-047','CON-014','CON-026'], 'confirmed goal; threshold provisional'),
('003', 'Agent-reliable unambiguous source', 'P0', 'Compare familiar, compact and structured authoring on held-out tasks; count all teaching/schema/repair tokens; separate first parse/type/test success and reject ambiguity without silent repair. Human source readability is not a primary objective.', ['002'], ['PRO-039','CON-025','CON-026'], 'goal confirmed; first-principles surface review open'),
('004', 'Deterministic checking', 'P0', 'Canonical diagnostics and checked IR hashes match across workers 1/2/4/8 and cache on/off.', ['018'], ['PRO-018','PRO-024','CON-003'], 'confirmed goal'),
('005', 'Parallel body checking', 'P0', 'Independent bodies can be scheduled concurrently; measure check-only wall/CPU/RSS across graph shapes; avoid small-project slowdown >10% via sequential fallback.', ['004','006'], ['PRO-009','PRO-024','CON-015'], 'confirmed goal; architecture proposed'),
('006', 'Correct incremental cache', 'P0', 'Private edits reuse unaffected checks; public contract edits invalidate all semantic dependents; corrupt/stale entries fail safely.', ['004','020'], ['PRO-017','PRO-018','CON-015'], 'confirmed goal'),
('007', 'Checked resource ownership', 'P0', 'Reject duplicated owners, use-after-close/move, invalid states and abandoned supported paths; test file/socket/SSH/transaction/task families.', ['017','018'], ['PRO-006','PRO-029','PRO-034','CON-005'], 'confirmed goal; rules proposed'),
('008', 'Fallible async cleanup', 'P0', 'Normal/error/early/cancel/partial-init exits attempt bounded cleanup, report close failures and preserve local ownership outcomes; remote completion explicitly excluded.', ['007','009'], ['PRO-006','PRO-044','CON-005','CON-020'], 'confirmed goal; async lowering unimplemented'),
('009', 'Safe bounded runtime concurrency', 'P0', 'Reject borrowed task escape and unsafe shared mutation; bound tasks/queues and test cancellation/backpressure; no deadlock-freedom claim.', ['007','018'], ['PRO-020','PRO-030','PRO-044','CON-010','CON-022','CON-029'], 'confirmed goal'),
('010', 'Optional runtime components', 'P0', 'Pure kernel imports no collector, scheduler, network or reflection subsystem; full apps disclose required runtime roots.', ['014'], ['PRO-013','PRO-014','CON-031'], 'confirmed goal'),
('011', 'Auditable interoperability', 'P0', 'C/WIT adapters declare layouts, ownership, errors, callbacks, threads and unwind policy; malformed foreign values cannot enter safe types unchecked.', ['007','017'], ['PRO-001','PRO-019','PRO-026','CON-004','CON-019'], 'confirmed goal'),
('012', 'First-class Wasm', 'P0', 'Same deterministic fixtures pass native and bare Wasm; WASI 0.2/0.3 and browser host capabilities validated independently.', ['011','018'], ['PRO-032','CON-016','CON-039'], 'confirmed goal'),
('013', 'Measured deployment reach', 'P1', 'Publish clean-runner cross-build/setup/capability matrix and failures for every claimed target.', ['012','020'], ['PRO-031','CON-016','CON-039'], 'confirmed goal; priorities proposed'),
('014', 'Complete artifact accounting', 'P0', 'Publish stripped/unstripped/transfer/full installed bytes, static/dynamic/host dependencies, features and source/tool hashes.', ['020'], ['PRO-021','PRO-040','CON-019','CON-031','CON-037'], 'confirmed goal'),
('015', 'DefraDB equivalence and improvement', 'P0 ultimate', 'Pinned feature-equivalent Go/Rust/candidate suites pass; target >=20% full-footprint reduction and <=5% throughput regression at matched safety.', ['001','007','009','011','012','014','021'], ['PRO-038','PRO-046','CON-034','CON-040'], 'confirmed ultimate goal; thresholds provisional'),
('016', 'Research provenance and coverage', 'P0', '100 numbered dossiers, exactly two canonical catalogues, all findings traced to sources/dispositions/requirements; gaps explicit.', [], ['PRO-007','CON-023'], 'confirmed deliverable'),
('017', 'Explicit trust boundary', 'P0', 'Safe code has no unchecked pointer/resource escape; unsafe/FFI contracts inventoried and independently fuzzed/reviewed.', ['018'], ['PRO-037','CON-002','CON-004','CON-042','CON-043'], 'confirmed goal; soundness unproven'),
('018', 'Stable static semantics', 'P0', 'Primitive/union/generic/effect rules checked; identical overflow, bounds and evaluation semantics across profiles.', [], ['PRO-003','PRO-012','PRO-017','PRO-027','PRO-035','CON-006','CON-018','CON-024','CON-032'], 'confirmed goal; specific rules proposed'),
('019', 'Agent/editor interfaces', 'P1', 'JSON diagnostics with spans/symbols; API summaries; revision-checked edits reject stale input; context cost recorded.', ['004','018'], ['PRO-043','PRO-047','CON-026','CON-044'], 'proposed mechanisms for confirmed goal'),
('020', 'Reproducible builds and experiments', 'P0', 'Locks, source/toolchain/host hashes and exact commands reconstruct artifacts; disclose nondeterminism and unobservable billed usage.', [], ['PRO-018','PRO-038','CON-003','CON-011'], 'confirmed goal'),
('021', 'Runtime and memory evaluation', 'P1', 'Report repeated useful-work throughput, p50/p95 startup/latency and peak memory on equivalent workloads; no empty-program-only claim.', ['001','014'], ['PRO-004','PRO-040','PRO-042','CON-036','CON-037','CON-041'], 'confirmed goal'),
('022', 'Local readable specification', 'P0', 'Local browser serves all dossiers/spec/matrices with search, usable navigation, light/dark, keyboard/mobile support, no remote runtime dependency.', ['016'], ['PRO-047','CON-044'], 'confirmed deliverable'),
('023', 'Time to useful feedback', 'P1', 'Measure check, emit, link, run, trace and next-edit latency independently; bounded redacted output; no release-only semantic changes.', ['004','006','019'], ['PRO-047','CON-024'], 'confirmed goal'),
('024', 'Surface and bloat control', 'P1', 'Every feature assigned to core/library/package/compiler/tool/UI with runtime, maintenance and context cost; deferred features are not advertised as available.', ['016'], ['PRO-039','CON-007','CON-014','CON-023'], 'confirmed goal'),
]


def main():
    requirements = []
    for number, title, priority, acceptance, dependencies, findings, status in ROWS:
        requirements.append(dict(id='REQ-' + number, title=title, rationale='The brief prioritizes correct maintainable software, measured cost, safe resources and portable deployment.',
                                 priority=priority, acceptance=acceptance, dependencies=['REQ-' + d for d in dependencies],
                                 findings=findings, status=status, validation='Independent fixtures, negative corpus, and protocols in 11-evaluation.md',
                                 evidence='100-language dossiers and catalogue links; measured subset only in results/', implementation='research/prototype or unrun; see results'))
    (DATA / 'requirements.json').write_text(json.dumps(requirements, indent=2) + '\n')
    lines = ['# Requirements and MVP scope', '',
             'IDs express goals; candidate mechanisms remain proposals until implemented and tested. Dependencies are logical prerequisites and may contain design co-dependencies; this is not a compiler import graph. Quantitative thresholds are provisional engineering hurdles to calibrate, not observed results.', '',
             '| ID | Requirement / priority | Acceptance | Dependencies | Evidence trace |', '| --- | --- | --- | --- | --- |']
    for r in requirements:
        lines.append(f"| {r['id']} | {r['title']} ({r['priority']}) | {r['acceptance']} | {', '.join(r['dependencies']) or 'None'} | {', '.join(r['findings'])} |")
    lines += ['', '## Status, validation and rationale', '',
              'Every row follows the brief\'s central objective: total cost of reaching correct, tested, maintainable software. The machine-readable requirements retain status, rationale, dependencies, evidence and validation fields. Resource, scheduler and arithmetic experiments exercise only narrow parts of these criteria. Full agent, target, proof and Defra acceptance is unrun.', '',
              '## MVP non-goals', '',
              'No full DefraDB rewrite, universal target support, GPU compiler, tracing GC, unbounded reflection, general macros, hot redefinition, transparent distribution, solver runtime, whole-program proof, deadlock proof, self-hosting, custom IDE, public package registry, natural-language executable syntax, or final naming/SEO. Optional packages may be researched without promising them as language features.', '',
              'MVP scope: deterministic document/CRDT kernels, a static scalar/record/union frontend, declared interfaces, ownership/resource checking, C wrappers, native/Wasm kernels, compact diagnostics, tests, and a reproducible build. Async resource/runtime support requires its own acceptance gate before being included.']
    (DOCS / '05-requirements.md').write_text('\n'.join(lines) + '\n')
    groups = {
        '007': ['cleanup','ownership','protocol-state','cleanup-gap'],
        '009': ['isolation','parallel-runtime','structured-tasks','supervision','mailbox-growth','deadlock','race-limits','isolation-complexity','reentrancy'],
        '011': ['abi','interop','migration','gradual','boundary-trust','interop-friction'],
        '014': ['layout-control','specialization','specialization-cost','runtime-footprint','transfer-cost'],
        '013': ['platform','host-lock-in','legacy-host','target-coupling','accelerator-portability'],
        '024': ['array','data-parallel','declarative','dsl','metaprogramming','proofs','proof-cost','solver-cost','search-cost','ecosystem-gap','complexity','domain-mismatch'],
        '006': ['interfaces','inference','local-checking','dataflow','global-inference'],
        '019': ['workflow','structured-editing','visual-cost','notation-cost','natural-language-ambiguity'],
        '015': ['schema','query','transaction-locality','transaction-effects','semantic-traps'],
        '020': ['ambient-state','dialect-friction','maturity'],
        '021': ['streams','space-latency'],
        '010': ['embedding','explicit-allocation','cycle-cost'],
        '012': ['portable-ir'],
        '017': ['safety-partition','unsafe','unsoundness','alias-assumptions'],
    }
    matrix = json.loads((DATA / 'design-coverage.json').read_text())
    findings = {f['id']: f for f in json.loads((DATA / 'findings.json').read_text())}
    for row in matrix:
        key = findings[row['finding']]['key']
        number = next((n for n, keys in groups.items() if key in keys), '018')
        row['requirement'] = 'REQ-' + number
        row['decision_record'] = 'ADR-002' if number in ('007','009') else ('ADR-005' if number in ('014','010','021') else ('ADR-007' if number in ('012','013') else ('ADR-006' if number == '019' else ('ADR-001' if number == '006' else 'ADR-003'))))
        if key in ('contracts','contract-limits'): row['requirement'] = 'REQ-001'
        if key == 'libraries': row['requirement'] = 'REQ-002'
        if key in ('embedding','portable-ir'): row['decision_record'] = 'ADR-004'
    (DATA / 'design-coverage.json').write_text(json.dumps(matrix, indent=2) + '\n')
    with (DATA / 'design-coverage.csv').open('w', newline='') as file:
        writer = csv.DictWriter(file, fieldnames=list(matrix[0])); writer.writeheader(); writer.writerows(matrix)
    lines = ['# Full design coverage and conflict matrix', '',
             'All 47 pros and 44 cons receive a disposition, concrete response, cost and validation. All language mechanisms remain proposed. None is marked achieved or eliminated by a production compiler. A partial disposition refers to architectural scope, not an implementation success.', '',
             '| Finding | Disposition | Proposed mechanism | Requirement / decision | Cost or residual limitation | Validation |', '| --- | --- | --- | --- | --- | --- |']
    for row in matrix:
        lines.append(f"| {row['finding']} | {row['disposition']} | {row['mechanism']} | {row['requirement']} / {row['decision_record']} | {row['cost']} | {row['validation']} |")
    lines += ['', '## Conflicts that constrain the recommendation', '',
              '| Conflict | Findings | Resolution / cost | Validation |', '| --- | --- | --- | --- |',
              '| Specialization versus artifact/build size | PRO-040 / CON-037 | Shared generic bodies first; specialize measured hot paths | Matched throughput, retained symbols, compile latency |',
              '| Resource guarantees versus annotation/cleanup latency | PRO-006/029/034 / CON-005/007/020 | Separate obligations, explicit errors and bounded cleanup; more CFG work | Agent misuse tasks and fault injection |',
              '| Isolation versus transfer overhead | PRO-020/044 / CON-041 | Moves and bounded channels; shared buffers only under a contract | End-to-end copy and scheduling measurement |',
              '| Platform convenience versus footprint/host dependence | PRO-031/032 / CON-016/031/039 | Explicit profiles and complete host accounting | Clean-host matrix, no hidden runtime |',
              '| Small syntax versus ecosystem/context cost | PRO-039/043 / CON-014/026 | Reuse libraries; restricted Rust remains competitor | Cold and documented full-task agent study |',
              '| Inference versus parallel/incremental checking | PRO-017/024 / CON-015/018 | Local inference and explicit exported contracts | Private/public edit query counts and timings |',
              '| Rich contracts/proofs versus implementation cost | PRO-007/033 / CON-008/027 | Assertions/tests first; optional proofs with disclosed assumptions | Proof and repair cost, independent mutation tests |',
              '| Interactive observations versus reproducibility | PRO-047 / CON-003/017 | Bounded traces over locked builds | Repeatable trace fixtures, secret-redaction review |', '',
              'Potential Pareto improvements are hypotheses: removing accidental reflection roots, narrowing dependency features without losing required behavior, and fixing unnecessary copies can improve size and speed together. Removing actual capabilities is not a Pareto improvement. Machine-readable rows retain full source evidence and related/conflicting finding IDs.']
    (DOCS / 'design-coverage.md').write_text('\n'.join(lines) + '\n')
    print('24 requirements; 91 traced design dispositions')


if __name__ == '__main__':
    main()
