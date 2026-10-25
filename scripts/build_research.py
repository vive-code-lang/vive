#!/usr/bin/env python3
"""Rebuild the audited dossiers first, then the two canonical synthesis catalogues."""
import csv
import hashlib
import json
import re
from pathlib import Path
from audit_data import RECORDS
from catalogue_data import PROS, CONS

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs/vive'
DATA = DOCS / 'data'


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text.rstrip() + '\n')


def slug(text):
    return re.sub(r'[^a-z0-9]+', '-', text.lower()).strip('-') or 'language'


def main():
    inventory = json.loads((DATA / 'inventory.json').read_text())
    entries = {e['number']: e for e in inventory['entries']}
    sources = {e['number']: e for e in json.loads((DATA / 'sources.json').read_text())}
    web = {e['number']: e for e in json.loads((DATA / 'web-evidence.json').read_text())['entries']}
    support_path = DATA / 'supporting-sources.json'
    supporting = json.loads(support_path.read_text()) if support_path.exists() else []
    assert sorted(e['number'] for e in RECORDS) == list(range(1, 101))
    assert set(PROS) == {r['positive'] for r in RECORDS}
    assert set(CONS) == {r['negative'] for r in RECORDS}
    id_path = DATA / 'finding-ids.json'
    ids = json.loads(id_path.read_text()) if id_path.exists() else {}
    for prefix, keys in [('PRO', sorted(PROS)), ('CON', ['con:' + k for k in sorted(CONS)])]:
        next_number = max([int(value.split('-')[1]) for value in ids.values() if value.startswith(prefix + '-')] or [0]) + 1
        for key in keys:
            if key not in ids:
                ids[key] = f'{prefix}-{next_number:03}'; next_number += 1
    write(DATA / 'finding-ids.json', json.dumps(ids, indent=2))
    ledger = []
    limited = {57: 'Only the ITU contents and identity are verified; full CHILL rules remain unverified.',
               62: 'Vendor product description only; compiler/runtime details and modern host availability unresolved.',
               63: 'Modern descendant evidence only; original DiBOL semantics remain unverified.',
               93: 'R-author account of the S relationship is indirect evidence; original S normative semantics remain unverified.'}
    for r in RECORDS:
        n, e, s = r['number'], entries[r['number']], sources[r['number']]
        p, c = ids[r['positive']], ids['con:' + r['negative']]
        filename = f'{n:03}-{slug(e["name"])}.md'
        direct = s['status'] == 'retrieved' and s.get('text_characters', 0) >= 900
        state = 'reviewed-with-gaps' if n in limited or not direct else 'reviewed'
        evidence = limited.get(n, 'Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.')
        if not direct:
            evidence += ' Direct retrieval was blocked or incomplete.'
            evidence += (' Web evidence: ' + web[n]['scope']) if n in web else ' Retrieval gap remains in sources.json; treat detailed semantics as provisional.'
        confidence = 'limited' if n in limited else ('medium' if not direct else 'documented-qualitative')
        extra_refs = ', '.join(f"[{item['topic']}]({item['url']})" for item in supporting if item['inventory_entry'] == n)
        extra_line = ('Additional primary references: ' + extra_refs + '. Retrieval metadata is in [supporting-sources.json](../data/supporting-sources.json).') if extra_refs else ''
        additional_lines = []
        all_ids = [p,c]
        for item in r.get('additional', []):
            additional_id = ids[item['key'] if item['kind'] == 'PRO' else 'con:' + item['key']]
            all_ids.append(additional_id)
            catalogue = 'MASTER_PROS' if item['kind'] == 'PRO' else 'MASTER_CONS'
            additional_lines.append(f"- [{additional_id}](../{catalogue}.md#{additional_id.lower()}): {item['text']}")
        additional_section = ('## Further extracted mechanisms\n\n' + '\n'.join(additional_lines) + '\n\n') if additional_lines else ''
        text = f'''# {n}. {e['name']}

## Identity and evidence

{r['scope']}. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference]({r['url']}); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **{confidence}**. {evidence}

{extra_line}

## Advantage and enabling mechanism

[{p}](../MASTER_PROS.md#{p.lower()}): {r['advantage']}

## Disadvantage and root cause

[{c}](../MASTER_CONS.md#{c.lower()}): {r['limitation']}

{additional_section}
## Agent generation and repair

{r['agent']} These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

{r['deployment']} The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

{r['decision']} This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The {len(all_ids)} extracted mechanism records map to {', '.join(all_ids)}. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
'''
        write(DOCS / 'languages' / filename, text)
        ledger.append(dict(number=n, name=e['name'], dossier='languages/' + filename,
                           source=r['url'], positive=p, negative=c, findings=all_ids, review_status=state,
                           evidence_confidence=confidence, unresolved=evidence if state.endswith('gaps') else 'Agent, performance and deployment comparisons unrun'))
    write(DATA / 'coverage.json', json.dumps(ledger, indent=2))
    with (DATA / 'coverage.csv').open('w', newline='') as file:
        writer = csv.DictWriter(file, fieldnames=list(ledger[0]))
        writer.writeheader()
        writer.writerows(ledger)
    digest = hashlib.sha256(json.dumps(inventory['entries'], ensure_ascii=True, separators=(',', ':')).encode()).hexdigest()
    audit = ['# The 100-language audit', '',
             'All 100 entries have a substantive dossier and an explicit evidence review. Coverage does not mean every claim or deployment dimension is verified. No language-specific performance or agent benchmark was run.', '',
             f"Source: [{inventory['title']}]({inventory['url']}). Accessed {inventory['access_date']}. Stated update: {inventory['stated_update']}. The title still says 2025. Direct HTTP was blocked; rendered headings were extracted with the web tool. Exactly 100 contiguous headings were found, with no replacements. Canonical heading-array SHA-256: `{digest}`.", '',
             'The machine-readable snapshot preserves every heading. To reproduce, extract numbered H3 headings, compare number/name pairs, and report any drift instead of replacing entries. See `scripts/check_inventory.py`.', '',
             '## Identity caveats', '',
             'Assembly, SQL, Scheme, Lisp, Logo, APL, ML, Forth and Ladder Logic are families. Concrete dialects are named in dossiers. Visual Basic (14) is interpreted as VB.NET because the article discusses .NET; Classic Visual Basic (20) is separate. Lisp includes relatives separately listed here; they are retained as separate coverage entries, not counted as independent discoveries. ML (79) uses Standard ML; OCaml (85) is distinct. JScript differs from JavaScript. S differs from R. Curl differs from the curl HTTP utility. Q is interpreted as kdb+/q. Natural is a proper language name. LabVIEW is an environment containing the G dataflow language; OpenCL includes a kernel language and host API; SystemVerilog/VHDL are hardware languages. DiBOL descendant evidence does not establish original semantics.', '',
             '## Coverage ledger', '', '| Entry | Dossier | Review | Findings |', '| --- | --- | --- | --- |']
    for x in ledger:
        audit.append(f"| {x['number']} | [{x['name']}]({x['dossier']}) | {x['review_status']} | {', '.join(x['findings'])} |")
    audit += ['', '## Unresolved evidence and experiments', '',
              'Full original CHILL and DiBOL semantic verification, original S normative material, and deeper Curl implementation evidence remain open. Some publisher pages were blocked and reviewed through web extracts; see data/web-evidence.json. No historical compiler was inferred to support current Wasm. All 100 entries retain unrun quantitative and agent experiments. These gaps constrain adoption claims, not inventory coverage.']
    write(DOCS / '02-language-audit.md', '\n'.join(audit))
    progress = json.loads((DOCS / 'PROGRESS.json').read_text())
    progress.update(phase='catalogue-synthesis', dossiers_reviewed=100,
                    evidence_gaps=[x['number'] for x in ledger if x['review_status'].endswith('gaps')])
    write(DOCS / 'PROGRESS.json', json.dumps(progress, indent=2))
    # Synthesis begins only after every inventory entry has been emitted and reviewed.
    findings, matrix = [], []
    for kind, registry in [('PRO', PROS), ('CON', CONS)]:
        lines = [f'# MASTER_{"PROS" if kind == "PRO" else "CONS"}', '',
                 f'This is one of exactly two canonical consolidated findings catalogues. It contains {len(registry)} deduplicated mechanism records from the complete numbered audit. Source-specific conditions and provenance are retained in linked dossiers. A qualitative lesson is not evidence that Vive has achieved it.', '',
                 'Definitions below synthesize mechanisms rather than rank languages. Concrete claims are scoped to their source/dialect. Confidence applies to the mechanism; agent-token and comparative-size benefits remain hypotheses. Detailed unresolved evidence is preserved per contributor. Cross-cutting synthesis is identified where several domains contribute.', '']
        for key, values in sorted(registry.items()):
            definition, disposition, response, cost, validation = values
            fid = ids[key if kind == 'PRO' else 'con:' + key]
            contributors = [r for r in RECORDS if r['positive' if kind == 'PRO' else 'negative'] == key or any(item['kind'] == kind and item['key'] == key for item in r.get('additional', []))]
            opposite = sorted({ids[('con:' + r['negative']) if kind == 'PRO' else r['positive']] for r in contributors})
            provenance = ', '.join(f"[{r['number']}. {entries[r['number']]['name']}](languages/{r['number']:03}-{slug(entries[r['number']]['name'])}.md)" for r in contributors)
            source_links = ', '.join(f"[{r['number']}]({r['url']})" for r in contributors)
            lines += [f'## {fid}', '', f'**{key.replace("-", " ").capitalize()}**. {definition}', '',
                      f'Contributors: {provenance}. Sources: {source_links}.', '',
                      'Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.', '',
                      f'Vive relevance: {response}. Proposed disposition: **{disposition}**. Cost/residual limitation: {cost}. Validation: {validation}.', '',
                      f'Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: {", ".join(opposite)}. ' + ('Cross-cutting synthesis across multiple entries.' if len(contributors) > 1 else 'Single-entry mechanism; not generalized into an ecosystem-wide claim.'), '']
            item = dict(id=fid, key=key, definition=definition, disposition=disposition, mechanism=response,
                        cost=cost, validation=validation, contributors=[r['number'] for r in contributors], related=opposite)
            findings.append(item)
            matrix.append(dict(finding=fid, disposition=disposition, mechanism=response, cost=cost,
                               requirement='REQ-001', evidence='; '.join(r['url'] for r in contributors),
                               validation=validation, implementation_status='proposed', related='; '.join(opposite)))
        write(DOCS / f'MASTER_{"PROS" if kind == "PRO" else "CONS"}.md', '\n'.join(lines))
    write(DATA / 'findings.json', json.dumps(findings, indent=2))
    write(DATA / 'design-coverage.json', json.dumps(matrix, indent=2))
    with (DATA / 'design-coverage.csv').open('w', newline='') as file:
        writer = csv.DictWriter(file, fieldnames=list(matrix[0])); writer.writeheader(); writer.writerows(matrix)
    progress.update(phase='phase-3-additional-research', catalogues=dict(pros=len(PROS), cons=len(CONS)))
    write(DOCS / 'PROGRESS.json', json.dumps(progress, indent=2))
    print(f'100 dossiers; {len(PROS)} pros; {len(CONS)} cons; {len(matrix)} design dispositions')


if __name__ == '__main__':
    main()
