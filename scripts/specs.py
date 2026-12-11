#!/usr/bin/env python3
"""Maintain the paired Vive references and check named Core conformance fixtures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import html
import importlib.util
from html.parser import HTMLParser
import json
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.parse import unquote, urlsplit, urlunsplit

from artifacts import ensure as ensure_artifacts
from spec_grammar import Grammar
from spec_evidence import check_parameter_evidence, check_transition_evidence, check_retained_evidence, check_owner_helper_evidence, check_owner_loop_evidence, check_outcome_inference_evidence, check_three_cause_evidence, check_nested_evidence

ROOT = Path(__file__).resolve().parents[1]
SHARED = ROOT / 'docs/spec'
LAYERS = ('surface', 'core')


def git_base():
    git = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True, capture_output=True)
    return git.stdout.strip() if git.returncode == 0 else None


def read_json(path):
    return json.loads(path.read_text())


def relative(path, base):
    return Path(os.path.relpath(path, base)).as_posix()


def cell(value):
    return str(value).replace('|', '\\|').replace('\n', ' ')


def block(text, name, value):
    pattern = rf'(<!-- {name}:start -->)\n[\s\S]*?(<!-- {name}:end -->)'
    assert len(re.findall(pattern, text)) == 1, f'need exactly one {name} block'
    return re.sub(pattern, lambda m: m[1] + '\n' + value.strip() + '\n' + m[2], text)


class Edition:
    """Use the same review and generated Markdown for both readers."""

    def __init__(self):
        self.manifest = read_json(SHARED / 'compatibility.json')
        self.lock = read_json(SHARED / 'sources.lock.json')
        self.features = read_json(ROOT / 'surface/features.json')['features']
        self.markdown = {layer: self._markdown(layer) for layer in LAYERS}

    def _markdown(self, layer):
        manifest, lock = self.manifest, self.lock
        base = ROOT / layer / 'spec'
        text = (base / 'SPEC.md').read_text()
        meta = f"> **Paired edition {manifest['edition']} / contract {manifest['contract_revision']}.** The [CPU profiles](../../docs/spec/CPU.md) identify the implemented interfaces. The review covers interface source at `{lock['reviewed_commit']}`."
        text = block(text, 'edition', meta)
        rows = ['| Contract | Surface | Core target / current boundary | Connector |', '| --- | --- | --- | --- |']
        for rule in manifest['contracts']:
            partner = ROOT / rule['core' if layer == 'surface' else 'surface'].split('#')[0]
            link = relative(partner, base) + '#' + rule['id'].lower()
            rows.append(f"| [{rule['id']}]({link}) - {cell(rule['title'])} | {rule['surface_status']} | {cell(rule['core_status'])} | {rule['connector_status']} |")
        rows.extend(['', '### CPU conformance', '',
                     'The [release checks](../../docs/spec/CPU.md#release-checks) run these clients. '
                     'The report for a particular target records the observed outcomes.', '',
                     '| Executable client | Shared contracts |', '| --- | --- |'])
        for case in manifest['cpu_conformance']:
            link = relative(ROOT / case['path'], base)
            rules = ', '.join(f"[{rule}](#{rule.lower()})" for rule in case['contracts'])
            rows.append(f"| [{case['id']}]({link}) | {rules} |")
        text = block(text, 'compatibility', '\n'.join(rows))
        if layer == 'surface':
            text = block(text, 'grammar', '```ebnf\n' + (base / 'grammar.ebnf').read_text().strip() + '\n```')
            resources = (ROOT / 'surface/RESOURCES.md').read_text()
            table = resources.split('| ID / family |', 1)[1].split('\n\n', 1)[0]
            text = block(text, 'resources', '| ID / family |' + table)
            rows = ['| Feature guide | Shared rules |', '| --- | --- |']
            for feature in self.features:
                rules = ', '.join(f"[{r}](#{r.lower()})" for r in manifest['feature_rules'][feature['id']])
                guide = f"[{feature['id']}](../FEATURES.md#{feature['id'].lower()})"
                rows.append(f"| {guide} - {cell(feature['feature'])} | {rules} |")
            text = block(text, 'features', '\n'.join(rows))
        else:
            revision = lock['reviewed_commit']
            tree = f"https://github.com/vive-code-lang/vive/tree/{revision}/core"
            sources = (
                f"Browse the [Core tree at the reviewed revision]({tree}). To read a reviewed file "
                "locally, take its repository path from `files` in the [review record](../../docs/spec/sources.lock.json). "
                "In a checkout containing that commit, use `git show` with the recorded revision and path. "
                "For example, this prints the Core checker as it stood at review time.\n\n"
                f"```sh\ngit show {revision}:core/Vive/Core/Check.lean\n```"
            )
            text = block(text, 'sources', sources)
        return text

    def render(self, layer, *, atlas=None):
        import markdown

        manifest, lock = self.manifest, self.lock
        base = ROOT / layer / 'spec'
        text = self.markdown[layer]
        heading = re.match(r'^# [^\n]+\n\n([^\n]+)\n\n', text)
        assert heading, f'{layer}: missing title and lead'
        lead = heading[1]
        body = text[heading.end():]
        body = re.sub(r'<!-- edition:start -->[\s\S]*?<!-- edition:end -->', '', body)
        md = markdown.Markdown(extensions=['fenced_code', 'tables', 'toc', 'sane_lists'])
        content = md.convert(body)
        counterpart = 'core' if layer == 'surface' else 'surface'

        def rule_heading(match):
            attributes, number, title = match.groups()
            anchor = f'#vc-{number}'
            peer = f'../../{counterpart}/spec/SPEC.html{anchor}'
            peer_name = f'{counterpart.title()} rule'
            return (f'<h3{attributes}><span class="rule-id"><a href="{anchor}">VC-{number}</a> · '
                    f'<a href="{peer}" aria-label="{peer_name} VC-{number}">{peer_name}</a></span>{title}</h3>')

        @cache
        def link_target(url):
            parsed = urlsplit(html.unescape(url))
            if parsed.scheme or parsed.netloc or not parsed.path:
                return url
            target = (base / unquote(parsed.path)).resolve()
            if not target.is_relative_to(ROOT):
                raise ValueError(f'nonportable spec link: {url}')
            rel = target.relative_to(ROOT)
            if rel.as_posix() in [f'{name}/spec/SPEC.md' for name in LAYERS]:
                target = target.with_suffix('.html')
            elif atlas and target in atlas:
                target = ROOT / atlas[target]
            elif atlas:
                kind = 'tree' if target.is_dir() else 'blob'
                return urlunsplit(('https', 'github.com', f'/vive-code-lang/vive/{kind}/main/{rel.as_posix()}', parsed.query, parsed.fragment))
            return urlunsplit(('', '', relative(target, base), parsed.query, parsed.fragment))

        content = re.sub(r'(href|src)="([^"]+)"', lambda m: m[1] + '="' + html.escape(link_target(m[2]), quote=True) + '"', content)
        content = content.replace('<table>', '<div class="table-scroll" tabindex="0" role="region" aria-label="Scrollable reference table"><table>').replace('</table>', '</table></div>')
        content = re.sub(r'<h3([^>]*)>VC-(\d{3}) - ([\s\S]*?)</h3>', rule_heading, content)

        def diagram(match):
            attributes = dict(re.findall(r'([\w-]+)="([^"]*)"', match[0]))
            src = html.unescape(attributes.get('src', ''))
            filename = Path(src).name
            if filename not in ('layers.svg', 'obligations.svg', 'admission.svg'):
                return match[0]
            value = (ROOT / 'assets/spec' / filename).read_text()
            prefix = filename.replace('.', '-')
            value = value.replace('id="title"', f'id="{prefix}-title"').replace('id="desc"', f'id="{prefix}-desc"').replace('aria-labelledby="title desc"', f'aria-labelledby="{prefix}-title {prefix}-desc"')
            value = value.replace('<svg ', '<svg class="diagram" ', 1)
            return '<span class="diagram-scroll" tabindex="0" role="region" aria-label="Scrollable language diagram">' + value + '</span>'

        content = re.sub(r'<img\b[^>]*>', diagram, content)
        content = re.sub(r'<p>(<span class="diagram-scroll"[\s\S]*?</span>)</p>', r'\1', content)
        motion = '''<figure class="motion-figure" data-motion data-poster-light="../../assets/spec/lowering.png" data-poster-dark="../../assets/spec/lowering-dark.png" data-animation-light="../../assets/spec/lowering.gif" data-animation-dark="../../assets/spec/lowering-dark.gif"><div class="motion-viewport" tabindex="0" role="region" aria-label="Scrollable conceptual pipeline"><img src="../../assets/spec/lowering.png" alt="Conceptual pipeline: Surface, elaborate, Core, admit, execute" width="1000" height="242"></div><figcaption class="motion-controls"><button type="button" aria-pressed="false" hidden>Play animation</button><span>Conceptual pipeline, not a recorded compiler run. Static by default.</span></figcaption></figure>'''
        content = re.sub(r'<p><img[^>]*src="[^\"]*lowering\.gif"[^>]*\s*/?></p>', lambda _: motion, content)
        content = re.sub(r'<img[^>]*src="[^\"]*lowering\.gif"[^>]*\s*/?>', lambda _: motion, content)
        parts = re.split(r'(?=<h2\b)', content)
        content = parts[0] + ''.join('<section class="chapter">' + part + '</section>' for part in parts[1:])
        toc = ''.join(f'<li><a href="#{item["id"]}">{html.escape(item["name"])}</a></li>' for item in md.toc_tokens if item['level'] == 2)
        label = layer.title()
        selected = lambda name: ' aria-current="page"' if name == layer else ''
        return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="description" content="Vive {label} language reference: grammar, semantics, ownership, admission and the shared Surface/Core contract.">
<meta name="color-scheme" content="light dark"><title>Vive {label} specification</title>
<link rel="icon" href="../../assets/brand/icons/favicon.svg"><link rel="stylesheet" href="../../assets/spec/spec.css">
<script>try{{const t=localStorage.getItem('vive-theme');if(t==='light'||t==='dark')document.documentElement.dataset.theme=t}}catch(e){{}}</script>
<link rel="stylesheet" href="../../assets/interface.css"><script src="../../assets/interface.js" defer></script>
<script src="../../assets/spec/spec.js" defer></script></head><body>
<a class="skip" href="#content">Skip to specification</a>
<header class="masthead"><div class="masthead-inner"><a class="brand" href="../../surface/spec/SPEC.html" aria-label="Vive language reference"><img src="../../assets/brand/logo/mark-light@2x.png" width="40" height="40" alt="">vive</a>
<nav aria-label="Language layers"><a class="layer-link" href="../../surface/spec/SPEC.html"{selected('surface')}>Surface</a><a class="layer-link" href="../../core/spec/SPEC.html"{selected('core')}>Core</a><button id="theme-toggle" class="theme-switch" type="button" hidden>Theme</button></nav></div></header>
<div class="page-grid"><aside class="rail" aria-label="Reference navigation"><details id="chapter-navigation" open><summary>Chapters</summary><div class="rail-content"><div class="chapter-filter" hidden><label for="chapter-search">Find a chapter or rule</label><input id="chapter-search" type="search" placeholder="Ownership, VC-013, overflow" autocomplete="off"><p id="chapter-count" class="chapter-count" aria-live="polite"></p></div><ol class="chapters"><li hidden><a id="rule-match"></a></li>{toc}</ol>
<div class="rail-bottom"><a href="{link_target('../README.md')}">{label} guide</a><a href="{link_target('../../docs/README.md')}">Documentation map</a><a href="{link_target('../../docs/spec/README.md')}">Maintenance and checks</a><a href="SPEC.md" download>Markdown source</a></div></div></details></aside>
<main id="content"><header class="spec-hero"><p class="kicker">Vive language reference</p><h1>{label}</h1><p class="lead">{html.escape(lead)}</p><p class="edition">{manifest['surface_profile'] if layer == 'surface' else manifest['core_profile']} / {manifest['edition']} / contract {manifest['contract_revision']}<br>Interface source reviewed at <a href="https://github.com/vive-code-lang/vive/commit/{lock['reviewed_commit']}">{lock['reviewed_commit'][:7]}</a></p><img class="hero-fruit" src="../../assets/brand/logo/mark-light@2x.png" width="112" height="112" alt="Linked Yuzu partners"></header>
<article class="spec-body">{content}</article><footer class="endnote"><a href="{link_target('../../docs/spec/CPU.md')}">Supported CPU targets</a><a href="../../{counterpart}/spec/SPEC.html">Read the {counterpart.title()} specification</a></footer></main></div>
<p id="reader-status" class="sr-only" role="status" aria-live="polite"></p>
<!-- Generated from SPEC.md and the shared contract. Reviewed Git revision: {lock['reviewed_commit']} -->
</body></html>\n'''


class References(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.ids = []
        self.links = []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if 'id' in values:
            self.ids.append(values['id'])
        for field in ('href', 'src'):
            if values.get(field):
                self.links.append(values[field])


def check_evidence(manifest, grammar):
    ensure_artifacts("research")
    for rule in manifest['contracts']:
        # Keep the original scalar receipts tied to the contracts they exercised.
        scalar_rules = {'VC-001', 'VC-002', 'VC-013', 'VC-015', 'VC-016', 'VC-018', 'VC-019', 'VC-020'}
        if rule['id'] in scalar_rules:
            evidence_key = 'export_evidence' if rule['id'] == 'VC-013' else 'evidence'
            assert rule['evidence'] == manifest['surface_development_profile'][evidence_key]
        elif rule['id'] == 'VC-012':
            assert rule['evidence'] == manifest['surface_development_profile']['resource_module_evidence']
        elif rule['id'] == 'VC-003':
            assert rule['evidence'] == manifest['surface_development_profile']['public_outcome_evidence']
            assert (ROOT / rule['variant_evidence']).is_file()
        elif rule['id'] == 'VC-007':
            assert (ROOT / rule['variant_evidence']).is_file()
        elif rule['id'] == 'VC-004':
            assert rule['evidence'] == manifest['surface_development_profile']['nested_owner_evidence']
            assert rule['private_unit_guide'] == manifest['surface_development_profile']['private_unit_guide']
        elif rule['id'] == 'VC-005':
            assert rule['evidence'] == manifest['surface_development_profile']['private_unit_evidence']
    sys.path.insert(0, str(ROOT))
    named_spec = importlib.util.spec_from_file_location(
        'named_export_evidence', ROOT / 'surface/tests/named-exports/evidence.py')
    named_evidence = importlib.util.module_from_spec(named_spec)
    named_spec.loader.exec_module(named_evidence)
    named_path = manifest['surface_development_profile']['named_export_evidence']
    named_records = named_evidence.expand(read_json(ROOT / named_path))
    for cohort in ('qualified', 'reconciled', 'expanded_core'):
        assert set(named_records[cohort]) == {'clang', 'gcc'}
        for record in named_records[cohort].values(): named_evidence.validate(record)
    named_evidence.validate_compatibility(named_records['compatibility'])
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-012', 'VC-013'): assert rule['named_export_evidence'] == named_path
    from surface.tests.collections.opaque import evidence as opaque_evidence
    from surface.tests.operations.retire.evidence import validate as check_private_unit, expand_reconciliation
    from surface.tests.operations.split.evidence import validate as check_forwarding_runtime, validate_forwarding
    from surface.tests.operations.body_evidence import validate_source as check_body_source
    development = manifest['surface_development_profile']
    validate_forwarding(read_json(ROOT / development['operation_forwarding_source_evidence']))
    check_forwarding_runtime(read_json(ROOT / development['operation_forwarding_runtime_evidence']), surface=True)
    forwarding_fields = {key: value for key, value in development.items()
                         if key.startswith('operation_forwarding_')}
    assert set(forwarding_fields) == {
        'operation_forwarding_scope', 'operation_forwarding_guide',
        'operation_forwarding_corpus', 'operation_forwarding_receiver',
        'operation_forwarding_source_evidence', 'operation_forwarding_runtime_evidence'}
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-004', 'VC-005', 'VC-011', 'VC-012', 'VC-013'):
            assert all(rule.get(key) == value for key, value in forwarding_fields.items()), rule['id']
    body_fields = {key: value for key, value in development.items() if key.startswith('operation_body_')}
    assert set(body_fields) == {'operation_body_scope', 'operation_body_guide',
        'operation_body_corpus', 'operation_body_boundaries', 'operation_body_source_receiver',
        'operation_body_runtime_receiver', 'operation_body_source_evidence', 'operation_body_runtime_evidence'}
    body_source = read_json(ROOT / development['operation_body_source_evidence'])
    body_runtime = read_json(ROOT / development['operation_body_runtime_evidence'])
    check_body_source(body_source); check_forwarding_runtime(body_runtime, body_surface=True)
    assert body_source['source_revision'] == body_runtime['source_revision']
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-004', 'VC-005', 'VC-011', 'VC-012', 'VC-013'):
            assert all(rule.get(key) == value for key, value in body_fields.items()), rule['id']
    from surface.tests.operations.settlement.nested.source.integration.public_evidence import validate_source as check_nested_source
    nested_fields = {key: value for key, value in development.items() if key.startswith('nested_operation_')}
    assert nested_fields.get('nested_operation_source_evidence'), 'missing normal nested admission evidence'
    check_nested_source(read_json(ROOT / nested_fields['nested_operation_source_evidence']))
    for key, value in nested_fields.items():
        if key.endswith(('_guide', '_corpus', '_receiver', '_evidence')):
            assert (ROOT / value).is_file(), key
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-004', 'VC-005', 'VC-011', 'VC-012', 'VC-013'):
            assert all(rule.get(key) == value for key, value in nested_fields.items()), rule['id']
    from surface.tests.operations.whole_read.lexical.modules.evidence import validate_tools as check_lexical_tools, expand as expand_lexical
    lexical_fields = {key: value for key, value in development.items() if key.startswith('lexical_operation_')}
    tools = read_json(ROOT / lexical_fields['lexical_operation_source_evidence'])
    check_lexical_tools(tools)
    lexical_runs = expand_lexical(read_json(ROOT / lexical_fields['lexical_operation_runtime_evidence']))
    assert {run['source_revision'] for run in lexical_runs.values()} == {tools['source_revision']}
    for key, value in lexical_fields.items():
        if key.endswith(('_guide', '_corpus', '_receiver', '_evidence')):
            assert (ROOT / value).is_file(), key
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-004', 'VC-005', 'VC-011', 'VC-012', 'VC-013'):
            assert all(rule.get(key) == value for key, value in lexical_fields.items()), rule['id']
    unit_path = manifest['surface_development_profile']['private_unit_evidence']
    check_private_unit(read_json(ROOT / unit_path))
    unit_replay = manifest['surface_development_profile']['private_unit_reconciliation']
    expand_reconciliation(read_json(ROOT / unit_path), read_json(ROOT / unit_replay))
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-004', 'VC-013'):
            assert rule['private_unit_evidence'] == unit_path
    opaque_path = manifest['surface_development_profile']['opaque_resource_module_evidence']
    opaque_records = opaque_evidence.expand(read_json(ROOT / opaque_path))
    assert set(opaque_records['vector']) == {'clang', 'gcc'}
    for record in opaque_records['vector'].values(): opaque_evidence.validate_vector(record)
    opaque_evidence.validate_peer(opaque_records['peer'])
    opaque_evidence.validate_forgery(opaque_records['forgery'])
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-004', 'VC-012', 'VC-013'):
            assert rule['opaque_resource_module_evidence'] == opaque_path
    from surface.tests.collections.direct.evidence import expand as expand_instances, validate as check_instances
    for key in ('explicit_instance_evidence', 'explicit_instance_reconciliation'):
        instances = expand_instances(read_json(ROOT / manifest['surface_development_profile'][key]))
        assert set(instances['qualified']) == {'clang', 'gcc'}
        for run in instances['qualified'].values():
            check_instances(run)
    from surface.tests.modules.evidence import validate as check_module_evidence
    check_module_evidence(read_json(ROOT / manifest['surface_development_profile']['module_evidence']))
    check_module_evidence(read_json(ROOT / manifest['surface_development_profile']['module_edit_evidence']), edited=True)
    from surface.tests.modules.lexical.evidence import validate as check_module_lexical_evidence
    check_module_lexical_evidence(read_json(ROOT / manifest['surface_development_profile']['module_lexical_evidence']))
    from surface.tests.modules.outcomes.evidence import validate as check_module_outcome_evidence
    check_module_outcome_evidence(read_json(ROOT / manifest['surface_development_profile']['module_outcome_evidence']))
    from surface.tests.modules.resources.evidence import validate as check_resource_module_evidence, validate_emissions
    check_resource_module_evidence(read_json(ROOT / manifest['surface_development_profile']['resource_module_evidence']))
    validate_emissions(read_json(ROOT / manifest['surface_development_profile']['resource_module_emissions']))
    from surface.tests.public_outcome_evidence import validate as check_public_outcome_evidence
    check_public_outcome_evidence(read_json(ROOT / manifest['surface_development_profile']['public_outcome_evidence']))
    from surface.tests.resource_forwarding_evidence import validate as check_resource_forwarding_evidence
    check_resource_forwarding_evidence(read_json(ROOT / manifest['surface_development_profile']['resource_forwarding_evidence']))
    from surface.tests.modules.forwarders.evidence import validate as check_static_forwarding_evidence
    check_static_forwarding_evidence(read_json(ROOT / manifest['surface_development_profile']['static_forwarding_evidence']))
    from surface.tests.inference.contexts.evidence import validate as check_inference_context_evidence
    check_inference_context_evidence(read_json(ROOT / manifest['surface_development_profile']['inference_context_evidence']))
    check_inference_context_evidence(read_json(ROOT / manifest['surface_development_profile']['inference_assignment_evidence']), isolated=True)
    evidence = read_json(ROOT / manifest['surface_development_profile']['evidence'])
    assert evidence['passed'] and evidence['status'] == 'passed' and evidence['profile'] == 'scalar-0'
    assert evidence['controls']['source_edit_changes_behavior'] and evidence['controls']['cosmetic_edit_preserves_behavior']
    assert evidence['controls']['public_cli_run_build_rejection_trap'] == 'passed'
    assert len(evidence['controls']['mutation_controls']) == 2
    assert len(evidence['cases']) == evidence['expected_cases'] and evidence['cases'], 'incomplete Surface gate'
    for case in evidence['cases']:
        assert case['status'] == 'passed' and set(case['outcomes']) == {'reference', 'native-O0', 'native-O2'}
        assert all(value == case['expected'] for value in case['outcomes'].values()), 'Surface behavior mismatch'
    exports = read_json(ROOT / manifest['surface_development_profile']['export_evidence'])
    assert exports['passed'] and exports['status'] == 'passed' and exports['profile'] == 'scalar-0-direct-word'
    assert len(exports['cases']) == exports['expected_cases'] and exports['cases'], 'incomplete Surface export gate'
    for case in exports['cases']:
        assert set(case['outcomes']) == {'reference-clang', 'reference-gcc', 'native-clang', 'native-gcc'}
        assert all(value == case['expected'] for value in case['outcomes'].values()), 'Surface export behavior mismatch'
    results = read_json(ROOT / manifest['surface_development_profile']['result_evidence'])
    assert results['passed'] and results['status'] == 'passed' and results['profile'] == 'scalar-0-returned-results'
    assert results['independent_inputs'] == 131 and results['strategies'] == ['inline', 'shared']
    assert results['native_profiles'] == ['O0', 'O2', 'sanitized'] and len(results['runs']) == 2
    for run in results['runs']:
        assert run['status'] == 'passed' and run['reference_observations'] == 262 and run['native_observations'] == 786
        assert run['wrong_tag_mutation']['wrong_tag_detected'] and run['source_edit']['changed_payload_detected']
    structured = read_json(ROOT / manifest['surface_development_profile']['structured_outcome_evidence'])
    assert structured['passed'] and structured['status'] == 'passed' and structured['profile'] == 'scalar-0-named-outcomes'
    assert structured['merged_core_replay']['runs'] and all(run['status'] == 'passed' for run in structured['merged_core_replay']['runs'])
    for key in ('propagation_evidence', 'core_library_evidence', 'core_library_singleton_evidence'):
        data = read_json(ROOT / manifest['surface_development_profile'][key])
        assert data['status'] == 'passed' and len(data['cases']) == data['case_count']
        assert data['generated_from_surface'] and data['strategies'] == ['inline', 'shared']
        for run in data['runs'].values():
            assert run['passed'] and run['status'] == 'passed'
            assert sum(case['cases'] for case in run['runs']) == data['case_count'] * 2
            assert all(case['reference'] == 'passed' and
                       case['native'] == dict.fromkeys(('O0', 'O2', 'sanitized'), 'passed')
                       for case in run['runs'])
    owners = read_json(ROOT / manifest['surface_development_profile']['owner_evidence'])
    owner_cases = read_json(ROOT / 'surface/tests/resources/exit-policy.json')['cases']
    assert owners['status'] == 'passed' and owners['generated_from_surface']
    assert owners['cases'] == owner_cases and owners['case_count'] == len(owner_cases) == 13
    assert set(owners['runs']) == {'clang', 'gcc'}
    for run in owners['runs'].values():
        assert run['status'] == 'passed' and len(run['reference']) == 26
        assert len(run['native']) == 6
        for observations in run['native'].values():
            assert [r['observed'] for r in observations] == [c['expected'] for c in owner_cases]
    assert owners['later_holdouts']['status'] == 'passed'
    direct = read_json(ROOT / manifest['surface_development_profile']['owner_direct_evidence'])
    assert direct['status'] == 'passed' and direct['generated_from_surface']
    assert all(run['status'] == 'passed' for run in direct['runs'].values())
    assert len(direct['runs']['mapping-final']['controls']) == 6
    parameters = read_json(ROOT / manifest['surface_development_profile']['outcome_parameter_evidence'])
    parameter_cases = read_json(ROOT / 'surface/tests/parameters/cases.json')['cases']
    assert len(parameter_cases) == 176
    check_parameter_evidence(parameters, parameter_cases, owner_cases)
    check_outcome_inference_evidence(read_json(ROOT / manifest['surface_development_profile']['outcome_inference_evidence']),
        parameter_cases, read_json(ROOT / 'surface/tests/inference/outcomes/cases.json'),
        read_json(ROOT / 'surface/tests/parameters/rejections.json')['cases'])
    check_three_cause_evidence(read_json(ROOT / manifest['surface_development_profile']['three_cause_evidence']),
        read_json(ROOT / 'surface/tests/structured/three-causes/cases.json'))
    resource_cases = ROOT / 'surface/tests/resources'
    check_nested_evidence(read_json(ROOT / manifest['surface_development_profile']['nested_owner_evidence']),
        read_json(resource_cases / 'nested/cases.json')['cases'],
        read_json(resource_cases / 'nested/join-cases.json')['cases'],
        read_json(resource_cases / 'nested/rejections.json')['cases'],
        dict(helpers=owner_cases, loops=read_json(resource_cases / 'loops/cases.json')['cases'],
             ticket=read_json(resource_cases / 'commit-ticket/cases.json')['cases']))
    transitions = read_json(ROOT / manifest['surface_development_profile']['owner_transition_evidence'])
    transition_cases = read_json(ROOT / 'surface/tests/transitions/outcomes/cases.json')['cases']
    transition_refusals = read_json(ROOT / 'surface/tests/transitions/outcomes/rejections.json')['cases']
    check_transition_evidence(transitions, transition_cases, transition_refusals)
    retained = read_json(ROOT / manifest['surface_development_profile']['retained_owner_evidence'])
    retained_cases = read_json(ROOT / 'surface/tests/transitions/retained/cases.json')['additional_cases']
    retained_refusals = read_json(ROOT / 'surface/tests/transitions/retained/rejections.json')['cases']
    check_retained_evidence(retained, transition_cases + retained_cases, retained_refusals,
                            read_json(ROOT / 'surface/tests/transitions/retained/guard-cases.json')['cases'])
    check_owner_helper_evidence(read_json(ROOT / manifest['surface_development_profile']['owner_helper_evidence']),
                                owner_cases, read_json(ROOT / 'surface/tests/resources/helpers/rejections.json')['cases'])
    check_owner_loop_evidence(read_json(ROOT / manifest['surface_development_profile']['owner_loop_evidence']),
                              read_json(ROOT / 'surface/tests/resources/loops/cases.json')['cases'],
                              read_json(ROOT / 'surface/tests/resources/loops/rejections.json')['cases'], owner_cases)
    for case in read_json(ROOT / development['operation_body_corpus'])['positive']:
        grammar.accepts(case['source'])
    scope_runtime = importlib.import_module('surface.tests.resources.failure-scope.evidence')
    scope_tools = importlib.import_module('surface.tests.resources.failure-scope.loader_evidence')
    scope_tools.validate_normal(read_json(ROOT / manifest['surface_development_profile']['failure_scope_tools_evidence']))
    modules = importlib.import_module('surface.tests.resources.failure-scope.modules.evidence')
    module_scope = development['module_failure_scope']
    modules.validate(read_json(ROOT / module_scope['runtime']), normal=True)
    modules.validate_controls(read_json(ROOT / module_scope['controls']), normal=True)
    modules.validate_edit_runtime(read_json(ROOT / module_scope['edits']))
    loop_scope=development['loop_failure_scope']
    for key in ('proposal','guide','corpus','tool_receiver','runtime_receiver','freshness_receiver','artifact_receiver','prechange'):
        assert (ROOT / loop_scope[key]).is_file(), key
    loop_tools=importlib.import_module('surface.tests.resources.failure-scope.loops.admission.evidence')
    loop_runtime=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
    loop_records=ROOT / loop_scope['records']
    loop_tools.validate_closed(read_json(ROOT / loop_scope['prechange']))
    loop_tools.validate_normal(read_json(loop_records / 'public-tools.json'))
    loop_tools.validate_freshness(read_json(loop_records / 'freshness.json'))
    loop_tools.validate_artifacts(read_json(loop_records / 'artifacts.json'))
    for name in ('runtime','malformed','narrow','shadow','nested','wrong-break','wrong-shadow','wrong-nested','explicit'):
        loop_runtime.validate(read_json(loop_records / (name+'.json')))
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-003','VC-004','VC-011','VC-012','VC-015','VC-018','VC-019'):
            assert rule['loop_failure_scope']==loop_scope, rule['id']
    for key in ('failure_scope_runtime_evidence', 'failure_scope_neighbors_evidence'):
        scope_runtime.validate_normal(read_json(ROOT / manifest['surface_development_profile'][key]))
    word_scope = development['named_word_scope']
    for key in ('guide', 'corpus', 'source_profile', 'tools_receiver', 'host_receiver', 'runtime_receiver', 'declarations_receiver'):
        assert (ROOT / word_scope[key]).is_file(), key
    word_records = ROOT / word_scope['records']
    for module, key in (('candidate_tool_evidence', 'tools_evidence'), ('candidate_host_evidence', 'host_evidence'),
                        ('normal_runtime_evidence', 'runtime_evidence'), ('normal_declaration_evidence', 'declarations_evidence')):
        receiver = importlib.import_module('surface.tests.libraries.multi-output.admission.' + module)
        receiver.validate(read_json(word_records / word_scope[key]))
    for rule in manifest['contracts']:
        if rule['id'] in ('VC-003','VC-007','VC-011','VC-012','VC-013','VC-015','VC-018','VC-019','VC-020'):
            assert rule['named_word_scope'] == word_scope, rule['id']
    unit = manifest['surface_development_profile']
    for key in ('private_unit_guide', 'private_unit_receiver', 'private_unit_peer_receiver'):
        assert (ROOT / unit[key]).is_file(), key
    assert grammar.accepts((ROOT / unit['private_unit_corpus']).read_text())
    grammar.accepts((ROOT / manifest['surface_development_profile']['structured_outcome_corpus']).read_text())
    for key in ('propagation_corpus', 'core_library_corpus', 'core_library_singleton_corpus', 'owner_corpus', 'owner_direct_corpus', 'outcome_parameter_corpus', 'owner_transition_corpus', 'retained_owner_corpus', 'owner_helper_corpus', 'owner_loop_corpus'):
        grammar.accepts((ROOT / manifest['surface_development_profile'][key]).read_text())


def check(*, readers_only=False, write=False):
    edition = Edition()
    manifest, lock, features = edition.manifest, edition.lock, edition.features
    rendered = {layer: edition.render(layer) for layer in LAYERS}
    if write:
        for layer in LAYERS:
            base = ROOT / layer / 'spec'
            (base / 'SPEC.md').write_text(edition.markdown[layer])
            (base / 'SPEC.html').write_text(rendered[layer])
        print('Built both Markdown appendices and canonical HTML editions.')
    checkpoint = read_json(ROOT / 'surface/PROGRESS.json')
    assert manifest['core_reviewed_commit'] == lock['reviewed_commit'], 'reviewed revisions differ'
    assert manifest['automatic_surface_lowering'] == 'checked-core-profiles', 'unreviewed connector claim'
    assert checkpoint['specifications']['edition'] == manifest['edition']
    assert checkpoint['specifications']['contract_revision'] == manifest['contract_revision'], 'Surface checkpoint contract revision differs from the paired manifest'
    assert checkpoint['reviewed_core_revision'] == lock['reviewed_commit'], 'Surface checkpoint and source review differ'

    ids = {r['id'] for r in manifest['contracts']}
    assert ids == {f'VC-{n:03}' for n in range(1, 21)}, 'shared contract set changed without review'
    assert len(ids) == len(manifest['contracts']), 'duplicate shared contract'
    profiles = {profile['id'] for profile in manifest['profiles']} | {'all'}
    for rule in manifest['contracts']:
        assert set(rule['profiles']) <= profiles and rule['profiles'], rule['id']
        for layer in LAYERS:
            assert rule[layer] == f'{layer}/spec/SPEC.md#{rule["id"].lower()}', rule['id']
    for case in manifest['cpu_conformance']:
        assert (ROOT / case['path']).is_file(), case['id']
        assert case['contracts'] and set(case['contracts']) <= ids, case['id']
    assert set(manifest['feature_rules']) == {f['id'] for f in features}, 'lost feature mapping'
    assert all(set(rules) <= ids and rules for rules in manifest['feature_rules'].values()), 'unknown feature contract'

    grammar = Grammar((ROOT / 'surface/spec/grammar.ebnf').read_text())
    if not readers_only:
        check_evidence(manifest, grammar)
    syntax = {}
    for example in sorted((ROOT / 'surface/spec/examples').glob('*.vive')):
        syntax[example.name] = grammar.accepts(example.read_text())
    for bad in ['module broken', 'module broken; pub f() { value = ; }', 'module broken; pub f() { return "\\q"; }']:
        try:
            grammar.accepts(bad)
        except ValueError:
            pass
        else:
            raise AssertionError('grammar probe accepted a malformed source control')
    pages = {layer: References(rendered[layer]) for layer in LAYERS}
    references = {ROOT / layer / 'spec/SPEC.html': set(page.ids) for layer, page in pages.items()}
    for layer, page in pages.items():
        base = ROOT / layer / 'spec'
        expected = edition.markdown[layer]
        assert (base / 'SPEC.md').read_text() == expected, f'{layer}: stale generated Markdown appendices; run --write'
        assert (base / 'SPEC.html').read_text() == rendered[layer], f'{layer}: stale HTML; run --write'
        found = re.findall(r'<a id="(vc-\d{3})"></a>', expected)
        assert len(found) == len(ids) and {s.upper() for s in found} == ids, f'{layer}: missing/duplicate contract rules'
        for anchor in found:
            assert f'<a id="{anchor}"></a>\n### {anchor.upper()} - ' in expected, f'{layer}: {anchor} must lead to its own heading'
        assert len(page.ids) == len(references[base / 'SPEC.html']), f'{layer}: duplicate HTML IDs'
        for url in dict.fromkeys(page.links):
            parsed = urlsplit(unquote(url))
            if parsed.scheme or parsed.netloc:
                continue
            target = (base / parsed.path).resolve() if parsed.path else base / 'SPEC.html'
            assert target.is_relative_to(ROOT) and target.exists(), (layer, url)
            if parsed.fragment and target.suffix == '.html':
                if target not in references:
                    references[target] = set(References(target.read_text()).ids)
                assert parsed.fragment in references[target], (layer, url)
        for source in re.findall(r'```vive\n([\s\S]*?)\n```', expected):
            if source.startswith('module '):
                grammar.accepts(source)
        assert '/home/' not in expected and '.local/' not in expected, 'private machine context in public spec'
    resources = edition.markdown['surface']
    assert set(re.findall(r'\| (RP-\d+) ', resources)) == {f'RP-{n:02}' for n in range(1, 25)}, 'resource coverage lost'
    for fixture in manifest['fixtures']:
        assert (ROOT / fixture['path']).is_file(), fixture['id']
        if fixture.get('grammar'):
            grammar.accepts((ROOT / fixture['path']).read_text())
        if fixture['profile'] == 'owning-rust-host':
            assert (ROOT / fixture['api']).is_file(), fixture['id']
        assert fixture['kind'] in ('positive', 'negative'), fixture['id']
        assert fixture.get('contracts') and set(fixture['contracts']) <= ids, fixture['id']
    scope = 'Paired readers' if readers_only else 'Paired specs'
    print(f'{scope} pass: {len(ids)} contracts, {len(features)} retained features, '
          f'24 resource profiles, {len(syntax)} candidate grammar examples.')
    print(f'Source lock: {len(lock["files"])} paths at {lock["reviewed_commit"]}; '
          'this check does not update the review or run conformance cases.')
    return {'contracts': len(ids), 'features': len(features), 'resource_profiles': 24, 'reviewed_sources': len(lock['files']), 'surface_syntax_probe': syntax, 'surface_semantics_and_lowering': manifest['automatic_surface_lowering']}


def check_owning_fixture(fixture, binary, run):
    with tempfile.TemporaryDirectory(prefix='vive-owning-spec-') as temporary:
        temporary = Path(temporary)
        metadata = temporary / 'host-metadata.txt'
        metadata.write_text('')
        output = temporary / 'generated'
        status = 1 if fixture['kind'] == 'negative' else 0
        run([binary, ROOT / fixture['path'], ROOT / fixture['api'], metadata, output], status, fixture.get('diagnostic'))
        if status:
            assert not output.exists(), 'refused export published partial artifacts'


def conformance(lake=None):
    manifest = read_json(SHARED / 'compatibility.json')
    core = ROOT / 'core'
    binaries = {name: core / '.lake/build/bin' / name for name in ('vive', 'nativeC', 'nativeOwn')}
    env = os.environ.copy()
    if lake:
        lake = str(Path(lake).resolve())
        env['PATH'] = str(Path(lake).parent) + os.pathsep + env.get('PATH', '')
    command = [lake or shutil.which('lake') or 'lake', 'build', *binaries, 'declarations']
    lean_version = subprocess.check_output([command[0], 'env', 'lean', '--version'], cwd=core, env=env, text=True).strip()
    expected_lean = (core / 'lean-toolchain').read_text().strip().split(':v')[-1]
    assert f'version {expected_lean},' in lean_version, 'Core conformance must use its pinned Lean toolchain'
    subprocess.run(command, cwd=core, env=env, check=True, timeout=1200, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    compiler = os.environ.get('CC') or shutil.which('cc') or shutil.which('clang')
    rustc = shutil.which('rustc')
    assert compiler and rustc, 'native conformance needs a C compiler and rustc; no skipped pass'
    env['CC'] = compiler

    def run(args, expected=0, diagnostic=None):
        command_env = env
        if args[0] == sys.executable:
            # Each declared Python fixture may import helpers beside its runner.
            paths = [str(Path(args[1]).parent), *filter(None, env.get('PYTHONPATH', '').split(os.pathsep))]
            command_env = {**env, 'PYTHONPATH': os.pathsep.join(paths)}
        p = subprocess.run([str(a) for a in args], cwd=core, env=command_env, capture_output=True, text=True, timeout=90)
        assert p.returncode == expected, f'expected {expected}: {args}\n{p.stdout[-1000:]}\n{p.stderr[-2000:]}'
        if diagnostic:
            assert diagnostic in p.stderr, p.stderr
        return p.stdout

    def check_fixture(fixture):
        path = relative(ROOT / fixture['path'], core)
        status = 1 if fixture['kind'] == 'negative' else 0
        if fixture['profile'] == 'rust-host':
            out = run([(core / 'tools/rust_host.py'), 'export', path, fixture['procedure']], status, fixture.get('diagnostic'))
            if status:
                assert not out, 'refused Rust export produced code'
        elif fixture['profile'] == 'c-host':
            out = run([binaries['nativeC'], 'export', path, fixture['procedure'], fixture['symbol'],
                       *fixture.get('options', [])], status, fixture.get('diagnostic'))
            if status:
                assert not out, 'refused C export produced code'
        elif fixture['profile'] == 'owning-rust-host':
            check_owning_fixture(fixture, binaries['nativeOwn'], run)
        else:
            run([binaries['vive'], fixture['check'], path], status, fixture.get('diagnostic'))
            if fixture.get('run'):
                data = json.loads(run([binaries['vive'], 'run', path]))
                assert data['status'] == 'ok', fixture['id']
                if 'expected_word' in fixture:
                    assert [row['word'] for row in data['rows'] if row['word'] is not None] == [fixture['expected_word']], fixture['id']
                if 'expected_result' in fixture:
                    assert data['result'] == fixture['expected_result'], fixture['id']
                if 'expected_saved' in fixture:
                    assert [n for row in data['rows'] for n in row['saved']] == fixture['expected_saved'], fixture['id']
        return {'id': fixture['id'], 'profile': fixture['profile'], 'outcome': 'passed', 'expected': fixture['kind']}

    native_storage = [f for f in manifest['fixtures']
                      if f['profile'] == 'storage' and f['check'] == 'check-exe' and f.get('run')]
    with tempfile.TemporaryDirectory(prefix='vive-spec-') as temporary, ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        temporary = Path(temporary)
        cursor_output = (temporary / 'cursor-vacancy').resolve()
        python = sys.executable
        probes = {
            'borrowed_rust_reference': [python, core / 'bench/optimizer/byte-equality/rust_check.py'],
            'storage_boundary_cases': [python, core / 'spec/storage/replay.py', ROOT],
            'named_host_results': [python, core / 'bench/host-results/check.py'],
            'local_export_packaging': [python, core / 'bench/foreign/local_exports.py'],
            'native_assembly': [python, core / 'tests/integration/native_assembly/check.py'],
            'slice_positions': [python, core / 'bench/scoped-records/slice-anchor/check.py'],
            'packed_byte_reads': [python, core / 'bench/byte-views/packed.py'],
            'packed_byte_writes': [python, core / 'bench/byte-views/packed-write.py'],
            'signed_word_operations': [python, core / 'bench/signed-words/check.py'],
            'ordinary_refusal_propagation': [python, core / 'tests/integration/source_forms/propagate.py'],
            'storage_growth': [python, core / 'bench/storage-growth/check.py'],
            'compaction': [python, core / 'bench/vector-compact/check.py', '--sanitize'],
            'cursor_vacancies': [python, core / 'bench/cursor-vacancy/check.py', '--sanitize', '--out', cursor_output],
            'byte_windows_reference': [lake or 'lake', 'env', 'lean', '--run',
                                       'bench/byte-windows/Reference.lean', core / 'tests/fixtures/media/png.vive'],
            'byte_windows_native': [python, core / 'bench/byte-windows/native.py', '--sanitize'],
            'resident_key_reads': [python, core / 'bench/ordered/check_resident_key.py', '--sanitize'],
            'call_bounds': [python, core / 'bench/optimizer/call-bounds/check.py', '--compiler', binaries['nativeC']],
            'reverse_byte_maps': [python, core / 'bench/byte-map/reverse.py'],
            'immutable_word_fallback': [python, core / 'bench/optimizer/value-ranges/check_interleave.py',
                                        '--compiler', binaries['nativeC']],
        }
        probe_outputs = pool.map(run, probes.values())
        runtime = temporary / 'runtime.o'
        cc = [compiler, '-std=c11', '-O2', '-pthread', '-Iruntime']
        run([*cc, '-c', 'runtime/runtime.c', '-o', runtime])

        def check_storage(fixture):
            with tempfile.TemporaryDirectory(dir=temporary) as work:
                c = Path(work) / 'example.c'
                c.write_text(run([binaries['nativeC'], ROOT / fixture['path']]))
                exe = Path(work) / 'example'
                run([*cc, c, runtime, '-lm', '-o', exe])
                assert run([exe]).strip() == str(fixture['expected_result']), fixture['id']
                return Path(fixture['path']).stem

        storage_results = pool.map(check_storage, native_storage)
        fixture_results = pool.map(check_fixture, manifest['fixtures'])
        template = (core / 'spec/examples/sum.vive').read_text()
        oracle_cases = []
        for n in [*range(21), 21, 2**64-1]:
            source = temporary / 'sum.vive'
            source.write_text(template.replace('set n 20', f'set n {n}'))
            data = json.loads(run([binaries['vive'], 'run', source]))
            assert data['status'] == ('ok' if n <= 20 else 'err'), n
            if n <= 20:
                words = [row['word'] for row in data['rows'] if row['word'] is not None]
                assert words == [n*(n+1)//2], (n, words)
            oracle_cases.append(n)
        host = run([(core / 'tools/rust_host.py'), 'export', 'spec/examples/host.vive', 'read_point'])
        rust = temporary / 'host.rs'
        rust.write_text(host + '\nstruct Point { value: u64 }\nstruct Binding;\nimpl Host for Binding { type Point = Point; fn point_value<\'call>(p: &\'call Point) -> u64 { p.value } }\nfn main() { for n in [0, 1, 42, u64::MAX] { let p=Point{value:n}; assert_eq!(evaluate::<Binding>(&p),(true,n)); } }\n')
        exe = temporary / 'host'
        run([core / 'tools/rust_host.py', 'rustc', '--edition=2021', '-O', rust, '-o', exe])
        run([exe])
        borrowed = run([(core / 'tools/rust_host.py'), 'export', 'spec/examples/borrowed-fields.vive', 'field_pair'])
        rust.write_text(borrowed + '''
fn main() {
    let bytes = [0xaa, 1, 2, 0x80, 0xfe, 0xff, 0x7f];
    assert_eq!(evaluate(&bytes, 1), Some((0x010280feff7f, 0x7ffffe800201)));
    assert_eq!(evaluate(&bytes[..6], 1), None);
    assert_eq!(evaluate(&bytes, u64::MAX), None);
}
''')
        run([core / 'tools/rust_host.py', 'rustc', '--edition=2021', '-O', rust, '-o', exe])
        run([exe])
        foreign_client = core / 'examples/resource/read-cursors.vive'
        foreign_provider = core / 'examples/resource/cursor.vive'
        foreign_export = [binaries['nativeC'], 'export', foreign_client, 'walk_pair', 'vive_walk_pair']
        for flags in ([], ['--trust-foreign-module', foreign_client]):
            assert not run(foreign_export + flags, 1, 'requires host trust for declaring module')
        foreign_c = temporary / 'foreign.c'
        foreign_c.write_text(run(foreign_export + ['--trust-foreign-module', foreign_provider]))
        run([compiler, '-std=c11', '-O2', '-Iruntime', '-c', foreign_c, '-o', temporary / 'foreign.o'])
        mixed_source = core / 'bench/foreign/writebacks.vive'
        output_roots = ['ordinary_outputs', 'recorded_outputs']
        entries = [name for root in output_roots for name in (root, 'vive_' + root)]
        run([binaries['nativeC'], 'export-many', mixed_source, temporary, *entries,
             '--trust-foreign-module', mixed_source])
        units = [temporary / ('vive_' + root + '.c') for root in output_roots]
        mixed_exe = temporary / 'mixed-outputs'
        run([compiler, '-std=c11', '-O2', '-Iruntime', '-I', temporary, *units,
             core / 'bench/foreign/writebacks.c', '-o', mixed_exe])
        run([mixed_exe])
        run([binaries['nativeC'], 'reference', foreign_client, 'walk_pair', 0, 2, 1, 2], 1,
            'reference execution does not support trusted foreign leaf')
        versions = {'lean': lean_version, **{name: subprocess.check_output([path, '--version'], text=True).splitlines()[0] for name, path in [('c', compiler), ('rust', rustc)]}}
        results = list(fixture_results)
        examples = list(storage_results)
        outputs = {key: value.strip() for key, value in zip(probes, probe_outputs)}
        word_inputs = outputs.pop('immutable_word_fallback')
        outputs['cursor_vacancies'] = outputs['cursor_vacancies'].removesuffix(f'; artifacts: {cursor_output}')
    report = {'schema_version': 1, 'edition': manifest['edition'], 'contract_revision': manifest['contract_revision'], 'passed': True,
              'git_base': git_base(),
              'reviewed_core_revision': manifest['core_reviewed_commit'],
              'fixture_paths': [fixture['path'] for fixture in manifest['fixtures']],
              'fixtures': results, 'bounded_sum_oracle_inputs': oracle_cases,
              'native_storage_examples': examples,
              'native_rust_host_inputs': ['0', '1', '42', 'u64::MAX'], 'toolchains': versions,
              'borrowed_rust_fields': 'both six-byte orders, declaration-order tuple, short slice and maximal offset',
              **outputs,
              'storage_boundary_cases': {'scalar': 1, 'maps': 15, 'reborrows': 2, 'native_host_admission': 4},
              'named_host_results': 'reference and native: result order, refusal/fault publication, result/view aliases and empty ranges',
              'signed_word_operations': 'native and forced unsigned comparisons, 240 reference cases and invalid-width rejection',
              'ordinary_refusal_propagation': 'four reference/native outcomes, allocation/disposal counts and four source-located rejection controls',
              'foreign_admission': 'default and importing-entry grants rejected; declaring-module grant and C object compilation passed; reference execution rejected',
              'foreign_output_selection': 'native mixed true/false provider outcomes preserve original formal positions and publish the selected outputs',
              'immutable_word_fallback': word_inputs,
              'limitations': ['Hand-authored Core counterpart in this harness; automatic scalar Surface conformance has a separate report.', 'Selected fixture/native outcomes; no new proof audit or general native correctness result.', 'Unique explicit frame layouts do not establish nominal custody or terminal-action enforcement.', 'Traversal Plan API is not exercised by this harness; general foreign provider behavior is not established.']}
    output = Path(os.environ.get("VIVE_SPEC_RESULTS", SHARED / "results")) / "conformance.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(f'Core checks pass: {len(results)} positive/rejection fixtures, {len(oracle_cases)} bounded oracle inputs, {len(native_storage)} native storage programs and four native Rust-host inputs. Surface scalar integration has a separate report.')
    return report


def cpu_conformance(destination, lake):
    """Run the maintained CPU clients at this revision and retain their actual exit codes."""
    manifest = read_json(SHARED / 'compatibility.json')
    core = ROOT / 'core'
    tools = ['vive', 'nativeC', 'surfaceCompiler', 'packageCore', 'declarations', 'viveLsp']
    env = os.environ.copy()
    if lake:
        lake = str(Path(lake).resolve())
        env['PATH'] = str(Path(lake).parent) + os.pathsep + env.get('PATH', '')
    subprocess.run([lake or 'lake', 'build', *tools], cwd=core, env=env, check=True)
    report = dict(edition=manifest['edition'], contract_revision=manifest['contract_revision'],
                  git_base=git_base(),
                  reviewed_core_revision=manifest['core_reviewed_commit'],
                  platform=platform.platform(), cases=[])
    commands = {'lean': [lake or 'lake', 'env', 'lean', '--version'],
                'cc': [env.get('CC', 'cc'), '--version'], 'rust': ['rustc', '--version']}
    report['toolchains'] = {k: subprocess.check_output(cmd, cwd=core, env=env, text=True).splitlines()[0]
                            for k, cmd in commands.items()}
    def run_client(case):
        path = case['path']
        command = [sys.executable, path]
        if case.get('unittest'):
            command = [sys.executable, '-m', 'unittest', path[:-3].replace('/', '.')]
        proc = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True)
        print(f"{case['id']} exited {proc.returncode}", flush=True)
        return dict(id=case['id'], command=command, status=proc.returncode,
                    stdout=proc.stdout, stderr=proc.stderr)

    if (ROOT/'revision').is_file():
        report['archive_revision'] = (ROOT/'revision').read_text().strip()
    with ThreadPoolExecutor() as workers:
        report['cases'] = list(workers.map(run_client, manifest['cpu_conformance']))
    failed = [case['id'] for case in report['cases'] if case['status']]
    report['passed'] = not failed
    destination.write_text(json.dumps(report, indent=2)+'\n')
    if failed:
        raise ValueError(f"CPU conformance failed for {', '.join(failed)}. See {destination}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--readers', action='store_true',
                        help='check the paired Markdown and HTML using the checkout alone, skipping archived evidence')
    parser.add_argument('--conformance', action='store_true')
    parser.add_argument('--cpu-conformance', metavar='REPORT', type=Path,
                        help='run the current CPU clients and write their observations to REPORT')
    parser.add_argument('--lake')
    parser.add_argument('--refresh-lock', action='store_true')
    parser.add_argument('--reason')
    args = parser.parse_args()
    if args.refresh_lock:
        if not args.reason or not args.reason.strip():
            parser.error('--refresh-lock requires a review --reason')
        lock = read_json(SHARED / 'sources.lock.json')
        revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
        lock['reviewed_commit'] = revision
        lock['review_reason'] = args.reason.strip()
        (SHARED / 'sources.lock.json').write_text(json.dumps(lock, indent=2) + '\n')
        manifest = read_json(SHARED / 'compatibility.json')
        manifest['core_reviewed_commit'] = revision
        (SHARED / 'compatibility.json').write_text(json.dumps(manifest, indent=2) + '\n')
        checkpoint_path = ROOT / 'surface/PROGRESS.json'
        checkpoint = read_json(checkpoint_path)
        checkpoint['reviewed_core_revision'] = revision
        checkpoint['specifications']['reviewed_core_revision'] = revision
        checkpoint_path.write_text(json.dumps(checkpoint, indent=2) + '\n')
        changes = SHARED / 'CHANGES.md'
        changes.write_text(changes.read_text() + f'\nInterface review at `{revision}`: {args.reason.strip()}\n')
        print('Recorded explicit interface review. Rebuild both specs and run checks.')
    if args.check or args.write or args.conformance or args.readers or not (args.refresh_lock or args.cpu_conformance):
        check(readers_only=args.readers, write=args.write)
    if args.conformance:
        conformance(args.lake)
    if args.cpu_conformance:
        cpu_conformance(args.cpu_conformance, args.lake)


if __name__ == '__main__':
    try:
        main()
    except (AssertionError, ValueError, FileNotFoundError, subprocess.SubprocessError) as error:
        print(f'Spec check failed: {error}', file=sys.stderr)
        sys.exit(1)
