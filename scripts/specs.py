#!/usr/bin/env python3
"""Maintain the paired Vive references and check named Core conformance fixtures."""
import argparse
from functools import cache, cached_property
import html
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit, urlunsplit

from documentation import Page, check_html_links
from spec_grammar import Grammar

ROOT = Path(__file__).resolve().parents[1]
SHARED = ROOT / 'docs/spec'
LAYERS = ('surface', 'core')
EBNF = 'surface/spec/grammar.ebnf'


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
        self.grammar = (ROOT / EBNF).read_text()

    @cached_property
    def markdown(self):
        return {layer: self._markdown(layer) for layer in LAYERS}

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
            text = block(text, 'grammar', '```ebnf\n' + self.grammar.strip() + '\n```')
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


def check_manifest(edition):
    manifest, lock, features = edition.manifest, edition.lock, edition.features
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
    return ids


def check_examples(grammar, manifest, ids):
    syntax = {}
    for example in sorted((ROOT / 'surface/spec/examples').glob('*.vive')):
        syntax[example.name] = grammar.check_example(example.read_text(), example.relative_to(ROOT))
    for bad in ['module broken', 'module broken; pub f() { value = ; }', 'module broken; pub f() { return "\\q"; }']:
        try:
            grammar.accepts(bad)
        except ValueError:
            pass
        else:
            raise AssertionError('grammar probe accepted a malformed source control')
    for fixture in manifest['fixtures']:
        assert (ROOT / fixture['path']).is_file(), fixture['id']
        if fixture.get('grammar'):
            grammar.check_example((ROOT / fixture['path']).read_text(), fixture['path'])
        if fixture['profile'] == 'owning-rust-host':
            assert (ROOT / fixture['api']).is_file(), fixture['id']
        assert fixture['kind'] in ('positive', 'negative'), fixture['id']
        assert fixture.get('contracts') and set(fixture['contracts']) <= ids, fixture['id']
    return syntax


def checked_readers(edition, grammar, ids):
    outputs = {}
    pages = {}
    for layer in LAYERS:
        base = ROOT / layer / 'spec'
        expected = edition.markdown[layer]
        found = re.findall(r'<a id="(vc-\d{3})"></a>', expected)
        assert len(found) == len(ids) and {s.upper() for s in found} == ids, f'{layer}: missing/duplicate contract rules'
        for anchor in found:
            assert f'<a id="{anchor}"></a>\n### {anchor.upper()} - ' in expected, f'{layer}: {anchor} must lead to its own heading'
        page = Page(edition.render(layer))
        outputs[base / 'SPEC.md'] = expected
        outputs[base / 'SPEC.html'] = page.content
        pages[base / 'SPEC.html'] = page
        assert all(count <= 1 for count in page.ids.values()), f'{layer}: duplicate HTML IDs'
        for match in re.finditer(r'```vive\n([\s\S]*?)\n```', expected):
            if match[1].startswith('module '):
                line = 1 + expected.count('\n', 0, match.start(1))
                grammar.check_example(match[1], f'{layer}/spec/SPEC.md', line)
        assert '/home/' not in expected and '.local/' not in expected, 'private machine context in public spec'
    check_html_links(ROOT, pages)
    resources = edition.markdown['surface']
    assert set(re.findall(r'\| (RP-\d+) ', resources)) == {f'RP-{n:02}' for n in range(1, 25)}, 'resource coverage lost'
    return outputs


def check(*, readers_only=False, write=False):
    edition = Edition()
    manifest, lock, features = edition.manifest, edition.lock, edition.features
    ids = check_manifest(edition)
    grammar = Grammar(edition.grammar, EBNF)
    syntax = check_examples(grammar, manifest, ids)
    outputs = checked_readers(edition, grammar, ids)
    if not readers_only:
        from spec_research import check_evidence
        check_evidence(manifest, grammar)
    for path, content in outputs.items():
        if path.is_file() and path.read_text() == content:
            continue
        if not write:
            raise ValueError(f'{path.relative_to(ROOT)} is stale. Regenerate with --write --readers.')
        path.write_text(content)
    if write:
        print('Built both Markdown appendices and canonical HTML editions.')
    scope = 'Paired readers' if readers_only else 'Paired specs'
    print(f'{scope} pass: {len(ids)} contracts, {len(features)} retained features, '
          f'24 resource profiles, {len(syntax)} candidate grammar examples.')
    print(f'Source lock: {len(lock["files"])} paths at {lock["reviewed_commit"]}; '
          'this check does not update the review or run conformance cases.')
    return {'contracts': len(ids), 'features': len(features), 'resource_profiles': 24, 'reviewed_sources': len(lock['files']), 'surface_syntax_probe': syntax, 'surface_semantics_and_lowering': manifest['automatic_surface_lowering']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--readers', action='store_true',
                        help='check the paired Markdown and HTML using the checkout alone, skipping archived evidence')
    parser.add_argument('--conformance', action='store_true',
                        help='run the full Core conformance harness and save its report')
    parser.add_argument('--fixture', metavar='ID', nargs='+',
                        help='replay selected Core fixtures from docs/spec/compatibility.json')
    parser.add_argument('--client', metavar='ID', nargs='+',
                        help='replay selected CPU clients from docs/spec/compatibility.json')
    parser.add_argument('--cpu-conformance', metavar='REPORT', type=Path,
                        help='run the current CPU clients and write their observations to REPORT')
    parser.add_argument('--lake', default='lake', help='Lake executable for conformance checks')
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
    check_pair = args.check or args.write or args.readers or args.conformance
    run_cases = args.fixture or args.client or args.cpu_conformance
    if check_pair or not (args.refresh_lock or run_cases):
        check(readers_only=args.readers, write=args.write)
    if args.conformance or run_cases:
        from lean_tools import lean_tools
        from spec_conformance import conformance, cpu_conformance, replay_clients, replay_fixtures
        manifest = read_json(SHARED / 'compatibility.json')
        with lean_tools(args.lake) as (lake, env):
            if args.fixture:
                replay_fixtures(manifest, args.fixture, lake, env)
            if args.client:
                replay_clients(manifest, args.client, lake, env)
            if args.conformance:
                conformance(manifest, lake, env)
            if args.cpu_conformance:
                cpu_conformance(manifest, args.cpu_conformance, lake, env)


if __name__ == '__main__':
    try:
        main()
    except (AssertionError, ValueError, FileNotFoundError, subprocess.SubprocessError) as error:
        print(f'Spec check failed: {error}', file=sys.stderr)
        sys.exit(1)
