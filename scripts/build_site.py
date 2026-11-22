#!/usr/bin/env python3
"""Offline static research atlas. Generated HTML has no hosted runtime dependency."""
import argparse
import functools
import html
import http.server
import json
import posixpath
import re
import shutil
import subprocess
import sys
from pathlib import Path
from urllib.parse import quote, urlsplit, urlunsplit
from build_overview import render_homepage
from build_brand_guide import render_brand_guide, render_404
from package_downloads import package_downloads
from build_mascot_motion import build_motion
from build_yuzu_studio import render_yuzu_studio
from build_readme_preview import render_readme
from specs import check as check_specs, render as render_spec
from build_theme import THEME, build as build_theme
try:
    import markdown
except ImportError:
    raise SystemExit('Install the pinned docs dependency: python3 -m venv .venv && .venv/bin/pip install -r requirements.txt')

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs/vive'
SURFACE = ROOT / 'surface'
SPEC_DOCS = ROOT / 'docs/spec'
SITE = ROOT / 'site'
# Frozen research articles keep their original citations. These receipts identify
# release members that can be restored separately from a clean checkout.
RECOVERED_EVIDENCE = (ROOT / 'docs/research/results/object-model/opus/log-recovery.json',)
GUIDES = [
    ('README', 'Documentation map'),
    ('surface/README', 'Write a Surface program'),
    ('core/README', 'Work with Core'),
    ('../surface/spec/SPEC', 'Surface specification'),
    ('../core/spec/SPEC', 'Core specification'),
    ('repository-architecture', 'Find code and tests'),
    ('benchmarks/README', 'Run benchmarks'),
    ('ports/README', 'Work on an application port'),
    ('agent-coordination', 'Coordinate a contribution'),
]
RESEARCH = [
    ('research/README', 'Cross-layer research index'),
    ('surface/RESEARCH', 'Surface evidence map'),
    ('research/async-operation-contracts', 'Async operation contracts'),
    ('research/operation-contracts', 'Independent operation histories'),
    ('research/agent-authoring-and-deployment', 'Agent authoring and deployment experiments'),
    ('index', 'Original feasibility recommendation'),
    ('01-feasibility', 'Feasibility and inventory'),
    ('02-language-audit', '100-language audit'),
    ('03-supplemental-research', 'Supplemental research'),
    ('04-architecture', 'Proposed architecture'),
    ('05-requirements', 'Original requirements'),
    ('06-language-specification', 'Revision 0.1 grammar'),
    ('07-resources-and-ssh', 'Resource protocols and SSH examples'),
    ('08-parallelism', 'Compiler and runtime parallelism study'),
    ('09-deployment-and-size', 'Deployment and size study'),
    ('10-defradb-parity', 'DefraDB acceptance workload'),
    ('11-evaluation', 'Evaluation protocols'),
    ('12-results', 'Feasibility results'),
    ('13-roadmap', 'Original roadmap and risks'),
    ('14-size-optimization', 'Binary size experiments'),
    ('15-defra-baselines', 'Defra builds and first primitive'),
    ('16-vive-identity', 'Vive naming'),
    ('17-first-principles', 'First-principles design review'),
    ('18-domain-frontend', 'Numeric frontend milestone'),
    ('19-lean-core', 'Independent Lean proof checkpoint'),
    ('20-vive-2-design', 'Recovered Surface/Core design'),
    ('MASTER_PROS', 'Design advantages'),
    ('MASTER_CONS', 'Design limitations'),
    ('design-coverage', 'Design coverage and conflicts'),
    ('examples', 'Proposed program examples'),
    ('bibliography', 'Sources and provenance'),
]


def sidebar(prefix, active):
    def links(entries):
        parts = []
        for filename, label in entries:
            current = ' aria-current="page"' if active == filename else ''
            target = posixpath.normpath('docs/' + filename + '.html')
            parts.append(f'<a href="{prefix}{target}"{current}>{html.escape(label)}</a>')
        return ''.join(parts)

    inventory = json.loads((DOCS / 'data/coverage.json').read_text())
    languages = ''.join(f'<a href="{prefix}docs/{row["dossier"].replace(".md", ".html")}"><span>{row["number"]:02}</span> {html.escape(row["name"])}</a>' for row in inventory)
    expanded = ' open' if any(filename == active for filename, _ in RESEARCH) else ''
    return (f'<nav aria-label="Documentation" class="side-links">{links(GUIDES)}'
            f'<details{expanded}><summary>Design studies and history</summary>{links(RESEARCH)}</details>'
            f'<details><summary>Language dossiers <span>100</span></summary>{languages}</details></nav>')


def article_kind(source):
    if source.is_relative_to(DOCS):
        return 'Original language research'
    if source.is_relative_to(ROOT / 'docs/research') or source in (SPEC_DOCS / 'RESEARCH.md', SURFACE / 'RESEARCH.md'):
        return 'Research and design'
    if source.is_relative_to(SURFACE / 'tests') or source.is_relative_to(SURFACE / 'authoring') or source.is_relative_to(ROOT / 'tests') or source.is_relative_to(ROOT / 'core/bench') or source.is_relative_to(ROOT / 'experiments'):
        return 'Studies and test guides'
    if source.parent == SURFACE / 'history' or source == SPEC_DOCS / 'CHANGES.md' or source.name.startswith('issue-triage-'):
        return 'Project history'
    if source.parent == SURFACE / 'design' or source.name in ('PLAN.md', 'DECISIONS.md', 'value-transport-plan.md'):
        return 'Design and planning'
    return 'Project guide'


def shell(title, content, prefix='', active='', article_label='', toc=''):
    article = bool(article_label)
    side = f'<aside class="sidebar" id="navigation">{sidebar(prefix, active)}</aside>' if article else ''
    primary = (f'<a href="{prefix}surface/spec/SPEC.html">Specification</a><a href="{prefix}docs/README.html">Guides</a><a href="{prefix}docs/surface/PLAN.html">Roadmap</a>' if article else f'<a href="{prefix}index.html#research">Research</a><a href="{prefix}index.html#binary-size">Results</a><a href="{prefix}index.html#defradb">DefraDB</a><a href="{prefix}surface/spec/SPEC.html">Specification</a>')
    overview_assets=f'<link rel="stylesheet" href="{prefix}assets/overview.css"><script src="{prefix}assets/overview.js" defer></script>' if not article else ''
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{html.escape(title)} - Vive</title>
<meta name="description" content="Vive research atlas: the language proposal, 100-language audit, measured experiments and DefraDB acceptance plan.">
<meta name="theme-color" content="{THEME['light']['canvas']}" media="(prefers-color-scheme: light)"><meta name="theme-color" content="{THEME['dark']['canvas']}" media="(prefers-color-scheme: dark)">
<meta property="og:title" content="Vive - language research"><meta property="og:description" content="Thoughtful language design, measured experiments, and a path to smaller systems."><meta property="og:image" content="{prefix}assets/brand/share/og-dark.png"><meta property="og:type" content="website">
<meta name="twitter:card" content="summary_large_image"><meta name="twitter:title" content="Vive - language research"><meta name="twitter:image" content="{prefix}assets/brand/share/og-dark.png">
<link rel="icon" href="{prefix}assets/brand/icons/favicon.svg" type="image/svg+xml"><link rel="icon" href="{prefix}assets/brand/icons/favicon.ico" sizes="16x16 32x32 48x48"><link rel="apple-touch-icon" href="{prefix}assets/brand/icons/apple-touch-icon.png">
<link rel="manifest" href="{prefix}assets/brand/icons/site.webmanifest">
<link rel="stylesheet" href="{prefix}assets/site.css"><script src="{prefix}assets/site.js" defer data-base="{prefix}"></script>
<link rel="stylesheet" href="{prefix}assets/brand.css">{overview_assets}
<link rel="stylesheet" href="{prefix}assets/interface.css"><script src="{prefix}assets/interface.js" defer></script>
<script>try{{const t=localStorage.getItem('vive-theme');if(t==='light'||t==='dark')document.documentElement.dataset.theme=t}}catch(e){{}}</script>
</head><body class="{'reading' if article else 'landing'}">
<a class="skip" href="#main">Skip to content</a>
<header class="topbar"><a class="brand" href="{prefix}index.html" aria-label="Vive research home"><img class="vive-mascot-mark" src="{prefix}assets/brand/logo/mark-light@2x.png" width="128" height="128" alt=""><span class="brand-lockup"><strong class="brand-wordmark">vive</strong><span class="brand-note">Language research</span></span></a>
<nav class="top-links" aria-label="Primary">{primary}</nav>
<div class="header-actions"><search><label class="sr-only" for="search">Search research</label><input id="search" type="search" placeholder="Search atlas" autocomplete="off" aria-controls="search-results" aria-expanded="false"><div id="search-results" class="search-results" hidden></div></search>
<button class="theme-toggle" type="button" aria-label="Change color theme">Theme</button>{'<button class="menu-toggle" type="button" aria-controls="navigation" aria-expanded="false">Menu</button>' if article else ''}</div></header>
{side}<div class="{'reading-layout' if article else 'page-layout'}"><main id="main"{' class="article-main"' if article else ''}>
{('<div class="article-meta"><span>' + article_label + '</span><a href="' + prefix + 'source/' + active + '.md">Read source</a></div>') if article else ''}
{content}</main>{'<aside class="toc" aria-label="On this page"><p>On this page</p>' + toc + '</aside>' if article else ''}</div>
<footer class="footer"><span>Vive / language research</span><span>Evidence, proposals, experiments.</span><a href="{prefix}brand/mascots/yuzu.html">Yuzu art &amp; themes</a><a href="{prefix}docs/bibliography.html">Sources & limitations</a><a href="{prefix}docs/licensing.html">License &amp; notices</a></footer>
<div id="notice" class="notice" role="status" aria-live="polite"></div></body></html>'''


def homepage():
    return render_homepage()


def publish_recovered_evidence():
    missing = {}
    for receipt in RECOVERED_EVIDENCE:
        record = json.loads(receipt.read_text())
        member = Path(record['curated_log']['original_path'])
        original = receipt.parent / member
        published = SITE / original.relative_to(ROOT)
        if published.is_file():
            continue
        restored = ROOT / record['restore']['directory'] / member
        if restored.is_file():
            published.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(restored, published)
        else:
            missing[original] = receipt
    return missing


def build():
    build_theme(check=True)
    check_specs()
    build_motion()
    package_downloads()
    if SITE.exists(): shutil.rmtree(SITE)
    SITE.mkdir()
    for name in ('LICENSE', 'NOTICE'):
        shutil.copy(ROOT / name, SITE / name)
    shutil.copytree(ROOT / 'assets', SITE / 'assets')
    shutil.copytree(ROOT / 'examples', SITE / 'examples', ignore=shutil.ignore_patterns('.vive-build'))
    shutil.copytree(DOCS / 'data', SITE / 'docs/data')
    shutil.copytree(DOCS / 'results', SITE / 'docs/results')
    shutil.copytree(DOCS / 'research', SITE / 'docs/research',
                    ignore=shutil.ignore_patterns('*.md', '__pycache__', '*.pyc'))
    shutil.copytree(ROOT / 'docs/research/results', SITE / 'docs/research/results')
    missing_evidence = publish_recovered_evidence()
    shutil.copytree(ROOT / 'docs/third-party', SITE / 'docs/third-party')
    shutil.copy(ROOT / 'docs/project-brief.txt', SITE / 'docs/project-brief.txt')
    shutil.copytree(SPEC_DOCS, SITE / 'docs/spec', ignore=shutil.ignore_patterns('*.md'))
    shutil.copytree(ROOT / 'docs/artifacts', SITE / 'docs/artifacts',
                    ignore=shutil.ignore_patterns('*.md'))
    for record in DOCS.glob('*.json'):
        shutil.copy(record, SITE / 'docs' / record.name)
    (SITE / 'docs/surface').mkdir(parents=True, exist_ok=True)
    for record in SURFACE.glob('*.json'):
        shutil.copy(record, SITE / 'docs/surface' / record.name)
    (SITE / 'source').mkdir()
    shutil.copy(ROOT / 'AGENTS.md', SITE / 'source/AGENTS.md')
    shutil.copy(ROOT / 'examples/prototype/kernel.vive', SITE / 'source/prototype-kernel.vive')
    kernel = ROOT / 'experiments/out/vive-size.wasm'
    if kernel.exists(): shutil.copy(kernel, SITE / 'assets/kernel.wasm')
    else:
        sys.path.insert(0, str(ROOT / 'experiments'))
        from compiler import build as compile_kernel
        compile_kernel(ROOT / 'examples/prototype/kernel.vive', 'wasm', 'size', SITE / 'assets/kernel.wasm')
    index = []
    sources = sorted(DOCS.rglob('*.md'))
    sources += sorted((ROOT / 'docs').glob('*.md'))
    sources += sorted(SPEC_DOCS.glob('*.md'))
    sources += sorted((ROOT / 'docs/research').rglob('*.md'))
    sources += sorted((ROOT / 'docs/artifacts').glob('*.md'))
    sources += sorted((ROOT / 'docs/design').rglob('*.md'))
    # Dedicated spec readers keep their separate generation path.
    sources += sorted(path for path in SURFACE.rglob('*.md')
                      if path.relative_to(SURFACE).parts[0] != 'spec'
                      and not any(part.startswith('.') for part in path.relative_to(SURFACE).parts))
    sources += [ROOT / 'experiments/bend-study/README.md',
                ROOT / 'editors/vive/README.md',
                ROOT / 'tests/operation_contracts/README.md',
                ROOT / 'tests/value_contracts/README.md',
                ROOT / 'tests/value_contracts/pinning/README.md',
                ROOT / 'tests/value_contracts/duties/README.md',
                ROOT / 'core/PLAN.md', ROOT / 'core/DESIGN.md',
                ROOT / 'core/design/value-transport-plan.md',
                ROOT / 'core/bench/scalar-inputs/host-reads/README.md']
    # Module entry points and the manuals they own are available in the offline atlas.
    sources += [ROOT / name for name in (
        'examples/durable-kv/README.md', 'benchmarks/studies/durable_kv/README.md',
        'core/design/debugging.md', 'core/tests/integration/integers/README.md',
        'core/tests/integration/objects/README.md', 'core/tests/integration/object_views/README.md',
        'core/tests/integration/object_providers/README.md', 'core/tests/integration/allocators/README.md',
        'core/tests/integration/foreign_callback/README.md', 'core/tests/integration/open_interface/README.md',
        'core/README.md', 'core/tools/optimizer.md', 'core/tools/native.md',
        'core/design/packages.md', 'core/design/checked-declarations.md',
        'core/design/loop-optimizer.md', 'benchmarks/README.md', 'benchmarks/POLICY.md',
        'ports/README.md', 'ports/defradb/README.md', 'ports/ffmpeg/README.md',
        'ports/ffmpeg/PORTING.md', 'ports/ffmpeg/wave/README.md',
    )]
    sources += sorted((ROOT / 'core/std').glob('*.md'))
    # Restored evidence can contain frozen copies of Markdown inputs. They
    # remain available at their recorded paths, but are not active articles.
    ignored = subprocess.run(['git', 'check-ignore', '-z', '--stdin'], cwd=ROOT,
                             input=b''.join(source.relative_to(ROOT).as_posix().encode() + b'\0'
                                            for source in sources), capture_output=True)
    if ignored.returncode not in (0, 1):
        raise RuntimeError('Cannot distinguish maintained documents from ignored evidence: '
                           + ignored.stderr.decode(errors='replace'))
    ignored_paths = set(ignored.stdout.split(b'\0'))
    sources = [source for source in sources
               if source.relative_to(ROOT).as_posix().encode() not in ignored_paths]

    def relative_document(source):
        if source.is_relative_to(DOCS):
            return source.relative_to(DOCS)
        if source.is_relative_to(ROOT / 'docs'):
            return source.relative_to(ROOT / 'docs')
        return source.relative_to(ROOT)

    document_urls = {source.resolve(): Path('docs') / relative_document(source).with_suffix('.html')
                     for source in sources}
    if len(set(document_urls.values())) != len(document_urls):
        raise ValueError('Documentation sources collide at a generated URL')
    for source in sources:
        relative = relative_document(source)
        text = source.read_text()
        title = next((line[2:] for line in text.splitlines() if line.startswith('# ')), source.stem)
        parser = markdown.Markdown(extensions=['fenced_code','tables','toc','sane_lists'], extension_configs={'toc': {'toc_depth': '2-3'}})
        content = parser.convert(text)

        def fix_link(match):
            attribute,link = match[1],match[2]
            parsed = urlsplit(link)
            if not parsed.scheme and not parsed.netloc and parsed.path:
                # Research records also link to repository source, outside the atlas.
                source_path = parsed.path
                historical_root = '/root/code/vive-code-lang/'
                if source_path.startswith(historical_root):
                    repository_path = source_path[len(historical_root):]
                    line = re.fullmatch(r'(.+):(\d+)', repository_path)
                    if line:
                        repository_path = line[1]
                        parsed = parsed._replace(fragment='L'+line[2])
                    link = urlunsplit(('https', 'github.com', '/vive-code-lang/vive/blob/main/'+quote(repository_path, safe='/'), parsed.query, parsed.fragment))
                else:
                    target = (source.parent / source_path).resolve()
                    target = missing_evidence.get(target, target)
                    if target in document_urls and not re.fullmatch(r'L\d+(?:-L\d+)?', parsed.fragment):
                        web_path = posixpath.relpath(document_urls[target].as_posix(),
                                                    (Path('docs') / relative.parent).as_posix())
                        return attribute+'="'+urlunsplit(('', '', web_path, parsed.query, parsed.fragment))+'"'
                    if (target.is_relative_to(ROOT / 'assets') or target.is_relative_to(ROOT / 'examples') or
                            target in (ROOT / 'LICENSE', ROOT / 'NOTICE', ROOT / 'docs/project-brief.txt')):
                        web_path = posixpath.relpath(target.relative_to(ROOT).as_posix(),
                                                    (Path('docs') / relative.parent).as_posix())
                        return attribute+'="'+urlunsplit(('', '', web_path, parsed.query, parsed.fragment))+'"'
                    if target in [ROOT / layer / ('spec/SPEC' + extension) for layer in ('surface', 'core') for extension in ('.md', '.html')]:
                        destination = target.relative_to(ROOT).with_suffix('.html')
                        web_path = posixpath.relpath(destination.as_posix(), (Path('docs') / relative.parent).as_posix())
                        link = urlunsplit(('', '', web_path, parsed.query, parsed.fragment))
                    elif target.is_relative_to(ROOT / 'docs/artifacts') and target.is_file() and target.suffix == '.json':
                        destination = target.relative_to(ROOT)
                        web_path = posixpath.relpath(destination.as_posix(), (Path('docs') / relative.parent).as_posix())
                        link = urlunsplit(('', '', web_path, parsed.query, parsed.fragment))
                    elif target.is_relative_to(SPEC_DOCS) and target.suffix in ('.md', '.json'):
                        destination = Path('docs/spec') / target.relative_to(SPEC_DOCS)
                        if destination.suffix == '.md': destination = destination.with_suffix('.html')
                        web_path = posixpath.relpath(destination.as_posix(), (Path('docs') / relative.parent).as_posix())
                        link = urlunsplit(('', '', web_path, parsed.query, parsed.fragment))
                    elif target.is_relative_to(ROOT / 'docs/research/results') and (target.suffix == '.json' or target.name.endswith('.json.gz') or target.is_dir()):
                        destination = target.relative_to(ROOT)
                        web_path = posixpath.relpath(destination.as_posix(), (Path('docs') / relative.parent).as_posix())
                        link = urlunsplit(('', '', web_path, parsed.query, parsed.fragment))
                    elif source.is_relative_to(SPEC_DOCS) and target.suffix == '.ebnf':
                        destination = target.relative_to(ROOT)
                        web_path = posixpath.relpath(destination.as_posix(), (Path('docs') / relative.parent).as_posix())
                        link = urlunsplit(('', '', web_path, parsed.query, parsed.fragment))
                    elif target.is_relative_to(SURFACE) and target.suffix in ('.md', '.json', '.vive'):
                        destination = Path('docs/surface') / target.relative_to(SURFACE)
                        if destination.suffix == '.md': destination = destination.with_suffix('.html')
                        elif target.is_file():
                            (SITE / destination).parent.mkdir(parents=True, exist_ok=True)
                            shutil.copy(target, SITE / destination)
                        web_path = posixpath.relpath(destination.as_posix(), (Path('docs') / relative.parent).as_posix())
                        link = urlunsplit(('', '', web_path, parsed.query, parsed.fragment))
                    elif target.is_relative_to(SURFACE) and (target.is_file() or target.is_dir()):
                        repository_path = target.relative_to(ROOT).as_posix()
                        kind = 'tree' if target.is_dir() else 'blob'
                        link = urlunsplit(('https', 'github.com', '/vive-code-lang/vive/'+kind+'/main/'+quote(repository_path, safe='/'), parsed.query, parsed.fragment))
                    elif target.is_relative_to(ROOT / 'tests') and target.suffix == '.json' and target.is_file():
                        destination = Path('docs') / target.relative_to(ROOT)
                        (SITE / destination).parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy(target, SITE / destination)
                        web_path = posixpath.relpath(destination.as_posix(), (Path('docs') / relative.parent).as_posix())
                        link = urlunsplit(('', '', web_path, parsed.query, parsed.fragment))
                    elif target.is_relative_to(ROOT) and (target.is_relative_to(ROOT / 'benchmarks') or target.is_relative_to(ROOT / 'core') or target.is_relative_to(ROOT / 'ports') or target.is_relative_to(ROOT / 'tests') or target.is_relative_to(ROOT / 'experiments') or target.is_relative_to(ROOT / 'proofs') or target.is_relative_to(ROOT / 'scripts') or target == ROOT / 'AGENTS.md' or re.fullmatch(r'L\d+(?:-L\d+)?', parsed.fragment)):
                        repository_path = target.relative_to(ROOT).as_posix()
                        kind = 'tree' if target.is_dir() else 'blob'
                        link = urlunsplit(('https', 'github.com', '/vive-code-lang/vive/'+kind+'/main/'+quote(repository_path, safe='/'), parsed.query, parsed.fragment))
            if source.is_relative_to(SURFACE):
                if link.startswith('../docs/vive/'):
                    link = '../' + link[len('../docs/vive/'):]
                elif link.startswith('../docs/'):
                    link = '../' + link[len('../docs/'):]
                elif link.startswith('../assets/') or link in ('../LICENSE', '../NOTICE'):
                    link = '../' + link
            if link == '../design-identity.md' and not source.is_relative_to(SURFACE): link = 'design-identity.md'
            if link.startswith('../../assets/') and not source.is_relative_to(SURFACE):
                return attribute+'="../assets/' + link[len('../../assets/'):] + '"'
            if not re.match(r'^[a-zA-Z]+:', link):
                link = re.sub(r'\.md(?=#|$)', '.html', link)
            return attribute+'="' + link + '"'

        content = re.sub(r'(href|src)="([^"]+)"', fix_link, content)
        content = content.replace('<table>', '<div class="table-scroll" tabindex="0" role="region" aria-label="Scrollable data table"><table>').replace('</table>', '</table></div>')
        prefix = '../' * (len(relative.parts))
        active = str(relative.with_suffix(''))
        output = SITE / 'docs' / relative.with_suffix('.html'); output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(shell(title, content, prefix, active, article_kind(source), parser.toc))
        src_output = SITE / 'source' / relative; src_output.parent.mkdir(parents=True, exist_ok=True); shutil.copy(source, src_output)
        plain = html.unescape(re.sub('<[^>]+>', ' ', content))
        index.append(dict(title=title, url='docs/' + str(relative.with_suffix('.html')), text=re.sub(r'\s+', ' ', plain)))
    for layer in ('surface', 'core'):
        destination = SITE / layer / 'spec'
        shutil.copytree(ROOT / layer / 'spec', destination)
        content = render_spec(layer, atlas=document_urls)
        (destination / 'SPEC.html').write_text(content)
        plain = re.sub(r'<(script|style)\b[^>]*>[\s\S]*?</\1>', '', content)
        plain = html.unescape(re.sub('<[^>]+>', ' ', plain))
        index.append(dict(title=f'Vive {layer.title()} specification', url=f'{layer}/spec/SPEC.html', text=re.sub(r'\s+', ' ', plain)))
    (SITE / 'index.html').write_text(shell('Language design, with evidence', homepage()))
    (SITE / 'readme.html').write_text(render_readme())
    (SITE/'brand').mkdir()
    (SITE/'brand/index.html').write_text(shell('The Vive identity',render_brand_guide(),prefix='../'))
    (SITE/'brand/mascots').mkdir()
    for route in ['index.html','sheet.html','themes.html','yuzu.html']:
        (SITE/'brand/mascots'/route).write_text(render_yuzu_studio())
    (SITE/'404.html').write_text(shell('Page not found',render_404(),prefix='/'))
    (SITE / 'assets/search.json').write_text(json.dumps(index, ensure_ascii=True))
    print(f'Built local atlas: {len(index)} research pages + homepage', flush=True)


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--serve', action='store_true'); parser.add_argument('--port', type=int, default=8787)
    args = parser.parse_args(); build()
    if args.serve:
        class AtlasHandler(http.server.SimpleHTTPRequestHandler):
            def send_error(self,code,message=None,explain=None):
                if code==404 and (SITE/'404.html').exists():
                    body=(SITE/'404.html').read_bytes()
                    self.send_response(404);self.send_header('Content-Type','text/html; charset=utf-8');self.send_header('Content-Length',str(len(body)));self.end_headers()
                    if self.command!='HEAD':self.wfile.write(body)
                else:super().send_error(code,message,explain)
        handler = functools.partial(AtlasHandler, directory=str(SITE))
        server = http.server.ThreadingHTTPServer(('127.0.0.1', args.port), handler)
        print(f'Open http://localhost:{args.port}', flush=True)
        try: server.serve_forever()
        except KeyboardInterrupt: pass


if __name__ == '__main__':
    main()
