#!/usr/bin/env python3
"""Build Vive's local documentation from the repository guides and research records."""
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
import tempfile
from importlib.util import find_spec
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit, urlunsplit
from artifacts import CATALOG, REPO, members
from build_overview import render_atlas
from build_brand_guide import render_brand_guide, render_404
from package_downloads import package_downloads
from build_mascot_motion import build_motion
from build_yuzu_studio import render_yuzu_studio
from build_readme_preview import render_readme
from specs import Edition, REFERENCES
from build_theme import THEME, build as build_theme
from documentation import documentation_sources, maintained_guides, render_markdown, source_target

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs/vive'
SURFACE = ROOT / 'surface'
SPEC_DOCS = ROOT / 'docs/spec'
SITE = ROOT / 'site'
HOME = ROOT / 'docs/README.md'
README = ROOT / 'README.md'
# The atlas preserves these collections independently of the current guide navigation.
ATLAS_COLLECTIONS = (ROOT / 'docs', SURFACE, ROOT / 'tests', ROOT / 'experiments',
                     ROOT / 'core/bench/scalar-inputs/host-reads',
                     ROOT / 'benchmarks/studies/durable_kv')
# Frozen research articles keep their original citations. These receipts identify
# release members that can be restored separately from a clean checkout.
RECOVERED_EVIDENCE = (ROOT / 'docs/research/results/object-model/opus/log-recovery.json',)
GUIDES = [
    ('README', 'Documentation home'),
    ('first-program', 'Write your first program'),
    ('surface/BUILDING', 'Build and export'),
    ('examples/README', 'Runnable examples'),
    ('../surface/spec/SPEC', 'Surface specification'),
    ('../core/spec/SPEC', 'Core specification'),
    ('surface/std/README', 'Surface library'),
    ('core/std/README', 'Core library'),
    ('repository-architecture', 'Find code and tests'),
    ('documentation', 'Maintain the documentation'),
]
RESEARCH = [
    ('research/README', 'Cross-layer research index'),
    ('surface/RESEARCH', 'Surface evidence map'),
    ('../atlas', 'Interactive feasibility atlas'),
    ('research/async-operation-contracts', 'Async operation contracts'),
    ('research/operation-contracts', 'Independent operation histories'),
    ('research/agent-authoring-and-deployment', 'Agent authoring and deployment experiments'),
    ('index', 'Original feasibility study'),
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


@functools.cache
def dossiers(prefix):
    inventory = json.loads((DOCS / 'data/coverage.json').read_text())
    languages = ''.join(f'<a href="{prefix}docs/{row["dossier"].replace(".md", ".html")}"><span>{row["number"]:02}</span> {html.escape(row["name"])}</a>' for row in inventory)
    return f'<details><summary>Language dossiers <span>{len(inventory)}</span></summary>{languages}</details>'


def sidebar(prefix, active, archive):
    def links(entries):
        parts = []
        for filename, label in entries:
            current = ' aria-current="page"' if active == filename else ''
            target = posixpath.normpath('docs/' + filename + '.html')
            parts.append(f'<a href="{prefix}{target}"{current}>{html.escape(label)}</a>')
        return ''.join(parts)

    if archive:
        expanded = ' open' if any(filename == active for filename, _ in RESEARCH) else ''
        history = (f'<details{expanded}><summary>Design studies and history</summary>{links(RESEARCH)}</details>'
                   + dossiers(prefix))
    else:
        history = links([('research/README', 'Research index'), ('../atlas', 'Original research atlas')])
    return f'<nav aria-label="Documentation" class="side-links">{links(GUIDES)}{history}</nav>'


def article_kind(source, maintained):
    if source.name == 'RESEARCH.md' or source == ROOT / 'docs/research/README.md':
        return 'Research index'
    if source.is_relative_to(DOCS):
        return 'Feasibility archive'
    for folder, kind in (
        ('docs/research', 'Research'),
        ('benchmarks/cases', 'Benchmark case'),
        ('benchmarks/studies', 'Benchmark study'),
        ('experiments', 'Experiment'),
        ('core/bench', 'Core checks'),
        ('core/design/protocol-obligations', 'Protocol study'),
        ('core/tests', 'Core tests'),
        ('surface/tests', 'Surface tests'),
        ('surface/authoring', 'Authoring study'),
        ('surface/design', 'Surface design'),
        ('tests', 'Project tests'),
    ):
        if source.is_relative_to(ROOT / folder):
            return kind
    if source.name == 'PLAN.md' or source.name.endswith('-plan.md'):
        return 'Development plan'
    if source.name in ('HISTORY.md', 'CHANGES.md') or source.name.startswith('issue-triage-'):
        return 'Project history'
    if maintained:
        return 'Maintained guide'
    return 'Project record'


def search_entry(title, url, content, kind, maintained):
    def plain(fragment):
        text = html.unescape(re.sub('<[^>]+>', ' ', fragment))
        return ' '.join(text.split())

    content = re.sub(r'<(script|style)\b[^>]*>[\s\S]*?</\1>', '', content)
    content = re.sub(r'^\s*<h1\b[^>]*>.*?</h1>', '', content, flags=re.S)
    headings, anchors = [], []
    if maintained:
        for fragment, heading in re.findall(r'<h[23]\b[^>]*\sid="([^"]+)"[^>]*>(.*?)</h[23]>', content, flags=re.S):
            headings.append((html.unescape(fragment), plain(heading)))
        anchors = [html.unescape(anchor) for anchor in re.findall(r'<a\b[^>]*\s(?:name|id)="([^"]+)"', content)]
    primary = kind in ('Maintained guide', 'Maintained specification')
    return dict(title=title, url=url, kind=kind, maintained=maintained, primary=primary,
                headings=headings, anchors=anchors, text=plain(content))


def shell(title, content, prefix='', active='', article_label='', toc='', *, archive=False):
    article = bool(article_label)
    side = f'<aside class="sidebar" id="navigation">{sidebar(prefix, active, archive)}</aside>' if article else ''
    primary = f'<a href="{prefix}index.html">Guides</a>'
    if archive and not article:
        primary += '<a href="#research">Languages</a><a href="#binary-size">Results</a><a href="#defradb">DefraDB</a>'
    else:
        primary += (f'<a href="{prefix}surface/spec/SPEC.html">Surface</a>'
                    f'<a href="{prefix}core/spec/SPEC.html">Core</a>'
                    f'<a href="{prefix}atlas.html">Research atlas</a>')
    overview_assets=f'<link rel="stylesheet" href="{prefix}assets/overview.css"><script src="{prefix}assets/overview.js" defer></script>' if not article else ''
    description = 'Explore the original Vive feasibility study.' if archive else 'Write, build and test Vive programs with the Surface and Core guides.'
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{html.escape(title)} - Vive</title>
<meta name="description" content="{description}">
<meta name="theme-color" content="{THEME['light']['canvas']}" media="(prefers-color-scheme: light)"><meta name="theme-color" content="{THEME['dark']['canvas']}" media="(prefers-color-scheme: dark)">
<meta property="og:title" content="{html.escape(title)} - Vive"><meta property="og:description" content="{description}"><meta property="og:image" content="{prefix}assets/brand/share/og-dark.png"><meta property="og:type" content="website">
<meta name="twitter:card" content="summary_large_image"><meta name="twitter:title" content="{html.escape(title)} - Vive"><meta name="twitter:image" content="{prefix}assets/brand/share/og-dark.png">
<link rel="icon" href="{prefix}assets/brand/icons/favicon.svg" type="image/svg+xml"><link rel="icon" href="{prefix}assets/brand/icons/favicon.ico" sizes="16x16 32x32 48x48"><link rel="apple-touch-icon" href="{prefix}assets/brand/icons/apple-touch-icon.png">
<link rel="manifest" href="{prefix}assets/brand/icons/site.webmanifest">
<link rel="stylesheet" href="{prefix}assets/site.css"><script src="{prefix}assets/site.js" defer data-base="{prefix}"></script>
<link rel="stylesheet" href="{prefix}assets/brand.css">{overview_assets}
<link rel="stylesheet" href="{prefix}assets/interface.css"><script src="{prefix}assets/interface.js" defer></script>
<script>try{{const t=localStorage.getItem('vive-theme');if(t==='light'||t==='dark')document.documentElement.dataset.theme=t}}catch(e){{}}</script>
</head><body class="{'reading' if article else 'landing'}">
<a class="skip" href="#main">Skip to content</a>
<header class="topbar"><a class="brand" href="{prefix}index.html" aria-label="Vive documentation home"><img class="vive-mascot-mark" src="{prefix}assets/brand/logo/mark-light@2x.png" width="128" height="128" alt=""><span class="brand-lockup"><strong class="brand-wordmark">vive</strong><span class="brand-note">Documentation</span></span></a>
<nav class="top-links" aria-label="Primary">{primary}</nav>
<div class="header-actions"><search><label class="sr-only" for="search">Search documentation</label><input id="search" type="search" placeholder="Search docs" autocomplete="off" aria-controls="search-results" aria-expanded="false"><div id="search-results" class="search-results" hidden></div></search>
<button class="theme-toggle" type="button" aria-label="Change color theme">Theme</button>{'<button class="menu-toggle" type="button" aria-controls="navigation" aria-expanded="false">Menu</button>' if article else ''}</div></header>
{side}<div class="{'reading-layout' if article else 'page-layout'}"><main id="main"{' class="article-main"' if article else ''}>
{('<div class="article-meta"><span>' + article_label + '</span><a href="' + prefix + 'source/' + active + '.md">Read source</a></div>') if article else ''}
{content}</main>{'<aside class="toc" aria-label="On this page"><p>On this page</p>' + toc + '</aside>' if article else ''}</div>
<footer class="footer"><a href="{prefix}index.html">Vive documentation</a><a href="{prefix}atlas.html">Original research atlas</a><a href="{prefix}brand/mascots/yuzu.html">Yuzu art &amp; themes</a><a href="{prefix}docs/bibliography.html">Research sources</a><a href="{prefix}docs/licensing.html">License &amp; notices</a></footer>
<div id="notice" class="notice" role="status" aria-live="polite"></div></body></html>'''


def article_path(source):
    if source.is_relative_to(DOCS):
        return Path('docs') / source.relative_to(DOCS)
    relative = source.relative_to(ROOT)
    if source.is_relative_to(ROOT / 'docs'):
        return relative
    return Path('docs') / relative


def local_resource(target):
    """Find the staged asset, or stage a linked program or data file beside its guides."""
    original = target.relative_to(ROOT)
    if (SITE / original).is_file() or original.parts[:2] in (('surface', 'spec'), ('core', 'spec')):
        return original
    if target.is_relative_to(ROOT / 'docs/research/results') and (SITE / original).is_dir():
        return original
    relative = article_path(target)
    output = SITE / relative
    if output.is_file():
        return relative
    if target.suffix not in ('.vive', '.json', '.tsv', '.csv') or not target.is_file():
        return None
    output.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(target, output)
    return relative


def document_url(source):
    if source == README:
        return Path('readme.html')
    if source in REFERENCES:
        return source.relative_to(ROOT).with_suffix('.html')
    return article_path(source).with_suffix('.html')


class SiteLinks:
    """Publish links from guides and the paired specification into one site tree."""

    def __init__(self, sources, missing_evidence):
        self.documents = {source: document_url(source) for source in sources}
        if len(set(self.documents.values())) != len(self.documents):
            raise ValueError('Documentation sources collide at a generated URL')
        self.missing_evidence = missing_evidence
        self.resource = functools.cache(local_resource)

    def publish(self, target, url, folder):
        target = self.missing_evidence.get(target, target)
        if isinstance(target, str):
            return urlsplit(target)._replace(query=url.query, fragment=url.fragment).geturl()
        if not re.fullmatch(r'L\d+(?:-L\d+)?', url.fragment):
            output = self.documents.get(target) or self.resource(target)
            if output is not None:
                path = quote(posixpath.relpath(output, folder))
                return urlunsplit(('', '', path, url.query, url.fragment))
        kind = 'tree' if target.is_dir() else 'blob'
        path = f'/{REPO}/{kind}/main/' + quote(target.relative_to(ROOT).as_posix())
        return urlunsplit(('https', 'github.com', path, url.query, url.fragment))

    def rewrite(self, content, source, destination):
        """Resolve links from the Markdown source, then relativize them for the reader."""
        def rewrite(match):
            url = urlsplit(html.unescape(match[3]))
            if url.scheme or url.netloc or not url.path:
                return match[0]
            path = unquote(url.path)
            historical_root = '/root/code/vive-code-lang/'
            if path.startswith(historical_root):
                path = '/' + path.removeprefix(historical_root)
                line = re.fullmatch(r'(.+):(\d+)', path)
                if line:
                    path = line[1]
                    url = url._replace(fragment='L' + line[2])
            target = source_target(source, path)
            if not target.is_relative_to(ROOT):
                return match[0]
            link = self.publish(target, url, destination.parent)
            return match[1] + match[2] + html.escape(link, quote=True) + match[2]

        return re.sub(r"""(<[a-zA-Z][^>]*?\s(?:href|src)\s*=\s*)(["'])(.*?)\2""", rewrite, content)


def publish_recovered_evidence():
    missing = {}
    for archive in json.loads(CATALOG.read_text())['research']:
        for path in members(archive):
            if not (ROOT / path).is_file():
                missing[ROOT / path] = f"https://github.com/{REPO}/blob/{archive['git_source']}/{quote(path)}"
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


def build_demo_kernel():
    output = SITE / 'assets/kernel.wasm'
    kernel = ROOT / 'experiments/out/vive-size.wasm'
    sys.path.insert(0, str(ROOT / 'experiments'))
    from compiler import Diagnostic, build as compile_kernel
    with tempfile.TemporaryDirectory(prefix='vive-docs-kernel-') as scratch:
        if not kernel.is_file():
            kernel = Path(scratch) / 'kernel.wasm'
            try:
                compile_kernel(ROOT / 'examples/prototype/kernel.vive', 'wasm', 'size', kernel)
            except (Diagnostic, subprocess.CalledProcessError) as error:
                if isinstance(error, Diagnostic) and error.code not in ('T001', 'T002'):
                    raise
                print(f'Optional WebAssembly demo unavailable. {error}', file=sys.stderr)
                return False
        shutil.copyfile(kernel, output)
    return True


# Bookmarks to sections of the original landing page still open the interactive study.
ATLAS_SECTIONS = """<script>
if (['#achievements','#binary-size','#research','#language','#defradb','#try-it'].includes(location.hash)
    && !document.getElementById(location.hash.slice(1))) {
  location.replace('atlas.html' + location.search + location.hash);
}
</script>"""


def published_record(source):
    return (source == ROOT / 'HANDOVER.md'
            or (source.name != 'WORK_LOG.md' and any(source.is_relative_to(folder)
                                                    for folder in ATLAS_COLLECTIONS)))


def build():
    if find_spec('markdown') is None:
        raise SystemExit("Run 'make setup' to install the documentation dependencies.")
    build_theme(check=True)
    if SITE.exists(): shutil.rmtree(SITE)
    SITE.mkdir()
    for name in ('LICENSE', 'NOTICE'):
        shutil.copy(ROOT / name, SITE / name)
    shutil.copytree(ROOT / 'assets', SITE / 'assets')
    build_motion(SITE / 'assets/brand')
    package_downloads(SITE)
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
    shutil.copy(ROOT / 'examples/prototype/kernel.vive', SITE / 'source/prototype-kernel.vive')
    kernel_available = build_demo_kernel()
    index = []
    documents = documentation_sources()
    guides = set(maintained_guides(documents))
    sources = [p for p in documents if p in guides or published_record(p)]
    links = SiteLinks(sources, missing_evidence)
    for source in sources:
        if source in REFERENCES:
            continue
        url = links.documents[source]
        maintained = source in guides
        kind = article_kind(source, maintained)
        body, toc = render_markdown(source)
        if source == README:
            content = links.rewrite(body, source, url)
            (SITE / url).write_text(render_readme(content))
            continue

        heading = re.search(r'<h1\b[^>]*>(.*?)</h1>', body, re.S)
        title = html.unescape(re.sub('<[^>]+>', '', heading[1])) if heading else source.stem
        relative = url.relative_to('docs')
        original = SITE / 'source' / relative.with_suffix('.md')
        original.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, original)
        index.append(search_entry(title, url.as_posix(), body, kind, maintained))

        destinations = (url, Path('index.html')) if source == HOME else (url,)
        for destination in destinations:
            prefix = '../' * (len(destination.parts) - 1)
            content = links.rewrite(body, source, destination)
            content = content.replace('<table>', '<div class="table-scroll" tabindex="0" role="region" aria-label="Scrollable data table"><table>').replace('</table>', '</table></div>')
            if destination == Path('index.html'):
                content += ATLAS_SECTIONS
            output = SITE / destination
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_text(shell(title, content, prefix, relative.with_suffix('').as_posix(), kind,
                                    toc, archive=source.is_relative_to(DOCS)))
    edition = Edition()
    for layer in edition.markdown:
        source = ROOT / layer / 'spec'
        destination = SITE / layer / 'spec'
        shutil.copytree(source, destination)
        content = edition.render(layer, publish_link=links.publish)
        (destination / 'SPEC.html').write_text(content)
        main = re.search(r'<main\b[^>]*>(.*?)</main>', content, flags=re.S)[1]
        index.insert(0, search_entry(f'Vive {layer.title()} language specification', f'{layer}/spec/SPEC.html',
                                     main, 'Maintained specification', maintained=True))
    atlas = render_atlas(kernel_available=kernel_available)
    (SITE / 'atlas.html').write_text(shell('Original feasibility study', atlas, archive=True))
    (SITE/'brand').mkdir()
    (SITE/'brand/index.html').write_text(shell('The Vive identity',render_brand_guide(),prefix='../'))
    (SITE/'brand/mascots').mkdir()
    for route in ['index.html','sheet.html','themes.html','yuzu.html']:
        (SITE/'brand/mascots'/route).write_text(render_yuzu_studio())
    (SITE/'404.html').write_text(shell('Page not found',render_404(),prefix='/'))
    (SITE / 'assets/search.json').write_text(json.dumps(index, ensure_ascii=True))
    print(f'Built local documentation: {len(index)} searchable pages', flush=True)


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--serve', action='store_true'); parser.add_argument('--port', type=int, default=8787)
    args = parser.parse_args(); build()
    if args.serve:
        class AtlasHandler(http.server.SimpleHTTPRequestHandler):
            # Open source and grammar links as readable text in the browser.
            extensions_map = http.server.SimpleHTTPRequestHandler.extensions_map | {
                '.vive': 'text/plain; charset=utf-8',
                '.ebnf': 'text/plain; charset=utf-8',
                '.md': 'text/plain; charset=utf-8',
            }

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
