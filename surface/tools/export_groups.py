"""Publish callable Core exports from a checked Surface graph."""
import argparse
from contextlib import contextmanager, suppress
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from surface.tools.authored_source import Graph
from surface.tools.provider_snapshot import ProviderSnapshot, capture
from surface.tools.native_frontend import Diagnostic, entry_path, request
from surface.tools.edit import EditError, source_revision, revision_scope

PROFILE = 'scalar-0'


class ExportGroupError(Exception):
    def __init__(self,code,message):
        self.code=code
        super().__init__(message)


def fresh(plan):
    if plan['logical'].resolve()!=plan['graph'].entry or not plan['graph'].unchanged():
        raise ExportGroupError('S_STALE','source or import target changed during export planning')


def validate_entries(entries):
    if not entries or any(not isinstance(e,str) or
            not re.fullmatch('[A-Za-z_][A-Za-z_0-9]*',e) for e in entries) or len(set(entries))!=len(entries):
        raise ExportGroupError('S_EXPORT_GROUP','select distinct public entry names')


class ExportSource(Graph):
    """Keep command spellings for source and provider lookup at publication."""

    def __init__(self, source, providers=()):
        self.directory = Path.cwd()
        self.lookups = [(name, entry_path(name, self.directory)) for name in (source, *providers)]
        path = self.lookups[0][1]
        roots = tuple(root for _, root in self.lookups[1:])
        super().__init__(path, path.read_bytes(), providers=roots)
        self.providers = roots or self.inferred_providers

    def unchanged(self):
        return all(entry_path(name, self.directory) == path for name, path in self.lookups) and super().unchanged()


def prepare(source, entries, *, calls='inline', bundle=False, library=None,
            allow_provider=False, output_dir=None, source_maps=True):
    validate_entries(entries)
    if calls not in ('inline', 'shared', 'auto'):
        raise ExportGroupError('S_EXPORT_GROUP', 'unknown export call strategy')
    if not isinstance(bundle, bool):
        raise ExportGroupError('S_EXPORT_GROUP', 'bundle selection must be boolean')
    if type(allow_provider) is not bool or (allow_provider and library is None):
        raise ExportGroupError('S_EXPORT_GROUP', 'provider admission requires an explicit checked library')
    roots, provider = (), {}
    if library is not None:
        roots = library.roots if isinstance(library, ProviderSnapshot) else (str(library.entry),)
        provider = dict(providerFiles=roots, providerInterface=library.interface)
    graph = source if isinstance(source, Graph) else ExportSource(source, roots)
    logical = graph.requested_entry
    # A mixed client still imports value modules. Their inferred selections
    # can differ. Keep the joint snapshot for freshness without imposing it
    # on each import. Staged copies have explicit roots.
    if graph.infers_frame_providers and graph.inferred_providers == tuple(map(Path, roots)):
        provider = {}
    response = request('export-group', path=str(logical), files=graph.physical_files(),
                       entries=entries, calls=calls, bundle=bundle, allowProvider=allow_provider, includeMap=source_maps,
                       **({'outputDir':str(output_dir)} if output_dir else {}), **provider)
    files, products = {}, []
    for index, product in enumerate(response['entries']):
        entry = product['entry']
        core = f'{index}-{entry}.vive'
        item = dict(entry=entry, core=core)
        files[core] = product['core']
        if source_maps:
            mapping = f'{index}-{entry}.map.json'
            item['source_map'] = mapping
            files[mapping] = json.dumps(dict(source=logical.name, mappings=product['mappings']), indent=2) + '\n'
        item.update(core_entry=product['core_entry'], api=product['api'])
        if 'call_selection' in product:
            item['call_selection'] = product['call_selection']
        products.append(item)
    manifest = dict(schema_version=1,status='emitted-core-exports',profile=response.get("profile",PROFILE),
                    source=logical.name,revision=source_revision(graph,graph.root),calls=calls,
                    core_admission=response.get('core_admission','not-run'),entries=products,**revision_scope(graph.root))
    if bundle:
        manifest['core_module'] = 'exports.vive'
        files['exports.vive'] = ''.join(
            f'pub import "{p["core"]}" as _unit{ix} ({p["core_entry"]})\n' for ix, p in enumerate(products))
    plan = dict(logical=logical,graph=graph,files=files,manifest=manifest,bindings=response.get('bindings',{}))
    if isinstance(library, ProviderSnapshot):
        plan['provider'] = library
        manifest['provider_revision'] = library.revision
    fresh(plan)
    return plan


@contextmanager
def publication(plan, destination, manifest, *, recheck=None):
    """Create bundle members exclusively. Linking the manifest commits the bundle."""
    fresh(plan)
    destination.mkdir()
    owned = []

    def create(name):
        path = destination / name
        stream = path.open('xb')
        owned.append(path)
        return stream

    pending = destination / '.manifest.pending'
    try:
        yield create
        with create(pending.name) as stream:
            stream.write((json.dumps(manifest, indent=2) + '\n').encode('utf-8'))
        if recheck:
            recheck()
        fresh(plan)
        os.link(pending, destination / 'manifest.json')
    except BaseException:
        for path in reversed(owned):
            with suppress(OSError):
                path.unlink()
        with suppress(OSError):
            destination.rmdir()
        raise
    # Readers may already see the manifest. A leftover hard link is harmless.
    with suppress(OSError):
        pending.unlink()


def publish(plan, destination):
    destination = Path(destination).absolute()
    manifest = plan['manifest']
    provider = plan.get('provider')

    def recheck():
        try:
            provider.require_current(engine='surface', mode='sources')
        except EditError as error:
            raise ExportGroupError('S_STALE', 'Core provider changed during export') from error

    with publication(plan, destination, manifest, recheck=recheck if provider else None) as create:
        for name, text in plan['files'].items():
            with create(name) as stream:
                stream.write(text.encode('utf-8'))
    receipt = dict(status='emitted-core-exports', profile=manifest['profile'], output_dir=str(destination),
                   manifest='manifest.json', entries=[p['entry'] for p in manifest['entries']],
                   revision=manifest['revision'], core_admission=manifest['core_admission'])
    if 'core_module' in manifest:
        receipt['core_module'] = manifest['core_module']
    return receipt


def main(argv=None):
    parser=argparse.ArgumentParser(prog='vive emit-core-exports', description='Emit Surface callable exports')
    parser.add_argument('source')
    parser.add_argument('--entry',action='append',required=True)
    parser.add_argument('--output-dir',type=Path,required=True)
    parser.add_argument('--calls',choices=('inline','shared','auto'),default='inline')
    parser.add_argument('--bundle',action='store_true',help='emit one importing Core module with distinct named roots')
    parser.add_argument('--core-library', help='use a checked Core provider for the group')
    args=parser.parse_args(argv)
    try:
        # A missing destination is part of this command's contract. Refuse
        # before planning, then rely on exclusive mkdir to close the race.
        if args.output_dir.exists() or args.output_dir.is_symlink():
            raise ExportGroupError('S_OUTPUT_EXISTS','export output directory must not exist')
        graph = ExportSource(args.source, (args.core_library,) if args.core_library else ())
        roots = graph.providers
        provider = capture(*roots, engine='surface') if roots else None
        plan = prepare(graph, args.entry, calls=args.calls, bundle=args.bundle, output_dir=args.output_dir,
                       library=provider, allow_provider=provider is not None)
        print(json.dumps(publish(plan, args.output_dir)))
        return 0
    except Diagnostic as error:
        diagnostic=error.record()
    except ExportGroupError as error:
        diagnostic=dict(code=error.code,message=str(error))
    except OSError as error:
        diagnostic=dict(code='S_IO',message=error.strerror or str(error))
    except subprocess.CalledProcessError:
        diagnostic=dict(code='S_TOOL',message='could not capture checked source revision')
    print(json.dumps(dict(status='rejected-core-exports',profile=PROFILE,diagnostic=diagnostic)),file=sys.stderr)
    return 2


if __name__=='__main__':raise SystemExit(main())
