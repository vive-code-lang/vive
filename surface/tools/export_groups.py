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
from surface.tools.authored_source import CapturedFiles, CommandPaths
from surface.tools.provider_snapshot import capture_for
from surface.tools.native_frontend import Diagnostic, request
from surface.tools.edit import EditError, source_revision, revision_scope


class ExportGroupError(Exception):
    def __init__(self,code,message):
        self.code=code
        super().__init__(message)


def fresh(plan):
    if not plan['graph'].unchanged():
        raise ExportGroupError('S_STALE','source or import target changed during export planning')


def validate_entries(entries):
    if not entries or any(not isinstance(e,str) or
            not re.fullmatch('[A-Za-z_][A-Za-z_0-9]*',e) for e in entries) or len(set(entries))!=len(entries):
        raise ExportGroupError('S_EXPORT_GROUP','select distinct public entry names')


def query_provider(read, *args, **options):
    try:
        return read(*args, **options)
    except EditError as error:
        raise ExportGroupError('S_STALE', 'Core provider changed during export') from error


def read_group(operation, source, entries, providers=(), *, query=request, engine='surface', lake=None, **options):
    validate_entries(entries)
    paths = CommandPaths(source, providers)
    reply = query(operation, path=str(paths.entry.resolve(strict=True)), entries=entries, includeSources=True,
                  providerFiles=paths.providers, **options)
    graph = CapturedFiles(paths, reply)
    logical = graph.requested_entry
    manifest = dict(schema_version=1, profile=reply['profile'], source=logical.name,
                    revision=source_revision(graph, graph.root), **revision_scope(graph.root),
                    core_admission=reply['core_admission'], entries=reply['entries'])
    plan = dict(logical=logical, graph=graph, manifest=manifest)
    if providers:
        provider_query = dict(engine=engine, lake=lake)
        provider = query_provider(capture_for, graph, **provider_query)
        plan.update(provider=provider, provider_query=provider_query)
        manifest['provider_revision'] = provider.revision
    fresh(plan)
    return plan


def prepare(source, entries, *, bundle=False, providers=(), output_dir=None):
    if not isinstance(bundle, bool):
        raise ExportGroupError('S_EXPORT_GROUP', 'bundle selection must be boolean')
    plan = read_group('export-group', source, entries, providers, bundle=bundle,
                      outputDir=str(output_dir or Path.cwd()))
    manifest = plan['manifest']
    files, products = {}, []
    for index, product in enumerate(manifest['entries']):
        entry = product['entry']
        core = f'{index}-{entry}.vive'
        mapping = f'{index}-{entry}.map.json'
        files[core] = product['core']
        files[mapping] = json.dumps(dict(source=manifest['source'], mappings=product['mappings']), indent=2) + '\n'
        products.append(dict(entry=entry, core=core, source_map=mapping,
                             core_entry=product['core_entry'], api=product['api']))
    if bundle:
        manifest['core_module'] = 'exports.vive'
        files['exports.vive'] = ''.join(
            f'pub import "{p["core"]}" as _unit{ix} ({p["core_entry"]})\n' for ix, p in enumerate(products))
    manifest.update(status='emitted-core-exports', entries=products)
    plan['files'] = files
    return plan


@contextmanager
def publication(plan, destination, manifest):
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
        if provider := plan.get('provider'):
            query_provider(provider.require_current, mode='sources', **plan['provider_query'])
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
    with publication(plan, destination, manifest) as create:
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
    parser.add_argument('--bundle',action='store_true',help='emit one importing Core module with distinct named roots')
    parser.add_argument('--core-library', action='append', default=[], help='repeat to select more providers')
    args=parser.parse_args(argv)
    try:
        # A missing destination is part of this command's contract. Refuse
        # before planning, then rely on exclusive mkdir to close the race.
        if args.output_dir.exists() or args.output_dir.is_symlink():
            raise ExportGroupError('S_OUTPUT_EXISTS','export output directory must not exist')
        plan = prepare(args.source, args.entry, bundle=args.bundle, output_dir=args.output_dir,
                       providers=args.core_library)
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
    print(json.dumps(dict(status='rejected-core-exports',profile='frame',diagnostic=diagnostic)),file=sys.stderr)
    return 2


if __name__=='__main__':raise SystemExit(main())
