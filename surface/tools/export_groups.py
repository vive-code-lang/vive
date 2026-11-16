"""Bounded pure export groups through the normal Surface checker and emitters."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from surface.tools.authored_source import Graph
from surface.tools.native_frontend import Diagnostic, request
from surface.tools.edit import source_revision, revision_scope

PROFILE = 'scalar-0'

MAX_ENTRIES=8


class ExportGroupError(Exception):
    def __init__(self,code,message):
        self.code=code
        super().__init__(message)


def fresh(plan):
    if plan['logical'].resolve()!=plan['graph'].entry or not plan['graph'].unchanged():
        raise ExportGroupError('S_STALE','source or import target changed during export planning')


def validate_entries(entries):
    if not 1<=len(entries)<=MAX_ENTRIES or any(not isinstance(e,str) or
            not re.fullmatch('[A-Za-z_][A-Za-z_0-9]*',e) for e in entries) or len(set(entries))!=len(entries):
        raise ExportGroupError('S_EXPORT_GROUP','select one to eight distinct public entry names')


def prepare(source, entries, *, calls='inline', bundle=False, library=None,
            allow_provider=False, output_dir=None):
    validate_entries(entries)
    if calls not in ('inline', 'shared', 'auto'):
        raise ExportGroupError('S_EXPORT_GROUP', 'unknown export call strategy')
    if not isinstance(bundle, bool):
        raise ExportGroupError('S_EXPORT_GROUP', 'bundle selection must be boolean')
    if type(allow_provider) is not bool or (allow_provider and library is None):
        raise ExportGroupError('S_EXPORT_GROUP', 'provider admission requires an explicit checked library')
    logical = Path(source).absolute()
    graph = Graph(logical, logical.read_bytes())
    provider = {} if library is None else dict(provider=str(library.entry), providerInterface=library.interface)
    response = request('export-group', path=str(logical), files=graph.source_files(),
                       entries=entries, calls=calls, bundle=bundle, allowProvider=allow_provider,
                       **({'outputDir':str(output_dir)} if output_dir else {}), **provider)
    files, products = {}, []
    for index, product in enumerate(response['entries']):
        entry = product['entry']
        core = f'{index}-{entry}.vive'
        mapping = f'{index}-{entry}.map.json'
        files[core] = product['core']
        files[mapping] = json.dumps(dict(source=logical.name, mappings=product['mappings']),indent=2) + '\n'
        products.append(dict(entry=entry, core=core, source_map=mapping,
                             core_entry=product['core_entry'], api=product['api'],
                             **({'call_selection': product['call_selection']} if 'call_selection' in product else {})))
    manifest = dict(schema_version=1,status='emitted-core-exports',profile=response.get("profile",PROFILE),
                    source=logical.name,revision=source_revision(graph,graph.root),calls=calls,
                    core_admission=response.get('core_admission','not-run'),entries=products,**revision_scope(graph.root))
    if bundle:
        manifest['core_module'] = 'exports.vive'
        files['exports.vive'] = ''.join('import ' + p['core'] + '\n' for p in products)
    plan = dict(logical=logical,graph=graph,files=files,manifest=manifest,bindings=response.get('bindings',{}))
    fresh(plan)
    return plan


def publish(plan,destination):
    destination=Path(destination).absolute();fresh(plan)
    # Exclusive directory creation preserves existing files, empty directories
    # and symlinks. All products have already passed source checking/emission.
    destination.mkdir()
    owned=[]
    try:
        for name,text in plan['files'].items():
            path=destination/name
            with path.open('x',encoding='utf-8') as file:
                owned.append(path);file.write(text)
        pending=destination/'.manifest.pending'
        with pending.open('x',encoding='utf-8') as file:
            owned.append(pending);file.write(json.dumps(plan['manifest'],indent=2)+'\n')
        fresh(plan)
        manifest=destination/'manifest.json'
        # Atomic no-replace completion marker. It cannot expose a partly
        # written JSON manifest or replace another process's marker.
        os.link(pending,manifest);owned.append(manifest)
    except BaseException:
        for path in reversed(owned):
            try:path.unlink(missing_ok=True)
            except OSError:pass
        try:destination.rmdir()
        except OSError:pass
        raise
    # Completion has committed. A leftover pending hard link is harmless; do
    # not report a completed group as failed for this cosmetic cleanup.
    try:pending.unlink()
    except OSError:pass
    return dict(status='emitted-core-exports',profile=plan['manifest']['profile'],output_dir=str(destination),
        manifest='manifest.json',entries=[p['entry'] for p in plan['manifest']['entries']],
        revision=plan['manifest']['revision'],core_admission=plan['manifest']['core_admission'],
        **({'core_module':plan['manifest']['core_module']} if 'core_module' in plan['manifest'] else {}))


def main(argv=None):
    parser=argparse.ArgumentParser(description='Emit a bounded group of pure Surface callable exports')
    parser.add_argument('source',type=Path)
    parser.add_argument('--entry',action='append',required=True)
    parser.add_argument('--output-dir',type=Path,required=True)
    parser.add_argument('--calls',choices=('inline','shared','auto'),default='inline')
    parser.add_argument('--bundle',action='store_true',help='emit one importing Core module with distinct named roots')
    args=parser.parse_args(argv)
    try:
        # A missing destination is part of this command's contract. Refuse
        # before planning, then rely on exclusive mkdir to close the race.
        if args.output_dir.exists() or args.output_dir.is_symlink():
            raise ExportGroupError('S_OUTPUT_EXISTS','export output directory must not exist')
        print(json.dumps(publish(prepare(args.source,args.entry,calls=args.calls,bundle=args.bundle,output_dir=args.output_dir),args.output_dir)))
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
