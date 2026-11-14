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
from surface.compiler.frontend import Diagnostic,Emitter,PROFILE,Token
from surface.compiler.modules import Graph
from surface.compiler.shared import emit_shared
from surface.compiler.readonly_views import is_readonly_type
from surface.compiler.readonly_views import is_byte_type,is_word_span_type
from surface.compiler.profiles import SourceProfile
from surface.tools.edit import source_revision,revision_scope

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


def prepare(source,entries,*,calls='inline',bundle=False,library=None,allow_provider=False):
    validate_entries(entries)
    if calls not in ('inline','shared','auto'):
        raise ExportGroupError('S_EXPORT_GROUP','unknown export call strategy')
    if not isinstance(bundle,bool):
        raise ExportGroupError('S_EXPORT_GROUP','bundle selection must be boolean')
    if type(allow_provider) is not bool or (allow_provider and library is None):
        raise ExportGroupError('S_EXPORT_GROUP','provider admission requires an explicit checked library')
    logical=Path(source).absolute();graph=Graph(logical)
    root=graph.read(graph.entry,Token('',1,1,graph.entry.name));checked=graph.check(root,library=library)
    unsupported_views=any(is_readonly_type(checked,kind.root().name) and not (
        checked.source_profile is SourceProfile.READONLY_BYTES and
        fn.modes.get(token.text)=='view' and
        (is_byte_type(checked,kind.root().name) or is_word_span_type(checked,kind.root().name)))
        for fn in checked.functions.values() for (token,_),kind in zip(fn.params,fn.parameter_types))
    if (checked.resources or hasattr(checked,'operation_profile') or unsupported_views or
            ((checked.library or checked.externals) and not allow_provider)):
        raise ExportGroupError('S_EXPORT_GROUP','export groups require closed copyable values or normal readonly Bytes/Words inputs')
    if allow_provider:
        from surface.compiler.core_calls import WordCall, OutcomeCall
        # Exact classes matter: owning call plans subclass WordCall.
        if (checked.host_schemas or checked.variant_providers or any(
                type(plan) not in (WordCall,OutcomeCall) or
                any(kind not in ('bytes','span') for _,kind in getattr(plan,'readonly_types',()))
                for plan in checked.externals.values())):
            raise ExportGroupError('S_EXPORT_GROUP','provider exports require ordinary words or retained readonly bytes/spans')
    # Validate every selection before emitting a prefix. Use the normal host
    # entry gate, including public visibility and closed callable values.
    for entry in entries:checked.host_entry(entry)
    files={};products=[]
    for index,entry in enumerate(entries):
        export_name='bundle_entry_'+str(index) if bundle else None
        call_selection = None
        if calls == 'auto':
            from surface.compiler.call_planning import emit_auto
            text,mappings,call_selection = emit_auto(checked,entry,export_name=export_name)
        else:
            text,mappings=(Emitter(checked).program_export(entry,export_name=export_name) if calls=='inline'
                else emit_shared(checked,entry,export_name=export_name))
        stem=str(index)+'-'+entry;core=stem+'.vive';mapping=stem+'.map.json'
        files[core]=text
        files[mapping]=json.dumps(dict(source=logical.name,mappings=mappings),indent=2)+'\n'
        products.append(dict(entry=entry,core=core,source_map=mapping,
            core_entry=export_name or 'surface_export',api=checked.api(entry),
            **({'call_selection':call_selection} if call_selection is not None else {})))
    manifest=dict(schema_version=1,status='emitted-core-exports',profile=PROFILE,source=logical.name,
        revision=source_revision(graph,root),calls=calls,core_admission='not-run',entries=products,**revision_scope(root))
    if bundle:
        manifest['core_module']='exports.vive'
        files['exports.vive']=''.join('import '+p['core']+'\n' for p in products)
    plan=dict(logical=logical,graph=graph,files=files,manifest=manifest,bindings=dict(checked.externals))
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
    return dict(status='emitted-core-exports',profile=PROFILE,output_dir=str(destination),
        manifest='manifest.json',entries=[p['entry'] for p in plan['manifest']['entries']],
        revision=plan['manifest']['revision'],core_admission='not-run',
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
        print(json.dumps(publish(prepare(args.source,args.entry,calls=args.calls,bundle=args.bundle),args.output_dir)))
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
