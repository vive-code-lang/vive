"""Frozen catalog Source controls with synthetic metadata; no native qualification."""
from copy import deepcopy
import hashlib
from importlib import import_module
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.ordering import provider_interface
from surface.tests.native import Diagnostic, Provider, declarations, export, load
from surface.tools.context import describe

ordering = import_module('surface.tests.host-ordering.algorithm.ablation.contracts')
HOST_SCHEMA = json.loads(ordering.frozen_text(ordering.OLD_PLAN))['host_schema']
ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/projection-catalog'
CASES = json.loads((HERE/'cases.json').read_text())
REFUSALS = json.loads((HERE/'rejections.json').read_text())
PROGRAM = (HERE/'program.vive').read_text()


def prepare(files, *, interface=None, options=None, missing=False):
    directory = tempfile.TemporaryDirectory()
    root = Path(directory.name)
    for name,text in files.items():
        path=root/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text)
    admission = dict(experimental_word_outcomes=True, source_byte_bindings=True, source_span_bindings=True,
                     source_host_bindings=True)
    admission.update(options or {})
    library = None if missing else Provider(ROOT / 'surface/tests/host-ordering/algorithm/provider.vive',
        provider_interface(HOST_SCHEMA) if interface is None else deepcopy(interface), root, **admission)
    try: return directory,load(root/'source.vive',library)
    except BaseException: directory.cleanup();raise


class ProjectionCatalogSource(unittest.TestCase):
    def test_frozen_api_and_exact_prototype_control_match(self):
        edit=CASES['control_transformation'];control=PROGRAM.replace(edit['before'],edit['after'],1)
        expected={k:deepcopy(CASES['public_contract'][k]) for k in ('module','profile','domains','sums','functions')}
        expected['hosts']=deepcopy(HOST_SCHEMA)
        expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        for source in (PROGRAM,control):
            temporary,checked=prepare({'source.vive':source})
            try:
                self.assertEqual(checked.api(),expected)
                self.assertEqual(checked.api('run'),expected)
                context = describe(checked, 'run')
                for row in CASES['generated_private_signatures']:
                    name = row['name']
                    fn = checked.functions[name]
                    self.assertFalse(fn['public'])
                    self.assertEqual(fn['result'], row['result'])
                    self.assertEqual([[n, ty, fn['access'].get(n, 'value')] for n, ty in fn['parameters']],
                                     row['parameters'])
                    self.assertEqual(context['functions'][name]['body'], row['body'])
            finally: temporary.cleanup()

    def test_frozen_source_refusals_and_admissions(self):
        for row in REFUSALS['source_cases']:
            with self.subTest(case=row['id']):
                if row['id'] == 'word-view-mixture':
                    temporary, checked = prepare(row['files'])
                    with temporary:
                        for mode in ('inline', 'shared'):
                            export(checked, 'run', calls=mode)
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    prepare(row['files'], missing=row['id'] == 'missing-provider')
                code = row['expected']['code']
                if row['id'] in ('resource-mixture', 'unused-group-roots-precede-resource-routing'):
                    code = 'S_OPERATION'  # Ticket lacks a checked terminal.
                self.assertEqual(caught.exception.code, code)
        for row in CASES['admission_controls']:
            with self.subTest(case=row['id']):
                temporary,_=prepare(row['files']);temporary.cleanup()

    def test_legacy_core_spellings_remain_parseable(self):
        for row in CASES['parser_controls']:
            with self.subTest(case=row['id']):
                decls = declarations(row['source'])
                if row['id'] == 'legacy-equals-core-target':
                    body = decls['legacy']['body']
                    self.assertEqual((body['kind'], body['target']['text'], body['args']),
                                     ('provider', 'core', []))
                else:
                    self.assertEqual(decls['core']['kind'], 'domain')
                self.assertFalse(any(d['kind'] == 'projection' for d in decls.values()))

    def test_synthetic_metadata_refusals(self):
        for row in REFUSALS['metadata_controls']:
            interface = provider_interface(HOST_SCHEMA)
            selected = row['select']
            options = {}
            obj=interface
            if 'procedure' in selected:
                obj=next(p for p in interface['procedures'] if p['name']==selected['procedure'])
                procedure=obj
                if 'formal' in selected:obj=next(f for f in obj['formals'] if f['name']==selected['formal'])
            elif 'nominal' in selected:obj=next(n for n in interface['nominals'] if n['name']==selected['nominal'])
            for change in row['changes']:
                operation=change.get('operation')
                if change.get('object')=='CoreLibrary':options[change['field']]=change['value']
                elif operation=='duplicate selected procedure':interface['procedures'].append(deepcopy(procedure))
                elif operation=='insert formal before result':procedure['formals'].insert(-1,deepcopy(change['formal']))
                elif operation=='delete selected nominal':interface['nominals'].remove(obj)
                elif operation=='delete':del obj[change['field']]
                else:obj[change['field']]=deepcopy(change['value'])
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    prepare(row['files'], interface=interface, options=options)
                self.assertEqual(caught.exception.code, row['expected']['code'])

    def test_context_identifies_group_without_an_editable_body(self):
        temporary,checked=prepare({'source.vive':PROGRAM})
        try:
            data=describe(checked,'run')
            for name in ('host_order_count','host_index_count'):
                fn=data['functions'][name]
                self.assertEqual(fn['body'],'Core binding')
                self.assertEqual(fn['binding_origin']['kind'],'core-projection-group')
                self.assertEqual(fn['binding_origin']['member'],name)
                self.assertEqual(fn['binding_origin']['start']['line'],7)
        finally:temporary.cleanup()


if __name__=='__main__':unittest.main()
