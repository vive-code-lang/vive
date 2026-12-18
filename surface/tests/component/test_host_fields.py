"""Replay independent host projection cases against Surface and exported Core."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'host-fields'
SOURCE = HERE / 'reads.vive'


def cases(group):
    for folder in ('', 'paths', 'slices', 'text'):
        rows = json.loads((HERE / folder / 'CASES.json').read_text())[group]
        for row in rows:
            entry = (folder or 'row') + '_' + row['entry']
            inputs = row['inputs']
            if folder in ('', 'paths'):
                inputs = [bool(inputs[0])]
            hosts = [row['order'], row['index']] if folder == 'text' else [row['host']]
            value = row['expected']['value']
            if folder == 'text' and value is not None:
                value = bool(value)
            yield row, entry, hosts, inputs, value


class HostFields(unittest.TestCase):
    def test_checked_paths_and_core_export(self):
        with tempfile.TemporaryDirectory() as tmp:
            exported = {}
            for row, entry, hosts, inputs, value in cases('behaviors'):
                if entry not in exported:
                    out = request('emit-core-export', path=str(SOURCE), entry=entry, outputDir=tmp)
                    path = Path(tmp) / (entry + '.vive')
                    path.write_text(out['core'])
                    exported[entry] = path
                for path in (SOURCE, exported[entry]):
                    with self.subTest(entry=entry, row=row['id'], path=path.name):
                        result = request('run', path=str(path), entry=entry, inputs=encode(hosts + inputs))
                        expected = {'status': 'err' if value is None else 'ok', 'result': value}
                        self.assertEqual(result['observation'], expected)
                        self.assertIs(type(result['observation']['result']), type(value))

    def test_refuse_incompatible_paths(self):
        for expr in ('row.primary.len', 'word(row.primary == row.mirror)',
                     'word(order.conditions[0].fields[0] == order.conditions[0].desc)'):
            with self.subTest(expr=expr), self.assertRaises(Diagnostic):
                request('check', path=str(SOURCE), source=SOURCE.read_text() +
                        f'fn bad(row:Root, order:Order):word => {expr}\n')

    def test_reject_malformed_snapshots_at_the_field(self):
        for host, field in (({'rows': [{}], 'mirrors': []}, "store.rows[0] needs field 'value'"),
                            ({'rows': [], 'mirrors': [{'value': 5, 'ready': 1}]},
                             'store.mirrors[0].ready')):
            with self.subTest(host=host):
                with self.assertRaises(Diagnostic) as error:
                    request('run', path=str(SOURCE), entry='slices_words', inputs=[host, 0])
                self.assertEqual(error.exception.code, 'S_INPUT')
                self.assertIn(field, error.exception.message)

    def test_nested_host_reads_keep_the_issued_element_type(self):
        source = """family Issue name
  pub host name x:word
  pub host Store rows:name[]
instantiate Issue Entry
pub fn first(store:Store):word => store.rows[0].x
"""
        for name in ("Entry", "Item"):
            case = dict(path="<source>", entry="first", source=source.replace("Issue Entry", f"Issue {name}"))
            rows = request("run", inputs=[{"rows": [{"x": 13}]}], **case)
            self.assertEqual(rows["observation"], {"status": "ok", "result": 13})
            fields = {n["name"]: n["fields"] for n in request("api", **case)["nominals"]}
            self.assertEqual(fields["Store"][0]["ty"]["element"]["name"], name)
            self.assertEqual(fields[name][0]["name"], "x")

    def test_len_is_also_a_host_field_name(self):
        source = """pub host Counts len:word names:str[]
pub fn count(row:Counts):word => row.len + row.names.len
"""
        reply = request('run', path='<source>', source=source, entry='count',
                        inputs=[{'len': 40, 'names': ['first', 'second']}])
        self.assertEqual(reply['observation'], {'status': 'ok', 'result': 42})
