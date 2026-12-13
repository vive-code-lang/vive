"""Public variant contracts and the independent padded-word observer."""
from ctypes import c_uint64 as Word
import json
import tempfile
import unittest

from core.tests.integration.scalar_cases import Probe, check_probes
from surface.tests.public_outcome_fixtures import CORPUS, HERE, fixture
from surface.tools import context, edit
from surface.tools.native_frontend import Diagnostic, request

ENTRY = HERE / 'entry.vive'


def probe(name, cases):
    ins, outs = CORPUS['dimensions'][name]
    return Probe(name, [Word] * ins, (Word,) * outs, cases)


def expected(row):
    words = row['expected']['words']
    if row['expected']['status'] == 'trap':
        return None
    return words[0] if len(words) == 1 else words


class PublicOutcomes(unittest.TestCase):
    def test_padded_observer_in_reference_and_native_c(self):
        probes = {name: probe(name, []) for name in CORPUS['dimensions']}
        for row in CORPUS['cases']:
            probes[row['entry']].cases.append((*row['inputs'], expected(row)))
        check_probes(HERE / 'words.vive', list(probes.values()))

    def test_admitted_wrong_guards_and_order_change_results(self):
        rows = {row['id']: row for row in CORPUS['cases']}
        with tempfile.TemporaryDirectory() as directory:
            path = fixture(directory).with_name('words.vive')
            body = path.read_text()
            probes = []
            for before, after, key, wrong in (
                ('  guard t <= 3\n', '', 'constant-unused-bad-tag', 7),
                ('    guard a == 0 && b == 0 && c == 0\n', '', 'identity-empty-pad-one', [0, 0, 0, 0]),
                ('reply(t,a)?, reply(u,b)?', 'reply(u,b)?, reply(t,a)?', 'pick-left-same-contract', [1, 3]),
            ):
                body = body.replace(before, after)
                row = rows[key]
                self.assertNotEqual(wrong, expected(row))
                probes.append(probe(row['entry'], [(*row['inputs'], wrong)]))
            path.write_text(body)
            check_probes(path, probes)

    def test_promoted_public_parameters_accept_typed_inputs(self):
        source = """import std.result (Result)
import "../modules/outcomes/outcomes.vive" as a
pub domain N = 0..=3
pub variant S = Ready derive copy forget
pub variant R = All a:N b:N c:N derive copy forget
pub fn result(v:Result<N,N>):N => 0
pub fn ready(v:S):N => 0
pub fn all(v:R):N => 0
pub fn echo(v:a.Report):a.Report => v
"""
        contracts = [('result', [('Ok', 1), ('Err', 1)]), ('ready', [('Ready', 0)]),
                     ('all', [('All', 3)]), ('echo', [('Value', 1), ('Fault', 1), ('Pair', 2), ('Empty', 0)])]
        frozen = json.loads((HERE / 'promotions.json').read_text())['cases']
        for (entry, choices), case in zip(contracts, frozen, strict=True):
            for (tag, *fields), words in case['observations']:
                # In the typed interface an inactive nonzero word is an extra field.
                name, count = choices[tag] if tag < len(choices) else ('Unknown', 0)
                while len(fields) > count and fields[-1] == 0:
                    fields.pop()
                arg = dict(tag=name, payload=fields)
                call = dict(path=ENTRY, source=source, entry=entry, inputs=[arg])
                with self.subTest(entry=entry, arg=arg):
                    if words is None:
                        with self.assertRaises(Diagnostic) as rejected:
                            request('run', **call)
                        self.assertEqual(rejected.exception.code, 'S_INPUT')
                    else:
                        value = (dict(tag=choices[words[0]][0], payload=words[1:1 + choices[words[0]][1]])
                                 if entry == 'echo' else words[0])
                        self.assertEqual(request('run', **call)['observation'], dict(status='ok', result=value))

    def test_distinct_and_hidden_types_are_located_at_the_client(self):
        header = 'import contracts as c (N,E,Report)\nimport std.result (Result)\n'
        with tempfile.TemporaryDirectory() as directory:
            path = fixture(directory)
            report = next(t for t in path.with_name('contracts.vive').read_text().splitlines()
                          if t.startswith('pub variant Report '))
            path.with_name('other.vive').write_text('import contracts (N,E)\n' + report + '\n')
            for fn, reason in (
                ('pub fn f(value):N => 0', 'missing type'),
                ('pub fn f(v:Result<N,c.Other>):Report => c.to_report(v)', 'c.Other'),
                ('import other as d\npub fn f(v:d.Report):Report => v', 'd.Report'),
                ('pub fn f(v:c.Hidden):N => 0', 'c.Hidden'),
                ('pub fn f(v:Result<N,c.Private>):N => 0', 'c.Private'),
                ('pub fn f():Report => c.to_report(0)', 'Result<N,E>'),
                ('pub fn f(v:c.Other):Report => c.to_report(Result.Err<N,E>(v))', 'c.Other'),
            ):
                with self.subTest(fn=fn), self.assertRaises(Diagnostic) as refused:
                    request('check', path=path, source=header + fn)
                self.assertIn(reason, str(refused.exception))
                self.assertEqual(refused.exception.token.line, (header + fn).count('\n') + 1)

    def test_nested_and_unused_values_are_checked_before_the_call(self):
        source = ENTRY.read_text() + '\npub fn nested(v:Result<Report,E>):N => 0\n'
        detail = dict(tag='Detail', payload=[7, 3, True])
        nested = dict(tag='Ok', payload=[detail])
        self.assertEqual(request('run', path=ENTRY, source=source, entry='nested', inputs=[nested])
                         ['observation']['result'], 0)
        detail['payload'][1] = 4
        with self.assertRaisesRegex(Diagnostic, 'outside E'):
            request('run', path=ENTRY, source=source, entry='nested', inputs=[nested])

    def test_selected_api_and_body_edit_follow_imported_types(self):
        with tempfile.TemporaryDirectory() as directory:
            path = fixture(directory)
            api = request('api', path=path, entry='read')
            self.assertEqual(api['domains'], {'E': {'bounds': [0, 3]}, 'N': {'bounds': [0, 7]}})
            report, = api['nominals']
            self.assertEqual([c['name'] for c in report['alternatives']], ['Empty', 'Value', 'Pair', 'Detail'])
            view = context.inspect(path, 'result', dependencies=True)
            self.assertIn(report, view['nominals'])
            self.assertIn('match result', view['functions']['contracts.vive::to_report']['body'])
            before = edit.inspect(path, 'read')
            edit.apply(path, 'read', before['revision'], '=> 7')
            self.assertEqual(request('api', path=path, entry='read'), api)
            with self.assertRaises(edit.EditError) as caught:
                edit.apply(path, 'read', before['revision'], before['body'])
            self.assertEqual(caught.exception.code, 'E_STALE')
            got = request('run', path=path, entry='read', inputs=[dict(tag='Empty', payload=[])])
            self.assertEqual(got['observation']['result'], 7)
