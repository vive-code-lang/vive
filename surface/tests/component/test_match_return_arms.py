"""Explicit returning arms retain return, scope and source-depth semantics."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export, parse

HERE = Path(__file__).resolve().parents[1]/'match-return-arms'
CONTROL = (HERE/'control.vive').read_text()
CANDIDATE = (HERE/'candidate.vive').read_text()


def meaning(value):
    if isinstance(value, dict):
        return {key: meaning(item) for key,item in value.items()
                if key not in ('site','line','column','ordinal')}
    if isinstance(value, list):
        return [meaning(item) for item in value]
    return value


class MatchReturnArms(unittest.TestCase):
    def test_short_arms_have_the_same_existing_statement_tree(self):
        self.assertEqual(meaning(parse(CANDIDATE)), meaning(parse(CONTROL)))
        fn = parse(CANDIDATE)['declarations'][-1]
        arms = fn['body']['statements'][0]['arms']
        self.assertIsNone(arms[0]['body'][0]['value'])
        self.assertEqual([a['body'][0]['kind'] for a in arms], ['ret','ret'])

    def test_return_sites_are_the_authored_tokens(self):
        tree = parse(CANDIDATE)
        run,refused = tree['declarations'][-2:]
        actual = [run['body']['statements'][0]['arms'][0]['body'][0],
                  *[arm['body'][0] for arm in refused['body']['statements'][0]['arms']]]
        for node,expected in zip(actual,json.loads((HERE/'ORIGINS.json').read_text())['short_return_tokens'],strict=True):
            self.assertEqual(node['site'], {k:expected[k] for k in ('line','column')})
            self.assertEqual(CANDIDATE.splitlines()[expected['line']-1][expected['column']-1:][:6], 'return')

    def test_both_emitters_preserve_api_and_checked_core(self):
        models = [check(source) for source in (CONTROL,CANDIDATE)]
        self.assertEqual(models[0].api(), models[1].api())
        for entry in ('run','refused'):
            for mode in ('inline','shared'):
                with self.subTest(entry=entry,mode=mode):
                    self.assertEqual(export(models[0],entry,calls=mode)[0],
                                     export(models[1],entry,calls=mode)[0])

    def test_short_form_does_not_admit_expressions_or_arbitrary_statements(self):
        for row in json.loads((HERE/'NEGATIVES.json').read_text())['rows']:
            self.assertEqual(CANDIDATE.count(row['old']), 1)
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                check(CANDIDATE.replace(row['old'],row['new'],1))
            if row['expected']=='S_SYNTAX':
                self.assertEqual(caught.exception.code,'S_SYNTAX')
            else:
                # Ok has no constructor context for this scalar return.
                self.assertEqual(caught.exception.code,'S_NAME')

    def test_known_bool_cannot_replace_a_scalar_numeric_return(self):
        source=CANDIDATE.replace('return Out(value)+Out(mode);','return true;',1)
        with self.assertRaises(Diagnostic) as caught: check(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_exhaustiveness_and_duplicate_tags_still_refuse(self):
        source='module m; domain N=0..1; sum R { V(N), E } f(r:R)->N { match r { BODY } }'
        for body in ('V(n) => return n;',
                     'V(n) => return n; V(m) => return m; E => return 0;'):
            with self.subTest(body=body), self.assertRaises(Diagnostic):
                check(source.replace('BODY',body))

    def test_logical_arm_and_spawn_depth_match_braced_blocks(self):
        # One logical arm scope is charged even when its braces are omitted.
        for levels,spawn,accepted in ((30,False,True),(31,False,False),
                                      (29,True,True),(30,True,False)):
            value='spawn g { return n; }' if spawn else 'n'
            for braced in (False,True):
                body=f'return {value};'
                if braced: body='{ '+body+' }'
                source=('module m; domain N=0..1; sum R { V(N), E } f(r:R)->N { '
                        +'if true { '*levels+'match r { V(n) => '+body
                        +' E => { return 0; } }'+' }'*levels+' }')
                with self.subTest(levels=levels,spawn=spawn,braced=braced):
                    if accepted: parse(source)
                    else:
                        with self.assertRaises(Diagnostic) as caught: parse(source)
                        self.assertEqual(caught.exception.code,'S_LIMIT')


if __name__=='__main__':
    unittest.main()
