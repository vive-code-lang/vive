"""Independent snapshots from the native checked-source and parsed-source interfaces."""
import unittest

from surface.tests.native import check, parse


class AuthoredSnapshot(unittest.TestCase):
    def test_source_override_changes_the_leaf_and_preserves_prior_result(self):
        def source(value):
            return ('module deep; pub run(flag:Bool) -> Bool { '
                    'if flag { if flag { return ' + value + '; } } return false; }')
        original = parse(source('true'))
        changed = parse(source('false'))

        def leaf(tree):
            body = tree['declarations'][0]['body']['statements']
            return body[0]['yes'][0]['yes'][0]['value']['value']
        self.assertIs(leaf(original), True)
        self.assertIs(leaf(changed), False)
        self.assertEqual(parse(source('true')), original)

    def test_mutating_one_response_cannot_change_a_later_native_check(self):
        source = 'module plain; pub run() -> Bool { return true; }'
        program = check(source)
        program.api()['functions']['run']['result'] = 'Forged'
        self.assertEqual(check(source).api()['functions']['run']['result'], 'Bool')


if __name__ == '__main__':
    unittest.main()
