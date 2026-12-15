import unittest

from scripts.check_cpu_reports import review


class CpuReports(unittest.TestCase):
    def setUp(self):
        self.manifest = dict(edition='draft', contract_revision=3, core_reviewed_commit='b' * 40,
                             cpu_conformance=[dict(id='one', path='one.py'),
                                              dict(id='two', path='test/two.py', unittest=True)])
        self.report = dict(edition='draft', contract_revision=3, reviewed_core_revision='b' * 40,
                           git_base='a' * 40, platform='macOS-15.8.3-arm64-arm-64bit', passed=True,
                           toolchains=dict(lean='Lean 4', cc='Clang 18', rust='rustc 1.98'),
                           cases=[dict(id='one', command=['/bin/python3', 'one.py'], status=0, stdout='', stderr=''),
                                  dict(id='two', command=['python', '-m', 'unittest', 'test.two'],
                                       status=0, stdout='', stderr='')])

    def check(self):
        return review(self.report, 'macosx_15_0_arm64', 'a' * 40, self.manifest)

    def test_observe_signal_even_when_no_stderr(self):
        self.assertEqual(self.check()['failed'], {})
        self.report['cases'][0]['status'] = -9
        with self.assertRaisesRegex(ValueError, 'contradicts'):
            self.check()
        self.report['passed'] = False
        self.assertEqual(self.check()['failed'], {'one': -9})

    def test_wrong_host_or_contract_cannot_qualify(self):
        for key, value in [('platform', 'Linux-6.1-arm64'), ('platform', 'macOS-15-x86_64'),
                           ('git_base', 'd' * 40), ('contract_revision', 3.0), ('edition', 'previous')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                review(dict(self.report, **{key: value}), 'macosx_15_0_arm64', 'a' * 40, self.manifest)

    def test_duplicate_case_wrong_entry_and_boolean_exit(self):
        one, two = self.report['cases']
        for last in [one, dict(two, command=one['command']), dict(two, status=False)]:
            with self.subTest(last=last), self.assertRaises(ValueError):
                review(dict(self.report, cases=[one, last]), 'macosx_15_0_arm64', 'a' * 40, self.manifest)
