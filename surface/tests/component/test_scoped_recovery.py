"""Surface admission and authored custody at the recovery sites of three edits."""
from pathlib import Path

from surface.tests.component.test_scope_origins import _SourceFixture
from surface.tests.native import export, load, request


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/context/scoped-recovery'
SEEDS = ROOT / 'surface/tests/context/scope-origins'
EDITIONS = (
    (SEEDS / 'before.vive', PACKET / 'candidate-main.vive', 'worker'),
    (SEEDS / 'after.vive', PACKET / 'candidate-wrapper9.vive', 'worker'),
    (SEEDS / 'shadow.vive', PACKET / 'candidate-shadow.vive', 'run'),
)


class ScopedRecoveryPrerequisites(_SourceFixture):
    def test_edits_preserve_the_public_contract_and_both_lowering_modes(self):
        for seed, candidate, _ in EDITIONS:
            original = load(seed, self.library())
            recovery = load(candidate, self.library())
            self.assertEqual(original.api(), recovery.api())
            for path, program in ((seed, original), (candidate, recovery)):
                overlay = load(path, self.library(), source=path.read_text())
                for name in program.api()['functions']:
                    for calls in ('inline', 'shared'):
                        with self.subTest(source=path.name, entry=name, calls=calls):
                            core, mappings = export(program, name, calls=calls)
                            self.assertTrue(core)
                            self.assertTrue(mappings)
                            self.assertEqual((core, mappings), export(overlay, name, calls=calls))

    def test_consuming_recovery_match_changes_the_owner_before_both_returns(self):
        for _, candidate, name in EDITIONS:
            with self.subTest(source=candidate.name):
                program = load(candidate, self.library())
                report = request('authoring-sites', **program.fields)
                source = candidate.read_text().splitlines()
                def at(text):
                    line, = [i for i, value in enumerate(source, 1) if text in value]
                    site, = [row for row in report['statements'] if row['function']['name'] == name
                             and row['head_span'][0] == line]
                    return site
                match = at('match close_reader(h)')
                self.assertEqual([duty['name'] for duty in match['live']], ['h'])
                for text in ('return Ok(0);', 'return Err(c);'):
                    returned = at(text)
                    self.assertEqual(returned['kind'], 'return')
                    self.assertEqual(returned['live'], [])
                    self.assertEqual(returned['trap_duty'], [])
