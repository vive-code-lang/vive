"""Compare counted collection placements with the original allocation histories."""
import json

from surface.tests.fixtures.packages import ROOT
from surface.tests.fixtures.word_resources import word_rows

HERE = ROOT / 'surface/tests/collections/counted'
BAG = (HERE.parent / 'typed/bag.vive').read_text()
POLICY = (HERE / 'policy.vive').read_text().replace('../typed/', '')
READER = (HERE / 'reader.vive').read_text().replace('../typed/', '')


def loop_form(policy, form):
    if form == 'while':
        return policy.replace('  for i in ..limit', '  i := 0\n  while i < limit').replace(
            '  return true', '    i += 1\n  return true')
    if form == 'captured':
        return policy.replace('  for i in ..limit', '  for i in ..limit\n    limit = 0')
    return policy


def stage(work, placement, form='count'):
    policy = loop_form(POLICY, form)
    bag, reader = BAG, READER
    if placement != 'imported':
        reader = reader.replace('import "policy.vive" as p\n', '')
        policy = policy.split('\n', 1)[1]
        if placement == 'defining':
            bag += '\n' + policy.replace('b.', '')
            reader = reader.replace('p.fill', 'b.fill')
        else:
            reader = reader.replace('p.fill', 'fill') + '\n' + policy.replace('pub fn fill', 'fn fill')
    if form == 'alias':
        reader = 'import "bag.vive" as other\n' + reader.replace('b.pop', 'other.pop')
    (work / 'bag.vive').write_text(bag)
    (work / 'policy.vive').write_text(policy)
    path = work / 'reader.vive'
    path.write_text(reader)
    return path


def replay(test, path, suite):
    packet = json.loads((HERE / suite / 'CASES.json').read_text())
    for row, ref, native in word_rows(path, packet['runtime'], 'observe'):
        with test.subTest(case=row['id']):
            test.assertEqual(ref, row['reference'])
            expected = row['native']
            test.assertEqual({k: native[k] for k in expected}, expected)
            test.assertEqual(native['raw_words'], expected['words'] or packet['output_sentinel'])
