"""Only the selected arm may run or trap while the caller holds leases."""
import json
import unittest

from surface.tests.fixtures.lease_snapshots import COMMON, RESOURCES, VISIT, check, replay_rows

HELPERS = """domain Tiny = 0..=0
fn safe(value:Positive, trip:bool):Positive
  bad:word := if trip then 1 else 0
  checked := Tiny(bad)
  return value
fn pair(left right:Positive, trip:bool):Pair => Pair(left,safe(right,trip)?)
fn relay(left right:Positive, trip:bool):Pair => pair(left,right,trip)?
fn project(gate:Gate,mode:Mode):Positive
  return match try leases.probe(gate)
    ok(_) => relay(2,9,mode == 1)?.left
    err(_) => relay(7,3,mode == 2)?.right
"""
RECORD = """fn compute(gate:Gate,mode:Mode):Score
  picked:Pair := match try leases.probe(gate)
    ok(_) => relay(2,9,mode == 1)?
    err(_) => relay(7,3,mode == 2)?
  return number(picked)? + Score(project(gate,mode)?)
"""
NAMED = """variant Choice = Have value:Pair | Short code:Positive derive copy forget
fn choose(value:Positive, short trip:bool):Choice
  if !short
    return Choice.Have(relay(value,9,trip)?)
  return Choice.Short(safe(value,trip)?)
fn compute(gate:Gate,mode:Mode):Score
  picked:Choice := match try leases.probe(gate)
    ok(_) => choose(2,false,mode == 1)?
    err(_) => choose(7,true,mode == 2)?
  total:Score := match picked
    Have(p) => number(p)?
    Short(code) => Score(code)*10 + 3
  return total + Score(project(gate,mode)?)
"""
PROJECTION = """fn compute(gate:Gate,mode:Mode):Score => Score(project(gate,mode)?)
pub fn run_projection(gate:Gate,mode:Mode):Answer => visit(1,gate,mode,true)?
"""


class PureAggregateHelpers(unittest.TestCase):
    def test_guarded_returns_and_projection_cleanup(self):
        sources = {'record': RECORD, 'named': NAMED}
        rows = json.loads((RESOURCES / 'pure-aggregate-helpers/CASES.json').read_text())['rows']
        for shape, body in sources.items():
            picked = [r for r in rows if r['shape'] == shape and r['entry'] != 'run_projection']
            replay_rows(COMMON + HELPERS + body + VISIT, ['run_plain', 'run_keep'], picked)
        projections = [r for r in rows if r['entry'] == 'run_projection']
        replay_rows(COMMON + HELPERS + PROJECTION + VISIT, ['run_plain', 'run_projection'], projections)

    def test_identical_fields_do_not_unify_nominal_results(self):
        body = COMMON + HELPERS + RECORD + VISIT
        twin = 'record Twin left right:Positive derive copy forget\n'
        changed = body.replace('fn relay', twin + 'fn relay')
        result = check(changed.replace('=> pair(left,right,trip)?', '=> Twin(left,right)'))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Pair', result.stderr)
        self.assertIn('Twin', result.stderr)


if __name__ == '__main__':
    unittest.main()
