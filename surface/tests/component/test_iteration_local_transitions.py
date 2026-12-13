"""An iteration transfers its owner to the selected arm of the actual producer."""
from importlib import import_module
import re
import unittest

from surface.tests.fixtures.iteration_cleanup import (
    OWNERS, ROOT, cases, check_histories, forms, reader_actors, reader_controls,
)
from surface.tools.native_frontend import Diagnostic, request

PACKET = OWNERS.with_name('iteration-local-transitions')
SOURCE = PACKET / 'reader.vive'
READER = SOURCE.read_text()
recipe = import_module('surface.tests.resources.iteration-local-transitions.sources')
faults = import_module('surface.tests.resources.iteration-local-transitions.fault_reference')
split = import_module('surface.tests.resources.iteration-local-transitions.split_discriminator')


def histories():
    actors = reader_actors()
    suite = cases(PACKET)
    for row in suite['rows'] + suite['required_before_promotion_fault_profiles']:
        if 'requested_fault' in row:
            stimulus = row['requested_fault']
            kind = 2 if 'read_error_at_index' in stimulus else 1
            script = dict(open_error_at=4, read_error_at=stimulus.get('read_error_at_index', 4), close_error_at=4)
            actor = row['expected']['actor']
        else:
            kind, script = 0, row['script']
            if 'actor_literal' in row:
                actor = row['actor_literal']
            else:
                actor = actors[row.get('actor_ref', row.get('actor_new_ref'))]
        provider = faults.source(recipe, script, kind, repo=ROOT) + split.SPLIT_PROC
        provider = re.sub(r'^(resource |sealed variant |proc )', r'pub \1', provider, flags=re.M)
        yield row, actor, [*reader_controls(script), kind], provider


def replay(test, programs, rows):
    check_histories(test, programs, rows, source=PACKET, host=PACKET / 'host.c',
                    actor=PACKET / 'actor-fault.c', trusted=OWNERS)


class IterationLocalTransitions(unittest.TestCase):
    def test_stored_transfer_and_taking_relay_select_the_same_owner(self):
        direct = READER.replace('selected := step(move h,kind)?', 'invoke p.iteration_step h kind selected ?')
        replay(self, [('direct', direct), *forms(READER, 3)], list(histories()))

    def test_old_and_selected_owners_cannot_be_interchanged(self):
        end = '''End(next) =>
          match settle(move next)?
            Err(code) => return Err(code)
            Ok(_) => break'''
        for before, after, reason in [
            ('updated:Total :=', 'invoke p.iteration_read(h,again) either\n          updated:Total :=',
             "'h' is not definitely live"),
            (end, 'End(next) => break', "'next' must be vacant"),
            (end, 'End(_) => break', "'Reader' has no implicit disposer"),
            ('step(move h,kind)', 'step(h,kind)', "move h"),
            ('step(move h,kind)', 'step(edit h,kind)', "move h"),
            ('Data(next,value)', 'Data(value,next)', 'expected Reader, found word'),
        ]:
            with self.subTest(after=after), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=SOURCE, source=READER.replace(before, after))

    def test_same_result_type_does_not_choose_the_producer(self):
        adapters = '''
variant Step = Data reader:Reader value:word | End reader:Reader | Fault reader:Reader code:word

fn split(take owner:Reader, kind:word):Step
  if try invoke p.iteration_split(owner,kind,data)
    return Data(move owner,data)
  return Fault(move owner,data)

fn stored(take owner:Reader, kind:word):Step
  match step(move owner,kind)?
    Data(next,value) => return Data(move next,value)
    End(next) => return End(move next)
    Fault(next,code) => return Fault(move next,code)
'''
        rows = {row['id']: (row, actor, controls, model) for row, actor, controls, model in histories()}
        # Only the stored producer maps the second successful read to End.
        for producer, case in [('stored', 'End-second'), ('split', 'Data-three')]:
            source = READER.replace('selected := step', 'selected := ' + producer) + adapters
            row, actor, controls, model = rows[case]
            row = dict(row, inputs=[3, 1])
            replay(self, [(producer, source)], [(row, actor, controls, model)])


if __name__ == '__main__':
    unittest.main()
