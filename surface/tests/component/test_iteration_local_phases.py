"""Consume each generation using the terminal of its actual selected phase."""
from importlib import import_module
import re
import unittest

from surface.tests.fixtures.iteration_cleanup import OWNERS, cases, check_histories, forms
from surface.tools.native_frontend import Diagnostic, request

PACKET = OWNERS.with_name('iteration-local-phases')
SOURCE = PACKET / 'writer.vive'
WRITER = SOURCE.read_text()
model = import_module('surface.tests.resources.iteration-local-phases.reference')


def histories():
    for row in cases(PACKET)['rows']:
        script, expected = row['script'], row['expected']
        actor = {key: expected[key] for key in ('events', 'instances')}
        # This packet records the raw caller storage even on refusal.
        result = dict(ok=expected['ok'], raw_words=expected['words'], elements_held=0,
                      words=expected['words'] if expected['ok'] else [])
        provider = re.sub(r'^(resource |sealed variant |proc (?!raw_))', r'pub \1', model.source(script), flags=re.M)
        yield dict(row, expected=result), actor, [model.SCRIPTS[script['second']]], provider


class IterationLocalPhases(unittest.TestCase):
    def test_selected_writer_phase_controls_settlement_on_every_path(self):
        check_histories(self, forms(WRITER, 2), list(histories()), source=PACKET,
                        host=PACKET / 'host.c', actor=PACKET / 'actor.c', trusted=PACKET)

    def test_each_transfer_invalidates_exactly_the_consumed_owner(self):
        flush = 'invoke p.flush_outcome dirty selected ?'
        unknown = WRITER[WRITER.index('NoReceipt(next,cause)'):WRITER.index('      else\n        settled :=')]
        for before, after, reason in [
            (flush, 'invoke p.close_clean(clean,again) either\n        ' + flush,
             "'clean' is not definitely live"),
            (flush, flush + '\n        invoke p.discard_dirty(dirty,again) either',
             "'dirty' is not definitely live"),
            ('p.release_unknown', 'p.discard_dirty', "'next': expected Dirty, found Uncertain"),
            (unknown, 'NoReceipt(next,cause) => break\n', "'next' must be vacant"),
            ('close(move clean)', 'close(clean)', 'move clean'),
            (flush, flush + '\n        if try invoke p.open_writer(i,another,extra)\n          unused := 0',
             "different ownership states for 'another'"),
        ]:
            with self.subTest(after=after), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=SOURCE, source=WRITER.replace(before, after))

    def test_a_refusal_handler_cannot_abandon_an_owner_returned_by_cleanup(self):
        text = WRITER + '''
fn begin(take owner:Clean) -> next:Dirty ! code:word
  a:word := 17
  b:word := 33
  if try invoke p.queue(owner,a,b,next,code)
    return move next
  invoke p.close_clean(owner,ignored) either
  fail code
'''
        original = 'on fail invoke p.close_clean(clean,ignored) either'
        settled = '''on fail
        if try invoke begin(clean,pending,code)
          invoke p.discard_dirty(pending,unused) either
        fail'''
        request('check', path=SOURCE, source=text.replace(original, settled))
        abandoned = 'on fail invoke begin(clean,pending,code) either'
        with self.assertRaisesRegex(Diagnostic, "different ownership states for 'pending'"):
            request('check', path=SOURCE, source=text.replace(original, abandoned))


if __name__ == '__main__':
    unittest.main()
