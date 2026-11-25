"""Acquisitions of one Surface role must agree on the checked Core carrier."""
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from surface.tests.native import Diagnostic, Provider, load


ROOT = Path(__file__).resolve().parents[3]
TOOLS = ROOT / 'core/.lake/build/bin'
PRODUCERS = '''
namespace

private record AlternateDequeIter<T> anchored Deque<T> front:word cap:word left:word

fn deque_alternate_iter<T>(edit deq:ref<Deque<T>>) -> alt:AlternateDequeIter<T>@deq
  front = 0
  cap = 0
  left = 0
  pack alt front cap left

fn bare_iter(edit deq:ref<Deque<word>>) -> iter:DequeIter<word>@deq
  front = 0
  cap = 0
  left = 0
  pack iter front cap left
'''
SOURCE = '''module client;
pub domain Done=0..0;
pub resource Deque using release;
pub resource Iter;
pub release(take deq:Deque)->Result[Done,Done] = deque_drop[word];
{acquisitions}pub run()->Done {{ return Done(0); }}
'''
ACQUIRE = 'pub {name}(view deq:Deque)->Result[Iter,Done] = {target}[word];\n'


class AnchoredProviderCarriers(unittest.TestCase):
    def test_checked_producers_for_one_role_share_the_exact_carrier(self):
        with TemporaryDirectory(prefix='vive-anchored-carriers-') as temporary:
            root = Path(temporary)
            stdlib = root / 'std'
            shutil.copytree(ROOT / 'core/std', stdlib)
            source = stdlib / 'owned_deque.vive'
            source.write_text(source.read_text() + '\n' + PRODUCERS)
            admission = subprocess.run([TOOLS / 'vive', 'check', source],
                                       capture_output=True, text=True, timeout=30)
            self.assertEqual(admission.returncode, 0, admission.stdout + admission.stderr)
            snapshot = subprocess.run([TOOLS / 'declarations', '--snapshot', source],
                                      capture_output=True, text=True, timeout=30)
            self.assertEqual(snapshot.returncode, 0, snapshot.stdout + snapshot.stderr)
            provider = Provider.for_source(source, json.loads(snapshot.stdout)['interface'],
                                           output_directory=root)
            first = ACQUIRE.format(name='first', target='deque_iter')
            same = ACQUIRE.format(name='other', target='deque_iter')
            alternative = ACQUIRE.format(name='other', target='deque_alternate_iter')
            client = root / 'client.vive'
            explicit = 'concrete(view deq:Deque)->Result[Iter,Done] = bare_iter;\n'
            for label, acquisitions in (('same carrier', first + same),
                                        ('alternate by itself', alternative),
                                        ('explicit nongeneric target', first + explicit)):
                with self.subTest(label=label):
                    client.write_text(SOURCE.format(acquisitions=acquisitions))
                    self.assertIn('run', load(client, provider).api()['functions'])

            client.write_text(SOURCE.format(acquisitions=first + alternative))
            with self.assertRaises(Diagnostic) as caught:
                load(client, provider)
            self.assertEqual(caught.exception.code, 'S_LIBRARY')
            self.assertIn('anchored role producers must share one exact Core carrier',
                          caught.exception.message)
            self.assertEqual(caught.exception.token.source, client.name)
            self.assertEqual(caught.exception.token.line, 7)

            bare = 'bare_iter(view deq:Deque)->Result[Iter,Done];\n'
            client.write_text(SOURCE.format(acquisitions=first + bare))
            with self.assertRaises(Diagnostic) as caught:
                load(client, provider)
            self.assertEqual(caught.exception.code, 'S_LIBRARY')
            self.assertIn('anchored producers require an explicit provider target',
                          caught.exception.message)
            self.assertEqual(caught.exception.token.source, client.name)
            self.assertEqual(caught.exception.token.line, 7)
