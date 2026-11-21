"""Private worker controls with independently specified physical frames and exits."""
import re
import unittest

from surface.tests.fixtures.owned_product import FIELDS, SOURCE, checked, interface, product
from surface.tests.native import Diagnostic


class OwnedProductCore(unittest.TestCase):
    def test_private_workers_preserve_metadata_and_forward_terminal_status(self):
        report = product(checked())
        self.assertEqual(report['coreFields'], [['child', 'buffer<word>'], ['m0', 'word'], ['m1', 'word']])
        self.assertEqual(report['sourceSingletons'], [0, 0])
        text = report['core']
        self.assertTrue(text.startswith('private resource OwnedTrial child:buffer<word> m0:word m1:word'))
        headers = re.findall(r'^private proc (\w+) in (.*) ok (.*) err (.*)$', text, re.M)
        self.assertEqual(headers, [
            ('OwnedTrial_make', 'child:buffer<word> m0:word m1:word box?:OwnedTrial', 'm0 m1 box', 'child m0 m1'),
            ('OwnedTrial_unpack', 'box:OwnedTrial child?:buffer<word> r0?:word r1?:word', 'child r0 r1', 'box'),
            ('OwnedTrial_finish', 'box:OwnedTrial', '-', '-')])
        make, unpack, finish = text.split('private proc ')[1:]
        self.assertLess(make.index('set s1 m1'), make.index('pack box child s0 s1'))
        self.assertIn('unpack box child r0 r1', unpack)
        self.assertIn('call vector_drop<word> child -> done refused\ndone:\n  return ok\nrefused:\n  return err', finish)
        self.assertLess(finish.index('unpack box child r0 r1'), finish.index('call vector_drop<word> child'))
        self.assertEqual(text.count('\nend\n'), 3)
        self.assertNotIn('drop box', text)

    def test_zero_and_four_words_have_no_phantom_slots(self):
        for width in (0, 4):
            fields = [('data', 'Numbers'), *[(f'f{i}', 'Meta') for i in range(width)]]
            with self.subTest(width=width):
                report = product(checked(), fields)
                self.assertEqual(len(report['coreFields']), width + 1)
                self.assertEqual(report['core'].count('\n  set '), width)
                self.assertEqual(report['core'].count('\n  drop r'), width)
                self.assertNotRegex(report['core'], rf'\br{width}\b')

    def test_terminal_selection_uses_checked_formal_and_actual_target(self):
        data = interface()
        data['procedures'][0]['name'] = 'drop_alternative'
        program = checked(SOURCE.replace('vector_drop[word]', 'drop_alternative[word]'), data)
        report = product(program)
        self.assertEqual(report['terminalProcedure'], 'drop_alternative<word>')
        self.assertIn('call drop_alternative<word> child -> done refused', report['core'])

    def test_retained_borrowed_constrained_and_extra_output_ports_refuse(self):
        expected = {'retained': 'consume its owner', 'borrowed': 'consume its owner',
                    'extra-output': 'single buffer port'}
        for change, message in expected.items():
            data = interface()
            proc = data['procedures'][0]
            if change == 'retained':
                proc['formals'][0]['ok'] = True
            elif change == 'borrowed':
                proc['formals'][0]['loanFrom'] = 'root'
            else:
                proc['formals'].append(dict(name='out', ty={'kind': 'word'}, entry=False, ok=True, err=False))
            with self.subTest(change=change), self.assertRaisesRegex((Diagnostic, RuntimeError), message):
                product(checked(data=data))

    def test_word_key_bounds_discharge_instead_of_constraining(self):
        # fc7e54717 discharges unconditional properties of word actuals, so a
        # key bound over the word parameter no longer constrains the product;
        # the constrained-family refusal is the orderParams path.
        data = interface()
        data['procedures'][0]['keyParams'] = ['T']
        report = product(checked(data=data))
        self.assertEqual(report['terminalProcedure'], 'vector_drop<word>')
        data = interface()
        data['procedures'][0]['orderParams'] = ['T']
        with self.assertRaisesRegex((Diagnostic, RuntimeError), 'constrained'):
            product(checked(data=data))

    def test_names_and_width_cannot_inject_core_fragments(self):
        for name in ('Other', 'OwnedTrial\nproc forged'):
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'product name'):
                product(checked(), core_name=name)
        with self.assertRaisesRegex(RuntimeError, 'four'):
            product(checked(), [FIELDS[0], *[(f'f{i}', 'Meta') for i in range(5)]])


if __name__ == '__main__':
    unittest.main()
