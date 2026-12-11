"""One copyable nominal contract is shared by all callers of a private helper."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export, load, request


EXAMPLE = Path(__file__).resolve().parents[2] / 'spec/examples/private-value-returns.vive'


class PrivateValueSignatures(unittest.TestCase):
    def test_constructor_and_caller_supply_both_sides_of_a_helper(self):
        inferred = load(EXAMPLE)
        explicit = load(EXAMPLE, source=EXAMPLE.read_text()
                        .replace('pair(a b) =>', 'pair(a b:Digit) -> Pair =>')
                        .replace('choose(p) =>', 'choose(p:Pair) -> Result[Digit,Digit] =>'))
        for mode in ('inline', 'shared'):
            self.assertEqual(export(inferred, 'digit', calls=mode)[0],
                             export(explicit, 'digit', calls=mode)[0])
        for right, expected in [(8, 8), (0, 3)]:
            actual = request('run', **inferred.fields, entry='digit', inputs=[3, right])
            self.assertEqual(actual['observation'], {'status': 'ok', 'value': expected})

    def test_inferred_sum_evaluates_only_the_selected_record_payload(self):
        model = check('''module lazy_payload; pub domain N=0..9;
            record Box { value:N; } sum Choice { Missing, Have(Box) }
            pub run(flag:Bool,d:N) -> N => match select(flag,d) {
                Missing => 0; Have(x) => x.value;
            };
            select(flag d) -> Choice => pick(flag,d);
            pick(flag d) => if flag then Have(box(d)) else Missing();
            box(d) => Box(9/d);
        ''')
        for inputs, expected in [([False, 0], {'status': 'ok', 'value': 0}),
                                 ([True, 3], {'status': 'ok', 'value': 3}),
                                 ([True, 0], {'status': 'trap'})]:
            for mode in ('inline', 'shared'):
                actual = request('run', **model.fields, entry='run', inputs=inputs, calls=mode)
                self.assertEqual(actual['observation'], expected)

    def test_identical_layouts_do_not_unify_at_call_sites(self):
        with self.assertRaises(Diagnostic) as caught:
            check('''module nominal; pub domain N=0..9;
                record Point { x:N; } record Sample { x:N; }
                read(p) { return p.x; }
                pub run() -> N { return read(Point(1)) + read(Sample(2)); }
            ''')
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_inferred_outcome_cannot_hide_a_helper_with_its_own_tag(self):
        with self.assertRaises(Diagnostic) as caught:
            check('module collision; domain N=0..9; Ok(r:Result[N,N]) { return r; }')
        self.assertEqual(caught.exception.code, 'S_DUPLICATE')
