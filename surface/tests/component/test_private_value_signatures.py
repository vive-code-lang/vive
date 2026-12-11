"""All callers of a private helper share one nominal contract."""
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

    def test_typed_edit_and_view_preserve_mutation_and_trap(self):
        model = check('''module typed_access; pub domain Digit=0..9;
            second(view data:bytes) => data[1];
            put(edit data:bytes,n) { data[0] = n; return second(data); }
            pub run(edit data:bytes,n:Digit) -> Digit => put(data,n);
        ''', source_profile='readonly-bytes')
        for mode in ('inline', 'shared'):
            for data, expected in [('hex:0802', {'status': 'ok', 'value': 2, 'mutableBytes': [[3, 2]]}),
                                   ('hex:08', {'status': 'trap', 'mutableBytes': [[3]]}),
                                   ('hex:08ff', {'status': 'trap', 'mutableBytes': [[3, 255]]})]:
                actual = request('run', **model.fields, entry='run', inputs=[data, 3], calls=mode)
                self.assertEqual(actual['observation'], expected)

    def test_untyped_view_refuses_a_byte_descriptor(self):
        with self.assertRaises(Diagnostic) as caught:
            check('''module borrowed;
                head(view data) => u8(data[0]);
                pub read(view data:bytes) -> u8 => head(data);
            ''', source_profile='readonly-bytes')
        self.assertEqual(caught.exception.code, 'S_INFERENCE')

    def test_inferred_result_keeps_the_duty_to_consume_a_taken_owner(self):
        source = '''module taking; import std.vector as v;
            consume(take xs:v.Vector) { gone := v.release(xs); return true; }
            pub run() -> Bool {
                match v.init(1) { Ok(xs) => { return consume(xs); } Err(_) => { return false; } }
            }
        '''
        model = check(source)
        self.assertEqual(request('run', **model.fields, entry='run', inputs=[])['observation'],
                         {'status': 'ok', 'value': True})
        with self.assertRaises(Diagnostic) as caught:
            check(source.replace('gone := v.release(xs);', ''))
        self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_grouped_views_share_a_mode_and_infer_distinct_resources(self):
        source = '''module capacities; import std.vector as v; import std.deque as d;
            record Counts { n:v.Count; m:d.Count; }
            query(view vec queue) {
                Ok(n) := v.capacity(vec) else { return Counts(0,0); }
                Ok(m) := d.capacity(queue) else { return Counts(0,0); }
                return Counts(n,m);
            }
            pub run(view xs:v.Vector, view ys:d.Deque) -> v.Count => query(xs,ys).n;
        '''
        query = check(source).functions['query']
        self.assertEqual(query['parameters'], [['vec', 'std.vector.Vector'], ['queue', 'std.deque.Deque']])
        with self.assertRaises(Diagnostic) as caught:
            check(source.replace('query(xs,ys)', 'query(ys,xs)'))
        self.assertEqual(caught.exception.code, 'S_TYPE')
        self.assertNotIn('conversion', caught.exception.message)

    def test_caller_selects_a_returned_tag_in_either_declaration_order(self):
        prefix = '''module choose; import std.vector as v;
            pub sum Choice { Fresh(v.Count), Empty }
            Fresh(n:v.Count) -> Result[v.Vector,v.Refused] => v.init(n);
        '''
        caller = 'pub run(n:v.Count) -> Choice => relay(n);'
        for expr in ['Fresh(n)', 'if n==0 then Empty() else Fresh(n)']:
            helper = f'relay(n) => {expr};'
            for decls in [(caller, helper), (helper, caller)]:
                model = check(prefix + '\n'.join(decls))
                actual = request('run', **model.fields, entry='run', inputs=[3])
                self.assertEqual(actual['observation'],
                                 {'status': 'ok', 'value': {'tag': 'Fresh', 'payload': [3]}})

    def test_qualified_sum_supplies_an_inferred_return_and_keeps_its_identity(self):
        source = '''module choose; pub domain N=0..9;
            sum Light { Hit(N) } sum Dark { Hit(N) }
            Hit(n:N) -> N => 0;
            pub run(n:N) -> N => match relay(n) { Hit(x) => x; };
            relay(n) => Dark.Hit(n);
        '''
        model = check(source)
        self.assertEqual(request('run', **model.fields, entry='run', inputs=[7])['observation'],
                         {'status': 'ok', 'value': 7})
        with self.assertRaises(Diagnostic) as caught:
            check(source.replace('relay(n) => Dark', 'relay(n) -> Light => Dark'))
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_imported_sum_constructor_needs_no_expected_result(self):
        model = check('''module pick; import std.vector as v;
            choose(n) => v.Search.Found(n);
            pub run(n:v.Count) -> v.Count => match choose(n) {
                Found(x) => x; Missing => 0; ReadRefused => 1;
            };
        ''')
        self.assertEqual(request('run', **model.fields, entry='run', inputs=[5])['observation'],
                         {'status': 'ok', 'value': 5})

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
