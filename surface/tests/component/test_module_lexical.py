"""Bare contextual tags cannot capture another module's scalar declarations."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, export, load
from surface.tools.native_frontend import request


HERE = Path(__file__).resolve().parents[1]/'modules/lexical'


class ModuleLexical(unittest.TestCase):
    def test_sum_declaration_and_value_names(self):
        source = """module counts;
domain N = 0..10;
record Counts { sum:N; }
sum Change { Keep, Add(N) }
sum(row:Counts, delta:Change) -> N {
    return match delta { Keep => row.sum; Add(x) => row.sum + x; };
}
pub report(n:N) -> N {
    sum := sum(Counts(4), Add(n));
    return sum;
}
"""
        result = request('run', path='<source>', source=source, entry='report', inputs=[3])
        self.assertEqual(result['observation']['value'], 7)

    def test_field_named_sum_does_not_select_value_records(self):
        source = """module counts;
record Count { value:word; }
record Stats { sum:Count; }
pub fn report(n:word) -> result:word {
    row := Stats(Count(n));
    unpack(row, item);
    unpack(item, result);
}
"""
        result = request('run', path='<source>', source=source, entry='report', inputs=[9])
        self.assertEqual(result['observation']['value'], 9)

    def test_value_functions_can_construct_records_with_builtin_fields(self):
        source = """module counters;
pub record Count { value:word; active:bool; }
pub make(n:u8)->Count => Count(word(n), n > 0);
pub report(n:u8)->word {
    count := make(n);
    if count.active { return count.value; }
    return 1;
}
"""
        for n, expected in ((9, 9), (0, 1)):
            result = request('run', path='<source>', source=source, entry='report', inputs=[n])
            self.assertEqual(result['observation']['value'], expected)

    def test_grouped_fields_keep_distinct_positions_and_sites(self):
        source = """module edges;
pub record Edge { lo hi:u8; active:bool; }
pub width(e:Edge)->i16 {
    if e.active { return i16(e.hi) - i16(e.lo); }
    return 0;
}
pub run(x y:u8)->i16 => width(Edge(x, y, true));
"""
        grouped = check(source)
        expanded = check(source.replace('lo hi:u8;', 'lo:u8; hi:u8;'))
        self.assertEqual(grouped.api('width'), expanded.api('width'))
        result = request('run', **grouped.fields, entry='run', inputs=[255, 1])
        self.assertEqual(result['observation']['value'], -254)
        for fields in ('hi hi:u8;', 'lo hi:u8; mid hi:u8;'):
            text = source.replace('lo hi:u8;', fields)
            with self.assertRaises(Diagnostic) as caught:
                check(text)
            self.assertEqual(caught.exception.code, 'S_DUPLICATE')
            self.assertEqual(caught.exception.token.column, text.splitlines()[1].rindex('hi') + 1)

    def test_nested_record_and_sum_payloads_select_value_fields(self):
        cases = (
            ('pub domain N = 0..7; pub record Box { num:Num; mark:N; } '
             'pub peek(b:Box)->u8 => b.num.n;', 't.Box(t.Num(n),0)'),
            ('pub sum Choice { Empty, Selected(Num) } '
             'pub peek(c:Choice)->u8 => match c { Empty => 0; Selected(x) => x.n; };',
             'Selected(t.Num(n))'),
        )
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for declarations, argument in cases:
                (root/'types.vive').write_text('module types; pub record Num { n:u8; } ' + declarations)
                (root/'app.vive').write_text('module app; import types as t; '
                    f'pub run(n:u8)->u8 => t.peek({argument});')
                result = request('run', path=str(root/'app.vive'), entry='run', inputs=[255])
                self.assertEqual(result['observation']['value'], 255)

    def test_mixed_file_keeps_independent_value_and_place_records(self):
        path = HERE.parents[2] / 'spec/examples/mixed-records.vive'
        sample = {'point': {'x': 255, 'y': 1}, 'valid': True}
        toggled = request('run', path=str(path), entry='toggle', inputs=[sample])
        self.assertEqual(toggled['observation']['value'], dict(sample, valid=False))
        count = request('run', path=str(path), entry='count', inputs=[513])
        self.assertEqual(count['observation']['value'], 513)

    def test_nominal_field_in_a_data_only_import(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root/'data.vive').write_text("""module data;
pub domain Channel = u8;
pub record Sample { channel:Channel; reading:u16; }
""")
            path = root/'app.vive'
            path.write_text("""module app;
import data as d;
pub sample(n:u16) -> d.Sample => d.Sample(3, n);
""")
            result = request('run', path=str(path), entry='sample', inputs=[513])
            self.assertEqual(result['observation']['value'], {'channel':3, 'reading':513})

    def test_unrelated_helpers_preserve_a_physical_record_import(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root/'app.vive').write_text("""module app;
import types as t;
pub fn read(n:word) -> out:word {
    let c:t.Count = t.Count(n);
    unpack(c, out);
}
""")
            mode = 'pub sum Mode { Count(Bool), Idle } '
            (root/'modes.vive').write_text('module modes; ' + mode)
            record = 'pub record Count { value:word; } '
            imported = 'import modes as m; ' + record
            for body in (record, record + 'pub ready() -> Bool { return true; }',
                         record + mode + 'pub mode()->Mode { return Count(true); }',
                         imported + 'pub mode()->m.Mode { return Count(true); }',
                         imported + 'pub mode()->m.Mode { x:m.Mode := Count(true); return x; }',
                         record + 'pub domain word = 0..3;',
                         record + 'pub domain mark = 0..9; pub record Page { mark(value):Count; n:word; }',
                         record + 'domain N = 0..1; record Mark { flag:N; } '
                         'pub ready() -> Bool { m := Mark(1); return m.flag == 1; }'):
                (root/'types.vive').write_text('module types; ' + body)
                result = request('run', path=str(root/'app.vive'), entry='read', inputs=[9])
                self.assertEqual(result['observation']['value'], 9)

            # A fresh binding needs the value record even when a tag shares its name.
            for body in (record + mode, imported):
                (root/'types.vive').write_text('module types; ' + body +
                    'pub read(n:word)->word { c := Count(n); return c.value; }')
                result = request('run', path=str(root/'types.vive'), entry='read', inputs=[9])
                self.assertEqual(result['observation']['value'], 9)

    def test_public_primitive_product_supports_both_import_roles(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            path = root/'client.vive'
            body = 'module types; pub record Count { value:word; } '
            pair = 'pub record Pair { lo hi:u8; } pub pair(p:Pair)->Pair => p; '
            for extra in ('', 'pub sum Holder { SomeCount(Count), Empty }',
                          pair, pair + 'pub fn copy(n:word)->out:word { out=n; }'):
                (root/'types.vive').write_text(body + extra)
                for reader in ('pub read(n:word)->word { c := t.Count(n); return c.value; }',
                               'pub fn read(n:word)->out:word { let c:t.Count=t.Count(n); unpack(c,out); }'):
                    path.write_text('module client; import types as t; ' + reader)
                    result = request('run', path=str(path), entry='read', inputs=[513])
                    self.assertEqual(result['observation']['value'], 513)

    def test_data_import_keeps_transitive_place_calls(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root/'inner.vive').write_text('module inner; pub fn copy(n:word) -> out:word { out=n; }')
            (root/'data.vive').write_text('module data; import inner as i; pub domain Tag=u8; '
                'pub read(n:word) -> word => i.copy(n);')
            limits = root/'limits.vive'
            limits.write_text('module limits; pub domain Limit = u16;')
            (root/'modes.vive').write_text('module modes; import limits as l; import data as d; '
                'pub sum Mode { Count(d.Tag), Timed(l.Limit) }')
            path = root/'app.vive'
            frame = 'module app; import modes as m; pub fn echo(n:word) -> out:word { out=n; }'
            path.write_text(frame + ' pub start() -> m.Mode => Count(7);')
            result = request('run', path=str(path), entry='start', inputs=[])
            self.assertEqual(result['observation']['value'], {'tag':'Count', 'payload':[7]})
            # The intermediate namespace checks its types even with a place-only client.
            path.write_text(frame)
            limits.write_text('module limits; pub sum Limit { Invalid(Missing) }')
            with self.assertRaises(Diagnostic) as caught:
                request('run', path=str(path), entry='echo', inputs=[9])
            self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_dependency_scalar_names_remain_lexical(self):
        for root in ('entry.vive','clean.vive'):
            checked=load(HERE/root)
            for name in ('next','wrapped','bound','assigned','inferred_scalar'):
                self.assertEqual(set(checked.functions['units.'+name]['calls']),{'units.Ok'})
            self.assertEqual(set(checked.functions['units.later']['calls']),{'units.Err'})
            self.assertEqual(set(checked.functions['units.through']['calls']),{'units.accept','units.Ok'})
            self.assertEqual(set(checked.functions['units.failed']['calls']),set())
            self.assertEqual(set(checked.functions['domaincase.wrapped']['calls']),set())
            self.assertEqual(set(checked.functions['qualified']['calls']),{'exposed.Ok'})
            self.assertEqual(set(checked.functions['qualified_err']['calls']),{'exposed.Err'})

    def test_unrelated_root_helpers_do_not_change_lowered_behavior(self):
        for strategy in ('inline','shared'):
            codes=[]
            for root in ('entry.vive','clean.vive'):
                checked=load(HERE/root)
                code,_=export(checked, 'wrapped', calls=strategy)
                codes.append(code)
            self.assertEqual(codes[0],codes[1])

    def test_missing_local_and_qualified_scalar_calls_do_not_become_constructors(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']),tempfile.TemporaryDirectory() as directory:
                root=Path(directory)
                for path in HERE.glob('*.vive'):shutil.copy(path,root/path.name)
                (root/'entry.vive').write_text(case['source'])
                for path,text in case['files'].items():(root/path).write_text(text)
                with self.assertRaises(Diagnostic) as caught:load(root/'entry.vive')
                self.assertEqual(caught.exception.code,case['diagnostic'])
                self.assertEqual(caught.exception.token.source,case['origin'])


if __name__=='__main__':unittest.main()
