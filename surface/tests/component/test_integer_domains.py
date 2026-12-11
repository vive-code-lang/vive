import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from surface.tests.native import Diagnostic, check, export, load, request


class IntegerDomains(unittest.TestCase):
    def test_one_integer_declares_a_singleton(self):
        source = "module sentinel; pub domain Missing = -1; pub miss()->Missing { return -1; }"
        self.assertEqual(check(source).api("miss")["domains"], {"Missing": [-1, -1]})
        with self.assertRaises(Diagnostic) as error:
            check(source.replace("return -1", "return 0"))
        self.assertEqual(error.exception.code, "S_CONSTANT")

    def test_checked_conversion_keeps_the_same_api_and_core(self):
        source = """module bounds;
pub domain Offset = i16;
pub domain Size = word;
pub length(n:Offset)->Size { return Size(n); }
"""
        explicit = source.replace("i16", "-32768..32767").replace("word", "0..18446744073709551615")
        short, long = check(source), check(explicit)
        self.assertEqual(short.api("length"), long.api("length"))
        self.assertEqual(export(short, "length")[0], export(long, "length")[0])

    def test_equal_intervals_still_need_a_conversion(self):
        with self.assertRaises(Diagnostic) as error:
            check("module pair; domain Key = word; domain Index = u64; pub f(k:Key)->Index { return k; }")
        self.assertEqual(error.exception.code, "S_TYPE")

    def test_restricted_domain_uses_the_exact_lower_limit(self):
        source = "module limits; pub domain Below = i64.min..-1; pub low()->Below => Below.min;"
        program = check(source)
        result = request("run", **program.fields, entry="low", inputs=[])
        self.assertEqual(int(result["observation"]["value"]), -(2**63))
        with self.assertRaises(Diagnostic) as error:
            check(source.replace("..-1", "..word.max"))
        self.assertEqual(error.exception.code, "S_UNSUPPORTED")

    def test_signed_bounds_fold_in_the_destination_domain(self):
        source = """module bounds;
pub domain Delta = i16;
pub width()->Delta { return Delta(i8.max) - i8.min; }
"""
        self.assertEqual(export(check(source), "width")[0],
                         export(check(source.replace("Delta(i8.max) - i8.min", "255")), "width")[0])
        with self.assertRaises(Diagnostic) as error:
            check("module narrow; pub f()->u8 { return u16.max; }")
        self.assertEqual(error.exception.code, "S_CONSTANT")

    def test_bound_supplies_an_unconstrained_comparison_domain(self):
        program = check("module equal; pub f()->Bool { return word.max == 18446744073709551615; }")
        self.assertEqual(request("run", **program.fields, entry="f", inputs=[])["observation"],
                         {"status": "ok", "value": True})

    def test_imported_bound_and_shadowing_record_path(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)
            (path / "limits.vive").write_text("module limits; pub domain N = 0..9;")
            source = """module client;
import limits as p;
record Value { max:p.N; }
record Box { N:Value; }
pub remaining(n:p.N)->p.N {
    top := p.N.max;
    p := Box(Value(n));
    return top - p.N.max;
}
"""
            program = load(path / "client.vive", source=source)
            result = request("run", **program.fields, entry="remaining", inputs=[4])
            self.assertEqual(result["observation"], {"status": "ok", "value": 5})

    def test_binder_shadows_builtin_and_uses_each_callers_interval(self):
        program = check("""module limits;
pub domain Small = 2..7;
pub domain Negative = -9..-2;
pub last[Word](x:Word)->Bool => x == Word.max;
pub small(x:Small)->Bool => last(x);
pub negative(x:Negative)->Bool => last(x);
""")
        for entry, end in (("small", 7), ("negative", -2)):
            for x in (end - 1, end):
                result = request("run", **program.fields, entry=entry, inputs=[x])
                self.assertEqual(result["observation"], {"status": "ok", "value": x == end})
