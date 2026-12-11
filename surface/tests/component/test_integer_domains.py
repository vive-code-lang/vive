import unittest

from surface.tests.native import Diagnostic, check, export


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
