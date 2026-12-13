import unittest

from surface.authoring.source_text import omit_comments, omit_payloads


class SourceText(unittest.TestCase):
    def test_comment_markers_inside_operands(self):
        value = '  x = "https://host/#name\\\"/*"'
        source = f'/* opening\n*/\n{value} // note\n\n  y = `#` # note'
        self.assertEqual(omit_comments(source), f'{value}\n\n  y = `#`\n')

    def test_assembly_immediates_and_following_comments(self):
        source = """fragment Tail()
  | subs x10, x10, #1
asm fragment Shift n
  lsl x9, x9, #{n}
asm fn load
  | mov x9, #0
  instructions
    # advance one row
    ldp q0, q1, [x9], #32
end
fn get
  return 1 # result
"""
        expected = source.replace("    # advance one row\n", "").replace(" # result", "")
        self.assertEqual(omit_comments(source), expected)

    def test_selected_tables_keep_declarations_and_uses(self):
        source = "private table K u8\n  1 2 3\nend\ntable Shift u8\n  4\nend\n"
        self.assertEqual(omit_payloads(source, {"K"}), (source.replace("  1 2 3\n", ""), 1))

    def test_dedent_keeps_schema_and_following_instruction_block(self):
        source = "pub table Price\n  columns unit:u16\n  40\npub proc f in x:word ok = err =\n  return ok\nend\n"
        self.assertEqual(omit_payloads(source, {"Price"}), (source.replace("  40\n", ""), 1))
