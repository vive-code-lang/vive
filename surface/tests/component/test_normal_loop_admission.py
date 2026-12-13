"""Return, refusal and cleanup compose across reader loops and imported calls."""
import unittest

from surface.tests.fixtures.loop_cleanup import READER, controls, reference, replay
from surface.tests.fixtures.packages import workspace


class NormalLoopAdmission(unittest.TestCase):
    def test_imported_loop_preserves_file_events_and_error_precedence(self):
        replay(self, READER, 'baseline', 'malformed-cleanup')

    def test_early_error_uses_the_local_binding_even_when_cleanup_uses_its_name(self):
        source = READER.replace('      i += 1', """      ignored:Code := 0
      if i == 1
        on fail fail
        return finish(move h,Err(ignored),replace)?
      i += 1""")
        case = next(row for row in controls.corpus()['keep'] if row['id'] == 'three-reads')
        with workspace() as work:
            (work / 'reader.vive').write_text(source)
            self.assertEqual(reference(work, case, entry='run', replace=False),
                             dict(status='ok', result=dict(tag='Err', payload=[0])))

    def test_retained_parent_keeps_its_own_read_position(self):
        source = READER.replace('pub fn run(limit:', 'fn run(edit parent:Reader, limit:') + '''
pub fn start(limit:Count, mode:Mode, value:Byte, replace:bool):Reply
  if try invoke p.open_reader(parent,opened)
    on fail invoke p.close_reader(parent,ignored) either
    child := run(edit parent,limit,mode,value,replace)?
    invoke p.read_reader parent data ?
    reply:Reply := match child
      Ok(total) => Ok(total + Total(data))
      Err(code) => Err(code)
    on fail fail
    return finish(move parent,reply,replace)?
  return Err(Code(opened))
'''
        case = next(row for row in controls.corpus()['keep'] if row['id'] == 'three-reads')
        with workspace() as work:
            (work / 'reader.vive').write_text(source)
            # The child reads 2, 3 and 5. Its parent still reads 2 first.
            self.assertEqual(reference(work, case, entry='start', replace=False),
                             dict(status='ok', result=dict(tag='Ok', payload=[12])))


if __name__ == '__main__':
    unittest.main()
