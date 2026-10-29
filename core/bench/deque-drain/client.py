"""Instantiate the double-ended drain with the same word and owner representation as retain."""
import os
from pathlib import Path

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
def make(directory,kind):
    close='''call deque_drain_close<word> drain q -> done pending_close
pending_close:
  call deque_drain_close<word> drain q -> done pending_close
done:
  return ok''' if kind=='word' else '''jump remaining
remaining:
  call deque_drain_next<Resident> drain item else release
  call dispose_item item -> remaining remaining
release:
  call deque_drain_finish_empty<Resident> drain q -> done remaining
done:
  return ok'''
    helpers=(CORE/'bench/deque-filter'/(kind+'.vive.inc')).read_text()
    source=(HERE/'trace.vive.in').read_text().replace('@HELPERS@',helpers)
    source=source.replace('@T@','word' if kind=='word' else 'Resident').replace('@CLOSE@',close)
    output=directory/'trace.vive'
    output.write_text(source.replace('@LIB@',os.path.relpath(CORE/'std/owned_deque.vive',directory)))
    return output
