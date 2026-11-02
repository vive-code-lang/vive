"""Instantiate the double-ended drain with the same word and owner representation as retain."""
from collections import deque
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


DRIVER = '''#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_drain(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char** argv) {
    if(argc!=8)return 2;
    uint64_t x[7],h=0;
    for(int i=0;i<7;++i)x[i]=strtoull(argv[i+1],NULL,10);
    if(!vive_drain(x[0],x[1],x[2],x[3],x[4],x[5],x[6],&h))return 1;
    printf("%" PRIu64 "\\n",h);
}'''


def cases(n):
    bounds = [
        ('whole', 0, n, 0, n),
        ('prefix', 0, n // 4, 0, 0),
        ('suffix', 3 * n // 4, n, 1, 0),
        ('near-front', n // 8, 3 * n // 8, 0, 0),
        ('near-back', 5 * n // 8, 7 * n // 8, 1, 0),
        ('partial-alternating', n // 4, 3 * n // 4, 2, n // 8),
        ('empty', n // 2, n // 2, 0, 1),
    ]
    return [(label, (n, n, n // 3, lo, hi, style, limit))
            for label, lo, hi, style, limit in bounds]

def expected(case):
    _, n, front, lo, hi, style, limit = case
    ring = [*range(front - 1, -1, -1), *range(front, n)]
    pending = deque(ring[lo:hi])
    mask = (1 << 64) - 1
    def fold(h, item):
        return ((33 * h + item) * 33 + (item & 3)) & mask
    h = 11
    for seen in range(limit):
        h = (33 * h + len(pending)) & mask
        if not pending:
            break
        back = style == 1 or (style == 2 and seen % 2 == 1)
        h = fold(h, pending.pop() if back else pending.popleft())
    h = (33 * h + (9 if pending else 7)) & mask
    survivors = ring[:lo] + ring[hi:]
    h = (33 * h + len(survivors)) & mask
    for item in survivors:
        h = fold(h, item)
    return h
