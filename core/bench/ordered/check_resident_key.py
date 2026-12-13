"""Read nested resident keys through scoped field loans and reject forbidden escapes."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE/'.lake/build/bin'
SOURCE = HERE/'resident_key.vive'
MASK = 2**64 - 1


def traces():
    def key(i):
        return (i >> 2, (i ^ 3, i))
    for n in (0,1,4,10,43,128,257):
        for start in sorted({*range(min(n+2,17)), n//2, max(0,n-1), n, n+1, MASK}):
            for exclusive in (0,1):
                h = 1
                for i in sorted(range(n),key=key):
                    k = key(i)
                    if k < key(start) or (exclusive and k == key(start)):
                        continue
                    for x in (k[0], *k[1], i+37):
                        h = (h*33+x) & MASK
                yield n,start,exclusive,h


def rejected(tmp):
    header = (f'import "{os.path.relpath(SOURCE,tmp)}" (PathKey)\n'
              'import std.btree (BTreeCursor, BTreeVisit, btree_visit_close)\n'
              'proc bad in visit:BTreeVisit<PathKey,word> value:word ok visit value err visit value\n'
              '  locals view:ref<BTreeVisit<PathKey,word>> key:ref<PathKey> words:ref<owner> '
              'at:ref<word> cur:BTreeCursor<PathKey,word> k:PathKey pos:word\n')
    view = '  ref.local view visit\n'
    key = view + '  ref.field key view key\n'
    words = key + '  ref.field words key words\n'
    cases = [
        ('unpack', '  unpack visit cur pos k\n', 'private to its module'),
        ('position', view+'  ref.field at view slot\n', 'private to its module'),
        ('wrong_type', view+'  ref.field at view key\n', 'PathKey>, found ref<word>'),
        ('drop_parent', key+'  drop view\n  ref.field words key words\n', 'live read span or reference'),
        ('close', words+'  call btree_visit_close<PathKey,word> visit value cur else fail\n  ref.load pos words 0 else fail\n', 'live read span or reference'),
        ('write', words+'  owner.store words 0 7 else fail\n', 'expected owner'),
        ('malformed', '', "'read' must precede a field"),
    ]
    for name,body,message in cases:
        src = tmp/f'{name}.vive'
        source = ('opaque record Bad value:word read\n' if name == 'malformed'
                  else header + body + '  fault\nfail:\n  fault\nend\n')
        src.write_text(source)
        proc = subprocess.run([BINS/'vive','check',src],capture_output=True,text=True)
        assert proc.returncode == 1 and message in proc.stderr, (name,proc.stderr)
    return len(cases)


def main(sanitize):
    cases = list(traces())
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t).resolve()
        c=tmp/'unit.c'
        c.write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,'resident_keys','vive_keys']))
        driver=tmp/'driver.c'
        driver.write_text(r"""
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
extern bool vive_keys(uint64_t, uint64_t, uint64_t, uint64_t *);
int main(void) {
    uint64_t n, start, exclusive, expected, actual;
    unsigned total = 0;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64, &n, &start, &exclusive, &expected) == 4) {
        if (!vive_keys(n, start, exclusive, &actual) || actual != expected) return 1;
        ++total;
    }
    printf("%u\n", total);
}
""")
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        exe=tmp/'keys'
        subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime',driver,c,'-o',exe],check=True)
        data=''.join(' '.join(map(str,row))+'\n' for row in cases)
        assert int(subprocess.check_output([exe],input=data,text=True)) == len(cases)
        for n,start,exc,h in cases:
            if n <= 10 and start in (0,2,n,MASK):
                ref=json.loads(subprocess.check_output([BINS/'nativeC','reference',SOURCE,'resident_keys',
                    str(n),str(start),str(exc),'--fuel','2000000']))
                assert ref == {'status':'ok','result':h}, (n,start,exc,h,ref)
        negative=rejected(tmp)
    print(f'{len(cases)} resident-key scans agree, {negative} invalid clients or declarations rejected')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
