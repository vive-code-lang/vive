"""Exercise resident and field loans at the checked source boundary."""
import ctypes
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile
from textwrap import dedent

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE/'.lake/build/bin'
MAX = 2**64 - 1


def reject(tmp, name, slots, operations, reason, declarations=''):
    path = tmp / (name + '.vive')
    path.write_text('import storage\n' + declarations + '\n' + dedent(slots).strip() + '\n' +
                    dedent(operations).strip() + '\nend\n')
    p = subprocess.run([BIN/'vive', 'check', path], capture_output=True, text=True)
    assert p.returncode == 1 and reason in p.stderr, (name, reason, p.stderr)


def rejections(tmp):
    word = 'proc bad in x:word ok x err x\n  locals r:ref<word>'
    for name, write in [('set', 'set x 0'), ('bin', 'add x x 1'), ('select', 'select.lt x 0 1 2 3')]:
        reject(tmp, name, word, f'ref.local r x\n{write}\ndrop r\nreturn ok', 'live read span or reference')
    reject(tmp, 'byte_output', 'proc bad in x:word src:bytes ok = err =\n  locals r:ref<word>',
           'ref.local r x\nbytes.load x src 0 else done\ndone:\ndrop r\nreturn ok', 'live read span or reference')
    reject(tmp, 'owner_output', 'proc bad in x:word src:owner ok = err =\n  locals r:ref<word>',
           'ref.local r x\nowner.load x src 0 else done\ndone:\ndrop r\nreturn ok', 'live read span or reference')
    reject(tmp, 'argument', word, 'ref.local r x\ncall edit x else done\ndone:\ndrop r\nreturn ok',
           'live read span or reference', 'proc edit in value:word ok value err value\n set value 3\n return ok\nend')
    for name, update in [('swap','buffer.swap vec 0 1'), ('reserve','buffer.reserve vec 8'),
                         ('exchange','buffer.exchange vec 0 item')]:
        reject(tmp, name, 'proc bad in vec:buffer<word> item:word ok = err =\n  locals r:ref<word>',
               'buffer.borrow r vec 0 else refused\n'+update+' else close\nclose:\ndrop r\nrefused:\nreturn ok', 'live read span or reference')
    reject(tmp, 'vacant', 'proc bad in vec:slots<word> ok = err =\n  locals r:ref<word> x:word',
           'slots.borrow r vec 0 -> close miss\nclose:\ndrop r\nreturn ok\nmiss:\nref.word x r\nreturn err', 'not definitely live')
    reject(tmp, 'drop_parameter', 'proc bad in r:ref<word> ok r err r', 'drop r\nreturn ok', 'cannot be dropped')
    reject(tmp, 'move', word+' s:ref<word>', 'ref.local r x\nmove r s\ndrop s\nreturn ok', 'cannot be moved')
    reject(tmp, 'escape', 'proc bad in x:word out?:ref<word> ok x out err x', 'ref.local out x\nreturn ok', 'must remain live on both exits')
    reject(tmp, 'record_escape', 'proc bad in - ok - err -', 'return ok', 'cannot be stored', 'record Bad loan:ref<word>')
    reject(tmp, 'buffer_escape', 'proc bad in vec:buffer<ref<word>> ok = err =', 'return ok', 'cannot be stored')
    reject(tmp, 'nested', 'proc bad in rec:Outer ok = err =\n locals root:ref<Outer> child:ref<word>',
           'ref.local root rec\nref.field child root tag\ndrop root\ndrop child\nreturn ok', 'live read span or reference', 'record Outer tag:word')


    reject(tmp, 'mixed_eq', 'proc bad in left:ref<word> right:ref<owner> result?:word ok = result err =',
           'ref.eq result left right\nreturn ok', 'expected ref<word>')
    reject(tmp, 'store_eq', 'proc bad in left:ref<buffer<word>> result?:word ok = result err =',
           'ref.eq result left left\nreturn ok', 'key')


def main():
    probe = HERE/'probe.vive'
    cc = os.getenv('CC', 'clang')
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t)
        rejections(tmp)
        c = tmp/'probe.c'
        c.write_bytes(subprocess.check_output([BIN/'nativeC', 'export', probe, 'borrowed_order', 'vive_order']))
        lib = tmp/'probe.so'
        subprocess.run([cc, '-O3', '-fPIC', '-shared', '-std=c11', '-I', CORE/'runtime', c, '-o', lib], check=True)
        order = ctypes.CDLL(str(lib)).vive_order
        word = ctypes.c_uint64
        order.argtypes = [word]*8+[ctypes.POINTER(word)]
        order.restype = ctypes.c_bool
        variants = [(0,0,0,0),(0,0,0,MAX),(0,1,0,0),(0,1,MAX,0),(0,2,0,0),(0,2,3,0),
                    (0,2,3,MAX),(0,5,1,0),(0,5,2,0),(1,0,0,0),(2**63,2,3,1),(MAX,3,MAX,MAX)]
        def key(fields):
            tag,n,last,ident = fields
            return (tag, ([0]*(n-1) + [last]) if n else [], ident)
        for i, (a,b) in enumerate(itertools.product(variants, repeat=2)):
            ordering = int(key(a) >= key(b)) + int(key(a) > key(b))
            expected = ordering * 100 + int(key(a) == key(b)) * 10 + 1
            dst = word(MAX)
            assert order(*a,*b,ctypes.byref(dst)) and dst.value == expected, (a,b,dst.value)
            if i % 5 == 0:
                output = subprocess.check_output([BIN/'nativeC','reference',probe,'borrowed_order',*map(str,a+b)])
                assert json.loads(output) == {'status':'ok','result':expected}
        print('144 borrowed order, equality and reflexivity cases match the tuple oracle; illegal mutations, escapes and invalid loans reject')


if __name__ == '__main__':
    main()
